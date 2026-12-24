import Refine.Frazil.Statement.Dense
import Refine.Frazil.Proof.Joined.Turns
import Refine.SeedEngine.Proof.Plan.Facts
/-! # The machine finds its strings on dense streams -/
noncomputable section
namespace Refine.Frazil.Joined.Dry
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (keys.Keys)
open seed_engine.program (Step Folds)
variable {x : Party} {aes : Cipher} {k : keys.Keys} {t : Tape}

/-! ## Draws -/
/-- n draws from place i on end within c bytes, if these lie under 2^56. -/
def Within {α : Type} (i c : ℕ) (a : Option (α × ℕ)) : Prop := ∃ x, a = some x ∧ (i + c ≤ 2 ^ 56 → x.2 ≤ i + c)
theorem Within.map {α β : Type} {i c c' : ℕ} {a : Option (α × ℕ)} (h : Within i c a) (f : α → β) (e : c ≤ c') :
    Within i c' (a.map fun r => (f r.1, r.2)) :=
  let ⟨y, a, b⟩ := h; ⟨_, by rw [a]; rfl, fun q => by have := b (by omega); dsimp only; omega⟩
theorem many (one : ℕ → Option (ℕ × ℕ)) (all : ℕ → ℕ → Option (List ℕ × ℕ)) (h0 : ∀ i, all 0 i = some ([], i))
    (hs : ∀ n i, all (n + 1) i = (one i).bind fun a => (all n a.2).map fun b => (a.1 :: b.1, b.2)) (h : ∀ i, Soon i (one i)) (n i : ℕ) :
    Within i (1024 * n) (all n i) := by
  induction n generalizing i with
  | zero => exact ⟨_, h0 i, fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨a, ea, la⟩ := h i
    obtain ⟨b, eb, lb⟩ := ih a.2
    refine ⟨_, by rw [hs, show one i = some a from ea, Option.bind_some, eb]; rfl, fun q => ?_⟩
    have := la (by omega)
    have := lb (by omega)
    dsimp only; omega
section
variable (h : DenseTape t) (n i : ℕ)
include h
theorem manyQ : Within i (1024 * n) (manyBelowQ t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => (h i).1) n i
theorem manyWide : Within i (1024 * n) (manyBelowWide t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => (h i).2.1) n i
theorem manyLarge : Within i (1024 * n) (Large.manyBelowP t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => (h i).2.2.1) n i
theorem manyShort : Within i (1024 * n) (manyBelowP t n i) := many _ _ (fun _ => rfl) (fun _ _ => rfl) (fun i => (h i).2.2.2) n i
theorem next {ring : Ring} (hr : RingOk ring) : Within i (2 ^ 15 * n + 1) (nextVec t i ring n) := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨m, rfl | rfl, -, hm⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · exact ⟨_, rfl, fun _ => by dsimp only; omega⟩
  · exact (manyQ h n i).map _ (by omega)
  · exact ⟨_, rfl, fun _ => by dsimp only; omega⟩
  · exact (manyQ h (11 * n) i).map _ (by omega)
  · have := Nat.mul_le_mul_left n hm
    exact ⟨_, rfl, fun _ => by simp only [ringBytes]; omega⟩
  · have := Nat.mul_le_mul_right n hm
    exact ⟨_, rfl, fun _ => by simp only [ringBytes, Nat.mul_assoc]; omega⟩
  · exact (manyWide h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.big (l.map fun x => (x : SeedEngine.Fp))) (by omega)
  · exact (manyWide h (6 * n) i).map _ (by omega)
  · exact (manyLarge h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.large (l.map fun x => (x : Large.Fp))) (by omega)
  · exact (manyLarge h (6 * n) i).map _ (by omega)
  · exact (manyShort h n i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.ten (l.map fun x => (x : Fs))) (by omega)
  · exact (manyShort h (26 * n) i).map (c' := 2 ^ 15 * n + 1) (fun l => Vec.p26 (pList n l)) (by omega)
end
theorem Within.isSome {α : Type} {i c} {a : Option (α × ℕ)} (h : Within i c a) : a.isSome := let ⟨_, e, _⟩ := h; by simp [e]
theorem fold_some {α β : Type} (f : β → α → Option β) (l : List α) (h : ∀ b, ∀ a ∈ l, (f b a).isSome) (b : β) : (l.foldlM f b).isSome := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h b a (by simp))
    rw [List.foldlM_cons, e]
    exact ih (fun b a m => h b a (by simp [m])) y
theorem mapM_some {α β : Type} (f : α → Option β) (l : List α) (h : ∀ a, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h a)
    obtain ⟨z, e'⟩ := Option.isSome_iff_exists.1 ih
    simp [List.mapM_cons, e, e']
theorem nextVecs_some (h : DenseTape t) (l : List Ring) (hl : ∀ r ∈ l, RingOk r) (i : ℕ) : (nextVecs t i l).isSome := by
  induction l generalizing i with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨a, e, -⟩ := next h 1 i (hl r (by simp))
    simpa [nextVecs, e] using ih (fun r m => hl r (by simp [m])) a.2
theorem padded_some (h : DenseTape t) (l : ℕ) (plus : Bool) : ∀ (steps : List Step) (v : List Vec) (i : ℕ), (∀ s ∈ steps, RingOk s.ring ∧ 0 < s.count.val) →
    i + 2 ^ 16 * (steps.map (·.count.val)).sum ≤ 2 ^ 56 → (Party.padded t l plus steps v i).isSome
  | [], _, _, _, _ => by simp [Party.padded]
  | _ :: _, [], _, _, _ => by simp [Party.padded]
  | s :: rest, v :: more, i, ok, le => by
    rw [List.map_cons, List.sum_cons] at le
    have c := (ok s (by simp)).2
    have tail (j : ℕ) (hj : j ≤ i + 2 ^ 16 * s.count.val) := padded_some h l plus rest more j (fun s m => ok s (by simp [m])) (by omega)
    unfold Party.padded
    split
    · obtain ⟨a, e, b⟩ := next h s.count.val i (ok s (by simp)).1
      have := b (by omega)
      rw [e, Option.filter_some, if_pos (by simp only [decide_eq_true_eq]; omega)]
      simpa using tail a.2 (by omega)
    · simpa using tail i (by omega)
theorem batch_some (h : DenseTape t) (P f m i) : (Check.batch P f m t i).isSome := by
  unfold Check.batch
  split <;> simp only [Option.isSome_map, Check.Side.batch, Check.Side.batchWhole, Check.checkK, Check.checkF, Check.checkSix, Check.checkLarge,
    Check.checkP, Option.isSome_some]
  exacts [(manyWide h ..).isSome, (manyShort h ..).isSome, (manyLarge h ..).isSome, (manyQ h ..).isSome]
theorem foldAt_some (h : DenseTape t) (P f m l i c) : (Check.foldAt P f m l t i c).isSome := by
  rcases c with σ | σ | ⟨n, σ⟩ | σ | σ | σ <;> simp only [Check.foldAt, Option.isSome_map, Check.Side.fold, Check.checkK, Check.checkF, Check.checkSix,
    Check.checkLarge, Check.checkP, Option.isSome_some]
  exacts [(manyQ h ..).isSome, (manyWide h ..).isSome, (manyShort h ..).isSome, (manyLarge h ..).isSome]

/-! ## Steps -/
/-- a does not halt for want of strings, and each result meets Q. -/
def Moist {α : Type} (a : Halts α) (Q : α → Prop) : Prop := a ≠ .error .dry ∧ Sat a Q
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem Moist.pure {a : α} (h : Q a) : Moist (pure a) Q := ⟨nofun, .pure h⟩
theorem Moist.bind {a : Halts β} {f : β → Halts α} (h : Moist a R) (hf : ∀ r, R r → Moist (f r) Q) : Moist (a >>= f) Q := by
  cases a with
  | ok r => exact hf r (h.2 r rfl)
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), nofun⟩
theorem Moist.map {a : Halts β} {f : β → α} (h : Moist a fun r => Q (f r)) : Moist (f <$> a) Q := by
  cases a with
  | ok r => exact .pure (h.2 r rfl)
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), nofun⟩
theorem Moist.ite {c : Prop} {_ : Decidable c} {a b : Halts α} (h : c → Moist a Q) (h' : ¬ c → Moist b Q) : Moist (if c then a else b) Q := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Moist.need (p : Prop) : Moist (need p) fun _ => True := by
  unfold Batch.need; split
  exacts [⟨nofun, fun _ _ => trivial⟩, ⟨nofun, fun _ _ => trivial⟩]
theorem Moist.draws {o : Option α} (h : o.isSome) : Moist (draws o) fun _ => True := by
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 h
  exact ⟨nofun, fun _ _ => trivial⟩
end
/-- The coins come from a dense stream. -/
def Coins (x : Party) : Prop := ∀ c ∈ x.coins, DenseTape c.1
/-- y has the plan, the round and dense coins. -/
def Keeps (x y : Party) : Prop := y.plan = x.plan ∧ y.done = x.done ∧ Coins y
theorem no_link (n : x.plan.link = none) (i r : ℕ) : ¬ AtLink x.plan i r := fun ⟨_, m, _⟩ => by simp [n] at m
theorem ends_coins {α : Type} {a : Move α} (h : Coins a.2) : Coins (Party.ends a).2 := by
  unfold Party.ends; split <;> exact h

variable (D : Dense) (n : x.plan.link = none) (c : Coins x)
include n c
theorem linkStep_moist : Moist x.linkStep fun a => a.2 = x := by
  unfold Party.linkStep
  split
  · exact .pure rfl
  · rw [if_neg (no_link n _ _), if_neg (no_link n _ _), if_neg (no_link n _ _)]; exact .pure rfl
omit n in
theorem weighRows_moist : Moist x.weighRows (Keeps x) := by
  unfold Party.weighRows
  split
  · exact .pure ⟨rfl, rfl, c⟩
  · rename_i y e
    exact (Moist.need _).bind fun _ _ => (Moist.draws (fold_some _ _ (fun _ _ _ => by simpa using batch_some (c y e) ..) _)).bind fun _ _ =>
      .pure ⟨rfl, rfl, by rintro _ ⟨⟩; exact c y e⟩
theorem prepare_moist : Moist x.prepare fun a => Keeps x a.2 := by
  unfold Party.prepare
  have self : Keeps x x.form := ⟨rfl, rfl, c⟩
  refine .ite (fun _ => .pure ⟨rfl, rfl, c⟩) fun _ => .ite (fun _ => .pure self) fun _ => ?_
  have rest (a : Move Unit) (h : a.2 = x.form) {p d e : Prop} [Decidable p] [Decidable d] [Decidable e]
      {g : Party → Halts (Move Unit)} (hg : ∀ y, Keeps x y → Moist (g y) fun b => Keeps x b.2) : Moist
        (if p then pure a else if d then pure (.error .Order, a.2) else if e then a.2.weighRows >>= g else pure a.2 >>= g) fun b => Keeps x b.2 :=
    .ite (fun _ => .pure (h ▸ self)) fun _ => .ite (fun _ => .pure (h ▸ self)) fun _ => .ite
      (fun _ => h ▸ (weighRows_moist (x := x.form) c).bind fun y e => hg y e) fun _ => (Moist.pure (Q := Keeps x) (h ▸ self)).bind hg
  exact .ite (fun _ => (linkStep_moist (x := x.form) n c).bind fun a e => rest a e fun y q => (Moist.need _).bind fun _ _ => .pure q)
    fun _ => (Moist.pure (Q := fun a : Move Unit => a.2 = x.form) rfl).bind fun a e => rest a e fun y q => (Moist.need _).bind fun _ _ => .pure q
include D
theorem take_moist (b) : Moist (x.take aes k b) fun a => Coins a.2 := by
  unfold Party.take
  refine .map (Q := fun a : Move Unit => Coins a.2) (And.imp_right (fun s r e => ends_coins (s r e)) (?_ : Moist _ fun a : Move Unit => Coins a.2))
  refine .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .pure c
  · unfold Party.joined
    exact .ite (fun _ => .pure c) fun _ => .ite (fun _ => .pure c) fun _ => .ite (fun _ => (Moist.need _).bind fun _ _ => .pure c) fun _ => .pure c
  · unfold Party.takenTagged
    split
    · exact .pure c
    unfold Party.taken
    refine .ite (fun _ => .pure c) fun _ => .ite (fun _ => .pure c) fun _ => Moist.bind (R := fun _ => True) ?_ fun _ _ =>
      Moist.bind (R := fun _ => True) ?_ fun _ _ => .pure (by rintro _ ⟨⟩; exact (D [] _ _).2)
    · unfold Party.weigh
      split
      · rw [if_neg (no_link n _ _)]; exact .pure trivial
      · exact .pure trivial
    · unfold Party.fold
      refine (Moist.need _).bind fun _ _ => .draws (fold_some _ _ (fun a y _ => ?_) _)
      split
      · simpa using foldAt_some (D [] _ _).2 ..
      · rfl
omit n in
theorem round_moist (hp : Plain x.plan) (d : x.done < rounds x.plan) : Moist (x.round k) fun a => Coins a.2 := by
  unfold Party.round
  have sub : x.mine.Sublist (Batch.places x.plan (x.done + 1)) := List.filter_sublist
  have lt := hp.counts_lt (r := x.done + 1) (by omega) d sub
  have bl := hp.bundle_lt (r := x.done + 1) (by omega) d .Residue
  have bs := hp.bundle_lt (r := x.done + 1) (by omega) d .Short
  rw [cap] at lt bl bs
  refine (Moist.need _).bind fun _ _ => .ite (fun _ => .pure c) fun _ => (Moist.draws (fold_some _ _ (fun v l _ => ?_) _)).bind fun _ _ => ?_
  · refine padded_some (D _ _ _).1 _ _ _ _ _ (fun s m => ?_) (by rw [List.map_map]; exact (by omega : ∀ a : ℕ, a < 2 ^ 32 → 0 + 2 ^ 16 * a ≤ 2 ^ 56) _ lt)
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    have S := hp.steps p ((hp.mem_places (by omega) d).1 (sub.subset mp)).1
    exact ⟨S.1.imp_right (·.imp (·.1) (·.1)), S.2.1⟩
  · refine .ite (fun _ => .pure c) fun no => absurd ⟨fun b _ => ?_, fun b _ => ?_⟩ no
    · obtain ⟨y, e, l⟩ := manyQ (t := coverTape k b "seed-engine/cover-residues" (x.done + 1) x.g) (D _ _ _).1 (bundle x.plan (x.done + 1) .Residue) 0
      exact ⟨y.1, y.2, (l (by omega)).trans (by omega), e⟩
    · obtain ⟨y, e, l⟩ := manyShort (t := coverTape k b "seed-engine/cover-short" (x.done + 1) x.g) (D _ _ _).1 (bundle x.plan (x.done + 1) .Short) 0
      exact ⟨y.1, y.2, (l (by omega)).trans (by omega), e⟩
omit n in
theorem sealedRound_moist (hp : Plain x.plan) (d : x.done < rounds x.plan) : Moist (x.sealedRound k) fun a => Coins a.2 :=
  .map ((round_moist D c hp d).imp_right fun s b e => by
    have := s b e
    beta_reduce
    split
    · obtain ⟨_, q⟩ := seal_shape (x := b.2) (k := k) ‹_›
      dsimp only; rw [q]; exact this
    · exact this)
omit n in
theorem verdict_moist (hp : Plain x.plan) : Moist (x.verdict aes k) fun a => Coins a.2 := by
  obtain ⟨-, m, m1, m2, sub⟩ := hp.rings
  have ok : ∀ r ∈ checkRings x.plan, RingOk r := fun r hr => by
    have := sub.subset hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RingOk, PlainRing, WideRing, ShortRing, m1, m2]
  have one (y : Party) (e : y.plan = x.plan) (v : ℕ) : (y.toTarget k v).isSome := by
    simp only [Party.toTarget, Option.isSome_map, covered, e]
    exact fold_some _ _ (fun _ _ _ => by rw [Option.isSome_map]; exact nextVecs_some (D _ _ _).1 _ ok 0) _
  unfold Party.verdict
  dsimp only
  split <;> refine (Moist.need _).bind fun _ _ => Moist.bind (.draws (mapM_some _ _ fun _ => one _ ?_ _)) fun _ _ =>
    Moist.bind (.draws (one _ ?_ _)) fun _ _ => .pure c <;> rfl
theorem send_moist (hp : Plain x.plan) (d : x.done ≤ rounds x.plan) : Moist (x.send aes k) fun a => Coins a.2 := by
  unfold Party.send
  refine .map (And.imp_right (fun s r e => ends_coins (s r e)) (?_ : Moist _ fun a : Move Common.Bytes => Coins a.2))
  unfold Party.message
  have rest (a : Move Unit) (h : Keeps x a.2) : Moist (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
        pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                              mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }))
      fun b => Coins b.2 := by
    split
    · exact .pure h.2.2
    · exact .ite (fun _ => (verdict_moist D h.2.2 (h.1 ▸ hp)).bind fun _ q => .pure q)
        fun e => (sealedRound_moist D h.2.2 (h.1 ▸ hp) (by rw [h.1, h.2.1]; omega)).bind fun _ q => .pure q
  exact .ite (fun _ => .pure c) fun _ => .ite (fun _ => (Moist.pure (Q := fun a : Move Unit => Keeps x a.2) ⟨rfl, rfl, c⟩).bind rest)
    fun _ => (prepare_moist n c).bind rest

omit D n c
theorem ends_plan {α : Type} (a : Move α) : (Party.ends a).2.plan = a.2.plan := by unfold Party.ends; split <;> rfl
theorem map_sat {α β : Type} {a : Halts β} {f : β → α} {Q : α → Prop} (h : Sat a fun r => Q (f r)) : Sat (f <$> a) Q := by
  cases a with
  | ok r => exact .pure (h r rfl)
  | error e => nofun
theorem take_plan (b) : Sat (x.take aes k b) fun a => a.2.plan = x.plan := by
  unfold Party.take
  refine map_sat fun r e => (ends_plan _).trans ((?_ : Sat _ fun a : Move Unit => a.2.plan = x.plan) r e)
  refine .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .pure rfl
  · unfold Party.joined
    exact .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .bind fun _ _ => .pure rfl) fun _ => .pure rfl
  · unfold Party.takenTagged
    split
    · exact .pure rfl
    unfold Party.taken
    exact .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .pure rfl) fun _ => .bind fun _ _ => .bind fun _ _ => .pure rfl
theorem send_plan : Sat (x.send aes k) fun a => a.2.plan = x.plan := by
  unfold Party.send
  refine map_sat fun r e => (ends_plan _).trans ((?_ : Sat _ fun a : Move Common.Bytes => a.2.plan = x.plan) r e)
  unfold Party.message
  have rest (a : Move Unit) (h : Same x a.2) : Sat (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
        pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                              mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }))
      fun b => b.2.plan = x.plan := by
    split
    · exact .pure h.1
    · exact .ite (fun _ => .bind fun b e => .pure (h.trans (verdict_same b e)).1) fun _ => .bind fun b e => .pure (h.trans (sealedRound_same b e)).1
  exact .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .bind fun a e => rest a (by cases e; exact .refl x))
    fun _ => .bind fun a e => rest a (prepare_same a e)
variable (E : Engine) (W : Words64)
include D E W
theorem reached_coins (h : Reached aes x) : x.plan.link = none → Coins x := by
  induction h with
  | start k s q held P x out _ _ _ _ e =>
    unfold Batch.start at e
    split at e <;> cases e
    exact fun _ => nofun
  | take x k b a _ _ e ih => exact fun n => have n := take_plan _ a e ▸ n; (take_moist D n (ih n) _).2 a e
  | send x k a h _ e ih =>
    obtain ⟨ok, -, -, d⟩ := E.rules W _ x h
    exact fun n => have n := send_plan a e ▸ n; (send_moist D n (ih n) ok.plain d).2 a e
  | settle x _ ih =>
    unfold Party.settle
    rw [ends_plan]
    split <;> exact fun n => ends_coins (ih n)
  | finish x b _ ih => exact fun n => ends_coins (ih ((congrArg (·.link) (ends_plan _)).symm.trans n))
  | stop x _ ih => exact ih
  | gift x y _ g ih => cases g <;> exact ih
theorem machine (h : Reached aes x) (n : x.plan.link = none) : x.send aes k ≠ .error .dry ∧ ∀ b, x.take aes k b ≠ .error .dry :=
  let ⟨ok, _, _, d⟩ := E.rules W _ x h
  have c := reached_coins D E W h n
  ⟨(send_moist D n c ok.plain d).1, fun b => (take_moist D n c b).1⟩
omit D E W in
theorem zero_dense : DenseTape fun _ => 0 := fun i => by
  have z (j m : ℕ) : number (Refine.Mldsa.read (fun _ => 0) j m) = 0 := by
    rw [show Refine.Mldsa.read (fun _ => (0 : Fin 256)) j m = List.replicate m 0 by simp [Refine.Mldsa.read]]
    simp [number]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ∃ k, triple (fun _ => 0) (i + 3 * k) < q := ⟨0, by simp [triple, z]⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by simp [triple, z])]; omega⟩
  · have h : ∃ k, number (Refine.Mldsa.read (fun _ => 0) (i + 8 * k) 8) < wideRoom := ⟨0, by rw [z]; decide⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by rw [z]; decide)]; omega⟩
  · have h : ∃ k, number (Refine.Mldsa.read (fun _ => 0) (i + 8 * k) 8) < Large.room Large.P := ⟨0, by rw [z]; decide⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by rw [z]; decide)]; omega⟩
  · have h : ∃ k, double (fun _ => 0) (i + 2 * k) < 1021 := ⟨0, by simp [double, z]⟩
    exact ⟨_, dif_pos h, fun _ => by rw [(Nat.find_eq_zero h).2 (by simp [double, z])]; omega⟩

end Refine.Frazil.Joined.Dry
