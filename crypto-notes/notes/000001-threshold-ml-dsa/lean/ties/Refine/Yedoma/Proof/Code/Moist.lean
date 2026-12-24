import Refine.Yedoma.Proof.Code.Streams
/-! # A target in a batch finds its strings on dense streams, and the steps of its stage -/
noncomputable section
namespace Refine.Yedoma.Joined.Dry
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Classical
open seed_engine (keys.Keys)
open Common (Bytes)
variable {x : Party} {aes : Cipher} {k : keys.Keys} {p : Prop}

/-- If p holds, a does not halt for want of strings. Each result meets Q. -/
def Moist {α : Type} (p : Prop) (a : Halts α) (Q : α → Prop) : Prop := (p → a ≠ .error .dry) ∧ ∀ r, a = .ok r → Q r
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem Moist.pure {a : α} (h : Q a) : Moist p (pure a) Q := ⟨fun _ => nofun, fun _ e => by cases e; exact h⟩
theorem Moist.bind {a : Halts β} {f : β → Halts α} (h : Moist p a R) (hf : ∀ r, R r → Moist p (f r) Q) : Moist p (a >>= f) Q := by
  cases a with
  | ok r => exact hf r (h.2 r rfl)
  | error e => exact ⟨fun t c => h.1 t (by cases c; rfl), nofun⟩
theorem Moist.map {a : Halts β} {f : β → α} (h : Moist p a R) (hf : ∀ r, R r → Q (f r)) : Moist p (f <$> a) Q := by
  cases a with
  | ok r => exact .pure (hf r (h.2 r rfl))
  | error e => exact ⟨fun t c => h.1 t (by cases c; rfl), nofun⟩
theorem Moist.mono {a : Halts α} {Q' : α → Prop} (h : Moist p a Q) (i : ∀ r, Q r → Q' r) : Moist p a Q' := ⟨h.1, fun r e => i r (h.2 r e)⟩
theorem Moist.ite {c : Prop} {_ : Decidable c} {a b : Halts α} (h : c → Moist p a Q) (h' : ¬ c → Moist p b Q) :
    Moist p (if c then a else b) Q := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem Moist.need {c : Prop} {f : Unit → Halts α} (h : Moist p (f ()) Q) : Moist p (Batch.need c >>= f) Q := by
  unfold Batch.need; split
  exacts [h, ⟨fun _ => nofun, nofun⟩]
theorem Moist.some {o : Option α} (h : p → o.isSome) : Moist p (draws o) fun _ => True := by
  cases o with
  | none => exact ⟨fun t => by simpa using h t, nofun⟩
  | some y => exact ⟨fun _ => nofun, fun _ _ => trivial⟩
theorem Moist.draws {o : Option β} {f : β → Halts α} (h : o.isSome) (hf : ∀ r, Moist p (f r) Q) : Moist p (draws o >>= f) Q :=
  (Moist.some fun _ => h).bind fun r _ => hf r
theorem Moist.foldlM {l : List β} {f : α → β → Halts α} {a : α} (h : Q a) (hs : ∀ a, ∀ b ∈ l, Q a → Moist p (f a b) Q) :
    Moist p (l.foldlM f a) Q := by
  induction l generalizing a with
  | nil => exact .pure h
  | cons b l ih =>
    rw [List.foldlM_cons]
    exact (hs a b (by simp) h).bind fun r hr => ih hr fun a b hb => hs a b (by simp [hb])
theorem ends_cases (a : Move α) : (∃ u, a.1 = .ok u ∧ Party.ends a = a) ∨ ∃ e, a.1 = .error e ∧ Party.ends a = (.error e, a.2.stop) := by
  obtain ⟨e | u, y⟩ := a
  exacts [.inr ⟨e, rfl, rfl⟩, .inl ⟨u, rfl, rfl⟩]
end

/-- The coins come from a dense stream. -/
def Coins (x : Party) : Prop := ∀ c ∈ x.coins, DenseTape c.1
/-- y has the plan, the holder and the round of x, and dense coins. -/
def Keeps (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧ Coins y
theorem Keeps.trans {x y z : Party} (a : Keeps x y) (b : Keeps y z) : Keeps x z := ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2⟩
/-- What a reply changes, and what a message changes. -/
def Took (x : Party) (a : Move Unit) : Prop := a.2.plan = x.plan ∧ Coins a.2 ∧ (a.2.stage = .Stopped ∧ a.1 ≠ .ok () ∨
  a.2.me = x.me ∧ a.2.stage = .Ready ∧ (x.stage = .Joined ∧ a.2.done = x.done ∨ x.stage = .Sent ∧ a.2.done = x.done + 1))
def Gave (x : Party) (a : Move Bytes) : Prop := Keeps x a.2 ∧ (a.2.stage = .Stopped ∧ (∀ u, a.1 ≠ .ok u) ∨
  (x.stage = .Ready ∨ x.stage = .Prepared) ∧ a.2.stage = if x.done = rounds x.plan then .Verdict else .Sent)

variable (D : Dense) (c : Coins x)
include c
theorem weighRows_moist : Moist p x.weighRows (Keeps x) := by
  unfold Party.weighRows
  split
  · exact .pure ⟨rfl, rfl, rfl, c⟩
  · rename_i y e
    exact .need (.draws (fold_some _ _ (fun _ _ _ => by simpa using batch_some (c y e) ..) _) fun _ =>
      .pure ⟨rfl, rfl, rfl, by rintro _ ⟨⟩; exact c y e⟩)
include D
theorem linkStep_moist : Moist p x.linkStep fun a => Keeps x a.2 := by
  have self : Keeps x x := ⟨rfl, rfl, rfl, c⟩
  unfold Party.linkStep
  split
  · exact .pure self
  refine .ite (fun _ => .need (.pure ?_)) fun _ => .ite (fun _ => .need (.draws (prove_some D ..) fun _ => .pure self)) fun _ =>
    .ite (fun _ => .need (.pure self)) fun _ => .pure self
  split <;> exact self
theorem prepare_moist : Moist p x.prepare fun a => Keeps x a.2 ∧ (a.1 = .ok () → x.stage = .Ready) := by
  unfold Party.prepare
  have self : Keeps x x := ⟨rfl, rfl, rfl, c⟩
  refine .ite (fun _ => .pure ⟨self, nofun⟩) fun s => .mono (Q := fun a : Move Unit => Keeps x a.2) ?_ fun _ h => ⟨h, fun _ => not_not.1 s⟩
  refine .ite (fun _ => .pure self) fun _ => ?_
  have rest (a : Move Unit) (h : Keeps x a.2) {b d e : Prop} [Decidable b] [Decidable d] [Decidable e]
      {g : Party → Halts (Move Unit)} (hg : ∀ y, Keeps x y → Moist p (g y) fun b => Keeps x b.2) : Moist p
        (if b then pure a else if d then pure (.error .Order, a.2) else if e then a.2.weighRows >>= g else pure a.2 >>= g) fun b => Keeps x b.2 :=
    .ite (fun _ => .pure h) fun _ => .ite (fun _ => .pure h) fun _ => .ite
      (fun _ => (weighRows_moist h.2.2.2).bind fun y e => hg y (h.trans e)) fun _ => (Moist.pure (Q := Keeps x) h).bind hg
  exact .ite (fun _ => (linkStep_moist (x := x.form) D c).bind fun a e => rest a e fun y q => .need (.pure q))
    fun _ => (Moist.pure (Q := fun a : Move Unit => Keeps x a.2) self).bind fun a e => rest a e fun y q => .need (.pure q)
theorem take_moist (light : p → Light x.plan) (b) : Moist p (x.take aes k b) (Took x) := by
  unfold Party.take
  refine .map (R := fun a : Move Unit => a.2.plan = x.plan ∧ Coins a.2 ∧ (a.1 = .ok () → a.2.me = x.me ∧
    (x.stage = .Joined ∧ a.2.done = x.done ∨ x.stage = .Sent ∧ a.2.done = x.done + 1))) ?_ fun a h => ?_
  swap
  · rcases ends_cases (a.1, { a.2 with stage := .Ready }) with ⟨u, e, e'⟩ | ⟨u, -, e'⟩ <;> rw [e']
    exacts [⟨h.1, h.2.1, .inr ⟨(h.2.2 e).1, rfl, (h.2.2 e).2⟩⟩, ⟨h.1, h.2.1, .inl ⟨rfl, nofun⟩⟩]
  refine .ite (fun s => ?_) fun _ => .ite (fun s => ?_) fun _ => .pure ⟨rfl, c, nofun⟩
  · unfold Party.joined
    exact .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => .ite
      (fun _ => .need (.pure ⟨rfl, c, fun _ => ⟨rfl, .inl ⟨s.2, rfl⟩⟩⟩)) fun _ => .pure ⟨rfl, c, fun _ => ⟨rfl, .inl ⟨s.2, rfl⟩⟩⟩
  · unfold Party.takenTagged
    split
    · exact .pure ⟨rfl, c, nofun⟩
    unfold Party.taken
    refine .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => .ite (fun _ => .pure ⟨rfl, c, nofun⟩) fun _ => Moist.bind (R := fun _ => True) ?_ fun _ _ =>
      Moist.bind (R := fun _ => True) ?_ fun _ _ => .pure ⟨rfl, by rintro _ ⟨⟩; exact (D [] _ _).2, fun _ => ⟨rfl, .inr ⟨s.2, rfl⟩⟩⟩
    · unfold Party.weigh
      split
      · exact .ite (fun _ => .need (.map (.some fun t => weigh_some D (light t) ..) fun _ _ => trivial)) fun _ => .pure trivial
      · exact .pure trivial
    · unfold Party.fold
      refine .need (.some fun _ => fold_some _ _ (fun a y _ => ?_) _)
      split
      · simpa using foldAt_some (D [] _ _).2 ..
      · rfl
theorem round_moist (hp : Plain x.plan) (d : x.done < rounds x.plan) : Moist p (x.round k) fun a => Keeps x a.2 := by
  have self : Keeps x x := ⟨rfl, rfl, rfl, c⟩
  unfold Party.round
  have sub : x.mine.Sublist (Batch.places x.plan (x.done + 1)) := List.filter_sublist
  have lt := hp.counts_lt (r := x.done + 1) (by omega) d sub
  have bl := hp.bundle_lt (r := x.done + 1) (by omega) d .Residue
  have bs := hp.bundle_lt (r := x.done + 1) (by omega) d .Short
  rw [cap] at lt bl bs
  refine .need (.ite (fun _ => .pure self) fun _ => .draws (fold_some _ _ (fun v l _ => ?_) _) fun _ => ?_)
  · refine padded_some (D _ _ _).1 _ _ _ _ _ (fun s m => ?_) (by rw [List.map_map]; exact (by omega : ∀ a : ℕ, a < 2 ^ 32 → 0 + 2 ^ 16 * a ≤ 2 ^ 56) _ lt)
    obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    have S := hp.sized ((hp.mem_places (by omega) d).1 (sub.subset mp)).1
    exact ⟨S.ring, S.pos⟩
  · refine .ite (fun _ => .pure self) fun no => absurd ⟨fun b _ => ?_, fun b _ => ?_⟩ no
    · obtain ⟨y, e, l⟩ := manyQ (t := coverTape k b "seed-engine/cover-residues" (x.done + 1) x.g) (D _ _ _).1 (bundle x.plan (x.done + 1) .Residue) 0
      exact ⟨y.1, y.2, (l (by omega)).trans (by omega), e⟩
    · obtain ⟨y, e, l⟩ := manyShort (t := coverTape k b "seed-engine/cover-short" (x.done + 1) x.g) (D _ _ _).1 (bundle x.plan (x.done + 1) .Short) 0
      exact ⟨y.1, y.2, (l (by omega)).trans (by omega), e⟩
omit D in
theorem seal_keeps (out) : Keeps x (x.seal k out).2 := by
  unfold Party.seal
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, c⟩
theorem sealedRound_moist (hp : Plain x.plan) (d : x.done < rounds x.plan) : Moist p (x.sealedRound k) fun a => Keeps x a.2 := by
  unfold Party.sealedRound
  refine (round_moist D c hp d).map ?_
  rintro ⟨e | out, y⟩ h
  exacts [h, h.trans (seal_keeps h.2.2.2 out)]
theorem verdict_moist (hp : Plain x.plan) : Moist p (x.verdict aes k) fun a => Keeps x a.2 := by
  have one (y : Party) (e : y.plan = x.plan) (v : ℕ) : (y.toTarget k v).isSome := by
    simp only [Party.toTarget, Option.isSome_map, e]
    exact covered_some D k (fun _ hr => (hp.rings_whole hr).ok) ..
  unfold Party.verdict
  dsimp only
  split <;> refine .need (.draws (mapM_some _ _ fun _ => one _ ?_ _) fun _ => .draws (one _ ?_ _) fun _ => .pure ⟨rfl, rfl, rfl, c⟩) <;> rfl
theorem send_moist (hp : Plain x.plan) (d : x.done ≤ rounds x.plan) : Moist p (x.send aes k) (Gave x) := by
  unfold Party.send
  refine .map (R := fun a : Move Bytes => Keeps x a.2 ∧ ∀ u, a.1 = .ok u →
    (x.stage = .Ready ∨ x.stage = .Prepared) ∧ a.2.stage = if x.done = rounds x.plan then .Verdict else .Sent) ?_ fun a h => ?_
  swap
  · rcases ends_cases a with ⟨u, e, e'⟩ | ⟨u, -, e'⟩ <;> rw [e']
    exacts [⟨h.1, .inr (h.2 u e)⟩, ⟨h.1, .inl ⟨rfl, fun _ => nofun⟩⟩]
  unfold Party.message
  have rest (a : Move Unit) (h : Keeps x a.2 ∧ (a.1 = .ok () → x.stage = .Ready ∨ x.stage = .Prepared)) : Moist p (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← if x.done = rounds x.plan then a.2.verdict aes k else a.2.sealedRound k
        pure (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                              mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }))
      fun b : Move Bytes => Keeps x b.2 ∧ ∀ u, b.1 = .ok u →
        (x.stage = .Ready ∨ x.stage = .Prepared) ∧ b.2.stage = if x.done = rounds x.plan then .Verdict else .Sent := by
    obtain ⟨h, s⟩ := h
    split
    · exact .pure ⟨h, nofun⟩
    · exact .ite (fun _ => (verdict_moist D h.2.2.2 (h.1 ▸ hp)).bind fun _ q => .pure ⟨h.trans q, fun _ _ => ⟨s ‹_›, rfl⟩⟩)
        fun e => (sealedRound_moist D h.2.2.2 (h.1 ▸ hp) (by rw [h.1, h.2.2.1]; omega)).bind fun _ q => .pure ⟨h.trans q, fun _ _ => ⟨s ‹_›, rfl⟩⟩
  exact .ite (fun _ => .pure ⟨⟨rfl, rfl, rfl, c⟩, nofun⟩) fun _ => .ite
    (fun s => (Moist.pure (Q := fun a : Move Unit => Keeps x a.2 ∧ (a.1 = .ok () → _)) ⟨⟨rfl, rfl, rfl, c⟩, fun _ => .inr s⟩).bind rest)
    fun _ => (prepare_moist D c).bind fun a h => rest a ⟨h.1, fun e => .inl (h.2 e)⟩

end Refine.Yedoma.Joined.Dry
