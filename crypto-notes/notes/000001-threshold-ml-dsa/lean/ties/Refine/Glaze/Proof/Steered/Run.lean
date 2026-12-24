import Refine.Glaze.Proof.Steered.Probe
import Refine.Glaze.Proof.Steered.Count
import Refine.Glaze.Proof.Bytes.World
/-! # The run up to a rare answer -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Hop (calls_add calls_le)
variable {Y : Setup} {g : Y.Tables} {α : Type}

/-- The layer, with a flag for the test before each move. -/
def flagging [Ear Y] (φ : Form) (k : Public) (y : Y.Point ⊕ Move Y) (u : Watch Y × Prop) : Above₅ Y (Tells Y y × Watch Y × Prop) := do
  let b ← probe k u.1 y
  (fun r => (r.1, r.2, u.2 ∨ b)) <$> Ear.run φ k y u.1
theorem flag_stays {Q : Type} {A : Q → Type} (h : (x : Q) → Hosted Y → PMF (A x × Hosted Y)) {β : Type} {p : Prog Q A β} {E : β → Prop}
    (l : Common.Leaves E p) (s) : (lawWith h p s).map (fun z => E z.1) True = 1 := by
  have : (lawWith h p s).map (fun z => E z.1) = .pure True := by
    induction p generalizing s with
    | ret a => rw [lawWith, PMF.pure_map, eq_true (show E a from l)]
    | draw q k ih => rw [lawWith, PMF.map_bind, funext fun b => ih b (l b) s, PMF.bind_const]
    | ask x k ih => rw [lawWith, PMF.map_bind, funext fun r : A x × Hosted Y => ih r.1 (l r.1) r.2, PMF.bind_const]
  rw [this, PMF.pure_apply, if_pos rfl]
theorem leaves_any₆ {Q β : Type} {A : Q → Type} {E : β → Prop} (h : ∀ b, E b) (p : Prog Q A β) : Common.Leaves E p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_after₆ {Q β γ : Type} {A : Q → Type} {D : β → Prop} {E : γ → Prop} {p : Prog Q A β} {f : β → Prog Q A γ} (h : Common.Leaves D p)
    (k : ∀ b, D b → Common.Leaves E (f b)) : Common.Leaves E (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun r => ih r (h r)
theorem flag_kept [Ear Y] (φ k) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) : ∀ u : Watch Y × Prop, u.2 → Common.Leaves (fun r => r.2.2) (p.serve (flagging φ k) u) := by
  induction p with
  | ret a => exact fun _ h => h
  | draw q c ih => exact fun u h b => ih b u h
  | ask x c ih =>
    exact fun u h => leaves_after₆ (D := fun r => r.2.2) (leaves_after₆ (leaves_any₆ (E := fun _ => True) (fun _ => trivial) _) fun _ _ =>
      leaves_after₆ (leaves_any₆ (E := fun _ => True) (fun _ => trivial) _) fun _ _ => by exact Or.inl h) fun r h => ih r.1 r.2 h
theorem bind_sum {γ : Type} (l : PMF γ) (x y z : γ → PMF Prop) (h : ∀ a ∈ l.support, x a True ≤ y a True + z a True) :
    l.bind x True ≤ l.bind y True + l.bind z True := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases c : l a = 0
  · simp [c]
  · exact mul_le_mul_right (h a c) _
/-- The layer over the host of K has the law of the host F with reasons. -/
def Hears [Ear Y] (K : Calls Y) (F : Funs Y) (g : Y.Tables) (pub : Public × Pair)
    (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) : Prop := ∀ y s w, Mirrored g pub dealt s → Watches w s →
  ∃ p : PMF (Tells Y y × Watch Y × Hosted Y), hostTold F g dealt y s = p.map (fun a => (a.1, a.2.2)) ∧
    lawWith (host K.toFuns g dealt) (Ear.run K.φ pub.1 y w) s = p.map (fun a => ((a.1, a.2.1), a.2.2)) ∧
    ∀ a ∈ p.support, Mirrored g pub dealt a.2.2 ∧ Watches a.2.1 a.2.2
/-- The hosts F₁ and F₂ agree where the test shows no rare answer. -/
def AgreeBut (F₁ F₂ : Funs Y) (g : Y.Tables) (pub : Public × Pair)
    (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) : Prop := ∀ s w y, Mirrored g pub dealt s → Watches w s →
  ∃ b, Yields g (probe pub.1 w y) b ∧ (¬ b → hostTold F₁ g dealt y s = hostTold F₂ g dealt y s)
theorem until_rare [Ear Y] (K : Calls Y) {F₁ F₂ : Funs Y} {pub dealt} (ag : AgreeBut F₁ F₂ g pub dealt)
    (hf : Hears K F₂ g pub dealt) (F : α × Hosted Y → Prop) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) α) :
    ∀ s w b, Mirrored g pub dealt s → Watches w s → (lawWith (hostTold F₁ g dealt) p s).map F True ≤
      (lawWith (hostTold F₂ g dealt) p s).map F True +
      (lawWith (host K.toFuns g dealt) (p.serve (flagging K.φ pub.1) (w, b)) s).map (fun z => z.1.2.2) True := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => le_self_add
  | draw l k ih =>
    intro s w b m ws
    simp only [lawWith, Prog.serve, PMF.map_bind]
    exact bind_sum l _ _ _ fun a _ => ih a s w b m ws
  | ask x k ih =>
    intro s w b m ws
    obtain ⟨b', seen, same⟩ := ag s w x m ws
    obtain ⟨p, e1, e2, hp⟩ := hf x s w m ws
    have e3 : lawWith (host K.toFuns g dealt) ((Prog.ask x k).serve (flagging K.φ pub.1) (w, b)) s = p.bind fun a =>
        lawWith (host K.toFuns g dealt) ((k a.1).serve (flagging K.φ pub.1) (a.2.1, b ∨ b')) a.2.2 := by
      rw [show (Prog.ask x k).serve (flagging K.φ pub.1) (w, b) = flagging K.φ pub.1 x (w, b) >>= fun r => (k r.1).serve (flagging K.φ pub.1) r.2 from rfl,
        flagging, bind_assoc, law_bind, Yields.law K g dealt seen, PMF.pure_bind, bind_map_left, law_bind]
      exact (congrArg (PMF.bind · _) e2).trans (PMF.bind_map _ _ _)
    rw [e3]
    by_cases c : b'
    · refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
      rw [PMF.map_bind, PMF.bind_apply, funext fun a => congrArg (p a * ·) (flag_stays _ (flag_kept K.φ pub.1 (k a.1) (a.2.1, b ∨ b') (.inr c)) a.2.2)]
      simp
    · rw [lawWith, lawWith, same c, e1, PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind, PMF.map_bind]
      exact bind_sum p _ _ _ fun a ha => ih _ _ _ _ (hp a ha).1 (hp a ha).2

/-- The flag at the end of the game behind the front. -/
def flagged [Ear Y] (φ : Form) (B : Listener Y) : OnPoints Y Prop := Y.S.setup >>= fun d => (fun r => r.1.1.2.2) <$>
  (((B (inputOf (S := Y.S) Y.C d)).serve (flagging φ d.1.1) ({}, False)).serve (front φ d.1.1) {}).serve Y.model.answer
    ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
theorem dealt_start {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) {x} (hx : x ∈ (fixed g Y.S.setup).support) : Keys (Y := Y) (fun i => (x.2.1 i).1.1.1) ∧
    Sim g x.1 (fun i => (x.2.1 i).1.1.1) {} {} ⟨⟨x.1, Y.C.toList.map .corrupt⟩, x.2.1, x.2.2⟩ := by
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine ⟨⟨row, fun i S ⟨_, hi, hS, hl⟩ => ?_⟩, rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun,
    fun _ _ _ => ⟨rfl, rfl⟩⟩
  · have : Y.Δ.rest (d.heldBy i) S i = Y.Δ.rest d S i := by unfold Dealer.rest; rw [held_twice]
    show Short (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i)) ∧
      (Y.ρ.checked (Y.Δ.rest (d.heldBy i) S i) (Y.Δ.shape (Y.Δ.rest (d.heldBy i) S i))).Passes 49 44.76 0.0159925
    rw [this]
    exact hs.check d (passes hs hd) S hS hl i hi
  · simp [joinsOf, List.filterMap_map]
  · simp [answersOf, List.filterMap_map]
  · rintro i run x ⟨o, n, m⟩; simp at m
  · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
    exacts [(n rfl).elim, n.elim, n.elim, nomatch n]
theorem flag_le (h : Handles fun _ => True) (K : Calls Y) (hg : Y.Drawn g) {pub dealt c} (keys : Keys dealt) (sim : Sim g pub dealt {} {} c)
    (p : Above₅ Y (α × Watch Y × Prop)) : (lawWith (host K.toFuns g dealt) p {}).map (fun z => z.1.2.2) True ≤
      fixed g ((fun r => r.1.1.2.2) <$> (p.serve (front K.φ pub.1) {}).serve Y.model.answer c) True := by
  rw [fix_map]
  exact run_le K g pub dealt (coupled_all K g pub dealt h hg keys) (fun o _ => .pure o.2.2) (fun o _ => .pure o.2.2) (fun _ _ _ _ _ => le_rfl) p _ _ _ sim
theorem told_flag [Ear Y] (h : Handles fun _ => True) (K : Calls Y) {F₁ F₂ : Funs Y} (B : Listener Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R)
    (hg : Y.Drawn g) (both : ∀ pub dealt, Keys dealt → AgreeBut F₁ F₂ g pub dealt ∧ Hears K F₂ g pub dealt) :
    winsTold F₁ g B ≤ winsTold F₂ g B + fixed g (flagged K.φ B) True := by
  unfold winsTold flagged
  rw [fix_bind]
  refine bind_sum _ _ _ _ fun x hx => ?_
  obtain ⟨keys, sim⟩ := dealt_start row hs hx
  rw [show (x.1, fun i => if i ∈ Y.C then some (x.2.1 i) else none) = inputOf (S := Y.S) Y.C x by unfold inputOf; congr!]
  exact (until_rare (pub := x.1) K (both _ _ keys).1 (both _ _ keys).2 (fun z => Wins g x.1.1 z.1 z.2) (B (inputOf (S := Y.S) Y.C x)) {} {} False ⟨_, _, sim⟩
    ⟨fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩).trans (add_le_add le_rfl (flag_le h K hg keys sim _))

/-! ## The flag is rare -/
def Rare : (z : Y.Point) → Streams.Hashes₅ Y.N z → Prop | .inl (.inl _), v => RunsOut v | _, _ => False
def RareAbove : (y : Y.Point ⊕ Move Y) → Replies Y y → Prop | .inl z, v => Rare z v | _, _ => False
def RareMove : (x : Common.Threshold.Move Y.S) → x.Reply → Prop | .oracle z, v => Rare z v | _, _ => False
theorem probe_sights (k) (w : Watch Y) (y) : Sights RareAbove id (probe k w y) := by
  have no : Sights RareAbove id (pure False : Above₅ Y Prop) := not_false
  have none' {β : Type} (p : Above₅ Y β) : Sights RareAbove (fun _ => False) p := .never (fun _ => not_false) p
  unfold probe
  split
  swap; · exact no
  cases w.pool _ _
  · exact no
  rw [Option.elim_some]
  split
  swap; · exact no
  exact (Sights.each (E := id) fun a => (none' _).bind fun _ _ => (none' _).bind fun _ _ =>
    (Sights.each (E := RunsOut) fun n => Sights.call (bad := RareAbove) (.inl (.inl (.inl _)))).map fun _ c => c).map fun _ c => c
theorem flagged_sights [Ear Y] (φ) (B : Listener Y) : Sights Rare id (flagged φ B) := by
  refine (Sights.never (E := fun _ => False) (fun _ => not_false) _).bind fun d _ =>
    Sights.map (E := fun r : (((Bytes × Bytes) × Watch Y × Prop) × Notes Y) × Config Y.S => r.1.1.2.2) ?_ fun _ c => c
  refine Sights.serve (bad := RareMove) (E := fun r : ((Bytes × Bytes) × Watch Y × Prop) × Notes Y => r.1.2.2) (fun x c => ?_)
    (Sights.serve (bad := RareAbove) (E := fun r : (Bytes × Bytes) × Watch Y × Prop => r.2.2) (fun y t => ?_)
    (Sights.flag (F := fun u : Watch Y × Prop => u.2) (fun y u n => ?_) _ _ not_false) _) _
  · cases x
    · exact (Sights.call _).map fun _ c => c
    all_goals exact .never (fun _ => not_false) _
  · rcases y with z | m
    · exact (Sights.call (bad := RareMove) (.oracle z)).map fun _ c => c
    · exact .never (fun _ => not_false) _
  · exact (probe_sights ..).bind fun b nb => (Sights.never (E := fun _ => False) (fun _ => not_false) _).map fun _ c => c.elim n nb
theorem probe_looks (row : Y.ρ ∈ rows) (k) (w : Watch Y) (y) : Looks (probe k w y) (2 ^ 16 * y.isRight.toNat) := by
  have N := row_small row
  unfold probe
  split
  swap; · exact .pure _ _
  cases w.pool _ _
  · exact .pure _ _
  rw [Option.elim_some]
  split
  swap; · exact .pure _ _
  refine ((Looks.each (n := 20 * 1 + (64 * 1 + 64 * 1)) fun a => ?_).map _).mono (show Y.ρ.K * _ ≤ 2 ^ 16 * 1 by omega)
  refine (Looks.members N.1 fun j => ?_).bind fun _ => (Looks.each fun j => ?_).bind fun _ => (Looks.each fun j => ?_).map _
  all_goals exact .look _
/-- The layer makes at most c calls of oracles a move. -/
def Costs [Ear Y] (φ : Form) (c : ℕ) : Prop := ∀ k (y : Y.Point ⊕ Move Y) w, Small w →
  Common.Law.Calls Sum.isLeft (Ear.run φ k y w) (y.isLeft.toNat + c * y.isRight.toNat) ∧
  Common.Law.Calls Sum.isRight (Ear.run φ k y w) y.isRight.toNat ∧ Common.Leaves (fun r => Small r.2) (Ear.run φ k y w)
theorem flagged_calls [Ear Y] (row : Y.ρ ∈ rows) (φ) {n : ℕ} (cost : Costs (Y := Y) φ n) (B : Listener Y) {q M : ℕ}
    (hB : ∀ x, Common.Law.Calls Sum.isLeft (B x) q ∧ Common.Law.Calls Sum.isRight (B x) M) :
    Common.Law.Calls atHash (flagged φ B) (q + (n + 2 ^ 19) * M) := by
  have step {o : Y.Point ⊕ Move Y → Bool} {γ δ : Type} {p : Above₅ Y γ} {f : γ → Above₅ Y δ} {P : γ → Prop} {n m : ℕ} (h : Common.Law.Calls o p n)
      (l : Common.Leaves P p) (e : ∀ a, P a → Common.Law.Calls o (f a) m) : Common.Law.Calls o (p >>= f) (n + m) := by
    induction p generalizing n with
    | ret a => exact Common.Law.calls_mono (e a l) (Nat.le_add_left ..)
    | draw q c ih => exact fun b hb => ih b (h b hb) (l b)
    | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Common.Law.calls_mono (ih r (h.2 r) (l r)) (by have := h.1; omega)⟩
  have one (k) (p : Prog (Y.Point ⊕ Move Y) (Tells Y) (Bytes × Bytes)) : ∀ (q M : ℕ) (u : Watch Y × Prop), Small u.1 →
      Common.Law.Calls Sum.isLeft p q → Common.Law.Calls Sum.isRight p M →
      Common.Law.Calls Sum.isLeft (p.serve (flagging φ k) u) (q + (n + 2 ^ 16) * M) ∧ Common.Law.Calls Sum.isRight (p.serve (flagging φ k) u) M := by
    induction p with
    | ret a => exact fun _ _ _ _ _ _ => ⟨trivial, trivial⟩
    | draw l c ih => exact fun q M u h a b => ⟨fun v hv => (ih v q M u h (a v hv) (b v hv)).1, fun v hv => (ih v q M u h (a v hv) (b v hv)).2⟩
    | ask y c ih =>
      intro q M u h a b
      obtain ⟨l1, l2, l3⟩ := cost k y u.1 h
      obtain ⟨p1, p2⟩ := probe_looks row k u.1 y
      have lv : Common.Leaves (fun r => Small r.2.1) (flagging φ k y u) :=
        leaves_after₆ (leaves_any₆ (E := fun _ => True) (fun _ => trivial) _) fun _ _ => leaves_after₆ l3 fun _ c => c
      have a1 := a.1
      have b1 := b.1
      refine ⟨Common.Law.calls_mono (step (calls_add p1 fun _ => calls_add (m := 0) l1 fun _ => trivial) lv
          fun r s => (ih r.1 _ _ r.2 s (a.2 r.1) (b.2 r.1)).1) (le_of_eq ?_),
        Common.Law.calls_mono (step (calls_add p2 fun _ => calls_add (m := 0) l2 fun _ => trivial) lv
          fun r s => (ih r.1 _ _ r.2 s (a.2 r.1) (b.2 r.1)).2) (by omega)⟩
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le a1
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le b1
      simp only [Nat.add_sub_cancel_left]
      ring
  refine calls_le (n := 0) (fun _ _ _ _ _ _ => trivial) (fun d => calls_add (n := q + (n + 2 ^ 19) * M) (m := 0) ?_ fun _ => trivial)
    ((Nat.zero_add _).trans (Nat.add_zero _)).le
  obtain ⟨c1, c2⟩ := one d.1.1 _ q M ({}, False) nofun (hB _).1 (hB _).2
  exact Common.Law.calls_mono (serve_two (answer_hashes (row_small row).2) _ _ _ _ (calls_serve (front_oracles φ _) _ _ _ c1)
    (calls_serve (front_moves φ _) _ _ _ c2)) (show 1 * (q + (n + 2 ^ 16) * M) + 2 ^ 17 * (2 * M) ≤ q + (n + 2 ^ 19) * M by simp only [Nat.add_mul]; omega)

end Refine.Glaze.Play
