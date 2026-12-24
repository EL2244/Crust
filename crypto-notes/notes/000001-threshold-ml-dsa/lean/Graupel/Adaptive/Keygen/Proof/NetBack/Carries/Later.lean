import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Hosts
/-! # The pads that carry the move: draws of pads, views, and one step of a party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded View Reply Message Halves Public Reads honest lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Net (Seat)
open Back.Gather (Low low offing Ans closes shifted offing_reply via_views law_of_reads)
open Back.Gather.Carry (Host pads pads_left pads_some pads_none signed signed_add plain bind_one coupled_each sum_shift)
open Pads (Edge Cover)
open Plays (step_none step_some)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded}

abbrev moves := Back.Gather.Carry.shift

/-! ## Pads -/
section
variable {τ : Type} {H H' : Host T N D F τ} {μ : Party × Party → Padded} {ν m : Counts} {Δ : Keygen.Whole.Held} {t t' : τ}
variable (μ ν Δ) in
/-- The tables differ by μ in round 23, and by ν times the move. -/
def Apart (tb tb' : Kept) : Prop := ∀ z, tb z = (tb' z).map (· + (moves μ z + ν z.1 • added Δ z.2.1 z.2.2))
variable (μ ν Δ t t') in
def Both (s s' : Kept × τ) : Prop := Apart μ ν Δ s.1 s'.1 ∧ s.2 = t ∧ s'.2 = t'
variable (m Δ) in
abbrev taken (z : Edge) : Padded := m z.1 • added Δ z.2.1 z.2.2
theorem draw_both (z : Edge) {s s'} (e : Both μ ν Δ t t' s s') : Coupled (fun r r' =>
    r.1 = r'.1 + (moves μ z + ((ν z.1 : ℤ) - m z.1) • added Δ z.2.1 z.2.2) ∧ Both μ ν Δ t t' r.2 r'.2) 1 0
      (pads H (.inr z) s) (moving (taken m Δ) H' (.inr z) s') := by
  obtain ⟨tb, _⟩ := s; obtain ⟨tb', _⟩ := s'
  obtain ⟨a, rfl, rfl⟩ := e
  dsimp only at a
  have sum (v : Padded) : v + (moves μ z + ν z.1 • added Δ z.2.1 z.2.2) =
      v + taken m Δ z + (moves μ z + ((ν z.1 : ℤ) - m z.1) • added Δ z.2.1 z.2.2) := by
    rw [sub_smul, natCast_zsmul, natCast_zsmul]; abel
  simp only [moving]
  rcases u : tb' z with _ | v
  · obtain ⟨f, f₁, f₂, e⟩ := pads_none H ((a z).trans (by rw [u]; rfl)) _
    obtain ⟨g, g₁, g₂, e'⟩ := pads_none H' u _
    rw [e, e', PMF.map_comp]
    intro G G' _ le
    rw [mean_map, mean_map, one_mul, add_zero, ← mean_unif_equiv (Equiv.addRight (moves μ z + ν z.1 • added Δ z.2.1 z.2.2))]
    refine mean_mono _ fun v _ => le _ _ ⟨sum v, fun y => ?_, rfl, rfl⟩
    by_cases n : y = z
    · subst n; dsimp only [comp_apply]; rw [f₁, g₁]; rfl
    · dsimp only [comp_apply]; rw [f₂ _ _ n, g₂ _ _ n]; exact a y
  · rw [pads_some H ((a z).trans (by rw [u]; rfl)), pads_some H' u, PMF.pure_map]
    exact Coupled.pure ⟨sum v, a, rfl, rfl⟩
variable (μ ν m Δ) in
/-- What is left to move on the pad z. -/
def gap (k' : Cover) (z : Edge) : Padded := moves (μ - k'.moved) z + ((ν z.1 : ℤ) - m z.1) • added Δ z.2.1 z.2.2
theorem pad_both {k k' : Cover} (zero : k.moved = 0) (z : Edge) {s s'} (e : Both μ ν Δ t t' s s') :
    Coupled (fun r r' => r.1 = r'.1 + gap μ ν m Δ k' z ∧ Both μ ν Δ t t' r.2 r'.2) 1 0
      (lawWith (pads H) (Pads.pad T N D F k z) s) (lawWith (moving (taken m Δ) H') (Pads.pad T N D F k' z) s') := by
  unfold Pads.pad
  rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  refine Coupled.map ((draw_both z e).mono (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
  dsimp only [gap, moves, Back.Gather.Carry.shift] at u ⊢
  rw [u.1, zero]
  generalize ((ν z.1 : ℤ) - m z.1) • added Δ z.2.1 z.2.2 = y
  split_ifs
  · rw [Pi.sub_apply, Pi.zero_apply]; abel
  · abel
theorem signed_gap (k' : Cover) (i ι v) : signed N (fun p => gap μ ν m Δ k' (p, ι, v)) i =
    (if ι = 23 then signed N (μ - k'.moved) i else 0) + tally N ν m i • added Δ ι v := by
  rw [← signed_tally, show (fun p => gap μ ν m Δ k' (p, ι, v)) = (fun p => moves (μ - k'.moved) (p, ι, v)) +
    fun p => ((ν p : ℤ) - m p) • added Δ ι v from rfl, signed_add]
  refine congrArg (· + _) ?_
  by_cases q : ι = 23
  · rw [if_pos q]; exact congrArg (signed N · i) (funext fun p => if_pos q)
  · rw [if_neg q]; exact Back.Gather.Carry.signed_zero fun _ => if_neg q
set_option maxRecDepth 8000 in
theorem total_both {k k' : Cover} (zero : k.moved = 0) (i ι v) {s s'} (e : Both μ ν Δ t t' s s') :
    Coupled (fun r r' => r.1 = r'.1 + ((if ι = 23 then signed N (μ - k'.moved) i else 0) + tally N ν m i • added Δ ι v) ∧
        Both μ ν Δ t t' r.2 r'.2) 1 0
      (lawWith (pads H) (Pads.total T N D F k i ι v) s) (lawWith (moving (taken m Δ) H') (Pads.total T N D F k' i ι v) s') := by
  unfold Pads.total
  rw [lawWith_map, lawWith_map]
  let x (j : Party) : Padded := gap μ ν m Δ k' ((min i j, max i j), ι, v)
  refine Coupled.map ((coupled_each (I := Both μ ν Δ t t') (Rel := fun j a a' =>
    a = a' + if j.val < N ∧ j ≠ i then (if i < j then x j else -x j) else 0) (fun j s s' e => ?_) s s' e).mono
      (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
  · split_ifs with a b
    all_goals first | exact Coupled.pure ⟨(add_zero _).symm, e⟩ | skip
    all_goals
      rw [lawWith_map, lawWith_map]
      refine Coupled.map ((pad_both zero _ e).mono (fun r r' u => ⟨?_, u.2⟩) le_rfl le_rfl)
      dsimp only
      rw [u.1]
    exact neg_add ..
  · refine (sum_shift u.1).trans (congrArg (_ + ·) ?_)
    rw [← signed_gap, signed]
end

/-! ## Views -/
theorem views_law {α : Type} (g : (z : (Call T N F ⊕ Names) ⊕ Edge) → Kept × Desk D × Low U →
      PMF (Two (Ans T N D F) (fun _ => Padded) z × Kept × Desk D × Low U)) (e : ∀ x u, g (.inl x) u = pads (own loads h U P d b o) (.inl x) u)
    {f : (z : Oracle ⊕ Keygen.Whole.Stream) → Pads.Under T N D F (Two Oracle.Ans Keygen.Whole.Stream.Ans z)}
    (e₁ : ∀ z, f (.inl z) = Pads.game T N D F (.move (.oracle (.inl z)))) (e₂ : ∀ z, f (.inr z) = Pads.game T N D F (.stream z))
    (p : Keygen.Whole.Code α) (tb k) (l : Low U) : lawWith g (p.via f) (tb, k, l) =
      (lawWith (low U) (p.via (Back.Gather.lift (P := P))) l).map fun r => (r.1, tb, k, r.2) := by
  rw [lawWith_via, lawWith_via]
  refine (lawWith_abs (h := fun z l => lawWith (low U) (Back.Gather.lift (P := P) z) l) (fun l => (tb, k, l)) (fun z l => Eq.symm ?_) p l).symm
  rcases z with z | z <;> simp only [e₁, e₂, Pads.game] <;> erw [lawWith_call] <;> rw [e, pads_left] <;>
    refine (PMF.map_comp ..).trans ((congrArg (PMF.map _) (lawWith_map ..)).trans ((PMF.map_comp ..).trans ?_))
  · exact congrArg (PMF.map _) (congrArg (lawWith _ · _) (if_pos trivial))
  · rfl

/-! ## One step -/
section
variable {C : Finset Party} {s : Run} {y : Party → Keygen.Whole.Held} {i : Party} {x : Reply} {O : Finset Party} {v : View}
theorem note_held : ({ s with held := y } : Run).note T N C i O x = { s.note T N C i O x with held := y } := by
  cases x <;> first | rfl | (simp only [Run.note]; split_ifs <;> rfl)
/-- A step on moved rows gives the same state, and a message that is moved. -/
theorem after_held {Δ : Keygen.Whole.Held} {e : ℤ} {u u' : Moulin.F} (held : y i = s.held i + e • Δ)
    (vow : s.round i + 1 = 30 → u = u' + e • v.check Δ) :
    Plays.after T N C loads u' { s with held := y } i x O v = (((Plays.after T N C loads u s i x O v).1.map
      (Sum.map (fun m => { m with padded := m.padded + e • v.share Δ 0 0 (s.round i + 1) }) id)),
        { (Plays.after T N C loads u s i x O v).2 with held := y }) := by
  unfold Plays.after
  rw [note_held]
  change (if ¬ s.Passes T N C loads i O (s.view i) v (s.round i) then _ else if s.round i = 31 then _ else _) = _
  by_cases p : ¬ s.Passes T N C loads i O (s.view i) v (s.round i)
  · rw [if_pos p, if_pos p]; rfl
  rw [if_neg p, if_neg p]
  by_cases q : s.round i = 31
  · rw [if_pos q, if_pos q]; rfl
  rw [if_neg q, if_neg q]
  refine Prod.ext (congrArg (fun m => some (Sum.inl m)) ?_) ?_
  · unfold Run.send
    dsimp only
    rw [held, share_move, Plays.note_held]
    split_ifs <;> rfl
  · unfold Run.send
    dsimp only
    rw [held, check_move, Plays.note_held]
    split_ifs with q
    · rw [vow q, add_assoc, add_comm u']
    · rfl
end
end Graupel.Adaptive.Keygen.NetBack.Carry
