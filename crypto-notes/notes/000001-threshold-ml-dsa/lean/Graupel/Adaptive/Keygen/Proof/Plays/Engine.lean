import Graupel.Adaptive.Keygen.Proof.Plays.Ends
/-! # The layer that plays all parties but h, over the ideal engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Host handed honest lead)
open Graupel.Keygen.Whole.Mirror (bind_same with_left)
open _root_.Graupel.Adaptive.Keygen.One (lead_others fallen_first)
open scoped ENNReal
variable {T N : ℕ} {h : Party} {C : Finset Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## Any honest party may take the remainder -/
theorem sum_two {M : Type} [AddCommMonoid M] {i j : Party} (lt : j.val < N) (ne : j ≠ i) (f : Party → M) :
    ∑ k with k.val < N ∧ k ≠ i, f k = f j + ∑ k with k.val < N ∧ k ≠ i ∧ k ≠ j, f k := by
  rw [← add_sum_erase _ f (a := j) (mem_filter.2 ⟨mem_univ _, lt, ne⟩)]
  refine congrArg (f j + Finset.sum · f) ?_
  ext k
  simp only [mem_erase, mem_filter, mem_univ, true_and]
  tauto
theorem remainder (hh : h ∈ honest N C) (σ : Names) (w : Held) : Coupled (fun u u' =>
    (fun j => if j = h then 0 else mixed C σ u' (some j)) = update (handed N C (mixed C σ u) w) h 0 ∧
      handed N (others N h) (mixed C σ u') w h = handed N C (mixed C σ u) w h) 1 0 (unif (Party → Held)) (unif (Party → Held)) := by
  have lt := (mem_honest.1 hh).1
  have hl : lead N C ∈ honest N C := by rw [lead, dif_pos ⟨h, hh⟩]; exact min'_mem ..
  by_cases e : h = lead N C
  · refine (Coupled.refl _).mono ?_ le_rfl le_rfl
    rintro u _ rfl
    refine ⟨funext fun j => ?_, by rw [handed, handed, if_pos (lead_others lt).symm, if_pos e]⟩
    rw [update_apply]
    exact ite_congr rfl (fun _ => rfl) fun n => (if_neg fun a => n (a.trans e.symm)).symm
  generalize hℓ : lead N C = ℓ at e hl
  let rest (u : Party → Held) : Held := w - σ none - ∑ k with k.val < N ∧ k ≠ ℓ ∧ k ≠ h, mixed C σ u (some k)
  let φ (u : Party → Held) : Party → Held := update (update u ℓ (rest u - u h)) h (rest u - u ℓ)
  have off (u) {k} (a : k ≠ ℓ) (b : k ≠ h) : φ u k = u k := (update_of_ne b ..).trans (update_of_ne a ..)
  have atl (u) : φ u ℓ = rest u - u h := (update_of_ne (Ne.symm e) ..).trans (update_self ..)
  have same (u) : ∑ k with k.val < N ∧ k ≠ ℓ ∧ k ≠ h, mixed C σ (φ u) (some k) =
      ∑ k with k.val < N ∧ k ≠ ℓ ∧ k ≠ h, mixed C σ u (some k) := sum_congr rfl fun k hk => by
    rw [mixed, mixed, off u (mem_filter.1 hk).2.2.1 (mem_filter.1 hk).2.2.2]
  have back : Involutive φ := fun u => funext fun k => by
    have r : rest (φ u) = rest u := congrArg (w - σ none - ·) (same u)
    by_cases b : k = h
    · rw [b, show φ (φ u) h = rest (φ u) - φ u ℓ from update_self .., r, atl, sub_sub_cancel]
    by_cases a : k = ℓ
    · rw [a, atl, r, show φ u h = rest u - u ℓ from update_self .., sub_sub_cancel]
    · rw [off _ a b, off _ a b]
  have free {j} (m : j ∈ honest N C) (u) : mixed C σ u (some j) = u j := if_neg (mem_honest.1 m).2
  refine .of_joint ((unif (Party → Held)).map fun u => (u, φ u)) ((PMF.map_comp ..).trans (PMF.map_id _))
    ((PMF.map_comp ..).trans (unif_map_equiv back.toPerm)) fun y hy => ?_
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  dsimp only
  refine ⟨funext fun j => ?_, ?_⟩
  · rw [update_apply]
    refine ite_congr rfl (fun _ => rfl) fun n => ?_
    rw [handed, hℓ]
    split_ifs with a
    · rw [a, free hl, atl, sum_two lt e, free hh]
      show w - σ none - _ - _ = w - σ none - _
      abel
    · rw [mixed, mixed, off u a n]
  · rw [handed, handed, if_pos (lead_others lt).symm, hℓ, if_neg e, free hh, sum_two (mem_honest.1 hl).1 (Ne.symm e), free hl, atl]
    simp only [and_comm (a := _ ≠ h), same]
    show w - σ none - (w - σ none - _ - _ + _) = _
    abel

/-! ## One call -/
variable (T N h loads D F c) in
/-- The layer and the game with one party as one host. -/
def both (x : Call T N F ⊕ Names) (u : (Bool × Desk D) × Bool × Lone T N F) :
    Code (Tamper.Named (Call.Ans T N D F) Names x × (Bool × Desk D) × Bool × Lone T N F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (guessing T N h F loads D x u.1).serve ((solo T N h F c).ideal N (others N h)) u.2
variable (T N loads D F c) in
/-- The answers over the ideal engine, with their types written out. -/
def ideally (x : Call T N F ⊕ Names) (u : Bool × Real T N D F) : Code (Tamper.Named (Call.Ans T N D F) Names x × Bool × Real T N D F) :=
  engine T N loads D F c x u
variable (h) in
def Linked (u : (Bool × Real T N D F) × Answers) (u' : ((Bool × Desk D) × Bool × Lone T N F) × Answers) : Prop :=
  u.2 = u'.2 ∧ u'.1.1.1 = u.1.1 ∧ u'.1.2.1 = u.1.1 ∧ Tied T N h D F u.1.2 u'.1.1.2 u'.1.2.2 ∧ (u.1.1 = false → ∀ j, u.1.2.2.1.round j = 21)
theorem ideally_moves (x : Call T N F ⊕ Names) (u : (Bool × Real T N D F) × Answers) :
    ∀ r ∈ (under (ro dist) (ideally T N loads D F c) x u).support, fallen T N F u.1.2.2.2.1 ⊆ fallen T N F r.2.1.2.2.2.1 ∧
      (#(fallen T N F u.1.2.2.2.1) < T → #(fallen T N F r.2.1.2.2.2.1) < T) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | σ
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact (and_assoc.2 (real_moves hz)).1
  · have same : Leaves (fun r => r.2.2.2.2.1 = u.1.2.2.2.1) (ideally T N loads D F c (.inr σ) u.1) := by
      rcases u with ⟨⟨_ | _, a⟩, t⟩
      exacts [fun _ _ => rfl, rfl]
    dsimp only
    rw [lawWith_leaves same _ y hy]
    exact ⟨Subset.rfl, id⟩
theorem linked_step (fit : Fit T N h) (keeps : ∀ x, Keeps T N h loads D F c x) (x : Call T N F ⊕ Names) (u u') (e : Linked h u u') :
    Coupled (fun r r' => h ∈ fallen T N F r.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Linked h r.2 r'.2) 1 0
      (under (ro dist) (ideally T N loads D F c) x u) (under (ro dist) (both T N h loads D F c) x u') := by
  obtain ⟨⟨n, a⟩, t⟩ := u
  obtain ⟨⟨⟨n₁, k⟩, n₂, b⟩, t'⟩ := u'
  obtain ⟨e₀, e₁, e₂, tied, waits⟩ := e
  dsimp only at e₀ e₁ e₂ tied waits
  subst t' n₁ n₂
  refine Coupled.map ?_
  rcases x with x | σ
  · have e : both T N h loads D F c (.inl x) ((n, k), n, b) = (fun r => (r.1.1, (n, r.1.2), n, r.2)) <$>
        (playing T N h F loads D x k).serve (alone T N h F c) b := by
      rw [both, guessing]
      erw [serve_map, (left_playing x k).serve (H := alone T N h F c) (H' := (solo T N h F c).ideal N (others N h)) (n, ·) (fun _ _ => rfl) b]
      exact (Functor.map_map ..).trans (Functor.map_map ..)
    rw [e, show ideally T N loads D F c (.inl x) (n, a) = (fun r => (r.1, n, r.2)) <$> real loads c x a from rfl, lawWith_map, lawWith_map]
    refine Coupled.map ((with_left (keeps x a k b t tied) fun r hr => (real_moves hr).2.2).mono ?_ le_rfl le_rfl)
    exact fun r r' ⟨w, e⟩ => e.imp_right fun e => ⟨e.1, e.2.1, rfl, rfl, e.2.2, fun n => w (waits n)⟩
  cases n
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, tied, nofun⟩)
  intro G G' h1 le
  have e := fun d : Keygen.Whole.Drawn => remainder (lead_honest fit tied.safe) σ d.whole
  refine (mean_bind ..).le.trans (le_trans (mean_mono _ fun d _ => (mean_bind ..).le.trans (e d _ (fun u' => G'
    (((), (true, { k with run := { k.run with
        held := fun j => if j = h then 0 else mixed k.fallen σ u' (some j), round := fun _ => 22 } }),
      true, b.1, { b.2.1 with held := handed N (others N h) (mixed k.fallen σ u') d.whole h, round := 22 }, b.2.2), t))
    (fun _ => mean_le_one _ h1) fun u u' m => (mean_pure ..).le.trans (le _ _ (.inr ⟨rfl, rfl, rfl, rfl, ?_, nofun⟩)))) ?_)
  · dsimp only
    rw [tied.fallen, m.1, m.2]
    exact tied.fallen ▸ tied_enter fit tied (waits rfl) _
  · simp only [one_mul, add_zero]
    refine (mean_comm ..).le.trans (le_of_eq (Eq.symm ((mean_bind ..).trans (congrArg _ (funext fun u' => ?_)))))
    exact (mean_bind ..).trans (congrArg _ (funext fun d => mean_pure ..))
end Graupel.Adaptive.Keygen.Plays
