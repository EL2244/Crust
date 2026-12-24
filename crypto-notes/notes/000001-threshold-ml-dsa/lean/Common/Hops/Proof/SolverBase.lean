import Common.Hops.Proof.LastAll
import Common.Hops.Proof.Basic
import Common.Hops.Proof.PassOwn
import Quantum.Proof.Side
/-! # Counts and marks for a solver -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum
variable {I Q α I' Q' α' T Z β G : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- A routine that weighs under 2 k makes at most one call below. -/
theorem weigh_once {o' : Q' → Bool} {k m j : ℕ} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k p m) (l : m < (j + 1) * k) :
    Law.Calls (onBelow fun _ => true) p j := by
  induction p generalizing m j with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask x f ih =>
    rcases x with y | z
    · obtain ⟨-, a, b⟩ := h
      obtain _ | j := j
      · omega
      · exact ⟨by simp, fun r => ih r (b r) (by rw [Nat.add_mul] at l; simp; omega)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r) (by simp; omega)⟩
/-- A routine that ends by adding does so on the points that it calls. -/
theorem ends_on [AddCommGroup G] {o o₂ : Q → Bool} {enc : (x : Q) → R x → G} {p : Prog Q R G} {n : ℕ} (h : Ends o enc p n)
    (i : ∀ y, ¬ Law.Calls (fun x => decide (x = y)) p 0 → o₂ y) : Ends o₂ enc p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h
  | ask x f ih =>
    refine ⟨i x fun c => by simpa using c.1, ?_⟩
    have := h.2
    split_ifs at this ⊢ with c
    exacts [this, ⟨this.1, fun r => ih r (this.2 r) fun y e => i y fun c => e (by simpa using c.2 r)⟩]
theorem ends_called [AddCommGroup G] {o : Q → Bool} {enc : (x : Q) → R x → G} {p : Prog Q R G} {n : ℕ} (h : Ends o enc p n) {y}
    (c : ¬ Law.Calls (fun x => decide (x = y)) p 0) : o y := by
  induction p generalizing n with
  | ret a => exact (c trivial).elim
  | draw q f ih => exact h.elim
  | ask x f ih =>
    by_cases e : x = y
    · exact e ▸ h.1
    have := h.2
    obtain ⟨r, hr⟩ := not_forall.1 fun u : ∀ r, Law.Calls (fun x => decide (x = y)) (f r) 0 => c ⟨by simp [e], by simpa using u⟩
    split_ifs at this
    · obtain ⟨b, t⟩ := this; rw [t] at hr; exact (hr trivial).elim
    · exact ih r (this.2 r) hr
/-- The calls of a run: the layer's own, and k for each call of the program. -/
theorem mine_calls {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {k : ℕ}
    (a : ∀ x s, o x → ∃ f, L.host x s = (·, s) <$> f ∧ Law.Calls c f k) {p : Prog Q R α} {s n h} (b : L.Mine o c p s n)
    (u : Law.Calls o p h) : Law.Calls c ((p.serve L.host s).bind fun r => L.last r.1 r.2) (n + k * h) := by
  induction p generalizing s n h with
  | ret x => exact Law.calls_mono b (Nat.le_add_right ..)
  | draw q f ih => exact fun i hi => ih i (b i hi) (u i hi)
  | ask x f ih =>
    refine Law.calls_bind.2 (Law.spends_bind.2 ?_)
    unfold Layer.Mine at b; obtain ⟨c1, c2⟩ := u; split_ifs at b with hx
    · obtain ⟨g, e, pl⟩ := a x s hx
      rw [hx] at c1 c2; obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' c1
      rw [e, Law.spends_map]
      exact Law.spends_of_calls pl (by simp [Nat.mul_add]; omega) fun y m hm =>
        Law.calls_bind.1 (Law.calls_mono (ih y (b y) (c2 y)) (by simp [Nat.mul_add] at hm ⊢; omega))
    · rw [Bool.not_eq_true] at hx; rw [hx] at c2
      exact (b.add _).imp fun r m ⟨j, d, e⟩ => by rw [e]; exact Law.calls_bind.1 (ih r.1 d (c2 r.1))
theorem fixed_cells {V' : Z → Type} (m : (z : Z) → V' z → V z) (g : (z : Z) → V' z) (p : Prog Z V β) :
    fixed g (p.via (R' := V') fun z => m z <$> call z) = fixed (fun z => m z (g z)) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (PMF.bind q) (funext ih)
  | ask x f ih => exact ih _
/-- Programs with one distribution at each table have one distribution on drawn tables. -/
theorem lazy_of_fixed (tb : Tables) (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (e : ∀ g, fixed g p = fixed g p') :
    lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have m (z) : (onSupport (ν z)).map Subtype.val = ν z := by
    ext b
    rw [PMF.map_apply]
    by_cases h : b ∈ (ν z).support
    · rw [tsum_eq_single ⟨b, h⟩ fun a ne => if_neg fun t => ne (Subtype.ext t.symm), if_pos rfl]; rfl
    · rw [(PMF.apply_eq_zero_iff _ _).2 h]; exact ENNReal.tsum_eq_zero.2 fun a => if_neg fun t : b = a.1 => h (t ▸ a.2)
  have t (q : Prog Z V Bool) := tb.1 Z Z Bool V (Quantum.Cell ν) ν (fun z => onSupport (ν z)) id (fun _ => Subtype.val) q injective_id m
  have le (q q' : Prog Z V Bool) (e : ∀ g, fixed g q = fixed g q') : lazy ν q (fun _ => none) true ≤ lazy ν q' (fun _ => none) true := by
    rw [← t q, ← t q']
    simpa [lazy_pure] using lazy_le _ _ _ (pure false) 1 0 fun g => by
      rw [one_mul, add_zero]; exact (le_of_eq (by erw [fixed_cells, fixed_cells, e])).trans le_self_add
  exact le_antisymm (le _ _ e) (le _ _ fun g => (e g).symm)
end Common.Hop
