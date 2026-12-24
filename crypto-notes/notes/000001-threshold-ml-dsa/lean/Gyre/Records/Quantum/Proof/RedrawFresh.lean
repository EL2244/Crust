import Gyre.Records.Quantum.Proof.RedrawUniform
/-! # A dealer's reads of its own streams draw fresh values -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Redraw
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- How a game shows a stream of the honest code's table: game 3 inlays the points of the address. -/
def mendOf (inlaid : Prop) (m : Mem p π) (sid : Digest) (j l : ℕ) : Long → Long :=
  if inlaid then mendS (m.streams (sid, j)) l else id
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- One read of a stream of the dealer, at its key, that the table lacks. -/
theorem read_one (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : ℕ} (hj : m.Dealt sid j) {K : Fin (p.T + 1) → Key}
    {l : ℕ} (hl : l ≤ p.T) (r₀ : ℕ) (s : Book p.N π × Log p π) {V : Part p π} (hK : V (KE (sid, j)) = some K)
    (hV : V (PS (nth K l) sid j l) = none) :
    Coupled (fun r w => r.1 = spread (p := p) r₀ (mendOf inlaid m sid j l w) ∧ r.2.1 = s ∧ r.2.2 (PS (nth K l) sid j l) = some w ∧
      ∀ a, a ≠ PS (nth K l) sid j l → r.2.2 a = V a) 1 0
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) (spread (p := p) r₀ <$> ask (.stream (nth K l) sid j l)) (s, V)) (unif Long) := by
  rw [lawWith_map, ask, lawWith_call]
  unfold under hostL look
  simp only [if_true, hl, hj, and_true, drawn, side, lawWith_map, lawWith_seq, lawWith_call]
  rw [ro_some _ hK]
  simp only [PMF.pure_map, PMF.pure_bind, if_true, priv, side, lawWith_map, lawWith_call]
  rw [ro_none _ hV, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  have e : law₂ (PS (p := p) (π := π) (nth K l) sid j l) = unif Long := rfl
  rw [e, PMF.map_comp]
  refine Coupled.map_left ((Coupled.refl (unif Long)).mono ?_ le_rfl le_rfl)
  rintro w _ rfl
  refine ⟨rfl, rfl, by simp, fun a ha => by dsimp only [Function.comp]; convert update_of_ne ha (some w) V⟩

theorem fresh_all {n : ℕ} (q : Fin n → Prop) [DecidablePred q] (e : Fin n → ℕ) (he : ∀ i i', q i → q i' → e i = e i' → i = i')
    (hl : ∀ i, q i → e i ≤ p.T) (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : ℕ}
    (hj : m.Dealt sid j) {K : Fin (p.T + 1) → Key} (r₀ : ℕ) (s : Book p.N π × Log p π) {V : Part p π}
    (hK : V (KE (sid, j)) = some K) (hV : ∀ i, q i → V (PS (nth K (e i)) sid j (e i)) = none) :
    Coupled (fun r w => r.1 = (fun i => if q i then spread (p := p) r₀ (mendOf inlaid m sid j (e i) (w i)) else 0) ∧ r.2.1 = s ∧
      (∀ i, q i → r.2.2 (PS (nth K (e i)) sid j (e i)) = some (w i)) ∧
      ∀ a, (∀ i, q i → a ≠ PS (nth K (e i)) sid j (e i)) → r.2.2 a = V a) 1 0
      (lawWith (under (ro law₂) (hostL z ν inlaid m))
        (each n fun i => if q i then spread (p := p) r₀ <$> ask (.stream (nth K (e i)) sid j (e i)) else pure 0) (s, V))
      (each n fun _ => unif Long) := by
  induction n generalizing V with
  | zero => exact Coupled.pure ⟨funext fun i => i.elim0, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (h0 : q 0) (i : Fin n) (hi : q i.succ) : (PS (p := p) (π := π) (nth K (e i.succ)) sid j (e i.succ)) ≠ PS (nth K (e 0)) sid j (e 0) :=
      fun h => by injection h with h; injection h with h; injection h with h; injection h with _ _ _ h; exact Fin.succ_ne_zero i (he _ _ hi h0 h)
    have one : Coupled (fun r w => r.1 = (if q 0 then spread (p := p) r₀ (mendOf inlaid m sid j (e 0) w) else 0) ∧ r.2.1 = s ∧
        (q 0 → r.2.2 (PS (nth K (e 0)) sid j (e 0)) = some w) ∧ ∀ a, (q 0 → a ≠ PS (nth K (e 0)) sid j (e 0)) → r.2.2 a = V a) 1 0
        (lawWith (under (ro law₂) (hostL z ν inlaid m))
          (if q 0 then spread (p := p) r₀ <$> ask (.stream (nth K (e 0)) sid j (e 0)) else pure 0) (s, V)) (unif Long) := by
      by_cases h0 : q 0
      · simp only [if_pos h0]
        exact (read_one z ν inlaid m hj (hl 0 h0) r₀ s hK (hV 0 h0)).mono (fun _ _ h => ⟨h.1, h.2.1, fun _ => h.2.2.1, fun a ha => h.2.2.2 a (ha h0)⟩)
          le_rfl le_rfl
      · simp only [if_neg h0, lawWith_pure]
        exact Coupled.of_left _ fun r hr _ => by
          rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨rfl, rfl, fun h => (h0 h).elim, fun _ _ => rfl⟩
    rw [each_succ, each_succ, lawWith_seq]
    refine Coupled.then' one fun r w h => ?_
    obtain ⟨r1, s', V'⟩ := r
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    cases h2
    rw [lawWith_seq]
    refine Coupled.then' (ih (fun i => q i.succ) (fun i => e i.succ) (fun _ _ a b h => Fin.succ_injective _ (he _ _ a b h)) (fun i => hl i.succ)
      (by rw [h4 _ (fun _ e' => by cases e')]; exact hK) fun i hi => (h4 _ fun h0 => ne h0 i hi).trans (hV _ hi)) fun r s h => ?_
    obtain ⟨g1, g2, g3, g4⟩ := h
    exact Coupled.pure ⟨by rw [g1, h1]; funext i; cases i using Fin.cases <;> rfl, g2,
      Fin.cases (fun h0 => (g4 _ fun i hi => (ne h0 i hi).symm).trans (by rw [h3 h0]; rfl)) g3,
      fun a ha => (g4 a fun i => ha i.succ).trans (h4 a (ha 0))⟩
end Gyre.Records.Typed.Lifted.Redraw
