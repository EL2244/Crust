import Gyre.Keyed.Quantum.Proof.RedrawUniform
/-! # A dealer's reads of its own streams draw fresh values -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- How a game shows a stream of the honest code's table: game 3 inlays the points of the address. -/
def mendOf (inlaid : Prop) (m : Mem p π) (sid : Digest) (j l : Party p) : Long → Long :=
  if inlaid then inlay (m.streams (sid, j)).1 ((m.streams (sid, j)).2 l) else id
theorem Coupled.map_left {α α' β : Type} {f : α → α'} {Rel : α' → β → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled (fun a b => Rel (f a) b) 1 0 p p') : Coupled Rel 1 0 (p.map f) p' := by
  have := c.map (g := id); rwa [PMF.map_id] at this
variable (z : Seeds p.N π) (ν : ℕ → Digest)
/-- One read of a stream of the dealer, at its key, that the table lacks. -/
theorem read_one (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : Party p} (hj : j ∉ p.C) {k : (Party p → Key) × (Party p → Key)}
    (l : Party p) (r₀ : ℕ) (b : Book p.N π) (lg : Log p π) {V : Part p π} (hK : V (KE (sid, j)) = some k)
    (hV : V (PS (k.1 l) sid j l) = none) :
    Coupled (fun r w => r.1 = spread (p := p) r₀ (mendOf inlaid m sid j l w) ∧ r.2.1 = (b, lg) ∧ r.2.2 (PS (k.1 l) sid j l) = some w ∧
      ∀ a, a ≠ PS (k.1 l) sid j l → r.2.2 a = V a) 1 0
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) (spread (p := p) r₀ <$> ask (.stream (k.1 l) sid j l)) ((b, lg), V)) (unif Long) := by
  rw [lawWith_map, ask, lawWith_call]
  unfold under hostL look
  simp only [Mem.Shown, true_or, and_true, if_pos hj, drawn, side, lawWith_map, lawWith_seq, lawWith_call]
  rw [ro_some _ hK]
  simp only [PMF.pure_bind, if_true, priv, side, lawWith_map, lawWith_call]
  rw [ro_none _ hV, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  have e : law₂ (PS (π := π) (k.1 l) sid j l) = unif Long := rfl
  rw [e, PMF.map_comp]
  refine Coupled.map_left ((Coupled.refl (unif Long)).mono ?_ le_rfl le_rfl)
  rintro w _ rfl
  refine ⟨rfl, rfl, by simp, fun a ha => by dsimp only [Function.comp]; convert update_of_ne ha (some w) V⟩

theorem fresh_all {n : ℕ} (e : Fin n → Party p) (he : Injective e) (inlaid : Prop) (m : Mem p π) {sid : Digest} {j : Party p}
    (hj : j ∉ p.C) {k : (Party p → Key) × (Party p → Key)} (r₀ : ℕ) (b : Book p.N π) (lg : Log p π) {V : Part p π}
    (hK : V (KE (sid, j)) = some k) (hV : ∀ i, V (PS (k.1 (e i)) sid j (e i)) = none) :
    Coupled (fun r w => r.1 = (fun i => spread (p := p) r₀ (mendOf inlaid m sid j (e i) (w i))) ∧ r.2.1 = (b, lg) ∧
      (∀ i, r.2.2 (PS (k.1 (e i)) sid j (e i)) = some (w i)) ∧ ∀ a, (∀ i, a ≠ PS (k.1 (e i)) sid j (e i)) → r.2.2 a = V a) 1 0
      (lawWith (under (ro law₂) (hostL z ν inlaid m)) (each n fun i => spread (p := p) r₀ <$> ask (.stream (k.1 (e i)) sid j (e i))) ((b, lg), V))
      (each n fun _ => unif Long) := by
  induction n generalizing V with
  | zero => exact Coupled.pure ⟨funext fun i => i.elim0, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : (PS (π := π) (k.1 (e i.succ)) sid j (e i.succ)) ≠ PS (k.1 (e 0)) sid j (e 0) :=
      fun h => by injection h with h; injection h with h; injection h with h; injection h with _ _ _ h; exact Fin.succ_ne_zero i (he h)
    rw [each_succ, each_succ, lawWith_seq]
    refine ((read_one z ν inlaid m hj (e 0) r₀ b lg hK (hV 0)).bind (k₂ := 1) (ε₂ := 0) fun r w h => ?_).mono (fun _ _ h => h)
      (mul_one _).le (by simp)
    obtain ⟨r1, ⟨b', lg'⟩, V'⟩ := r
    obtain ⟨h1, h2, h3, h4⟩ := h
    dsimp only at h1 h2 h3 h4
    cases h2
    rw [lawWith_seq]
    refine ((ih (fun i => e i.succ) (fun _ _ h => Fin.succ_injective _ (he h))
      (by rw [h4 _ (fun e' => by cases e')]; exact hK) fun i => (h4 _ (ne i)).trans (hV _)).bind (k₂ := 1) (ε₂ := 0)
      fun r s h => ?_).mono (fun _ _ h => h) (mul_one _).le (by simp)
    obtain ⟨g1, g2, g3, g4⟩ := h
    exact Coupled.pure ⟨by rw [g1, h1]; funext i; cases i using Fin.cases <;> rfl, g2,
      Fin.cases ((g4 _ fun i => (ne i).symm).trans (by rw [h3]; rfl)) g3,
      fun a ha => (g4 a fun i => ha i.succ).trans (h4 a (ha 0))⟩
end Gyre.Keyed.Typed.Lifted
