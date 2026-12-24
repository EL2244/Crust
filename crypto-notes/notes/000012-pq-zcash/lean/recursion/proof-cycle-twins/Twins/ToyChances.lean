import Twins.ToyUnfoldingEnds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
/-! Chances on the toy: the unfolding theorem with no hypothesis left, below 1; honest runs; each premise is used. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] {a : Par K}
section
variable [Fintype K]
theorem kap_le (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Bool => 4 / Fintype.card K) (fun _ => 2) (4 / Fintype.card K) 2 Q ≤
    Q * (4 * Q + 15) / Fintype.card K := by
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have q : (0:ℝ) ≤ Q := by positivity
  have : (0:ℝ) ≤ Q ^ 2 * (1 / Fintype.card K) := by positivity
  simp only [kapRows, Fintype.sum_bool, div_eq_mul_one_div (4:ℝ), div_eq_mul_one_div (Q * (4 * Q + 15) : ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left sq q]
/-- **Honest runs**: for a derivation of any depth and distinct keys (k1 ≠ k2), a caller with cost(d) calls ends with no event and accepted, with chance at least 1 - cost(4 cost + 15)/|K|. -/
theorem honest_pr (h : a.k1 ≠ a.k2) (d : Der K) : ∃ W : World (T K), W.Bound d.cost 0 ∧
    1 - (d.cost * (4 * d.cost + 15) : ℝ) / Fintype.card K ≤ pr (W.prog (S a)) (D0 a) fun E => Free (S a).Ev E ∧ Made a d E := by
  obtain ⟨W, b, e⟩ := honest_world h d
  refine ⟨W, b, le_trans ?_ (pr_mono (E := Free (S a).Ev) fun r E x f => ⟨f, e r E x f⟩)⟩
  have := (event_le rare freeStart (spent sound (keys h) adds7 b le_rfl)).trans (kap_le _)
  rw [pr_not, size0] at this
  simp only [zero_add, zero_mul, add_zero] at this
  linarith
/-- so a log with no event, on which the object is accepted and unfolds at that depth, exists -/
theorem honest_log (h : a.k1 ≠ a.k2) (d : Der K) (c : d.cost * (4 * d.cost + 15) < Fintype.card K) :
    ∃ E, D0 a <:+ E ∧ (S a).Keys E ∧ Free (S a).Ev E ∧
      ∃ u, (S a).AccTV E u ∧ run (get E) d.root = some u.root ∧ Down a E d.depth u ∧ (S a).Unfolds 2 E E u := by
  obtain ⟨W, -, e⟩ := honest_pr h d
  by_contra x
  rw [pr_zero fun r E y ⟨f, u, ⟨Rs, h1⟩, h2, h3⟩ => x ⟨E, y.suf, (keys h).ends y, f, u, ⟨Rs, h1⟩, h2, h3,
    unfolds sound ((keys h).ends y) f List.suffix_rfl (fun _ => le_rfl) h1⟩, sub_nonpos,
    le_div_iff₀ (by exact_mod_cast Fintype.card_pos), one_mul] at e
  exact absurd c (not_lt.2 (by exact_mod_cast e))
/-- set-up: derive two keys -/
def su (reg : K) : P (T K) Unit := .call (.inl (.kdf reg false)) fun _ => .call (.inl (.kdf reg true)) fun _ => .ret ()
def par (mu : I → K) (reg : K) (tau : K × K) (D : L (T K)) : Par K :=
  ⟨mu, reg, tau, (get D (.inl (.kdf reg false))).getD 0, (get D (.inl (.kdf reg true))).getD 0⟩
omit [Fintype K] in
theorem su_ends {mu reg tau r} {D : L (T K)} (x : Ends (su reg) [] r D) : D = D0 (par mu reg tau D) := by
  cases x with
  | old g _ => cases g
  | new _ y => cases y with
    | old g _ => simp [LazyTwins.get] at g
    | new _ z => cases z; simp [D0, par, LazyTwins.get]
theorem deltaK (mu : I → K) (reg tau) : pr (su reg) [] (fun D => ¬ ((S (par mu reg tau D)).Keys D ∧
    Free (S (par mu reg tau D)).Ev D)) ≤ 1 / Fintype.card K := by
  refine le_trans (pr_mono (F := fun D => (par mu reg tau D).k2 = (par mu reg tau D).k1) fun r D x n => by_contra fun y =>
    n ?_) ?_
  · generalize par mu reg tau D = b, su_ends (mu := mu) (tau := tau) x = e at y
    subst e
    exact ⟨keys (Ne.symm y), freeStart⟩
  · unfold pr su
    rw [ex_new rfl, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    rw [ex_new (by simp [LazyTwins.get])]
    refine le_trans (le_of_eq ?_) ((rare (a := par mu reg tau [])).ok v)
    rw [dens_eq]
    simp only [ex, par, LazyTwins.get]
    simp [S, mk]
/-- **The unfolding theorem on the toy, closed**: any parties with q calls and n verifications, keys drawn at set-up. -/
theorem closed (mu : I → K) (reg tau) (A : L (T K) → World (T K)) {q n : ℕ} (b : ∀ D, (A D).Bound q n) :
    ex (fun _ D => pr ((A D).progM (S (par mu reg tau D)) ∅) D fun E =>
      ¬ (S (par mu reg tau D)).Always (S (par mu reg tau D)).AccM 2 D E) (su reg) [] ≤
      ((q + 9 * n) * (4 * (q + 9 * n) + 15) + 1 : ℝ) / Fintype.card K := by
  refine (unfolding_setup (s0 := 0) (su reg) (fun D => S (par mu reg tau D)) A
    (fun D => ⟨sound, rare, fun _ => le_rfl, adds7, b D⟩) fun r D x => ?_).trans ?_
  · generalize par mu reg tau D = c, su_ends (mu := mu) (tau := tau) x = e
    subst e; exact size0.le
  · rw [add_div]
    exact add_le_add ((kap_le _).trans_eq (by push_cast; ring)) (deltaK mu reg tau)
/-- no accepted root without a logged ledger call, except with chance κ -/
theorem false_root_pr (h : a.k1 ≠ a.k2) {W : World (T K)} {q n : ℕ} (b : W.Bound q n) :
    pr (W.prog (S a)) (D0 a) (fun E => ∃ u, (S a).AccTV E u ∧ ∀ x y v, (.inl (.app x y), v) ∈ E → v.1 ≠ u.root) ≤
      ((q + 8 * n) * (4 * (q + 8 * n) + 15) : ℝ) / Fintype.card K := by
  refine (pr_mono fun r E x ⟨u, y, z⟩ => (false_root ((keys h).ends x) z).resolve_left fun n => n y).trans
    ((event_le rare freeStart (spent sound (keys h) adds7 b le_rfl)).trans ((kap_le _).trans_eq ?_))
  rw [size0]; push_cast; ring
end
/-- for every Q some field puts the bound below 1/2 -/
theorem small (Q : ℕ) : ∃ (K : Type) (_ : Field K) (_ : Fintype K), (Q * (4 * Q + 15) + 1 : ℝ) / Fintype.card K < 1 / 2 := by
  obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (2 * (Q * (4 * Q + 15) + 1) + 1)
  have := Fact.mk hp
  refine ⟨ZMod p, inferInstance, inferInstance, ?_⟩
  have : (2 * (Q * (4 * Q + 15) + 1) + 1 : ℝ) ≤ p := by exact_mod_cast l
  rw [ZMod.card, div_lt_iff₀ (by exact_mod_cast hp.pos)]
  linarith
/-- a chain of m re-masks over one payment -/
def remask (x y : K) : ℕ → Der K | 0 => .pay x y | m + 1 => .mask 1 (remask x y m)
theorem remask_spec (x y : K) (m) : (remask x y m).cost = 22 + 10 * m ∧ (remask x y m).depth = m + 1 ∧
    (remask x y m).root = (Der.pay x y).root := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih => exact ⟨by simp only [remask, Der.cost, ih]; ring, by simp only [remask, Der.depth, ih], ih.2.2⟩
/-! Tightness: an invalid table passes by a bad coin or a false claim; a false claim folds to a true one at a bad coin. -/
theorem nochk : ¬ chk a ⟨.mask, 0, .inl 0⟩ r0 := fun ⟨⟨_, h⟩, _⟩ => let ⟨_, _, e⟩ := h.allow; nomatch e
def tr1 (y : K) : Tr (T K) (AP (T K)) :=
  [(.com 0, (none, fun _ => 1), (0, y)), (.one .mask 0 (.inl 0) 0, (some r0, fun _ => 0), 0)]
/-- At any coin y the verifier passes an invalid table with true v0 and the hint y. For y = mu the claim
is true and the coin bad; for y ≠ mu no coin is bad and only the claim is false. -/
theorem bad_coin_tight (y : K) : (S a).dec .mask (clear (tr1 y)) [1] y y ∧ y = (S a).ev r0 ((S a).xi .mask (clear (tr1 y))) ∧
    ¬ (S a).valid ⟨.mask, 0, .inl 0⟩ ((S a).Ext (tr1 y)) ∧
    ((∀ c ∈ (S a).claims .mask (clear (tr1 y)) y, (S a).tru c) ↔ y = a.mu .mask) ∧
    (NoBad ((S a).bad false) (tr1 y) ↔ y ≠ a.mu .mask) := by
  refine ⟨⟨1, rfl, mul_one _⟩, ?_, fun h => nochk h.1, ?_, fun h e => h.1 ⟨_, _, _, _, rfl, nochk, ?_⟩, fun h => ⟨?_, ?_, trivial⟩⟩
  · change y = 0 + if chk a ⟨.mask, 0, .inl 0⟩ r0 then 0 else y
    rw [if_neg nochk, zero_add]
  · change (∀ c ∈ [((Pi.single I.mask 1 : I → K), y)], ∑ j, c.1 j * a.mu j = c.2) ↔ _
    simp [Pi.single_apply, eq_comm]
  · change y = a.mu .mask * 1 - 0
    simp [e]
  · rintro ⟨_, _, _, _, e, -, x⟩
    cases e
    exact h (by simpa [stOf, r0] using x)
  · rintro ⟨_, _, _, _, e, -⟩
    cases e
/-- A false claim under a true accumulator: the fold passes a true value exactly at the bad coin. -/
theorem fold_coin_tight (ρ : K) : (S a).tru (comb ρ [0, (Pi.single .mask 1, a.mu .mask + 1)]) ↔ ρ = 0 := by
  rw [S, tru_iff, ← pl_eval]
  simp [pl, dfc, Pi.single_apply]
end LazyTwins.Toy
