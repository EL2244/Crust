import NestedForkSpace
import ReadLine
open Finset Classical
namespace Blind
set_option autoImplicit false
set_option synthInstance.maxSize 1024
/-! An instance of the hypotheses of `blind` with depth, false values, a bad challenge, a collision
and a finder that takes time. -/

theorem unif_mass {D A B : Type} [Fintype D] [Fintype A] [Fintype B] [Nonempty B] (e : D ≃ A × B)
    (x : A) : mass (fun _ : D => (1 / Fintype.card D : ℝ)) (fun d => (e d).1 = x)
      = 1 / Fintype.card A := by
  have cB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mass
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single x (fun a _ h => by simp [h]) (by simp)]
  simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  by_cases cA : (Fintype.card A : ℝ) = 0
  · simp [cA]
  · field_simp

section
variable {K O : Type} [Fintype O] [Fintype K] [Field K]

/-- A run: the spot of each item, whether the prover lies, and one more coin. -/
abbrev Run (K O : Type) := (O → K) × Bool × K
/-- A run with the tapes of its lines. -/
abbrev XRun (K O : Type) (L : ℕ) := Run K O × (O → Fin L → Run K O)

/-- A lying prover logs a false value at every item, off by a nonzero amount that the coin sets. -/
noncomputable def lies (d : Run K O) : Finset K :=
  {if d.2.1 then (if d.2.2 = 0 then 1 else d.2.2) else 0}
/-- The value logged for item u, whose witness is the slope s u. -/
noncomputable def logged (s : O → K) (u : O) (d : Run K O) : K :=
  s u * d.1 u + if d.2.1 then (if d.2.2 = 0 then 1 else d.2.2) else 0
/-- Honest runs are accepted. So are lying ones at a bad challenge (coin 0) or a collision (coin 1). -/
def accepted (d : Run K O) : Prop := d.2.1 = false ∨ d.2.2 = 0 ∨ d.2.2 = 1
/-- What the extractor reads at item u, from spots and logged values alone. -/
noncomputable def slope {L : ℕ} (nu : ℕ) (s : O → K) (e : XRun K O L) (u : O) : Option K :=
  readLine (fun x w => (w - logged s u e.1) / (x - e.1.1 u)) nu {e.1.1 u} ∅
    ((List.ofFn (e.2 u)).map fun d => (d.1 u, {logged s u d}))
/-- A word names its item and is valid if it holds the item's slope. Its children are the items one
layer down. -/
def kid (rk : O → ℕ) (w : Option K × O) (v : O) : Prop := rk v + 1 = rk w.2
def good (s : O → K) (u : O) (w : Option K × O) : Prop := w = (some (s u), u)

/-- Items in layers rk, of any depth, with runs and draws uniform. Half of them lie, some lying runs
are accepted, and the extractor still explains every item of the top layer except with the error of
blind. -/
theorem layered [Nonempty O] [CharP K 2] (rk : O → ℕ) (s : O → K) (L L' nu : ℕ) (W : ℝ)
    (hL : 0 < L) (hL' : 0 < L') (hW : 2 * (Fintype.card O + 1) * L ≤ W) (hK : W ≤ Fintype.card K) :
    Pr (fun _ : XRun K O L => 1 / Fintype.card (XRun K O L)) (fun e => accepted e.1 ∧
        ∃ u, (∀ v, rk v ≤ rk u) ∧ ¬ Comp (fun u => (slope nu s e u, u)) (kid rk) (good s) u)
      ≤ err 1 (Fintype.card O) (Fintype.card O) 1 (1 / Fintype.card K) 1 W L L' nu
          (Fintype.card O) (Fintype.card K) := by
  have cK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have cO : (1 : ℝ) ≤ Fintype.card O := by exact_mod_cast Fintype.card_pos
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have cD : (0 : ℝ) < Fintype.card (Run K O) := by exact_mod_cast Fintype.card_pos
  set p : Run K O → ℝ := fun _ => 1 / Fintype.card (Run K O) with hpdef
  have p1 : ∑ d, p d = 1 := by
    simp only [hpdef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have m1 : mass p (fun _ => True) = 1 := by simpa [mass] using p1
  have pos1 : ∀ _c : O, 0 < mass p (fun _ => True) := fun _ => by rw [m1]; exact one_pos
  obtain ⟨pE, hpE⟩ : ∃ pE : XRun K O L → ℝ,
      pE = fun e => p e.1 * tw L p (fun (_ : O) _ => True) e.2 := ⟨_, rfl⟩
  have m2 : mass pE (fun _ => True) = 1 := by
    unfold mass
    simp only [ite_true, hpE]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, tw1 L _ _ pos1, mul_one, p1]
  obtain ⟨pr, hpr⟩ : ∃ pr : XRun K O L × (O → Fin L' → XRun K O L) → ℝ,
      pr = fun r => pE r.1 * tw L' pE (fun (_ : O) _ => True) r.2 := ⟨_, rfl⟩
  obtain ⟨hp, h1, ⟨F, hF⟩, ⟨G, hG⟩, ⟨H, hH⟩⟩ := nested (C := O) (A := O) (Bd := Unit)
    (Y := Unit) L L' p (fun _ => by positivity) p1
    (fun _ _ => True) pos1 pE hpE (fun _ _ => True) (fun _ => by rw [m2]; exact one_pos)
    (fun _ _ => True) (fun _ => by rw [m2]; exact one_pos) (fun _ _ => ()) pr hpr
  have unif : ∀ P : XRun K O L → Prop,
      Pr (fun _ => 1 / Fintype.card (XRun K O L)) P = Pr pr (fun r => P r.1) := fun P => by
    unfold Pr
    rw [Fintype.sum_prod_type (f := fun r : XRun K O L × (O → Fin L' → XRun K O L) =>
      pr r * if P r.1 then 1 else 0)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have t1 : ∑ T : O → Fin L' → XRun K O L, tw L' pE (fun _ _ => True) T = 1 := by
      convert tw1 L' pE (fun (_ : O) _ => True) (fun _ => by rw [m2]; exact one_pos)
    rw [Finset.sum_congr rfl (g := fun T => (pE e * if P e then 1 else 0) *
      tw L' pE (fun _ _ => True) T) fun T _ => by rw [hpr]; ring, ← Finset.mul_sum, t1, mul_one]
    congr 1
    simp only [hpE, tw, m1, ite_true, div_one]
    simp only [hpdef, Finset.prod_const, Finset.card_univ]
    rw [Fintype.card_prod (Run K O), Fintype.card_fun, Fintype.card_fun]
    push_cast
    simp only [one_div, mul_inv, inv_pow]
  obtain ⟨o⟩ := ‹Nonempty O›
  have d0 : Run K O := (fun _ => 0, true, 0)
  have r0 : XRun K O L × (O → Fin L' → XRun K O L) :=
    ((d0, fun _ _ => d0), fun _ _ => (d0, fun _ _ => d0))
  have muF : ∀ c, (F c).mu = p := fun c => by
    rw [(hF c r0).2.2.2.2.2, m1]; funext d; simp
  have qF : ∀ c, (F c).q = 1 := fun c => by rw [(hF c r0).2.2.2.2.1, m1]
  have qG : ∀ a, (G a).q = 1 := fun a => by rw [(hG a r0).2.2.2.2]; exact m2
  have qH : ∀ a, (H a).q = 1 := fun a => by rw [(hH a r0).2.2.2]; exact m2
  have marg : ∀ P : Run K O → Prop, Pr pr (fun r => P r.1.1) = mass p P := fun P => by
    have := (F o).mean fun d => if P d then 1 else 0
    rw [qF, muF, one_mul] at this
    unfold Pr mass
    rw [show (∑ d, if P d then p d else 0) = ∑ d, p d * (if P d then 1 else 0) from
      Finset.sum_congr rfl fun d _ => by split_ifs <;> simp, this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos ((hF o r).1.2 trivial), (hF o r).2.2.1]
  let ey : Run K O ≃ K × ((O → K) × Bool) :=
    ⟨fun d => (d.2.2, d.1, d.2.1), fun x => (x.2.1, x.2.2, x.1), fun _ => rfl, fun _ => rfl⟩
  have my : ∀ y : K, mass p (fun d => d.2.2 = y) = 1 / Fintype.card K := fun y => unif_mass ey y
  have mx : ∀ (c : O) (x : K), mass p (fun d => d.1 c = x) = 1 / Fintype.card K := fun c x =>
    unif_mass (((Equiv.funSplitAt c K).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)) x
  have tr : ∀ d : Run K O, d.2.1 = false → tru (votes fun _ : Run K O => 1) lies d :=
    fun d h => ⟨by simp [votes], by simp [lies, h]⟩
  let sp : XRun K O L → O → ℝ := fun e u =>
    steps (fun _ => 1) (fun d : Run K O => d.1 u) lies 1 (e.1.1 u) nu {e.1.1 u} ∅ (List.ofFn (e.2 u))
  have sp0 : ∀ e u, 0 ≤ sp e u := fun e u => steps_nonneg _ _ _ _ _ _ _ _ _
  let op : XRun K O L → O → Prop := fun e u => accepted e.1 ∧ ∀ v, rk u < rk v → slope nu s e v = some (s v)
  let dr : XRun K O L → ℝ := fun e => min L (∑ u, if op e u then sp e u else 0)
  have dr0 : ∀ e, 0 ≤ dr e := fun e => le_min L0.le (Finset.sum_nonneg fun u _ => by
    split_ifs; exacts [sp0 e u, le_rfl])
  let ft : XRun K O L × (O → Fin L' → XRun K O L) → ℝ := fun r =>
    1 + 1 * dr r.1 + ∑ a, (G a).on (fun _ d l =>
      pay (NewHit fun e : XRun K O L => e.1.2.1 = false) (probe 1 (fun _ => True) dr) d [] l) r
  have ft1 : ∀ r, 1 ≤ ft r := fun r => by
    have a := dr0 r.1
    have b : 0 ≤ ∑ a, (G a).on (fun _ d l => pay (NewHit fun e : XRun K O L => e.1.2.1 = false)
        (probe 1 (fun _ => True) dr) d [] l) r := Finset.sum_nonneg fun a _ => by
      simp only [Fork.on]; split_ifs
      · exact pay_nonneg _ _ (fun d => by have := dr0 d; simp only [probe, ite_true]; linarith) _ _ _
      · exact le_rfl
    simp only [ft]; linarith
  have b := blind (V := Unit) (U := O) (Wd := Option K × O) pr hp h1 L L' nu (Fintype.card O) 1 W L 1
    (Fintype.card O) (Fintype.card O) 1 (1 / Fintype.card K) one_pos W0 L0
    (by rw [div_mul_eq_mul_div, div_le_iff₀ W0]; linarith) hL'
    F (fun _ _ => 1) (fun c d => d.1 c) (fun _ _ => lies) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun _ _ d => by simp [lies])
    (fun c x => by rw [muF]; exact (mx c x).le)
    (by simp [qF]) (fun r => by simp [fun c => (hF c r).1])
    G (fun r => r.1) (fun a r => (hG a r).2.2.1) (fun _ _ e => e.1.2.1 = false) (fun _ _ => ())
    (fun _ _ => True) dr dr0 (fun e => min_le_left _ _) (by simp [qG])
    (fun r => (Finset.card_le_univ _))
    H (fun _ _ e => e.1.2.2 = 0) (fun _ => 1 / Fintype.card K)
    (fun a z => by
      have := (H a).mean fun e => if e.1.2.2 = 0 then 1 else 0
      rw [qH, one_mul] at this
      rw [← my 0, ← marg]
      unfold Pr mass
      rw [show (∑ d, if d.1.2.2 = 0 then (H a).mu d else 0)
        = ∑ d, (H a).mu d * (if d.1.2.2 = 0 then 1 else 0) from
        Finset.sum_congr rfl fun d _ => by split_ifs <;> simp, this]
      refine le_of_eq (Finset.sum_congr rfl fun r _ => ?_)
      rw [if_pos ((hH a r).1.2 trivial), (hH a r).2.2.1])
    (by
      rw [Fintype.sum_unique, qH]
      exact mul_le_mul_of_nonneg_right cO (by positivity))
    (fun r => r.1.1.2.2 = 1) ft (fun r => le_rfl)
    (by
      have e : Pr pr (fun r => r.1.1.2.2 = 1 ∨ ∃ a, (G a).thr r ∧
          Differs (fun e : XRun K O L => e.1.2.1 = false) (fun _ => ()) r.1 ((G a).tape r))
          = 1 / Fintype.card K := by
        rw [← my 1, ← marg]; congr 1; funext r; simp [Differs]
      have s : 1 ≤ ∑ r, pr r * ft r := by
        rw [← h1]
        exact Finset.sum_le_sum fun r _ => le_mul_of_one_le_right (hp r) (ft1 r)
      rw [e]
      exact (one_div_le_one_div_of_le W0 hK).trans (div_le_div_of_nonneg_right s W0.le))
    (fun r u => accepted r.1.1 ∧ ∀ v, rk v ≤ rk u) (fun r u => op r.1 u) (fun _ _ => True)
    (fun _ u c => c = u) (fun r u => (slope nu s r.1 u, u)) (fun _ u => (some (s u), u))
    (fun _ => kid rk) (fun _ => good s) (fun _ u => rk u)
    (fun r => ∑ c, if tru (votes fun _ : Run K O => 1) lies r.1.1 then sp r.1 c else 0)
    (fun r => Finset.sum_congr rfl fun c _ => by
      obtain ⟨a, _, c', d, _⟩ := hF c r
      simp only [Fork.on, if_pos (a.2 trivial), c', d, sp])
    (fun r _ _ _ u t => ⟨t.1, fun v h => absurd (t.2 v) (not_le.2 h)⟩)
    (fun r u o' ni _ nb => by
      have hb : r.1.1.2.1 = false := by
        rcases o'.1 with h | h | h
        · exact h
        · exact absurd (by rw [(hH () r).2.2.1]; exact h) (nb () ((hH () r).1.2 trivial))
        · exact absurd h ni
      exact ⟨⟨rfl, trivial⟩, fun c _ =>
        ⟨(hF c r).1.2 trivial, by rw [(hF c r).2.2.1]; exact tr _ hb⟩⟩)
    (fun c r => by simp [(hF c r).2.2.2.1])
    (fun r u _ _ _ h => by
      obtain ⟨_, _, c, d, _⟩ := hF u r
      obtain ⟨t, e⟩ := h u rfl
      rw [c, d] at e
      rw [c] at t
      have w0 : logged s u r.1.1 = s u * r.1.1.1 u := by
        have := Finset.mem_singleton.1 t.2
        rw [logged, ← this, add_zero]
      have el : lies = errsOf (fun d : Run K O => d.1 u) (fun d => {logged s u d})
          (fun x => s u * x) := by funext d; simp [lies, errsOf, logged]
      refine Prod.ext (readLine_true (fun d : Run K O => d.1 u) (fun d => {logged s u d})
        (fun x => s u * x) _ 1 _ _ (fun x e h => ?_) nu _ (by simpa [← el] using e)) rfl
      have := sub_ne_zero.2 h
      rw [w0]; field_simp; ring)
    (fun r _ h => (min_le_right _ _).trans (Finset.sum_le_sum fun u _ => by
      by_cases q : op r.1 u
      · have := (h u u q rfl).1.2
        rw [(hF u r).2.2.1] at this
        rw [if_pos q, if_pos this]
      · rw [if_neg q]; split_ifs; exacts [sp0 _ _, le_rfl]))
    (fun r _ _ hv u v o' k => ⟨o'.1, fun w h => by
      have k2 : rk v + 1 = rk u := k
      exact congrArg Prod.fst (hv w ⟨o'.1, fun x hx => o'.2 x (by omega)⟩)⟩)
    (fun r u v _ k => by have : rk v + 1 = rk u := k; omega)
  rw [unif]
  refine le_trans ?_ b
  unfold Pr
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hp r)
  split_ifs with x y y
  · exact le_rfl
  · obtain ⟨a, u, t, n⟩ := x
    exact absurd ((not_not.1 y).2 u ⟨a, t⟩) n
  · exact zero_le_one
  · exact le_rfl
end

/-- The event of layered can occur: a lying run accepted at a bad challenge is not explained, even
from two honest draws. -/
theorem layered_loses {K : Type} [Field K] [Fintype K] (s x0 x y : K) (hx : x ≠ x0) (hy : y ≠ x0)
    (hxy : y ≠ x) :
    let e : XRun K Unit 2 := ((fun _ => x0, true, 0),
      fun _ => ![(fun _ => x, false, 0), (fun _ => y, false, 0)])
    accepted e.1 ∧ ¬ Comp (fun u => (slope 2 (fun _ => s) e u, u)) (kid fun _ => 0)
      (good fun _ => s) () := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  rintro ⟨h, -⟩
  have a := sub_ne_zero.2 hx
  have b := sub_ne_zero.2 hy
  have n : (s * y - (s * x0 + 1)) / (y - x0) ≠ (s * x - (s * x0 + 1)) / (x - x0) := fun q => by
    rw [div_eq_div_iff b a] at q
    exact hxy (by linear_combination q)
  simp [good, slope, logged, readLine, hx, hy, hxy, n] at h

/-- A field of the size that the page uses. -/
theorem field_256 : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
    Fintype.card K = 2 ^ 256 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨GaloisField 2 256, inferInstance, Fintype.ofFinite _, inferInstance, ?_⟩
  rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  exact GaloisField.card 2 256 (by norm_num)

/-- layered for 128 items in any layers, over a field of 2^256 elements, with 2^40 draws a line. -/
theorem layered_small {K O : Type} [Field K] [Fintype K] [CharP K 2] [Fintype O]
    (hK : Fintype.card K = 2 ^ 256) (hO : Fintype.card O = 128) (L : ℕ) (hL : L = 2 ^ 40)
    (rk : O → ℕ) (s : O → K) :
    Pr (fun _ : XRun K O L => 1 / Fintype.card (XRun K O L)) (fun e =>
        accepted e.1 ∧ ∃ u, (∀ v, rk v ≤ rk u) ∧
          ¬ Comp (fun u => (slope L s e u, u)) (kid rk) (good s) u) ≤ 1 / 2 ^ 30 := by
  have p : 0 < L := by rw [hL]; positivity
  have : Nonempty O := Fintype.card_pos_iff.1 (by omega)
  refine (layered rk s L L L (2 ^ 255) p p ?_ ?_).trans ?_
  · rw [hO, hL]; norm_num
  · rw [hK]; norm_num
  · rw [hK, hO, hL]; norm_num [err]

/-- An honest run with two honest draws at new spots explains every item, in layers of any depth. -/
theorem layered_wins {K O : Type} [Field K] (rk : O → ℕ) (s : O → K) (x0 x y : K) (hx : x ≠ x0)
    (hy : y ≠ x0) (hxy : y ≠ x) (m : ℕ) :
    let e : XRun K O (m + 2) := ((fun _ => x0, false, 0),
      fun _ i => (fun _ => if i = 0 then x else y, false, 0))
    accepted e.1 ∧ ∀ u, Comp (fun u => (slope (m + 2) s e u, u)) (kid rk) (good s) u := by
  refine ⟨Or.inl rfl, fun u => complies (fun _ => True) _ _ _ rk
    (fun u v _ k => by have : rk v + 1 = rk u := k; omega) (fun u _ => ?_) u (Reach.top trivial)⟩
  have v : ∀ z, z ≠ x0 → (s u * z - s u * x0) / (z - x0) = s u := fun z hz => by
    have := sub_ne_zero.2 hz
    field_simp
  simp [good, slope, logged, readLine, List.ofFn_succ, hx, hy, hxy, v x hx, v y hy]
  generalize_proofs h
  rw [h.choose_spec.1]
  exact v y hy

/-- Every choice made: 128 items over a field of 2^256 elements, with 2^40 draws a line. For all layers
and slopes the bound holds, and some accepted run has every item explained. -/
theorem layered_256 : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (L : ℕ),
    Fintype.card K = 2 ^ 256 ∧ L = 2 ^ 40 ∧ ∀ (rk : Fin 128 → ℕ) (s : Fin 128 → K),
      Pr (fun _ : XRun K (Fin 128) L => 1 / Fintype.card (XRun K (Fin 128) L)) (fun e =>
        accepted e.1 ∧ ∃ u, (∀ v, rk v ≤ rk u) ∧
          ¬ Comp (fun u => (slope L s e u, u)) (kid rk) (good s) u) ≤ 1 / 2 ^ 30 ∧
      ∃ e : XRun K (Fin 128) L, accepted e.1 ∧
        ∀ u, Comp (fun u => (slope L s e u, u)) (kid rk) (good s) u := by
  obtain ⟨K, _, _, _, hK⟩ := field_256
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 2 = 2 ^ 40 := ⟨2 ^ 40 - 2, by norm_num⟩
  obtain ⟨a, b, c, ab, ac, bc⟩ := (Fintype.two_lt_card_iff (α := K)).1 (by rw [hK]; norm_num)
  refine ⟨K, _, _, m + 2, hK, hm, fun rk s => ⟨?_, _, layered_wins rk s a b c ab.symm ac.symm bc.symm m⟩⟩
  convert layered_small hK (Fintype.card_fin 128) _ hm rk s

/-- A fork on an event of probability 2/3: a fair bit as context, a run uniform on three values, and a
tape of L draws from the two values in the event. -/
theorem fork_two_thirds (L : ℕ) : ∃ (R : Type) (_ : Fintype R) (pr : R → ℝ)
    (F : Fork pr Bool (Fin 3) L), (∀ r, 0 ≤ pr r) ∧ ∑ r, pr r = 1 ∧ F.q = 2 / 3 ∧
      (F.nu = fun _ => 1 / 2) ∧ ∀ r, (F.thr r ↔ F.run r ≠ 0) ∧ (F.tape r).length = L := by
  have m : mass (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun d => d ≠ 0) = 2 / 3 := by
    simp [mass, Fin.sum_univ_three]; norm_num
  have pos : ∀ _c : Unit, 0 < mass (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun d => d ≠ 0) :=
    fun _ => by rw [m]; norm_num
  refine ⟨_, _, _, Fork.ofEvent L (fun _ => 1 / 2) (fun _ => 1 / 3) (fun _ d => d ≠ 0)
    (fun _ => by norm_num) (by simp) (fun _ => by norm_num) pos (),
    fun r => mul_nonneg (by norm_num) (tw0 L _ _ (fun _ => by norm_num) pos r.2.2), ?_, m, rfl,
    fun _ => ⟨Iff.rfl, List.length_ofFn⟩⟩
  have t := @tw1 _ _ _ _ (fun _ _ => propDecidable _) L _ _ pos
  unfold tw at t
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, t]
  norm_num

/-- The error of blind at the running parameters with one label: T = 2^105 queries, 64 places and
30 grinding bits, 24,634 lines, N = 4,800 * 2^32 steps, M = 40 N, round errors 2^-101, nu = 2^69,
L' = 2^120 and the largest limit B. At T = 2^106 no limit and no nu give 1/2. -/
theorem running_half :
    let e := fun (T B : ℝ) (nu : ℕ) => err 24634 (4800 * 2 ^ 32) (T * 64 / 2 ^ 30) (8 + 65280)
      (1 / 2 ^ 101) T (2 ^ 255) B (2 ^ 120) nu (40 * (4800 * 2 ^ 32)) (2 ^ 256)
    let y := fun T : ℝ => (40 * (4800 * 2 ^ 32) + 1) * T / 2 ^ 255
    (∃ B > 0, y (2 ^ 105) * B ≤ 1 / 2 ∧ e (2 ^ 105) B (2 ^ 69) ≤ 1 / 2) ∧
    ∀ B > 0, y (2 ^ 106) * B ≤ 1 / 2 → ∀ nu, 1 / 2 < e (2 ^ 106) B nu := by
  refine ⟨⟨2 ^ 255 / (2 * (40 * (4800 * 2 ^ 32) + 1) * 2 ^ 105), by positivity, by norm_num,
    by norm_num [err]⟩, fun B b h nu => ?_⟩
  have a : (2 / 5 : ℝ) ≤ 2 * (24634 * (2 ^ 106 * 64 / 2 ^ 30)) / B := by
    rw [le_div_iff₀ b]; norm_num at h ⊢; linarith
  have c : (0 : ℝ) ≤ (nu : ℝ) ^ 2 := by positivity
  have d : (0 : ℝ) ≤ 24634 * (2 * (4800 * 2 ^ 32) / ((nu : ℝ) + 1)) := by positivity
  simp only [err]
  norm_num at a d ⊢
  linarith
#print axioms layered
#print axioms layered_small
#print axioms layered_256
#print axioms fork_two_thirds
#print axioms running_half
end Blind
