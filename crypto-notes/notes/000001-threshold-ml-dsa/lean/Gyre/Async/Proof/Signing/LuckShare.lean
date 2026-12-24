import Gyre.Async.Proof.Signing.LuckCore
import Gyre.Async.Proof.Signing.LuckDef
open Common
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem three_le_card : 3 ≤ Fintype.card L := by
  have : _root_.Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  have h := Fintype.card_le_of_injective _ (algebraMap (ZMod q) L).injective
  rw [ZMod.card] at h
  exact le_trans (by norm_num [q]) h

omit [Algebra Fq L] in
theorem share_of_card {k : ℕ} (S : V L → Prop) [DecidablePred S]
    (h : (Finset.univ.filter S).card * Fintype.card L ≤ k * Fintype.card L ^ 3584) :
    (uY (V L)).toOuterMeasure {a | S a} ≤ k / (Fintype.card L : ℝ≥0∞) := by
  have h0 : (Fintype.card L : ℝ≥0∞) ≠ 0 := by simp
  have hV : (Fintype.card (V L) : ℝ≥0∞) = ((Fintype.card L ^ 3584 : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {a | S a} = (Finset.univ.filter S).card := Fintype.card_subtype _
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, hV, hc,
    ENNReal.div_le_iff (by simp) (ENNReal.natCast_ne_top _), ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

omit [Algebra Fq L] in
theorem card_first {m N : ℕ} (hm : m ≤ N) (B : (Fin m → L) → Prop) [DecidablePred B] :
    (Finset.univ.filter fun a : Fin N → L => B fun b => nth a b).card * Fintype.card L ^ m =
      (Finset.univ.filter B).card * Fintype.card L ^ N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : (Finset.univ.filter fun a : Fin (m + d) → L => B fun b => nth a b).card =
      ((Finset.univ.filter B) ×ˢ (Finset.univ : Finset (Fin d → L))).card := by
    refine (Finset.card_equiv (Fin.appendEquiv m d) fun x => ?_).symm
    have : (fun b : Fin m => nth (Fin.appendEquiv m d x) b) = x.1 := funext fun b => by
      rw [nth, dif_pos (by omega)]
      exact Fin.append_left x.1 x.2 b
    simp [this]
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_add]
  ring

omit [Algebra Fq L] in
theorem share_theta {m k : ℕ} (hm : m ≤ 3584) (B : (Fin m → L) → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card L ≤ k * Fintype.card L ^ m) :
    (uY (V L)).toOuterMeasure {a | B (thetaOf m a)} ≤ k / (Fintype.card L : ℝ≥0∞) := by
  refine share_of_card _ (Nat.le_of_mul_le_mul_right (c := Fintype.card L ^ m) ?_ (by positivity))
  have e := card_first hm B
  generalize Fintype.card L ^ 3584 = T at e ⊢
  calc _ = (Finset.univ.filter B).card * Fintype.card L * T := by rw [mul_right_comm, mul_right_comm _ _ T, ← e]; rfl
    _ ≤ k * Fintype.card L ^ m * T := Nat.mul_le_mul_right _ h
    _ = _ := by ring

omit [Algebra Fq L] in
theorem share_window {o m k : ℕ} (hm : o + m ≤ 3584) (B : (Fin m → L) → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card L ≤ k * Fintype.card L ^ m) :
    (uY (V L)).toOuterMeasure {a | B fun b => nth a (o + b)} ≤ k / (Fintype.card L : ℝ≥0∞) := by
  refine share_theta (m := o + m) hm (fun Θ => B fun b => Θ (Fin.natAdd o b)) ?_
  have e : (Finset.univ.filter fun Θ : Fin (o + m) → L => B fun b => Θ (Fin.natAdd o b)).card =
      ((Finset.univ : Finset (Fin o → L)) ×ˢ Finset.univ.filter B).card :=
    (Finset.card_equiv (Fin.appendEquiv o m) fun x => by simp).symm
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_add, mul_assoc, mul_left_comm k]
  exact Nat.mul_le_mul_left _ h

omit [Algebra Fq L] in
theorem share_first {k : ℕ} (B : L → Prop) [DecidablePred B] (h : (Finset.univ.filter B).card ≤ k) :
    (uY (V L)).toOuterMeasure {a | B (a 0)} ≤ k / (Fintype.card L : ℝ≥0∞) := by
  refine share_theta (m := 1) (by norm_num) (fun θ => B (θ 0)) ?_
  rw [pow_one]
  refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) h)
  exact Finset.card_equiv (Equiv.funUnique (Fin 1) L) fun x => by simp

omit [Algebra Fq L] in
theorem card_find {N : ℕ} {z : L} (hz : z ≠ 1) :
    (Finset.univ.filter fun a : Fin N → L => (List.ofFn a).find? (· ≠ 1) = some z).card * (Fintype.card L - 1) ≤
      Fintype.card L ^ N := by
  have key : ∀ (a : Fin N → L) (y : L), y ≠ 1 → (List.ofFn a).find? (· ≠ 1) = some z →
      (List.ofFn (Equiv.swap z y ∘ a)).find? (· ≠ 1) = some y := fun a y hy ha => by
    have e : ((fun x : L => decide (x ≠ 1)) ∘ Equiv.swap z y) = fun x => decide (x ≠ 1) := funext fun x => by
      have h1 : Equiv.swap z y 1 = 1 := Equiv.swap_apply_of_ne_of_ne hz.symm hy.symm
      simp only [comp_apply, ne_eq, decide_eq_decide, not_iff_not]
      exact ⟨fun h => (Equiv.swap z y).injective (h.trans h1.symm), fun h => h ▸ h1⟩
    rw [← List.map_ofFn, List.find?_map, e, ha, Option.map_some, Equiv.swap_apply_left]
  have hc : (Finset.univ.erase (1 : L)).card = Fintype.card L - 1 := by simp
  rw [← hc, ← Finset.card_product, ← Fintype.card_fin N, ← Fintype.card_fun, Fintype.card_fin, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x => Equiv.swap z x.2 ∘ x.1) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨a, y⟩ h ⟨a', y'⟩ h' e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at h h'
  have e1 := key a y h.2.1 h.1.2
  rw [show Equiv.swap z y ∘ a = Equiv.swap z y' ∘ a' from e, key a' y' h'.2.1 h'.1.2] at e1
  obtain rfl : y' = y := Option.some.inj e1
  exact Prod.ext ((Equiv.swap z y').injective.comp_left e) rfl

omit [Algebra Fq L] in
theorem card_zeta {N k : ℕ} (hN : 1 ≤ N) (B : L → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card L ≤ k * (Fintype.card L - 1)) :
    (Finset.univ.filter fun a : Fin N → L => B (((List.ofFn a).find? (· ≠ 1)).getD 0)).card * Fintype.card L ≤
      (k + 1) * Fintype.card L ^ N := by
  set F : L → Finset (Fin N → L) := fun z => Finset.univ.filter fun a => (List.ofFn a).find? (· ≠ 1) = some z
  set T := (Finset.univ.filter B).erase 1
  have hq : 1 < Fintype.card L := Fintype.one_lt_card
  have hsub : (Finset.univ.filter fun a : Fin N → L => B (((List.ofFn a).find? (· ≠ 1)).getD 0)) ⊆
      insert (fun _ => 1) (T.biUnion F) := fun a ha => by
    have ha := (Finset.mem_filter.1 ha).2
    cases e : (List.ofFn a).find? (· ≠ 1) with
    | none =>
      refine Finset.mem_insert.2 (Or.inl (funext fun i => ?_))
      simpa using List.find?_eq_none.1 e (a i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    | some z =>
      rw [e] at ha
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨z, Finset.mem_erase.2 ⟨by simpa using List.find?_some e,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩⟩)
  have h1 : (T.biUnion F).card * (Fintype.card L - 1) ≤ (Finset.univ.filter B).card * Fintype.card L ^ N := by
    refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z hz => card_find (Finset.mem_erase.1 hz).1).trans ?_
    exact Nat.mul_le_mul_right _ Finset.card_erase_le
  have h2 : (T.biUnion F).card * Fintype.card L ≤ k * Fintype.card L ^ N := by
    refine Nat.le_of_mul_le_mul_right (c := Fintype.card L - 1) ?_ (by omega)
    calc _ = (T.biUnion F).card * (Fintype.card L - 1) * Fintype.card L := by ring
      _ ≤ (Finset.univ.filter B).card * Fintype.card L ^ N * Fintype.card L := Nat.mul_le_mul_right _ h1
      _ = (Finset.univ.filter B).card * Fintype.card L * Fintype.card L ^ N := by ring
      _ ≤ k * (Fintype.card L - 1) * Fintype.card L ^ N := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have h3 : Fintype.card L ≤ Fintype.card L ^ N := Nat.le_self_pow (by omega) _
  calc _ ≤ ((T.biUnion F).card + 1) * Fintype.card L :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
    _ ≤ _ := by rw [add_mul, add_mul, one_mul, one_mul]; exact Nat.add_le_add h2 h3

omit [Algebra Fq L] in
theorem share_zeta {k : ℕ} (B : L → Prop) [DecidablePred B]
    (h : (Finset.univ.filter B).card * Fintype.card L ≤ k * (Fintype.card L - 1)) :
    (uY (V L)).toOuterMeasure {a | B (zetaOf a)} ≤ (k + 1 : ℕ) / (Fintype.card L : ℝ≥0∞) :=
  share_of_card (fun a => B (zetaOf a)) (card_zeta (N := 3584) (by norm_num) B h)
end Gyre.Async.Base.Luck
