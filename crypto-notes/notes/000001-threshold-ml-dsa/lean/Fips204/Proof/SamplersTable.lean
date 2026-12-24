import Fips204.Proof.SamplersPoly
import Fips204.Proof.Ntt
/-! # ExpandA, ExpandS and ExpandMask on a table of independent answers -/
noncomputable section
namespace Fips204.Count
open Finset Function Common Classical
open scoped ENNReal
variable {β γ α ι J : Type} [Fintype β] [Nonempty β] [Fintype ι] [Fintype J]

/-- The probability of P on a uniform value. -/
def pr (P : β → Prop) : ℝ≥0∞ := (#{o | P o} : ℕ) / (Fintype.card β : ℝ≥0∞)
theorem map_pr (f : β → α) (a : α) : (f <$> unif β) a = pr (f · = a) := by rw [unif_map_apply, pr, card_filter]
theorem pr_true : pr (fun _ : β => True) = 1 := by
  rw [pr, filter_true, card_univ]; exact ENNReal.div_self (by simp) (by simp)
/-- Values at distinct points of a uniform table are independent. -/
theorem pr_points [DecidableEq J] (x : ι → J) (hx : Injective x) (P : ι → β → Prop) :
    pr (fun T : J → β => ∀ i, P i (T (x i))) = ∏ i, pr (P i) := by
  have s : ({T | ∀ i, P i (T (x i))} : Finset (J → β)) = Fintype.piFinset fun d => {o | ∀ i, x i = d → P i o} := by
    ext T
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h d i e => e ▸ h i, fun h i => h _ i rfl⟩
  rw [Fintype.prod_of_injective x hx _ (fun d => pr fun o => ∀ i, x i = d → P i o) (fun d hd => ?_) fun i => ?_]
  · simp only [pr, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
    congr 1
    rw [← Nat.cast_prod, ← Fintype.card_piFinset]
    congr 2
  · rw [← pr_true (β := β)]; congr; funext o; exact propext ⟨fun _ => trivial, fun _ i e => absurd ⟨i, e⟩ hd⟩
  · congr; funext o; exact propext ⟨fun h j e => hx e ▸ h, fun h => h i rfl⟩
omit [Nonempty β] in
theorem pr_le {P : β → Prop} {P' : ι → β → Prop} (h : ∀ o, P o → ∃ i, P' i o) : pr P ≤ ∑ i, pr (P' i) := by
  simp only [pr, div_eq_mul_inv, ← sum_mul]
  gcongr
  rw [← Nat.cast_sum, Nat.cast_le]
  refine (card_le_card fun o ho => ?_).trans (card_biUnion_le (s := univ) (t := fun i => {o | P' i o}))
  simpa using h o (by simpa using ho)
/-- Fair samplers that read distinct inputs make a fair sampler of the family of values. -/
theorem fair_table {D : Finset Bytes} {n : ℕ} (x : ι → Bytes) (hx : Injective x) (hD : ∀ i, x i ∈ D) (s : ι → Xof → Option α)
    (loc : ∀ i (g : Bytes → ℕ → Fin 256), s i ⟨g, g⟩ = s i ⟨fun _ => g (x i), fun _ => g (x i)⟩)
    (T : Finset α) (fair : ∀ i, Fair (onBytes n (s i)) T) (F : Xof → Option γ) (e : γ → ι → α)
    (hF : ∀ X c, F X = some c ↔ ∀ i, s i X = some (e c i)) (h0 : ∀ X, F X = none → ∃ i, s i X = none)
    (U : Finset γ) (hU : ∀ c, c ∈ U ↔ ∀ i, e c i ∈ T) :
    Fair (onTable D n F) U ∧ onTable D n F none ≤ ∑ i, onBytes n (s i) none := by
  have inj : Injective fun i => (⟨x i, hD i⟩ : D) := fun i j h => hx (congrArg Subtype.val h)
  have one (i a) : onBytes n (s i) a = pr fun o : Fin n → Fin 256 => s i ⟨fun _ => stream o, fun _ => stream o⟩ = a := map_pr ..
  have all (c) : onTable D n F (some c) = ∏ i, onBytes n (s i) (some (e c i)) := by
    simp only [one, ← pr_points _ inj]
    rw [onTable, map_pr]
    refine congrArg pr (funext fun T => propext ((hF _ c).trans (forall_congr' fun i => ?_)))
    rw [loc i, dif_pos (hD i)]
  refine ⟨fair_of (∏ i, (1 - onBytes n (s i) none) / #T) (fun c hc => ?_) fun c hc => ?_, ?_⟩
  · rw [all]; exact prod_congr rfl fun i _ => (fair i _).1 ((hU c).1 hc i)
  · obtain ⟨i, hi⟩ := not_forall.1 (mt (hU c).2 hc)
    rw [all]; exact prod_eq_zero (mem_univ i) ((fair i _).2 hi)
  · rw [onTable, map_pr]
    refine (pr_le (P' := fun i T => s i ⟨fun _ => stream (T ⟨x i, hD i⟩), fun _ => stream (T ⟨x i, hD i⟩)⟩ = none)
      fun T h => ?_).trans_eq (sum_congr rfl fun i _ => ?_)
    · obtain ⟨i, h⟩ := h0 _ h
      exact ⟨i, by rwa [loc, dif_pos (hD i)] at h⟩
    · have := pr_points (fun _ : Unit => (⟨x i, hD i⟩ : D)) (fun _ _ _ => rfl)
        fun _ (o : Fin n → Fin 256) => s i ⟨fun _ => stream o, fun _ => stream o⟩ = none
      simpa only [one, forall_const, Fintype.prod_unique] using this

theorem every_none [Inhabited α] {n : ℕ} {f : Fin n → Option α} (h : every f = none) : ∃ i, f i = none := by
  by_contra c
  have := (every_eq_some f (.ofFn fun i => (f i).getD default)).2 fun i => by
    cases e : f i with
    | none => exact absurd ⟨i, e⟩ c
    | some a => simp [e]
  rw [h] at this; cases this
theorem map_get {o : Option (Vector α 256)} {v : Fin 256 → α} : o.map Vector.get = some v ↔ o = some (.ofFn v) := by
  have g : (Vector.ofFn v).get = v := funext fun i => Vector.getElem_ofFn ..
  cases o with
  | none => simp
  | some w => exact ⟨fun h => congrArg some (get_ext ((Option.some.inj h).trans g.symm)), fun h => by rw [h]; exact congrArg some g⟩
theorem every_coeffs [Inhabited α] {n : ℕ} (f : Fin n → Option (Vector α 256)) (c : Fin n → Fin 256 → α) :
    (every f).map coeffs = some c ↔ ∀ i, (f i).map Vector.get = some (c i) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, e, rfl⟩ i; rw [(every_eq_some f v).1 e i]; rfl
  · intro h
    refine ⟨.ofFn fun i => .ofFn (c i), (every_eq_some f _).2 fun i => by rw [map_get.1 (h i)]; simp, funext fun i => ?_⟩
    simp only [coeffs, Fin.getElem_fin, Vector.getElem_ofFn]
    exact funext fun j => Vector.getElem_ofFn ..
theorem two_bytes {rho : Bytes} {a b : ℕ} (h : rho ++ integerToBytes a 2 = rho ++ integerToBytes b 2) : a % 65536 = b % 65536 := by
  simp only [List.append_cancel_left_eq, integerToBytes_two, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at h
  omega

theorem expands : Expands := by
  intro p hp b D n rho
  have small : p.k ≤ 8 ∧ p.l ≤ 7 := by rcases hp with rfl | rfl | rfl <;> decide
  refine ⟨fun hn hD => ?_, fun hn hD => ?_, fun kappa hn hD => ?_⟩
  · have := fair_table (n := n) (fun i : Fin p.k × Fin p.l => rho ++ integerToBytes i.2 1 ++ integerToBytes i.1 1) (fun i j h => ?_)
      (fun i => hD _ i.1.isLt _ i.2.isLt)
      (fun i X => (rejNTTPoly X b (rho ++ integerToBytes i.2 1 ++ integerToBytes i.1 1)).map Vector.get) (fun _ _ => rfl) univ
      (fun i => (nttExact b n _ hn).2) (fun X => (expandA p X b rho).map fun A (i : Fin p.k) => coeffs A[i]) (fun c i => c i.1 i.2)
      (fun X c => ?_) (fun X h => ?_) univ (by simp)
    · refine ⟨this.1, this.2.trans_eq ?_⟩
      exact (sum_congr rfl (g := fun _ => nttOn b n [] none) fun _ _ => rfl).trans (by simp)
    · have := i.1.isLt; have := i.2.isLt; have := j.1.isLt; have := j.2.isLt
      simp only [integerToBytes_one, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
        List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rw [Prod.forall, Option.map_eq_some_iff]
      simp only [← every_coeffs]
      constructor
      · rintro ⟨A, e, rfl⟩ r; exact Option.map_eq_some_iff.2 ⟨_, (every_eq_some _ A).1 e r, rfl⟩
      · intro h
        choose row e1 e2 using fun r => Option.map_eq_some_iff.1 (h r)
        exact ⟨.ofFn row, (every_eq_some _ _).2 fun r => by simpa using e1 r, funext fun r => by simpa using e2 r⟩
    · obtain ⟨r, h⟩ := every_none (Option.map_eq_none_iff.1 h)
      obtain ⟨s, h⟩ := every_none h
      exact ⟨(r, s), by rw [h]; rfl⟩
  · let pos : Fin p.l ⊕ Fin p.k → ℕ := Sum.elim (·.val) (·.val + p.l)
    have lt (i) : pos i < p.l + p.k := by rcases i with i | i <;> have := i.isLt <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] <;> omega
    have := fair_table (n := n) (fun i => rho ++ integerToBytes (pos i) 2) (fun i j h => ?_) (fun i => hD _ (lt i))
      (fun i X => (rejBoundedPoly p X b (rho ++ integerToBytes (pos i) 2)).map Vector.get) (fun _ _ => rfl) (cube (-p.eta) p.eta)
      (fun i => (boundedExact p hp b n _ hn).2) (fun X => (expandS p X b rho).map fun s => (coeffs s.1, coeffs s.2))
      (fun c => Sum.elim c.1 c.2) (fun X c => ?_) (fun X h => ?_)
      ((Fintype.piFinset fun _ => cube (-p.eta) p.eta) ×ˢ Fintype.piFinset fun _ => cube (-p.eta) p.eta)
      (by simp only [mem_product, Fintype.mem_piFinset, Sum.forall, Sum.elim_inl, Sum.elim_inr, implies_true])
    · refine ⟨this.1, this.2.trans_eq ?_⟩
      exact (sum_congr rfl (g := fun _ => boundedOn p b n [] none) fun _ _ => rfl).trans (by simp)
    · have h := two_bytes h
      have := lt i; have := lt j
      have e : pos i = pos j := by omega
      rcases i with i | i <;> rcases j with j | j <;> have := i.isLt <;> have := j.isLt <;>
        simp only [pos, Sum.elim_inl, Sum.elim_inr] at e
      exacts [congrArg _ (Fin.ext e), by omega, by omega, congrArg _ (Fin.ext (by omega))]
    · simp only [Sum.forall, pos, Sum.elim_inl, Sum.elim_inr, ← every_coeffs, expandS]
      cases every fun r : Fin p.l => rejBoundedPoly p X b (rho ++ integerToBytes r 2) <;>
        cases every fun r : Fin p.k => rejBoundedPoly p X b (rho ++ integerToBytes (r + p.l) 2) <;> simp [Prod.ext_iff]
    · rw [Option.map_eq_none_iff, expandS] at h
      cases e1 : every fun r : Fin p.l => rejBoundedPoly p X b (rho ++ integerToBytes r 2) with
      | none => obtain ⟨r, h⟩ := every_none e1; exact ⟨.inl r, by simp only [pos, Sum.elim_inl, h]; rfl⟩
      | some s1 =>
        cases e2 : every fun r : Fin p.k => rejBoundedPoly p X b (rho ++ integerToBytes (r + p.l) 2) with
        | none => obtain ⟨r, h⟩ := every_none e2; exact ⟨.inr r, by simp only [pos, Sum.elim_inr, h]; rfl⟩
        | some s2 => rw [e1, e2] at h; cases h
  · refine (fair_table (n := n) (fun i : Fin p.l => rho ++ integerToBytes (kappa + i) 2) (fun i j h => ?_) (fun i => hD _ i.isLt)
      (fun i X => some (bitUnpack (X.h (rho ++ integerToBytes (kappa + i) 2) (32 * (1 + bitlen (p.gamma1 - 1))))
        (p.gamma1 - 1) p.gamma1).get) (fun _ _ => rfl) (cube (1 - p.gamma1) p.gamma1) (fun i => ?_)
      (fun X => some (coeffs (expandMask p X rho kappa))) id (fun X c => ?_) (fun _ => nofun) _
      fun c => Fintype.mem_piFinset).1
    · have := two_bytes h; have := i.isLt; have := j.isLt
      exact Fin.ext (by omega)
    · have := maskExact p hp n (rho ++ integerToBytes (kappa + i) 2) hn
      rwa [maskOn, onBytes, Functor.map_map] at this
    · simp only [Option.some.injEq, funext_iff (g := c), coeffs, expandMask, Fin.getElem_fin, Vector.getElem_ofFn, id]
end Fips204.Count
