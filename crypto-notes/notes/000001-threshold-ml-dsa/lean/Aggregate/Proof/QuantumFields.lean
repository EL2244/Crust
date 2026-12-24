import Aggregate.Statement.QuantumFields
import Aggregate.Proof.QuantumKeys
/-! # The written fields fit -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function Polynomial Moduli Digest.Family Iop.Compile _root_.Quantum
variable {Z V V' I T : Type} {p p' a b : ℕ}

/-! ## Fields -/
theorem eq_of_digits {d x y : ℕ} (hx : x < p ^ d) (hy : y < p ^ d) (h : ∀ i < d, x / p ^ i % p = y / p ^ i % p) : x = y := by
  induction d generalizing x y with
  | zero => rw [pow_zero] at hx hy; omega
  | succ d ih =>
    have e : x / p = y / p := ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) fun i hi => by
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h (i + 1) (by omega)
    have e₀ := h 0 (by omega)
    rw [pow_zero, Nat.div_one, Nat.div_one] at e₀
    rw [← Nat.div_add_mod x p, e, e₀, Nat.div_add_mod]
variable [Fact p.Prime] [Fact p'.Prime]
theorem fits_fields (M : Modulus p) {num : Z → ℕ} (L : ℕ) (inj : Injective num) (lt : ∀ z, num z < p ^ M.f.natDegree) :
    (M.fields num L).Fits := by
  haveI := Fact.mk M.irreducible
  have pos : 0 < M.f.natDegree := M.irreducible.natDegree_pos
  let e := (AdjoinRoot.powerBasisAux' M.monic).equivFun
  refine ⟨fun i z z' h => inj (eq_of_digits (lt z) (lt z') fun j hj => ?_), ?_⟩
  · have c (z) : (M.fields num L).code i z = e.symm fun j => (num z / p ^ j.1 : ℕ) :=
      congrArg (AdjoinRoot.mk _) (Finset.sum_range _)
    rw [c, c] at h
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun (e.symm.injective h) ⟨j, hj⟩)
  · have inside (n : Fin L) : n / M.f.natDegree < (L + M.f.natDegree - 1) / M.f.natDegree := by
      rw [show L + M.f.natDegree - 1 = L - 1 + M.f.natDegree by have := n.2; omega, Nat.add_div_right _ pos]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := n.2; omega))
    have out (x : ∀ i, (M.fields num L).F i) (n : Fin L) :
        (M.fields num L).out x n = e (x ⟨_, inside n⟩) ⟨n % M.f.natDegree, Nat.mod_lt _ pos⟩ := dif_pos (inside n)
    let g : (∀ i, (M.fields num L).F i) →+ (Fin L → ZMod p) := AddMonoidHom.mk' (M.fields num L).out fun x y =>
      _root_.funext fun n => by rw [Pi.add_apply, out, out, out]; exact congrFun (map_add e _ _) _
    have onto : Surjective (M.fields num L).out := fun w => by
      let x (j : Fin ((L + M.f.natDegree - 1) / M.f.natDegree)) :=
        e.symm fun i => if h : j.1 * M.f.natDegree + i < L then w ⟨_, h⟩ else 0
      refine ⟨x, _root_.funext fun n => (out x n).trans ?_⟩
      simp only [x, e.apply_symm_apply, Nat.div_add_mod', n.2, dif_pos]
    exact (Wise.map_unif g onto).trans (unif_eq _ _ _ _)
theorem card_fields (M : Modulus p) (num : Z → ℕ) (L : ℕ) (i) : Fintype.card ((M.fields num L).F i) = p ^ M.f.natDegree :=
  (Fintype.ofEquiv_card _).trans (by simp)
section
variable [Fintype V] [Nonempty V] [Fintype V'] [Nonempty V'] {F : Fields Z V} {F' : Fields Z V'}
theorem Fields.Fits.map (h : F.Fits) {g : V → V'} (hg : Bijective g) : (F.map g).Fits := ⟨h.1, unif_comp (f := F.out) (g := g) h.2 (unif_bij hg)⟩
theorem Fields.Fits.pair (h : F.Fits) (h' : F'.Fits) : (F.pair F').Fits := by
  refine ⟨fun | .inl i => h.1 i | .inr i => h'.1 i, ?_⟩
  have two : (unif ((∀ i, F.F i) × ∀ i, F'.F i)).map (Prod.map F.out F'.out) = unif (V × V') := by
    rw [unif_prod, unif_prod, ← h.2, ← h'.2]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, Prod.map]
  refine Eq.trans ?_ (two.trans (unif_eq _ _ _ _))
  rw [← unif_map_equiv (Equiv.sumPiEquivProdPi (Two F.F F'.F)), PMF.map_comp]
  exact congrArg₂ PMF.map rfl (unif_eq _ _ _ _)
end
theorem binary_degree (k : ℕ) : (binary k).f.natDegree = 2 * 3 ^ k := trinomial_degree k
theorem written : Written :=
  ⟨fun _ _ M _ num L inj lt => ⟨fits_fields M L inj lt, card_fields M num L⟩, binary_degree,
    fun _ _ _ _ _ _ _ _ h => ⟨fun _ => h.map, fun _ => h.pair⟩⟩

/-! ## Values -/
theorem rows_bijective : Bijective (rows (T := T) (a := a) (b := b)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (.refl T)).trans (Equiv.curry _ _ _)).bijective
/-- Rows, each read through a bijection. -/
theorem rows_through {U : Type} {g : (Fin b → T) → U} (h : Bijective g) : Bijective fun (v : Fin (a * b) → T) i => g (rows v i) :=
  h.comp_left.comp rows_bijective
theorem fits_bits (k : ℕ) {num : Z → ℕ} (m w : ℕ) (inj : Injective num) (lt : ∀ z, num z < 2 ^ (2 * 3 ^ k)) :
    (bits k num m w).Fits :=
  (fits_fields _ _ inj (by rwa [binary_degree])).map (rows_through (finFunctionFinEquiv (m := 2)).bijective)
theorem fits_both (M : Modulus p) (M' : Modulus p') (h : p.Coprime p') [NeZero (p * p')] {num : Z → ℕ} (L : ℕ)
    (inj : Injective num) (lt : ∀ z, num z < p ^ M.f.natDegree) (lt' : ∀ z, num z < p' ^ M'.f.natDegree) :
    (M.both M' h num L).Fits := ((fits_fields M L inj lt).pair (fits_fields M' L inj lt')).map
  ((ZMod.chineseRemainder h).symm.bijective.comp_left.comp (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective)
theorem noise_bijective (q : Params) : Bijective (noise q) :=
  rows_through (rows_through (g := fun v : Fin 2 → ZMod 2 => (decide (v 0 = 1), decide (v 1 = 1))) (by decide))
theorem fits_entry (q : Params) (Place : Type) [Fintype Place] {B : Fields Z _} {R} (hB : B.Fits) (hR : R.Fits) :
    (entryCoins q B Place R).Fits := (hR.pair hB).map ((Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp
  ((rows_through rows_bijective).prodMap (rows_through (rows_through (noise_bijective q)))))
theorem fits_own (q : Params) {B : Fields Z _} {R} (hB : B.Fits) (hR : R.Fits) : (ownCoins q B R).Fits :=
  (hR.pair hB).map ((Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp_left.comp
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp
      (((rows_through (rows_through (noise_bijective q))).prodMap (rows_through rows_bijective)).comp Prod.swap_bijective)))

/-! ## Points -/
theorem number_inj {B : ℕ} (hB : 1 < B) {l l' : List ℕ} (h : ∀ x ∈ l, x < B) (h' : ∀ x ∈ l', x < B) (e : number B l = number B l') :
    l = l' := by
  have d {l : List ℕ} (h : ∀ x ∈ l, x < B) : Nat.digits B (number B l) = l ++ [1] :=
    Nat.digits_ofDigits B hB _ (fun x hx => (List.mem_append.1 hx).elim (h x) fun u => by rwa [List.mem_singleton.1 u])
      fun _ => by simp
  exact List.append_cancel_right ((d h).symm.trans (e ▸ d h'))
theorem number_lt {B n : ℕ} (hB : 1 < B) {l : List ℕ} (h : ∀ x ∈ l, x < B) (len : l.length < n) : number B l < B ^ n :=
  (Nat.ofDigits_lt_base_pow_length hB fun x hx => (List.mem_append.1 hx).elim (h x) fun u => by
    rwa [List.mem_singleton.1 u]).trans_le (Nat.pow_le_pow_right hB.le (by simpa using len))
theorem address_injective : Injective address := Fin.val_injective.comp finFunctionFinEquiv.injective
theorem address_lt (x) : address x < 256 ^ 8 := (finFunctionFinEquiv x).2
theorem vals_lt {n : ℕ} (l : List (Fin n)) : ∀ x ∈ l.map Fin.val, x < n := fun x hx => by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.2
theorem text_injective : Injective (text (a := a)) := fun s s' e =>
  Subtype.ext (List.map_injective_iff.2 Fin.val_injective (number_inj (by norm_num) (vals_lt _) (vals_lt _) e))
theorem text_lt (s) : text (a := a) s < 256 ^ (a + 1) := number_lt (by norm_num) (vals_lt _) (by simpa using Nat.lt_succ_of_le s.2)
variable {N h : ℕ} {Val Y Wit : Type}
theorem cellWords_injective : Injective (cellWords (N := N) (h := h) (Val := Val) (Y := Y) (Wit := Wit)) := by
  have m {l l' : List (Fin (2 ^ 64))} : l.map Fin.val = l'.map Fin.val ↔ l = l' := List.map_inj_right fun _ _ => Fin.ext
  intro c c' e
  cases c <;> cases c' <;> simp only [cellWords, List.cons.injEq, Fin.val_inj, m, true_and, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, false_and, Nat.reduceEqDiff] at e
  · rw [e.1, e.2.1, Subtype.ext e.2.2]
  · rename_i s _ _ s' _ _
    obtain ⟨e₁, e₂⟩ := List.append_inj e.2.2.2 (by simp)
    rw [List.ofFn_injective e₁, List.ofFn_injective e₂, show s = s' by cases s; cases s'; simp_all]
  · rw [Subtype.ext e]
  · obtain ⟨e₁, e₂⟩ := List.append_inj e.2.2 (by simp)
    rw [e.1, e.2.1, List.ofFn_injective e₁, Subtype.ext e₂]
theorem cellWords_lt (c : Cell (onWords N h Val Y Wit)) : (∀ x ∈ cellWords c, x < 2 ^ 64) ∧ (cellWords c).length ≤ 11 + N + 2 * h := by
  have s {n : ℕ} (x : Fin n) (le : n ≤ 2 ^ 64) : x.1 < 2 ^ 64 := x.2.trans_le le
  cases c with
  | leaf t x row =>
    have := row.2
    exact ⟨by simpa only [cellWords, List.forall_mem_cons] using
      ⟨by norm_num, s t (by norm_num), s x (by norm_num), vals_lt _⟩, by simp [cellWords]; omega⟩
  | node u l r =>
    exact ⟨by simpa only [cellWords, List.forall_mem_cons] using
      ⟨by norm_num, s u.tree (by norm_num), s u.height (by norm_num), s u.index (by norm_num), vals_lt _⟩, by simp [cellWords]; omega⟩
  | keys l =>
    have := l.2
    exact ⟨by simpa only [cellWords, List.forall_mem_cons] using ⟨by norm_num, vals_lt _⟩, by simp [cellWords]; omega⟩
  | round c i cv m =>
    have := m.2
    exact ⟨by simpa only [cellWords, List.forall_mem_cons] using
      ⟨by norm_num, s c (by norm_num), s i (by norm_num), vals_lt _⟩, by simp [cellWords]; omega⟩
variable {id : I → Fin a → Fin (2 ^ 64)}
theorem input_small (c : Option I × Cell (onWords N h Val Y Wit)) :
    ∀ x ∈ c.1.elim [0] (fun k => 1 :: (List.ofFn (id k)).map Fin.val) ++ cellWords c.2, x < 2 ^ 64 := fun x hx => by
  refine (List.mem_append.1 hx).elim (fun u => ?_) ((cellWords_lt _).1 x)
  cases e : c.1 with
  | none => rw [e] at u; rw [List.mem_singleton.1 u]; norm_num
  | some k => rw [e] at u; exact (List.mem_cons.1 u).elim (fun v => by rw [v]; norm_num) (vals_lt _ x)
theorem input_injective (inj : Injective id) : Injective (input (N := N) (h := h) (Val := Val) (Y := Y) (Wit := Wit) id) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ e
  have e := number_inj (by norm_num) (input_small _) (input_small _) e
  cases k <;> cases k' <;> simp only [Option.elim, List.cons_append, List.nil_append, List.cons.injEq, true_and, zero_ne_one,
    one_ne_zero, false_and] at e
  · rw [cellWords_injective e]
  · obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
    rw [cellWords_injective e₂, inj (List.ofFn_injective (List.map_injective_iff.2 Fin.val_injective e₁))]
theorem input_lt (c : Option I × Cell (onWords N h Val Y Wit)) : input id c < (2 ^ 64) ^ (13 + a + N + 2 * h) :=
  number_lt (by norm_num) (input_small c) (by
    have := (cellWords_lt c.2).2
    cases c.1 <;> simp <;> omega)
theorem pow_le {w n k : ℕ} (le : w * n ≤ k) : (2 ^ w) ^ n ≤ 2 ^ k := by
  rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos le
theorem fits_text (k m w : ℕ) (le : 8 * (a + 1) ≤ 2 * 3 ^ k) : (bits k (text (a := a)) m w).Fits :=
  fits_bits k m w text_injective fun s => (text_lt s).trans_le (pow_le (w := 8) le)
theorem fits_input (k m w : ℕ) (inj : Injective id) (le : 64 * (13 + a + N + 2 * h) ≤ 2 * 3 ^ k) :
    (bits k (input (N := N) (h := h) (Val := Val) (Y := Y) (Wit := Wit) id) m w).Fits :=
  fits_bits k m w (input_injective inj) fun c => (input_lt c).trans_le (pow_le le)
theorem fitted : Fitted := by
  have b (x) : address x < 2 ^ (2 * 3 ^ 4) := (address_lt x).trans_le (by norm_num)
  refine ⟨fun m w => fits_bits 4 m w address_injective b, fun L => ⟨fits_fields _ L address_injective (by rwa [binary_degree]),
    fits_both cubic cubic' _ L address_injective (fun x => ?_) fun x => ?_, fits_fields _ L address_injective fun x => ?_⟩,
    fun _ _ _ q _ hB => ⟨fun _ => fits_entry q _ hB, fun _ => fits_own q hB⟩,
    fits_text 14 56 8 (by norm_num), fun I Val Y Wit a id h m inj ha hh => fits_input 15 m 64 inj (by omega)⟩
  · rw [cubic, natDegree_X_pow_sub_C]; exact (address_lt x).trans_le (by norm_num)
  · rw [cubic', natDegree_X_pow_sub_C]; exact (address_lt x).trans_le (by norm_num)
  · rw [square, natDegree_X_pow_sub_C]; exact (address_lt x).trans_le (by norm_num)
end Aggregate.Quantum.Tables
