import Gyre.Async.Proof.Model.HidingMul
import Gyre.Async.Statement.Model.Knowledge

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

open MvPolynomial

section Count

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def mlin (n : ℕ) (a : ℕ → F) (χ : Fin n → F) : F :=
  ∑ c ∈ Finset.range (2 ^ n), a c * ∏ b : Fin n, if c.testBit b then χ b else 1

noncomputable def mlinPoly (n : ℕ) (a : ℕ → F) : MvPolynomial (Fin n) F :=
  ∑ c ∈ Finset.range (2 ^ n), C (a c) * ∏ b : Fin n, if c.testBit b then X b else 1

noncomputable def bitsOf (n c : ℕ) : Fin n →₀ ℕ := ∑ b : Fin n, if c.testBit b then Finsupp.single b 1 else 0

theorem eval_mlinPoly (n : ℕ) (a : ℕ → F) (χ : Fin n → F) : eval χ (mlinPoly n a) = mlin n a χ := by
  simp only [mlinPoly, mlin, map_sum, map_mul, eval_C, map_prod]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
  split_ifs <;> simp

theorem prod_monomial (n c : ℕ) :
    (∏ b : Fin n, if c.testBit b then (X b : MvPolynomial (Fin n) F) else 1) = monomial (bitsOf n c) 1 := by
  rw [bitsOf, monomial_sum_one]
  refine Finset.prod_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · simp

theorem bitsOf_apply (n c : ℕ) (b : Fin n) : bitsOf n c b = if c.testBit b then 1 else 0 := by
  simp only [bitsOf, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single b]
  · split_ifs <;> simp
  · intro b' _ hb'
    split_ifs <;> simp [hb']
  · simp

theorem bitsOf_inj {n c c' : ℕ} (hc : c < 2 ^ n) (hc' : c' < 2 ^ n) (h : bitsOf n c = bitsOf n c') : c = c' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · have := congrArg (fun s => s ⟨i, hi⟩) h
    simp only [bitsOf_apply] at this
    by_cases h1 : c.testBit i <;> by_cases h2 : c'.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem coeff_mlinPoly (n : ℕ) (a : ℕ → F) {c0 : ℕ} (hc0 : c0 < 2 ^ n) :
    (mlinPoly n a).coeff (bitsOf n c0) = a c0 := by
  simp only [mlinPoly, prod_monomial, C_mul_monomial, mul_one, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single c0]
  · simp
  · intro c hc hne
    rw [if_neg fun e => hne (bitsOf_inj (Finset.mem_range.1 hc) hc0 e)]
  · intro h
    exact absurd (Finset.mem_range.2 hc0) h

theorem totalDegree_mlinPoly (n : ℕ) (a : ℕ → F) : (mlinPoly n a).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
  rw [prod_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  calc ∑ b : Fin n, bitsOf n c b ≤ ∑ _b : Fin n, 1 := Finset.sum_le_sum fun b _ => by
        rw [bitsOf_apply]; split_ifs <;> simp
    _ = n := by simp

theorem mlin_zeros (n : ℕ) (a : ℕ → F) (h : ∃ c < 2 ^ n, a c ≠ 0) :
    (Finset.univ.filter fun χ : Fin n → F => mlin n a χ = 0).card * Fintype.card F ≤ n * Fintype.card F ^ n := by
  obtain ⟨c0, hc0, ha⟩ := h
  have hp : mlinPoly n a ≠ 0 := fun h0 => ha (by rw [← coeff_mlinPoly n a hc0, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  have hsz := schwartz_zippel_totalDegree hp Finset.univ
  simp only [Fintype.piFinset_univ, eval_mlinPoly, Finset.card_univ] at hsz
  have hF : (0 : NNRat) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hdeg : ((mlinPoly n a).totalDegree : NNRat) ≤ n := by exact_mod_cast totalDegree_mlinPoly n a
  have h1 := hsz.trans (div_le_div_of_nonneg_right hdeg hF.le)
  rw [div_le_div_iff₀ (pow_pos hF n) hF] at h1
  exact_mod_cast h1

def textWeight (m : ℕ) (χ : Fin (m + 1) → F) (col : ℕ) : F :=
  χ (Fin.last m) * ∏ b : Fin m, if col.testBit b then χ b.castSucc else 1

theorem textWeight_eq {m col : ℕ} (hcol : col < 2 ^ m) (χ : Fin (m + 1) → F) :
    textWeight m χ col = ∏ b : Fin (m + 1), if (2 ^ m + col).testBit b then χ b else 1 := by
  rw [Fin.prod_univ_castSucc, textWeight, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fin.val_castSucc, Nat.testBit_two_pow_add_gt b.2]
  · rw [Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hcol]
    rfl

theorem check_mlin {m nc : ℕ} (hnc : nc ≤ 2 ^ m) (δ : ℕ → F) (δ' : F) (χ : Fin (m + 1) → F) :
    ∑ col ∈ Finset.range nc, textWeight m χ col * δ col + δ' =
      mlin (m + 1) (fun c => if c = 0 then δ' else if 2 ^ m ≤ c ∧ c - 2 ^ m < nc then δ (c - 2 ^ m) else 0) χ := by
  rw [mlin, pow_succ, mul_two, Finset.sum_range_add]
  have h1 : ∑ c ∈ Finset.range (2 ^ m), (if c = 0 then δ' else if 2 ^ m ≤ c ∧ c - 2 ^ m < nc then δ (c - 2 ^ m) else 0) *
      ∏ b : Fin (m + 1), (if c.testBit b then χ b else 1) = δ' := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro c hc h0
      rw [if_neg h0, if_neg (by have := Finset.mem_range.1 hc; omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.two_pow_pos m)) h
  have h2 : ∑ x ∈ Finset.range (2 ^ m), (if 2 ^ m + x = 0 then δ' else
      if 2 ^ m ≤ 2 ^ m + x ∧ 2 ^ m + x - 2 ^ m < nc then δ (2 ^ m + x - 2 ^ m) else 0) *
      ∏ b : Fin (m + 1), (if (2 ^ m + x).testBit b then χ b else 1) =
      ∑ col ∈ Finset.range nc, textWeight m χ col * δ col := by
    rw [← Finset.sum_range_add_sum_Ico _ hnc]
    rw [Finset.sum_eq_zero (s := Finset.Ico nc (2 ^ m)) fun x hx => by
      have := Finset.mem_Ico.1 hx
      rw [if_neg (by have := Nat.two_pow_pos m; omega), if_neg (by omega), zero_mul], add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.mem_range.1 hx
    rw [if_neg (by have := Nat.two_pow_pos m; omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      textWeight_eq (by omega), mul_comm]
  rw [h1, h2, add_comm]

def digestWeight (n : ℕ) (θ : Fin n → F) (v : ℕ) : F := ∏ b : Fin n, if v.testBit b then θ b else 1

theorem digest_mlin {n len : ℕ} (hlen : len ≤ 2 ^ n) (δ : ℕ → F) (θ : Fin n → F) :
    ∑ v ∈ Finset.range len, digestWeight n θ v * δ v = mlin n (fun v => if v < len then δ v else 0) θ := by
  rw [mlin, ← Finset.sum_range_add_sum_Ico _ hlen]
  rw [Finset.sum_eq_zero (s := Finset.Ico len (2 ^ n)) fun v hv => by
    rw [if_neg (by have := Finset.mem_Ico.1 hv; omega), zero_mul], add_zero]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [if_pos (Finset.mem_range.1 hv), mul_comm, digestWeight]

end Count

section Luck

variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A]
  [Algebra L A] [DecidableEq A]
  [DecidableEq P]

theorem check_share {m nc : ℕ} (hnc : nc ≤ 2 ^ m) (δ : ℕ → A) (δ' : A) (h : δ' ≠ 0 ∨ ∃ col < nc, δ col ≠ 0) :
    (Finset.univ.filter fun χ : Fin (m + 1) → L =>
        ∑ col ∈ Finset.range nc, algebraMap L A (textWeight m χ col) * δ col + δ' = 0).card * Fintype.card L ≤
      (m + 1) * Fintype.card L ^ (m + 1) := by
  classical
  obtain ⟨v, hv, hvh⟩ : ∃ v : A, v ≠ 0 ∧ (v = δ' ∨ ∃ col < nc, v = δ col) := by
    rcases h with h | ⟨col, hcol, h⟩
    · exact ⟨δ', h, Or.inl rfl⟩
    · exact ⟨δ col, h, Or.inr ⟨col, hcol, rfl⟩⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual L A, ℓ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv ((Module.forall_dual_apply_eq_zero_iff L v).1 hall)
  let a : ℕ → L := fun c' => if c' = 0 then ℓ δ' else if 2 ^ m ≤ c' ∧ c' - 2 ^ m < nc then ℓ (δ (c' - 2 ^ m)) else 0
  have hsub : (Finset.univ.filter fun χ : Fin (m + 1) → L =>
        ∑ col ∈ Finset.range nc, algebraMap L A (textWeight m χ col) * δ col + δ' = 0) ⊆
      Finset.univ.filter fun χ => mlin (m + 1) a χ = 0 := by
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
    have e := congrArg ℓ hχ
    simp only [map_add, map_sum, map_zero, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
    exact (check_mlin hnc (fun col => ℓ (δ col)) (ℓ δ') χ).symm.trans e
  have hne : ∃ c' < 2 ^ (m + 1), a c' ≠ 0 := by
    rcases hvh with rfl | ⟨col, hcol, rfl⟩
    · exact ⟨0, Nat.two_pow_pos _, by simpa [a] using hℓ⟩
    · refine ⟨2 ^ m + col, by rw [pow_succ]; omega, ?_⟩
      have h0 : 2 ^ m + col ≠ 0 := by have := Nat.two_pow_pos m; omega
      simpa [a, h0, hcol] using hℓ
  calc _ ≤ (Finset.univ.filter fun χ => mlin (m + 1) a χ = 0).card * Fintype.card L :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (m + 1) * Fintype.card L ^ (m + 1) := mlin_zeros (m + 1) a hne

theorem weighted_share {n len : ℕ} (hlen : len ≤ 2 ^ n) (δ : ℕ → A) (h : ∃ v < len, δ v ≠ 0) :
    (Finset.univ.filter fun θ : Fin n → L =>
        ∑ v ∈ Finset.range len, algebraMap L A (digestWeight n θ v) * δ v = 0).card * Fintype.card L ≤
      n * Fintype.card L ^ n := by
  classical
  obtain ⟨v0, hv0, hne⟩ := h
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual L A, ℓ (δ v0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ((Module.forall_dual_apply_eq_zero_iff L _).1 hall)
  have hsub : (Finset.univ.filter fun θ : Fin n → L =>
        ∑ v ∈ Finset.range len, algebraMap L A (digestWeight n θ v) * δ v = 0) ⊆
      Finset.univ.filter fun θ => mlin n (fun v => if v < len then ℓ (δ v) else 0) θ = 0 := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
    have e := congrArg ℓ hθ
    simp only [map_sum, map_zero, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
    rw [← digest_mlin hlen]
    exact e
  calc _ ≤ (Finset.univ.filter fun θ => mlin n (fun v => if v < len then ℓ (δ v) else 0) θ = 0).card *
        Fintype.card L := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ n * Fintype.card L ^ n := mlin_zeros n _ ⟨v0, by omega, by rw [if_pos hv0]; exact hℓ⟩

abbrev Later (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] :=
  (Sid P A → List Shape → Pub P A → Step → ℕ → List (List A × ℕ) → List A → (Wire → A) → List A) ×
    (Sid P A → List Shape → Pub P A → Step → ℕ → Proof P A → ℕ → Form K A Wire)

def withDigest (c : Ctx K A P) (n : ℕ) (θ : Fin n → L) : Ctx K A P :=
  { c with digestW := fun _ v => algebraMap L A (digestWeight n θ v) }

theorem trueOpen_of_same {c c' : Ctx K A P} (hn : c'.needsOn = c.needsOn) (hv : c'.stepVals = c.stepVals)
    (ht : c'.truePt = c.truePt) {F : Faults} {s : Sid P A} {D : Stmts P A} {ms : List ℕ} {acks : Option (Acks A)}
    {st : Step} {xs : List A} (h : c'.TrueOpen F s D ms acks st xs) : c.TrueOpen F s D ms acks st xs := by
  induction h with
  | mk h1 h2 _ h4 ih =>
    rw [hn] at h1
    rw [hv, ht] at h4
    exact .mk h1 h2 ih h4

theorem mulTrue_of_same {c c' : Ctx K A P} (hn : c'.needsOn = c.needsOn) (hv : c'.stepVals = c.stepVals)
    (ht : c'.truePt = c.truePt) (hm : c'.mode = c.mode) (hs : c'.shape = c.shape) {s : Sid P A} {D : Stmts P A}
    {st : Step} {vals : List (Step × List A)} (h : c'.MulTrue s D st vals) : c.MulTrue s D st vals := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← hn]; exact h1, fun y hy => trueOpen_of_same hn hv ht (h2 y hy), by rw [← hm, ← hs]; exact h3⟩

theorem pre_of_mul (c : Ctx K A P) {s : Sid P A} {η : Shape} {st : Step} (h : c.mode s η st = .mul) :
    ∃ k, st = .pre k := by
  cases st <;> simp [Ctx.mode] at h ⊢

theorem pre_of_reads (c : Ctx K A P) (hG : c.Good) {s : Sid P A} {η : Shape} {k : ℕ} {r : Step}
    (hr : r ∈ c.circ.reads s η (.pre k)) : ∃ k', r = .pre k' := by
  obtain ⟨hin, -, hn⟩ := hG.reads_lower s η (.pre k) r hr
  have hn' : r.needs = none := by rcases hn with h | h <;> simpa [Step.needs] using h
  simp only [Ctx.steps, List.mem_append, List.mem_map] at hin
  rcases hin with ⟨k', -, rfl⟩ | hin
  · exact ⟨k', rfl⟩
  · exfalso
    revert hin
    split
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨r', -, rfl | rfl | rfl⟩ <;> simp [Step.needs] at hn'
    · split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
        rintro (rfl | rfl | rfl) <;> simp [Step.needs] at hn'
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro rfl
      simp [Step.needs] at hn'

def PreReadsPre (c : Ctx K A P) : Prop :=
  ∀ s η k r, r ∈ c.circ.reads s η (.pre k) → ∃ k', r = .pre k'

theorem preReadsPre_of_good (c : Ctx K A P) (hG : c.Good) : PreReadsPre c := fun _ _ _ _ hr => pre_of_reads c hG hr

theorem needsOn_pre (c : Ctx K A P) (F : Faults) (s : Sid P A) (D : Stmts P A) (ms : List ℕ)
    (vals : List (Step × List A)) (k : ℕ) {j : ℕ} {sts : List Step}
    (h : c.needsOn F s D ms vals (.pre k) = some (j, sts)) :
    j = 0 ∧ sts = c.circ.reads s (c.shape F s 1 D) (.pre k) := by
  simp only [Ctx.needsOn, Ctx.needs, Ctx.needList, Ctx.servedBy, Step.attemptNo] at h
  cases hc : ((c.circ.reads s (c.shape F s 1 D) (Step.pre k)).all fun u => (vals.lookup u).isSome) <;>
    simp [hc] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem trueOpen_unique (c : Ctx K A P) (hR : PreReadsPre c) {F : Faults} {s : Sid P A} {D : Stmts P A} {ms : List ℕ}
    {acks : Option (Acks A)} {st : Step} {xs xs' : List A} (h : c.TrueOpen F s D ms acks st xs)
    (h' : c.TrueOpen F s D ms acks st xs') (hst : ∃ k, st = .pre k) : xs = xs' := by
  induction h generalizing xs' with
  | @mk st vals j xs h1 _ h3 h4 ih =>
    obtain ⟨k, rfl⟩ := hst
    cases h' with
    | @mk _ vals' j' _ h1' _ h3' h4' =>
      obtain ⟨rfl, hv1⟩ := needsOn_pre c F s D ms vals k h1
      obtain ⟨rfl, hv1'⟩ := needsOn_pre c F s D ms vals' k h1'
      have hm : vals.map (·.1) = vals'.map (·.1) := hv1.trans hv1'.symm
      have hv : vals = vals' := by
        have hl : vals.length = vals'.length := by simpa using congrArg List.length hm
        refine List.ext_getElem hl fun i hi hi' => ?_
        have hk : vals[i].1 = vals'[i].1 := by
          have := congrArg (fun l => l[i]?) hm
          simpa [hi, hi'] using this
        have h3i := h3' vals'[i] (List.getElem_mem hi')
        rw [← hk] at h3i
        have hpre : ∃ k', vals[i].1 = .pre k' := hR s (c.shape F s 1 D) k _
          (by rw [← hv1]; exact List.mem_map_of_mem (List.getElem_mem hi))
        exact Prod.ext hk (ih vals[i] (List.getElem_mem hi) h3i hpre)
      subst hv
      rw [h4, h4']

theorem mulTrue_vals (c : Ctx K A P) (hR : PreReadsPre c) {s : Sid P A} {D : Stmts P A} {st : Step}
    {vals vals' : List (Step × List A)} (h : c.MulTrue s D st vals) (h' : c.MulTrue s D st vals') : vals = vals' := by
  obtain ⟨k, rfl⟩ := pre_of_mul c h.2.2
  obtain ⟨-, hv1⟩ := needsOn_pre c _ s D [] vals k h.1
  obtain ⟨-, hv1'⟩ := needsOn_pre c _ s D [] vals' k h'.1
  have hm : vals.map (·.1) = vals'.map (·.1) := hv1.trans hv1'.symm
  have hl : vals.length = vals'.length := by simpa using congrArg List.length hm
  refine List.ext_getElem hl fun i hi hi' => ?_
  have hk : vals[i].1 = vals'[i].1 := by
    have := congrArg (fun l => l[i]?) hm
    simpa [hi, hi'] using this
  have e1 := h.2.1 vals[i] (List.getElem_mem hi)
  have e2 := h'.2.1 vals'[i] (List.getElem_mem hi')
  rw [← hk] at e2
  exact Prod.ext hk (trueOpen_unique c hR e1 e2 (hR s _ k _
    (by rw [← hv1]; exact List.mem_map_of_mem (List.getElem_mem hi))))

section Same

attribute [local semireducible] Ctx.wire

variable (c : Ctx K A P)

theorem serves_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).serves = c.serves := by
  funext F s η msgOf L V k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Ctx.serves, ih]
    rfl
theorem needsOn_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).needsOn = c.needsOn := by
  funext F s D ms vals st
  simp only [Ctx.needsOn, Ctx.needs, Ctx.servedBy, serves_dig]
  rfl
theorem stepVals_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).stepVals = c.stepVals := rfl
theorem truePt_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).truePt = c.truePt := rfl
theorem mode_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).mode = c.mode := rfl
theorem shape_dig (n : ℕ) (θ : Fin n → L) : (withDigest c n θ).shape = c.shape := rfl

end Same

theorem colsOn_len (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ)
    (pt : ℕ → Header P A → Val → A) : ∀ col ∈ c.colsOn F s pub st j pt, col.length = s.f + 1 := by
  intro col hcol
  simp only [Ctx.colsOn, Ctx.mulCols, List.mem_map] at hcol
  obtain ⟨⟨col0, q⟩, hq, rfl⟩ := hcol
  have h0 : col0 ∈ colsOf s.f (c.stepVals F s pub st pt) := by
    have := List.mem_map_of_mem (f := Prod.fst) hq
    simpa using this
  simp only [colsOf, List.mem_map] at h0
  obtain ⟨k, -, rfl⟩ := h0
  simp

theorem masksOn_len (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j : ℕ)
    (pt : ℕ → Header P A → Val → A) : (c.masksOn F s pub st j pt).length = s.f + 1 := by
  simp [Ctx.masksOn, Ctx.mulMasks]

open scoped Classical in
theorem luckySums_share (c : Ctx K A P) (hR : PreReadsPre c) (n : ℕ) (dg : Digest P A) (hlen : dg.sums.length ≤ 2 ^ n) :
    (Finset.univ.filter fun θ : Fin n → L => (withDigest c n θ).LuckySums dg).card * Fintype.card L ≤
      n * Fintype.card L ^ n := by
  classical
  set S := Finset.univ.filter fun θ : Fin n → L => (withDigest c n θ).LuckySums dg with hS
  rcases S.eq_empty_or_nonempty with he | ⟨θ0, hθ0⟩
  · rw [he, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  have hsame : ∀ θ : Fin n → L, ∀ vals, (withDigest c n θ).MulTrue dg.sid dg.deal dg.st vals →
      c.MulTrue dg.sid dg.deal dg.st vals := fun θ _ h =>
    mulTrue_of_same (needsOn_dig c n θ) (stepVals_dig c n θ) (truePt_dig c n θ) (mode_dig c n θ) (shape_dig c n θ) h
  obtain ⟨vals0, hm0, h0⟩ := (Finset.mem_filter.1 hθ0).2
  dsimp only at h0
  obtain ⟨hl0, -, hne0⟩ := h0
  rw [stepVals_dig, truePt_dig] at hl0 hne0
  set xs0 := c.stepVals Faults.none dg.sid ⟨[dg.deal], [], none, vals0⟩ dg.st (c.truePt dg.sid 0) with hxs0
  have hsub : S ⊆ Finset.univ.filter fun θ : Fin n → L => ∑ v ∈ Finset.range dg.sums.length,
      algebraMap L A (digestWeight n θ v) * (dg.sums.getD v 0 - xs0.getD v 0) = 0 := by
    intro θ hθ
    obtain ⟨vals, hm, h1⟩ := (Finset.mem_filter.1 hθ).2
    dsimp only at h1
    obtain ⟨-, hw, -⟩ := h1
    have hv := mulTrue_vals c hR (hsame θ vals hm) (hsame θ0 vals0 hm0)
    subst hv
    rw [stepVals_dig, truePt_dig] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hw' : weighted (fun v => algebraMap L A (digestWeight n θ v)) dg.sums =
        weighted (fun v => algebraMap L A (digestWeight n θ v)) xs0 := hw
    rw [weighted_eq, weighted_eq, ← hl0] at hw'
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hw'
  have hne : ∃ v < dg.sums.length, dg.sums.getD v 0 - xs0.getD v 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne0
    refine List.ext_getElem hl0 fun i hi hi' => ?_
    have := sub_eq_zero.1 (hall i hi)
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some] at this
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans (weighted_share hlen _ hne)

theorem card_exists_le {α : Type} [Fintype α] (ks : List ℕ) (E : ℕ → α → Prop) [∀ k a, Decidable (E k a)]
    {N B : ℕ} (h : ∀ k, (Finset.univ.filter (E k)).card * N ≤ B) :
    (Finset.univ.filter fun a => ∃ k ∈ ks, E k a).card * N ≤ ks.length * B := by
  classical
  calc _ ≤ (ks.toFinset.biUnion fun k => Finset.univ.filter (E k)).card * N :=
        Nat.mul_le_mul_right _ (Finset.card_le_card fun a ha => by
          obtain ⟨k, hk, he⟩ := (Finset.mem_filter.1 ha).2
          exact Finset.mem_biUnion.2 ⟨k, List.mem_toFinset.2 hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩)
    _ ≤ (∑ k ∈ ks.toFinset, (Finset.univ.filter (E k)).card) * N := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ ks.toFinset, B := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => h k
    _ ≤ ks.length * B := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (List.toFinset_card_le ks)

end Luck

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Polynomial

theorem omega_share {f L : ℕ} (hL : f + 1 ≤ 2 ^ L) (ε : ℕ → F) (hε : ∃ g ≤ f, ε g ≠ 0) :
    (Finset.univ.filter fun ρ : Fin L → F =>
        ∑ g ∈ Finset.range (f + 1), (∏ b : Fin L, if g.testBit b then ρ b else 1) * ε g = 0).card *
      Fintype.card F ≤ L * Fintype.card F ^ L := by
  have e : ∀ ρ : Fin L → F, ∑ g ∈ Finset.range (f + 1), (∏ b : Fin L, if g.testBit b then ρ b else 1) * ε g =
      mlin L (fun g => if g ≤ f then ε g else 0) ρ := by
    intro ρ
    rw [mlin, ← Finset.sum_range_add_sum_Ico _ hL]
    rw [Finset.sum_eq_zero (s := Finset.Ico (f + 1) (2 ^ L)) fun g hg => by
      rw [if_neg (by have := Finset.mem_Ico.1 hg; omega), zero_mul], add_zero]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [if_pos (by have := Finset.mem_range.1 hg; omega), mul_comm]
  simp only [e]
  obtain ⟨g, hg, hne⟩ := hε
  exact mlin_zeros L _ ⟨g, by omega, by rw [if_pos hg]; exact hne⟩

end Rounds

end Gyre.Async.Hiding
