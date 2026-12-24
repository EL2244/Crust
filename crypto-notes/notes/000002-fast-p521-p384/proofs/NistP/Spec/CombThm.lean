import NistP.Spec.CombCheck
import NistP.Spec.ExecThm

/-!
# Soundness of the checker for comb tables
-/
namespace NistP.Curve
variable {C : Curve} {A : ℕ × ℕ} {P : C.Point}

/-- STATUS: If `mulAff k (x, y)` returns a pair, it is the pair of reduced coordinates of `k P`. -/
theorem mulAff_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) {k : ℕ} {E : ℕ × ℕ}
    (h : C.mulAff k A = some E) : C.toExec (k • P) = some E := by
  simp only [Params.mulAff, seq_eq, Bool.cond_eq_ite, Bool.or_eq_true, Nat.beq_eq] at h
  split_ifs at h with h0
  rw [not_or] at h0
  have hZ : ((Jac.mul C.p (C.p - 3) k A.1 A.2).Z : C.F) ≠ 0 := fun e =>
    h0.2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e))
  have := Jac.mul_sound (ZMod.natCast_self _) C.p_prime.pos (Nat.pos_of_ne_zero h0.1)
    C.cast_p_sub_three hP hZ
  cases h
  refine toExec_eq_some_iff.2 ⟨Nat.mod_lt _ C.p_prime.pos, Nat.mod_lt _ C.p_prime.pos, ?_⟩
  simp only [ZMod.natCast_mod, Nat.cast_mul, invMod_cast]
  convert this using 1 <;> field_simp

theorem mulInt_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) {k : ℤ} {E : ℕ × ℕ}
    (h : C.mulInt k A = some E) : C.toExec (k • P) = some E := by
  have hn : (C.n : ℤ) ≠ 0 := by exact_mod_cast C.n_prime.ne_zero
  rw [← mulAff_sound hP h, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k hn),
    ← intCast_smul, ← intCast_smul, ZMod.intCast_mod]

theorem isAff_of_toExec {E : ℕ × ℕ} (h : C.toExec P = some E) :
    IsAff P (E.1 : C.F) (E.2 : C.F) := (toExec_eq_some_iff.1 h).2.2

theorem mulFrom_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) {k j : ℤ} {D E : ℕ × ℕ}
    (hD : IsAff (j • P) (D.1 : C.F) (D.2 : C.F)) (h : C.mulFrom k j A D = some E) :
    IsAff (k • P) (E.1 : C.F) (E.2 : C.F) := by
  rw [Params.mulFrom] at h
  split_ifs at h with h0
  · have := isAff_of_toExec (mulInt_sound hD h)
    rwa [← mul_zsmul, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h0)] at this
  · exact isAff_of_toExec (mulInt_sound hP h)

theorem evens_sound {D : ℕ × ℕ} {Q : C.Point} (hD : IsAff Q (D.1 : C.F) (D.2 : C.F)) :
    ∀ {l r : List (ℕ × ℕ)}, C.evens D l = some r → l.length = 2 * r.length ∧
      ∀ (f : ℕ → C.Point), (∀ i E, r[i]? = some E → IsAff (f i) (E.1 : C.F) (E.2 : C.F)) →
        ∀ i E, l[i]? = some E →
          IsAff (f (i / 2) + if i % 2 = 1 then Q else 0) (E.1 : C.F) (E.2 : C.F)
  | [], r, h => by cases h; simp
  | [_], r, h => by cases h
  | A :: B :: t, r, h => by
    simp only [Params.evens, Bool.cond_eq_ite] at h
    split_ifs at h with ha
    split at h
    · cases h
    rename_i r' hr
    cases h
    obtain ⟨hl, ih⟩ := evens_sound hD hr
    refine ⟨by simp [hl]; omega, fun f hf i E hi => ?_⟩
    have h0 := hf 0 A rfl
    match i, hi with
    | 0, hi => cases hi; simpa using h0
    | 1, hi => cases hi; simpa using isAdd_sound C.cast_p_sub_one h0 hD C.p_prime.pos ha
    | i + 2, hi =>
      have := ih (fun i => f (i + 1)) (fun i E h => hf (i + 1) E (by simpa using h)) i E
        (by simpa using hi)
      rwa [show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]

theorem isCombAux_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) :
    ∀ {low : List ℤ} {top j : ℤ} {D : ℕ × ℕ} {l : List (ℕ × ℕ)},
      IsAff (j • P) (D.1 : C.F) (D.2 : C.F) → C.isCombAux A low top j D l = true →
      l.length = 2 ^ low.length ∧ ∀ i E, l[i]? = some E →
        IsAff ((top + Sched.signedSum low i) • P) (E.1 : C.F) (E.2 : C.F)
  | [], top, j, D, l, _, h => by
    unfold Params.isCombAux at h
    split at h
    · rename_i E E' he
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain rfl : E = E' := Prod.ext h.1 h.2
      refine ⟨rfl, fun i E' hi => ?_⟩
      obtain rfl : E' = E := by simpa using List.mem_of_getElem? hi
      simpa [Sched.signedSum] using isAff_of_toExec (mulInt_sound hP he)
    · cases h
  | a :: low, top, j, D, l, hD, h => by
    rw [Params.isCombAux] at h
    split at h
    · cases h
    rename_i D' hD'
    split at h
    · cases h
    rename_i r hr
    have hD' := mulFrom_sound hP hD hD'
    obtain ⟨hl, ih⟩ := isCombAux_sound hP hD' h
    obtain ⟨hl', he⟩ := evens_sound hD' hr
    refine ⟨by rw [hl', hl, List.length_cons, pow_succ'], fun i E hi => ?_⟩
    convert he _ ih i E hi using 1
    rw [Sched.signedSum]
    split_ifs
    · rw [← add_zsmul]; congr 1; ring
    · rw [add_zero]; congr 1; ring

/-- STATUS: If `isComb T (x, y) l` accepts and `P` is the point `(x, y)`, then `l` has one entry for
each choice of signs of the lower teeth, and entry `i` holds the reduced coordinates of
`(top ± c₀ ± c₁ ± ..) P` with the signs given by the bits of `i`. -/
theorem isComb_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) {T : Sched.Table} {l : List (ℕ × ℕ)}
    (h : C.isComb T A l = true) :
    l.length = 2 ^ T.low.length ∧
      ∀ i E, l[i]? = some E → C.toExec (T.entry i • P) = some E := by
  simp only [Params.isComb, Bool.and_eq_true] at h
  obtain ⟨hl, he⟩ := isCombAux_sound hP (by simpa using hP) h.2
  refine ⟨hl, fun i E hi => ?_⟩
  have := List.all_eq_true.1 h.1 E (List.mem_of_getElem? hi)
  simp only [Bool.and_eq_true, Nat.blt_eq] at this
  exact toExec_eq_some_iff.2 ⟨this.1, this.2, he i E hi⟩

theorem isCombs_sound (hP : IsAff P (A.1 : C.F) (A.2 : C.F)) :
    ∀ {Ts : List Sched.Table} {ls : List (List (ℕ × ℕ))}, C.isCombs A Ts ls = true →
      ls.length = Ts.length ∧ ∀ t < Ts.length,
        (ls.getD t []).length = 2 ^ (Ts.getD t default).low.length ∧
        ∀ i E, (ls.getD t [])[i]? = some E → C.toExec ((Ts.getD t default).entry i • P) = some E
  | [], [], _ => by simp
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | T :: Ts, l :: ls, h => by
    simp only [Params.isCombs, Bool.and_eq_true] at h
    obtain ⟨hl, ih⟩ := isCombs_sound hP h.2
    refine ⟨by simp [hl], fun t ht => ?_⟩
    cases t with
    | zero => exact isComb_sound hP h.1
    | succ t => exact ih t (by simpa using ht)

/-- STATUS: If `isTables` accepts the tables of a schedule, then the pair `A` is a point `H` with
`D H = G`, and the stored pairs are the reduced coordinates of the multiples of `H` that the
schedule looks up. -/
theorem isTables_sound {S : Sched.Schedule} {D : ℤ} {ls : List (List (ℕ × ℕ))}
    (h : C.isTables S.tables D A ls = true) :
    ∃ (H : C.Point) (T : ℕ → ℕ → C.Point), C.toExec H = some A ∧ D • H = C.G ∧ S.TablesOk H T ∧
      ls.length = S.tables.length ∧ ∀ t < S.tables.length,
        (ls.getD t []).length = 2 ^ (S.tables.getD t default).low.length ∧
        ∀ i < (ls.getD t []).length, C.toExec (T t i) = (ls.getD t [])[i]? := by
  simp only [Params.isTables, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨H, hH⟩ := onCurve_iff.1 h1
  have hA := isAff_of_toExec hH
  obtain ⟨hl, ht⟩ := isCombs_sound hA h3
  refine ⟨H, fun t i => (S.tables.getD t default).entry i • H, hH,
    toExec_injective ((mulInt_sound hA h2).trans toExec_G.symm), fun _ _ _ _ => rfl, hl,
    fun t h => ⟨(ht t h).1, fun i hi => ?_⟩⟩
  rw [List.getElem?_eq_getElem hi]
  exact (ht t h).2 i _ (List.getElem?_eq_getElem hi)

end NistP.Curve
