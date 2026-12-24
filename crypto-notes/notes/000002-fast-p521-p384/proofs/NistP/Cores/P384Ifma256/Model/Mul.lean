import NistP.Cores.P384Ifma256.Model.Table
import NistP.Cores.P384Ifma256.Model.Horner
/-! # The routine for a variable point computes [k]P -/
namespace NistP.P384Ifma256
open Sched OverScript

theorem picks_append {R : Type} [Neg R] (Tx Ty : ℕ → ℕ → R) (x : ℕ) (l l' : List Step) :
    picks Tx Ty x (l ++ l') = picks Tx Ty x l ++ picks Tx Ty x l' := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [picks, ih]

theorem picks_twin {R : Type} [Neg R] (Tx Ty : ℕ → ℕ → R) (x : ℕ) :
    picks Tx Ty x twinSchedule.steps = picks Tx Ty x p384_ifma256_mul_signed.steps := by
  have : p384_ifma256_mul_signed.steps = p384_ifma256_mul_signed.steps.dropLast ++ [.add (p384_ifma256_mul_signed.out - 1) 98 false] := by
    decide +kernel
  rw [this, twinSchedule, picks_append, picks_append]; rfl

theorem horner_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y : F} (h : IsAff P x y)
    {S : Schedule} {o : ℕ} {sc : Script} (ho6 : o + 2 < 6)
    (hs : sc.proves params384.p params384.n a b hornerChain (hornerGiven S) (hornerClaims S o) = true)
    (ht : S.tables = p384_ifma256_mul_signed.tables) (hl : looksOk S = true) (hn : (lookFacts (.const 1) S.steps 0 0).length = 96)
    {s : ℕ} (safe : S.Safe (fun m i => (S.tables.getD m default).entry i • P) s)
    {T Y : List F} (hT : T = tableChain.eval [x, y])
    (hY : Y = hornerChain.eval (picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0) s S.steps ++
      T.drop 64)) :
    Y.getD (o + 2) 0 * Y.getD 6 0 ≠ 0 ∧ Over (-S.result (fun m i => (S.tables.getD m default).entry i • P) s)
      (Y.getD (o + 2) 0 * Y.getD 6 0) (Y.getD o 0) (Y.getD (o + 1) 0) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := table_correct ho h hT
  generalize hp : picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0) s S.steps = pk at hY
  have hlen : pk.length = 192 := by rw [← hp, length_picks, hn]
  have e : ∀ i, (pk ++ T.drop 64).getD (192 + i) 0 = T.getD (64 + i) 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  norm_num only at e0 e1 e2 e3
  obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) hs (pk ++ T.drop 64)
    (by simp [hlen, t0, hornerChain]) _
    (All.append (by
      subst hp
      refine lookFacts_hold (S := S) (T := fun m i => (S.tables.getD m default).entry i • P) _ fun tab top low hm i hi => ?_
      obtain ⟨q1, q2⟩ := looksOk_spec hl hm
      rw [q2] at hi
      rw [ht] at q1 hi ⊢
      have : ∀ j < p384_ifma256_mul_signed.tables.length, j < 4 ∧ ∀ i < 2 ^ (p384_ifma256_mul_signed.tables.getD j default).low.length,
          i < 8 ∧ (p384_ifma256_mul_signed.tables.getD j default).entry i = ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by
        decide +kernel
      obtain ⟨q3, q4⟩ := this tab q1
      simp only [ev, e0, e2, (q4 i hi).2]
      exact t4 tab q3 i (q4 i hi).1)
    (All.append (by
      simp only [All, List.forall_mem_cons, Fact.Holds, ev, e0, e1, e2, e3]
      exact ⟨t1, sub_eq_zero.2 t2, sub_eq_zero.2 t3, by simp⟩) (schedNz_holds safe _)))
  rw [← hY] at key
  have hy : Y.length = 7 := by rw [hY, eval_length]; rfl
  have e : ∀ i < 7, (Y ++ g).getD i 0 = Y.getD i 0 := fun i hi => getD_prefix _ _ (hy ▸ hi) _
  simp only [All, hornerClaims, List.forall_mem_cons, Fact.Holds, ev, eval_linAdd, schedReg_eval, Lin.eval, zero_add,
    neg_smul, one_smul] at key
  obtain ⟨k1, k2, -⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2
  rw [e _ (by omega), e _ (by omega)] at k1
  exact ⟨k2, k1⟩

theorem range_K0 : p384_ifma256_mul_signed.range0.lo ≤ signBits 384 K0 ∧ signBits 384 K0 ≤ p384_ifma256_mul_signed.range0.hi := by
  decide +kernel

theorem except_eq : p384_ifma256_mul_signed.except = [signBits 384 K0] := by decide +kernel

theorem K0_odd : K0 % 2 = 1 := by decide +kernel

theorem signBits_inj {t u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (h : signBits (t + 1) u = signBits (t + 1) v) : u = v := by
  simp only [signBits, Nat.shiftRight_eq_div_pow, pow_succ] at h
  omega

theorem finish_jac {Q : Pt'} {X N Z Zc : F} (hz : Z * Zc ≠ 0) (h : Over (-Q) (Z * Zc) X N) (neg : Bool) :
    Rep.jac (sgn neg • Q) (4 * X) (4 * (N - 2 * (flag (!neg) * N))) (2 * (Z * Zc)) := by
  obtain ⟨x, y, ha, hx, hn⟩ := h
  cases neg
  · exact ⟨x, -y, by simpa [sgn] using ha.neg, mul_ne_zero two_ne hz, by rw [hx]; ring, by rw [hn]; simp [flag]; ring⟩
  · exact ⟨x, y, by simpa [sgn] using ha, mul_ne_zero two_ne hz, by rw [hx]; ring, by rw [hn]; simp [flag]; ring⟩

/-- STATUS: the field-level model of the P-384 core for IFMA on 256 bits gives [k]P in Jacobian coordinates, for every
finite point P and 1 ≤ k < n. -/
theorem coreMulF_correct {P : P384.Point} {x y : F} (h : IsAff P x y) {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    Rep.jac (k • P) ((coreMulF k x y).getD 0 0) ((coreMulF k x y).getD 1 0) ((coreMulF k x y).getD 2 0) := by
  revert h
  refine transfer (M := fun _ _ P => IsAff P x y → Rep.jac (k • P) _ _ _) (fun ho P h => ?_) P
  obtain ⟨r1, r2⟩ := p384_ifma256_mul_signed.certified.sound (T := fun m i =>
    (p384_ifma256_mul_signed.tables.getD m default).entry i • P) (ho P h.ne_zero) (one_smul _ P) (fun _ _ _ _ => rfl) h1 hk
  change sgn (makeOdd params384.n k).2 • p384_ifma256_mul_signed.result _ (signs k) = _ at r1
  change signs k ∉ _ → p384_ifma256_mul_signed.Safe _ (signs k) at r2
  have hflag : (k % 2 == 1) = !(makeOdd params384.n k).2 := by unfold makeOdd; split <;> simp [*]
  have hodd : (makeOdd params384.n k).1 % 2 = 1 := by
    have : params384.n % 2 = 1 := by decide +kernel
    have : k < params384.n := hk
    unfold makeOdd; split <;> simp only <;> omega
  unfold coreMulF
  simp only [Int.cast_zero, hflag]
  generalize hT : tableChain.eval [x, y] = T
  generalize hY : hornerChain.eval (picks (fun j i => T.getD (16 * j + i) 0) (fun j i => T.getD (16 * j + 8 + i) 0)
    (signs k) p384_ifma256_mul_signed.steps ++ T.drop 64) = Y
  have : Y.length = 7 := by rw [← hY, eval_length]; rfl
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ : ∃ y0 y1 y2 y3 y4 y5 y6, Y = [y0, y1, y2, y3, y4, y5, y6] := by
    match Y, this with
    | [_, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  rw [← r1]
  by_cases sp : (makeOdd params384.n k).1 = K0
  · have hs : signs k = signBits 384 K0 := by rw [signs, sp]
    obtain ⟨a1, a2⟩ := Schedule.accepts_sound twin_accepts (ho P h.ne_zero)
      (T := fun m i => (twinSchedule.tables.getD m default).entry i • P) (fun _ _ _ _ => rfl) (x := signs k) hs.ge hs.le
    have := horner_correct ho h (by omega) twin_script rfl (by decide +kernel) (by decide +kernel) (a2 (by simp))
      hT.symm (hY.symm.trans (by rw [picks_twin]))
    have e : twinSchedule.result (fun m i => (twinSchedule.tables.getD m default).entry i • P) (signs k) =
        p384_ifma256_mul_signed.result (fun m i => (p384_ifma256_mul_signed.tables.getD m default).entry i • P) (signs k) := by
      rw [a1, (Schedule.accepts_sound p384_ifma256_mul_signed.check0 (ho P h.ne_zero) (fun _ _ _ _ => rfl)
        (x := signs k) (hs ▸ range_K0.1) (hs ▸ range_K0.2)).1]
    rw [e] at this
    simpa [mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, sp] using
      finish_jac this.1 this.2 (makeOdd params384.n k).2
  · have safe := r2 (by rw [except_eq, List.mem_singleton]; exact fun e => sp (signBits_inj hodd K0_odd e))
    have := horner_correct ho h (by omega) horner_script rfl (by decide +kernel) (by decide +kernel) safe
      hT.symm hY.symm
    simpa [mulFinish, mulFinish.lines0, Slp.eval, Slp.runLines, Expr.eval, flag, sp] using
      finish_jac this.1 this.2 (makeOdd params384.n k).2

end NistP.P384Ifma256
