import Potluck.Quantum.SignLeaf
import Potluck.Marked.Quantum
/-! `ε_leaf` from PRP security: one hybrid for each key on the path to the first leaf. -/
namespace Faest.Quantum.Sign.Leaf
open Prog hiding pure bind
open Ctx Marked
variable {C : Ctx}

theorem walk_real (hP : ParamsOK C.P) (iv uh r) : ∀ n ≤ C.P.L.log2,
    walk C iv uh n (C.prg ((C.fullKeys iv r).getD (above C n) 0) iv (above C n) _) = firstLeaf C iv uh r
  | 0, _ => by
    have e : C.P.pos 0 0 = above C 0 := by simp [Params.pos, above, Nat.two_pow_pos]
    have t : 0 + C.P.L - 1 = above C 0 := by simp [above]
    simp only [walk, firstLeaf, leafCommit, e, t]
    split
    · rename_i h
      have : C.P.ncom = 2 * C.P.lam := by simp [Params.ncom, h]
      refine bv_ext fun i hi => ?_
      simp only [BitVec.getLsbD_setWidth, prg_bit]
      simp (disch := omega) only [decide_eq_true, Bool.true_and]
    · rfl
  | n + 1, h => by
    have hL := L_big hP
    have two : 2 ≤ C.P.L / 2 ^ n := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos n), Nat.mul_comm, ← Nat.pow_succ]; exact (Nat.le_log2 (by omega)).1 h
    have le := Nat.div_le_self C.P.L (2 ^ n)
    have e : above C (n + 1) = (above C n - 1) / 2 := by
      simp only [above, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    rw [walk, ← walk_real hP iv uh r n (by omega), fullKeys_child iv r (β := above C n) (by unfold above; omega) (by unfold above; omega), e]
    refine congrArg (fun κ => walk C iv uh n (C.prg κ iv _ _)) (bv_ext fun i hi => ?_)
    simp only [childKey, BitVec.getLsbD_extractLsb', prg_bit]
    split <;> simp (disch := omega) only [decide_eq_true, Bool.true_and]

theorem above_top (hP : ParamsOK C.P) : above C C.P.L.log2 = 0 := by
  have hL := L_big hP
  have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos C.P.L.log2)).2 (show C.P.L < 2 * 2 ^ C.P.L.log2 by
    rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.lt_log2_self)
  unfold above; omega

/-- The chance of a match, if `F iv uh` averages over the expansion. -/
noncomputable def hit (n : Nat) (F : BitVec 128 → (BitVec (4 * C.P.lam) → Rat) → Rat) : Rat :=
  avg fun iv => avg fun uh => F iv fun s => avg fun r => ind (walk C iv uh n s = walk C iv uh C.P.L.log2 (C.prg r iv 0 _))

noncomputable def keyedHit (C : Ctx) (n : Nat) : Rat := hit (C := C) n fun iv f => avg fun κ : C.Key => f (C.prg κ iv (above C n) _)

theorem real_eq (n) : C.prpReal (leafAdv C n) = keyedHit C n := by
  have e (κ : C.Key) (iv) (l : List (Nat × Nat)) (f) :
      ((mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) l).lift (S := PrpSig) (S' := Sig.empty) fun x => .pure (C.E κ x)).expect f =
        f (l.map fun tj => C.E κ (ivAdd iv tj.1 tj.2)) := by
    induction l generalizing f with
    | nil => rfl
    | cons a l ih => simp only [mapList, lift_bind, lift_ask (S := PrpSig), expect_bind, expect_pure, ih, lift_pure, List.map_cons]
  have j (κ : C.Key) (iv t m) := join_enc κ iv t m [] []
  simp only [List.length_nil, List.nil_append, List.append_nil] at j
  simp only [prpReal, prob_eq, leafAdv, bind_eq, pure_eq, lift_bind, lift_bits, lift_pure, expect_bind, expect_bits, expect_pure, e, j,
    beq_iff_eq, keyedHit, hit]
  rw [avg_comm]; exact avg_congr fun iv => avg_comm _

theorem ideal_le (hP : ParamsOK C.P) (n) : prpIdeal (leafAdv C n) ≤ Marked.gamma * hit (C := C) n fun _ f => avg f := by
  have hl := hP.lam_le
  simp only [prpIdeal, prob_eq, leafAdv, bind_eq, pure_eq, simulate_bind, simulate_bits, simulate_pure, expect_bind, expect_bits,
    expect_pure, beq_iff_eq, hit, ← avg_mul_left]
  refine avg_mono fun iv => avg_mono fun uh => ?_
  simp only [avg_mul_left]
  have len : (prgSet (above C n) (4 * C.P.lam)).length ≤ 8 := by rw [si_len]; unfold nblk; omega
  refine Rat.le_trans (pi_perm_list (fun tj : Nat × Nat => ivAdd iv tj.1 tj.2) (n := 32) (by decide) _ [] ?_ (fun _ _ => rfl)
    (by simp; omega) (fun b => avg fun r => ind (walk C iv uh n (Ctx.join _ 0 b) = walk C iv uh C.P.L.log2 (C.prg r iv 0 _)))
    fun _ => avg_nonneg fun _ => ind_nonneg _) ?_
  · have ht : above C n < 2 ^ 32 := by have := hP.L_lt; have := Nat.div_le_self C.P.L (2 ^ n); unfold above; omega
    rw [List.Nodup, List.pairwise_map, prgSet, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h ?_) List.nodup_range
    rw [si_len] at len
    exact (pi_ivAdd_inj iv ht (by have := List.mem_range.1 ha; omega) ht (by have := List.mem_range.1 hb; omega) e).2
  · rw [show mapList (fun _ => bits 128) (prgSet _ _) = unifSet _ from rfl, si_one _ _ (by rw [si_len]; exact Nat.le_refl _)
      fun s => avg fun r => ind (walk C iv uh n s = walk C iv uh C.P.L.log2 (C.prg r iv 0 _))]
    exact Rat.mul_le_mul_of_nonneg_right (pi_pow_mono (by decide +kernel) (by omega)) (avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg _)

theorem hit_succ (n) : hit (C := C) (n + 1) (fun _ f => avg f) = keyedHit C n :=
  avg_congr fun iv => avg_congr fun uh => Reg.extract (m := 4 * C.P.lam) (if above C n % 2 = 1 then 0 else C.P.lam) C.P.lam (by split <;> omega)
    fun κ => avg fun r => ind (walk C iv uh n (C.prg κ iv (above C n) _) = walk C iv uh C.P.L.log2 (C.prg r iv 0 _))

theorem hit_zero : hit (C := C) 0 (fun _ f => avg f) ≤ 1 / 2 ^ (2 * C.P.lam) := by
  refine avg_le fun iv => avg_le fun uh => ?_
  dsimp only; rw [avg_comm]
  refine avg_le fun r => ?_
  generalize walk C iv uh C.P.L.log2 _ = c
  have n : 2 * C.P.lam ≤ C.P.ncom ∧ C.P.ncom ≤ 3 * C.P.lam := by unfold Params.ncom; split <;> omega
  refine Rat.le_trans (Std.le_of_eq ?_) (Tight.Early.inv_pow_le n.1)
  simp only [walk]
  split
  · exact avg_ind_setWidth_eq (by omega) c
  · rw [si_halves C.P.lam (3 * C.P.lam) (by omega) fun x y => ind ((C.leafHash uh x y).setWidth _ = c)]
    exact (avg_congr fun x => (Reg.xor_left _ fun y : BitVec (3 * C.P.lam) => ind (y.setWidth _ = c)).trans
      (avg_ind_setWidth_eq n.2 c)).trans (avg_const _)

theorem top_eq (hP : ParamsOK C.P) : keyedHit C C.P.L.log2 = leafClash C := by
  have e (iv uh r) := walk_real hP iv uh r _ (Nat.le_refl _)
  simp only [above_top hP, fullKeys_zero hP] at e
  simp only [keyedHit, hit, above_top hP, e, clash_eq]

theorem ladder {P : Nat → Rat} {c u ε : Rat} (hc : 1 ≤ c) (he : 0 ≤ ε) (h0 : P 0 ≤ c * u + ε) (n : Nat)
    (h : ∀ j < n, P (j + 1) ≤ c * P j + ε) : P n ≤ c ^ (n + 1) * (u + (n + 1 : Nat) * ε) := by
  have one : ∀ n : Nat, 1 ≤ c ^ n := fun n => by simpa using pi_pow_mono hc (Nat.zero_le n)
  induction n with
  | zero =>
    have := Rat.mul_le_mul_of_nonneg_right hc he
    rw [Rat.pow_succ, Rat.pow_zero, show ((0 + 1 : Nat) : Rat) = 1 from rfl]; clear h one; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) (show 0 ≤ c by grind)
    have b := Rat.mul_le_mul_of_nonneg_right (one (n + 1 + 1)) he
    have e := h n (by omega)
    rw [Rat.pow_succ c (n + 1)] at b ⊢; rw [Rat.natCast_add (n + 1), show ((1 : Nat) : Rat) = 1 from rfl]
    clear h ih one; generalize c ^ (n + 1) = x at *; grind

theorem keyed_le (hP : ParamsOK C.P) {ε : Rat} (he : 0 ≤ ε) (n) (h : ∀ j ≤ n, C.advPRP 0 (leafAdv C j) ≤ ε) :
    keyedHit C n ≤ Marked.gamma ^ (n + 1) * (1 / 2 ^ (2 * C.P.lam) + (n + 1 : Nat) * ε) := by
  have ar : ∀ {r i x : Rat}, max 0 (r - (1 + 0) * i) ≤ ε → i ≤ x → r ≤ x + ε := by clear h; grind
  have step : ∀ j ≤ n, keyedHit C j ≤ Marked.gamma * hit (C := C) j (fun _ f => avg f) + ε := fun j hj => by
    rw [← real_eq]; exact ar (h j hj) (ideal_le hP j)
  exact ladder gamma_range.1 he (Rat.le_trans (step 0 (Nat.zero_le _)) (Rat.add_le_add_right.2
    (Rat.mul_le_mul_of_nonneg_left hit_zero (Rat.le_trans (by decide) gamma_range.1)))) n fun j hj => by
      rw [← hit_succ j]; exact step (j + 1) hj

end Faest.Quantum.Sign.Leaf
namespace Faest
open Prog hiding pure bind
open Quantum Quantum.Sign Quantum.Sign.Leaf

theorem qLeafClash : QLeafClash := fun s T b => by
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  have hD : (faest s T b).P.L.log2 ≤ 15 := by show s.params.L.log2 ≤ 15; clear hP T; cases s <;> decide +kernel
  dsimp only
  generalize faest s T b = C at *
  have hl := hP.lam_le
  refine ⟨hD, fun n => ?_, fun ε h => ?_⟩
  · refine Ctx.AtMost.bind0 (atMost_bits _ _) fun iv => Ctx.AtMost.bind0 (atMost_bits _ _) fun uh =>
      Prog.AtMost.bind (m := 0) ((atMost_mapList (n := 1) fun _ _ => atMost_ask (S := PrpSig) _).mono ?_) fun _ => (atMost_bits _ _).map _
    rw [Ctx.si_len]; unfold Ctx.nblk; omega
  have he : 0 ≤ ε := Rat.le_trans (by unfold Ctx.advPRP; grind) (h 0 (Nat.zero_le _))
  have k := keyed_le hP he _ h
  have g : Marked.gamma ^ (C.P.L.log2 + 1) ≤ 17 / 16 :=
    Rat.le_trans (pi_pow_mono Marked.gamma_range.1 (b := 16) (by omega)) (by decide +kernel)
  have n : ((C.P.L.log2 + 1 : Nat) : Rat) * ε ≤ (16 : Nat) * ε :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) he
  have u := Tight.Early.inv_pow_pos (2 * C.P.lam)
  have a := Tight.Early.inv_pow_add C.P.lam 1
  have c := Tight.Early.inv_pow_le (a := C.P.lam + 1) (b := 2 * C.P.lam) (by have := hP.lam_ge; omega)
  rw [top_eq hP] at k
  have m := mul_le_mul' g (Rat.add_le_add_left.2 n) (Rat.add_nonneg (Rat.le_of_lt u) (Rat.mul_nonneg Rat.natCast_nonneg he)) (by decide +kernel)
  have ar : ∀ {x y u v w : Rat}, x ≤ y → y ≤ 17 / 16 * (u + (16 : Nat) * ε) → 0 < u → 2 ^ 1 * v = w → u ≤ v → x ≤ 17 * ε + w := by
    clear k g n u a c m h; simp only [show ((16 : Nat) : Rat) = 16 from rfl]; grind
  exact ar k m u a c

end Faest
