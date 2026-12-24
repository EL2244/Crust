import Potluck.Quantum.NoKeyLeaf
import Faest.Proof.CSMain
/-! Public keys with no valid key: the bound on the paper's `P_∅`. -/
namespace Faest.Quantum
open Prog hiding pure bind
namespace NoKey
open Ctx (hasTag tg)
variable {C : Ctx} {A : C.QPreForger} {q qs qp X N N' : Nat} {y : Rat} {L : List Query} {strong : Bool} {pk : PK C.P}

/-- `y` is the root of `2^-λ`, `X` bounds the forger's queries, and `N`, `N'` bound the sizes of the tables. -/
structure Sizes (P : Params) (y : Rat) (X N N' : Nat) : Prop where
  pos : 0 < y
  sq : y * y = 1 / 2 ^ P.lam
  tau : 11 ≤ P.tau ∧ P.tau ≤ 33
  room : X + 2 ^ 64 + 1 ≤ N' ∧ N' ≤ N ∧ 2 ^ 64 * 36 + 4 * X + 40 ≤ N
  out : (N : Rat) / 2 ^ P.M ≤ y * y
  h0 : (P.tau : Rat) / 2 ^ (P.lam + 1) ≤ 33 / 2 * (y * y)
  h1 : 3 * (N : Rat) / 2 ^ (2 * P.lam) ≤ 1 / 500 * (y * y)
  h20 : (N' : Rat) / 2 ^ (2 * P.lam) ≤ 1 / 2 ^ 62 * (y * y)
  h21 : (1 + ((P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * P.nD) / 2 ^ (4 * P.lam)
    + 2 * N / 2 ^ (8 * P.lam + 64) ≤ 1 / 500 * (y * y)
  h22 : (1 + 1 / 2 ^ 38) / 2 ^ P.lam + 2 * (N : Rat) / 2 ^ (3 * P.lam + 64) ≤ 21 / 20 * (y * y)
  h23 : 7 / 2 ^ P.lam ≤ 7 * (y * y)

theorem sizes (s : ParamSet) : Sizes s.params (1 / 2 ^ (s.params.lam / 2)) (2 ^ (s.params.lam / 2))
    (2 ^ (s.params.lam - 20)) (2 ^ (s.params.lam - 62)) := by
  constructor <;> cases s <;> decide +kernel

def early (C : Ctx) (qp : Nat) (t : Tag) : Nat := qp * (tg .Hlbl t + costSimDraft C t)
def late (C : Ctx) (q qp : Nat) (t : Tag) : Nat := q + qp * tg .H20 t + Single.Count.costVerify C t

theorem early_eq (C : Ctx) (qp) : early C qp .H0 = qp ∧ early C qp .H1 = qp * (C.P.tau + 1) ∧ early C qp .H20 = 0 ∧
    early C qp .H21 = qp ∧ early C qp .H22 = qp ∧ early C qp .H23 = 0 := by
  simp [early, costSimDraft, Ctx.costRec, tg]

theorem late_eq (C : Ctx) (q qp) : late C q qp .H0 = q + 1 ∧ late C q qp .H1 = q + (C.P.tau + 1) ∧
    late C q qp .H20 = q + qp + 1 ∧ late C q qp .H21 = q + 1 ∧ late C q qp .H22 = q + 1 ∧ late C q qp .H23 = q + 1 := by
  simp [late, Single.Count.costVerify, Ctx.costRec, tg]

/-- The search lemma for Game 6, in units of `2^-λ`. -/
theorem search_game (hS : Sizes C.P y X N N') (hA : C.QPreBounded A q qs qp)
    (hw : (after A qp pk (judged strong pk)).Within L) {tags : List Tag} (hn : tags.Nodup) {P n} (κ ρ : Tag → Rat) (κm : Rat)
    (hP : RecP tags P n fun t => κ t * (y * y)) (hκ : ∀ t, 0 ≤ κ t ∧ κ t ≤ κm ∧ 0 < ρ t ∧ 5 * κ t ≤ ρ t * ρ t)
    (hs : (tags.map (early C qp)).sum + (tags.map (late C q qp)).sum ≤ n ∧ n ≤ N) {b : Rat}
    (hb : ((tags.map (early C qp)).sum : Nat) * κm + (lsum tags (fun t => late C q qp t * ρ t) + 1) ^ 2 ≤ b) :
    logProb L P (after A qp pk (judged strong pk)) ≤ b * (y * y) := by
  have yy := sq_pos y
  refine Rat.le_trans (search (δm := κm * (y * y)) (r0 := y) (r := fun t => ρ t * y) (gt := early C qp) (nt := late C q qp) hn hP
    (fun t => ⟨Rat.mul_nonneg (hκ t).1 yy, Rat.mul_le_mul_of_nonneg_right (hκ t).2.1 yy⟩)
    (fun t _ => ⟨Rat.mul_pos (hκ t).2.2.1 hS.pos, ?_⟩) ⟨hS.pos, Rat.le_trans ?_ hS.out⟩ hw
    (fun t => QProg.atMost_ofProg (atMost_first qp pk)) (fun x t => atMost_second hA strong pk x) hs.1)
    (Rat.le_trans (step_le_of_eq ?_) (Rat.mul_le_mul_of_nonneg_right hb yy))
  · have := Rat.mul_le_mul_of_nonneg_right (hκ t).2.2.2 yy
    clear hb hs hκ; grind
  · exact div_le_div_right' (Rat.le_of_lt (step_two_pow_pos _)) (Rat.natCast_le_natCast.2 (by omega))
  · simp only [← Rat.mul_assoc, lsum_mul_right]
    clear hb hs hκ; grind

theorem sq_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have := mul_le_mul' h h h0 (Rat.le_trans h0 h); grind

theorem num_chain {q p τ : Rat} (hq : 0 ≤ q) (hτ : 11 ≤ τ) :
    (p * (τ + 1) + (p + p)) * 7 +
      ((q + (τ + 1)) * (1 / 10) + ((q + 1) * (1 / 10) + ((q + 1) * (23 / 10) + (q + 1) * 6)) + 1) ^ 2
      ≤ 7 * (τ + 3) * p + (17 / 2 * (q + 3 * τ)) ^ 2 := by
  rw [show (p * (τ + 1) + (p + p)) * 7 = 7 * (τ + 3) * p by grind]
  exact Rat.add_le_add_left.2 (sq_mono (by grind) (by grind))

theorem num_digest {q p τ : Rat} (hq : 0 ≤ q) (hτ : 11 ≤ τ) (h0 : 0 ≤ p) (hp : p ≤ 18446744073709551616) :
    ((q + p + 1) * (9 / 8589934592) + 1) ^ 2 ≤ 41 * p + 2 * (q + 3 * τ) ^ 2 := by
  refine Rat.le_trans (sq_mono (b := p * (9 / 8589934592) + (q + 3 * τ)) (by grind) (by grind)) ?_
  have h1 := Rat.mul_le_mul_of_nonneg_right hp h0
  clear hq hτ hp
  generalize q + 3 * τ = z
  have h2 := sq_pos (p * (9 / 8589934592) - z)
  grind

theorem num_total {z p τ : Rat} (hτ : 11 ≤ τ) (h0 : 0 ≤ p) :
    7 * (τ + 3) * p + (17 / 2 * z) ^ 2 + (41 * p + 2 * z ^ 2) + (p * (33 / 2) + (91 / 10 * z) ^ 2) ≤ 15 * τ * (z ^ 2 + p) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hτ h0
  have h2 := sq_pos z
  have h3 := Rat.mul_le_mul_of_nonneg_right hτ h2
  grind

theorem patterns_le (hC : C.OK) {top} (hcs : C.CSOK top) (hS : Sizes C.P y X N N') (hA : C.QPreBounded A q qs qp)
    (hq : q ≤ X) (hp : qp ≤ 2 ^ 64) (hpk : ∀ k, C.validKey pk k = false) (hw : (after A qp pk (judged strong pk)).Within L) :
    logProb L (Pattern C top pk) (after A qp pk (judged strong pk))
      + logProb L (fun _ => C.CollT .H20 (2 * C.P.lam)) (after A qp pk (judged strong pk))
      + logProb L (fun _ c => C.P.em = false ∧ C.AmbH0 c) (after A qp pk (judged strong pk))
      ≤ 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam := by
  have q0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have p0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have t11 : (11 : Rat) ≤ C.P.tau := Rat.natCast_le_natCast.2 hS.tau.1
  have room := hS.room
  have tau := hS.tau
  have add {a b c d : Rat} (h : a ≤ b * (y * y)) (k : c ≤ d * (y * y)) : a + c ≤ (b + d) * (y * y) := by
    rw [Rat.add_mul]; exact Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 k)
  rw [Rat.div_def, ← Rat.one_mul _⁻¹, ← Rat.div_def, ← hS.sq]
  refine Rat.le_trans (add (add ?_ ?_) ?_) (Rat.mul_le_mul_of_nonneg_right (num_total t11 p0) (sq_pos y))
  · refine search_game hS hA hw (by decide) (fun | .H23 => 7 | .H22 => 21 / 20 | _ => 1 / 500)
      (fun | .H23 => 6 | .H22 => 23 / 10 | _ => 1 / 10) 7 (recP_pattern hC hcs hpk N fun t => ?_)
      (fun t => by cases t <;> decide +kernel) ?_ ?_
    · cases t
      case H1 => exact hS.h1
      case H21 => exact hS.h21
      case H22 => exact hS.h22
      case H23 => exact hS.h23
      all_goals exact Rat.mul_nonneg (by decide +kernel) (sq_pos y)
    · have : qp * (C.P.tau + 1) ≤ qp * 34 := Nat.mul_le_mul_left _ (by omega)
      simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq]; omega
    · simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq, lsum_cons, lsum_nil, Nat.add_zero,
        Rat.add_zero, Rat.natCast_add, Rat.natCast_mul]
      exact num_chain q0 t11
  · refine search_game hS hA hw (by decide) (fun _ => 1 / 2 ^ 62) (fun _ => 9 / 8589934592) 1 (recP_digest C N' hS.h20)
      (fun _ => by decide +kernel) ?_ ?_
    · simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq]; omega
    · simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq, lsum_cons, lsum_nil, Nat.add_zero,
        Rat.add_zero, Rat.natCast_add, Rat.mul_one]
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_add]
      exact num_digest q0 t11 p0 (Rat.natCast_le_natCast.2 hp)
  · refine search_game hS hA hw (by decide) (fun _ => 33 / 2) (fun _ => 91 / 10) (33 / 2)
      (recP_leaf hC N (Rat.mul_nonneg (by decide +kernel) (sq_pos y)) hS.h0) (fun _ => by decide +kernel) ?_ ?_
    · simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq]; omega
    · simp only [List.map, List.sum_cons, List.sum_nil, early_eq, late_eq, lsum_cons, lsum_nil, Nat.add_zero,
        Rat.add_zero, Rat.natCast_add]
      clear add room tau hq hp
      exact Rat.add_le_add_left.2 (sq_mono (by grind) (by grind))

theorem lrun_test (H : Fn C.P.M) (e : Rat) (f : Result C → Prog C.O Bool) (ψ) :
    lrun H (fun x _ => e * (f x.2).ev H b2r) (after A qp pk (judged strong pk)) [] ψ = e * (after A qp pk f).run H ψ b2r := by
  rw [lrun_out, after_run, after_run _ _ _ f]
  simp only [judged, ev_bind, ev_pure, ev_const, QProg.run, Rat.mul_assoc, runK_mul_left]

theorem run_split (hC : C.OK) {top} (hcs : C.CSOK top) (hpk : ∀ k, C.validKey pk k = false) (H : Fn C.P.M) (ψ) :
    (gameNoKey C strong A qp pk).run H ψ b2r ≤
      ind (C.P.em = true) * (after A qp pk (injTest strong pk)).run H ψ b2r
      + ind (strong = true) * (after A qp pk (sprTest pk)).run H ψ b2r
      + (lrun H (fun _ c => ind (Pattern C top pk H c)) (after A qp pk (judged strong pk)) [] ψ
        + lrun H (fun _ c => ind (C.CollT .H20 (2 * C.P.lam) c)) (after A qp pk (judged strong pk)) [] ψ
        + lrun H (fun _ c => ind (C.P.em = false ∧ C.AmbH0 c)) (after A qp pk (judged strong pk)) [] ψ) := by
  have e : (gameNoKey C strong A qp pk).run H ψ b2r = lrun H (fun x _ => b2r x.1) (after A qp pk (judged strong pk)) [] ψ := by
    rw [gameNoKey_eq, lrun_out, after_run, after_run _ _ _ (judged strong pk)]
    simp only [judged, ev_bind, ev_pure]
  rw [e]
  simp only [← lrun_test (strong := strong), ← lrun_add]
  refine lrun_mono (c0 := []) _ (fun _ h => absurd h List.not_mem_nil) (fun ⟨w, z⟩ c D hD hn _ hs hr => ?_) ψ
  have nn (p : Prop) (f : Prog C.O Bool) : 0 ≤ ind p * f.ev H b2r :=
    Rat.mul_nonneg (ind_nonneg _) (ev_nonneg _ _ fun b => (b2r_range b).1)
  have key {w : Bool} {a b c d e : Rat} (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : 0 ≤ e)
      (_ : w = true → c = 1 ∨ d = 1 ∨ e = 1 ∨ a = 1 ∨ b = 1) : b2r w ≤ a + b + (c + d + e) := by
    clear nn; unfold b2r; grind
  refine key (nn _ _) (nn _ _) (ind_nonneg _) (ind_nonneg _) (ind_nonneg _) fun hw => ?_
  obtain rfl : w = true := hw
  refine (leaf_cases hC.params top hD hn hr).imp (fun h => ind_true ?_) (.imp (fun h => ind_true ?_)
    (.imp (fun ⟨h, iv, a, k, r⟩ => ind_true ⟨h, iv, a, hs k, r⟩) (.imp (fun h => ?_) fun h => ?_)))
  · exact (recP_pattern hC hcs hpk 0 fun _ => Rat.le_refl).mono H D c (fun _ k _ => hs k) h
  · exact (recP_digest C 0 Rat.le_refl).mono H D c (fun _ k _ => hs k) h
  all_goals dsimp only; rw [ind_true h.1, h.2, Rat.mul_one]

theorem one_key (hC : C.OK) (hS : Sizes C.P y X N N') (hA : C.QPreBounded A q qs qp) (hq : q ≤ X) (hp : qp ≤ 2 ^ 64)
    (hpk : ∀ k, C.validKey pk k = false) :
    probQROM (gameNoKey C strong A qp pk) ≤ ind (C.P.em = true) * probQROM (after A qp pk (injTest strong pk))
      + ind (strong = true) * probQROM (after A qp pk (sprTest pk))
      + 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam := by
  obtain ⟨top, hcs⟩ := hC.cs
  obtain ⟨n1, h1⟩ := probQROM_large (after A qp pk (injTest strong pk))
  obtain ⟨n2, h2⟩ := probQROM_large (after A qp pk (sprTest pk))
  obtain ⟨L, -, hL, w1, w2⟩ := exists_list (gameNoKey C strong A qp pk) (after A qp pk (judged strong pk)) (n1 + n2)
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (patterns_le hC hcs hS hA hq hp hpk w2))
  rw [probQROM_eq w1, h1 L (hL.mono (by omega)), h2 L (hL.mono (by omega))]
  simp only [logProb, E0, ← Es_mul_left, ← Es_add]
  exact Es_mono fun H => run_split hC hcs hpk H _

theorem all_keys (hC : C.OK) (hS : Sizes C.P y X N N') (hA : C.QPreBounded A q qs qp) (hq : q ≤ X) (hp : qp ≤ 2 ^ 64)
    (strong : Bool) : pNoKey C strong A qp ≤ (if C.P.em then C.advQInj (injAdv C strong A qp) else 0)
      + (if strong then C.advQSPR (sprAdv C A qp) else 0)
      + 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam := by
  have e (b : Bool) (x : Rat) : (if b then x else 0) = ind (b = true) * x := by
    rw [← ind_bool]; cases b <;> simp
  have h := @one_key C A q qs qp X N N' y strong
  have h0 : 0 ≤ 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam :=
    step_div_nn (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.add_nonneg (pow_two_nonneg _) Rat.natCast_nonneg)) (step_two_pow_pos _)
  generalize 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam = ε at h h0
  refine Rat.le_trans (avg_mono fun a => avg_mono (g := fun b =>
    ind (C.P.em = true) * probQROM (after A qp ⟨a, b⟩ (injTest strong ⟨a, b⟩))
      + ind (strong = true) * probQROM (after A qp ⟨a, b⟩ (sprTest ⟨a, b⟩)) + ε) fun b => ?_) ?_
  · by_cases k : ∀ k, C.validKey ⟨a, b⟩ k = false
    · rw [ind_true k, Rat.one_mul]; exact h hC hS hA hq hp k
    · rw [ind_false k, Rat.zero_mul]
      exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (ind_nonneg _) (probQROM_nonneg _))
        (Rat.mul_nonneg (ind_nonneg _) (probQROM_nonneg _))) h0
  · rw [e, e, advQInj_eq, advQSPR_eq]
    simp only [avg_add, avg_mul_left, avg_const]
    exact Rat.le_refl

end NoKey

theorem pNoKey_le (s : ParamSet) (T : Tables s.params) (sk : Bool) (hT : (faest s T sk).TablesOK)
    {A : (faest s T sk).QPreForger} {q qs qp : Nat} (hA : (faest s T sk).QPreBounded A q qs qp)
    (hq : q ≤ 2 ^ ((faest s T sk).P.lam / 2)) (hp : qp ≤ 2 ^ 64) (strong : Bool) :
    let C := faest s T sk
    pNoKey C strong A qp ≤ (if C.P.em then C.advQInj (injAdv C strong A qp) else 0)
      + (if strong then C.advQSPR (sprAdv C A qp) else 0)
      + 15 * (C.P.tau : Rat) * ((q + 3 * C.P.tau) ^ 2 + qp) / 2 ^ C.P.lam :=
  NoKey.all_keys (faest_OK s T sk hT) (NoKey.sizes s) hA hq hp strong

end Faest.Quantum
