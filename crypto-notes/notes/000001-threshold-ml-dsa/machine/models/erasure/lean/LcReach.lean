import LcP1
import LcP2
import LcP3
import LcP4
import LcP5
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem inv_step (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    Inv S o (eff S o s a) :=
  { sh1 := pres_sh1 W P I g
    lz := pres_lz W P I g
    nrec := pres_nrec W P I g
    arec := pres_arec W P I g
    ob := pres_ob W P I g
    oo := pres_oo W P I g
    oa := pres_oa W P I g
    ko := pres_ko W P I g
    rs1 := pres_rs1 W P I g
    fl := pres_fl W P I g
    rk := pres_rk W P I g
    kr := pres_kr W P I g
    kn := pres_kn W P I g
    u2 := pres_u2 W P I g
    u1 := pres_u1 W P I g
    r0 := pres_r0 W P I g
    rqb := pres_rqb W P I g
    rqo := pres_rqo W P I g
    rqn := pres_rqn W P I g
    rqg := pres_rqg W P I g
    rqh := pres_rqh W P I g
    r2 := pres_r2 W P I g
    r3 := pres_r3 W P I g
    g0 := pres_g0 W P I g
    g1 := pres_g1 W P I g
    g2 := pres_g2 W P I g
    g2n := pres_g2n W P I g
    g2o := pres_g2o W P I g
    e1 := pres_e1 W P I g
    e2 := pres_e2 W P I g
    er := pres_er W P I g
    ern := pres_ern W P I g
    ero := pres_ero W P I g
    akf := pres_akf W P I g
    nkf := pres_nkf W P I g
    f4 := pres_f4 W P I g
    m1 := pres_m1 W P I g
    m2 := pres_m2 W P I g
    k1 := pres_k1 W P I g
    k2 := pres_k2 W P I g
    f1 := pres_f1 W P I g
    f2 := pres_f2 W P I g
    f3 := pres_f3 W P I g
    c1 := pres_c1 W P I g
    c2 := pres_c2 W P I g
    c3 := pres_c3 W P I g
    c4 := pres_c4 W P I g
    bd := pres_bd W P I g }

theorem inv_reach (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) : Inv S o s := by
  induction h with
  | init => exact inv_init S o
  | step s a _ g ih => exact inv_step W P ih g

structure Inv2 (S : Setting H D K R) (o : Opts) (s : St H D K R) : Prop where
  rle : ∀ h c, s.rpc h c ≤ 3
  atb : o.atomic = true → ∀ h c q r', s.file h r' = true → S.ord c < S.ord (S.tgt r') → s.batch h c = some q → S.key q ≠ S.key r'
  atn : o.atomic = true → ∀ h r r', s.file h r' = true → S.ord (S.tgt r) < S.ord (S.tgt r') → S.src r ≠ none →
          (s.nal h r = true ∨ s.apN h r = true) → S.key r ≠ S.key r'
  ato : o.atomic = true → ∀ h r q r', s.file h r' = true → S.src r = some q → S.ord (S.tgt q) < S.ord (S.tgt r') →
          s.oal h r = true → S.key r ≠ S.key r'

theorem inv2_step (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv2 S o s) (g : guard S o s a) :
    Inv2 S o (eff S o s a) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  obtain ⟨rle, atb, atn, ato⟩ := I
  have hk := W.keySrc
  have h1 := @keyIs_some H D K R _ _ _ _ S
  have h2 := @ordLt_some H D K R _ _ _ _ S
  have h3 := @sd_some H D K R _ _ _ _ S
  clear W
  constructor
  · clear atb atn ato
    cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind
  · clear rle atn ato
    cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind
  · clear rle atb ato
    cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind
  · clear rle atb atn
    cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind

theorem inv2_reach (W : S.WF) (P : o.Primary) {s : St H D K R} (h : Reach S o s) : Inv2 S o s := by
  induction h with
  | init => constructor <;> simp [init]
  | step s a _ g ih => exact inv2_step W P ih g

end Lc
