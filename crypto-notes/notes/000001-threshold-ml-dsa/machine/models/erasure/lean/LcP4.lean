import LcInv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem pres_r0 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, 1 ≤ (eff S o s a).rpc h c → ∃ r' r0, (eff S o s a).rf h c = some r' ∧ (eff S o s a).file h r' = true ∧ S.ord c < S.ord (S.tgt r') ∧ S.tgt r0 = c ∧ S.key r0 = S.key r' ∧ (S.src r0 = none → 3 ≤ (eff S o s a).npc h r0) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hr0 := I.r0
  have hrk := I.rk
  have hsh1 := I.sh1
  have hob := I.ob
  have hoo := I.oo
  have hoa := I.oa
  have hsd_inv := @sd_inv H D K R _ _ _ _ S
  have hkeySrc := W.keySrc
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, holdsFor] at * <;> grind

theorem pres_e1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, 3 ≤ (eff S o s a).npc h r → (eff S o s a).lost h r = false → (eff S o s a).share h (S.tgt r) = some r ∨ ((eff S o s a).keys h (S.tgt r) = false ∧ (eff S o s a).share h (S.tgt r) = none ∧ (eff S o s a).res h (S.tgt r) = none) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have he1 := I.e1
  have hr2 := I.r2
  have hr3 := I.r3
  have hg2 := I.g2
  have hsh1 := I.sh1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_e2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, 3 ≤ (eff S o s a).npc h r → (eff S o s a).lost h r = false → (eff S o s a).share h (S.tgt r) = some r ∨ ∃ r'', (eff S o s a).kf r'' = true ∧ S.key r'' = S.key r ∧ S.ord (S.tgt r) < S.ord (S.tgt r'') := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have he2 := I.e2
  have he1 := I.e1
  have hr0 := I.r0
  have hfl := I.fl
  have hsh1 := I.sh1
  have hu2 := I.u2
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_m1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c r, (eff S o s a).mark h c = some r → allNew S (eff S o s a) r 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hm1 := I.m1
  have hc1 := I.c1
  have hc2 := I.c2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, allNew] at * <;> grind

theorem pres_m2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, 5 ≤ (eff S o s a).npc h r → allNew S (eff S o s a) r 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hm2 := I.m2
  have hc1 := I.c1
  have hc2 := I.c2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, allNew] at * <;> grind

theorem pres_er (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, (eff S o s a).erased h c = true → (eff S o s a).keys h c = false ∧ (eff S o s a).share h c = none ∧ (eff S o s a).res h c = none ∧ (eff S o s a).batch h c = none := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have her := I.er
  have hr2 := I.r2
  have hrqb := I.rqb
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_ern (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, (eff S o s a).erased h (S.tgt r) = true → (eff S o s a).nal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hern := I.ern
  have her := I.er
  have hrqh := I.rqh
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_ero (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → (eff S o s a).erased h (S.tgt q) = true → (eff S o s a).oal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hero := I.ero
  have her := I.er
  have hrqo := I.rqo
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

end Lc
