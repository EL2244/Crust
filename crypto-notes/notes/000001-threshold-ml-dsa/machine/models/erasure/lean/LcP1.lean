import LcInv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem pres_lz (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    o.lose = false → ∀ h r, (eff S o s a).lost h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hlz := I.lz
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_fl (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, (eff S o s a).file h r = true → (eff S o s a).kf r = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hfl := I.fl
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_g0 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ c, (eff S o s a).gu c = true → isRS S c := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hg0 := I.g0
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_g1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, 1 ≤ (eff S o s a).gpc h c → isRS S c := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hg0 := I.g0
  have hg1 := I.g1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_c2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, (eff S o s a).cnt h c = true → (eff S o s a).adv h c = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hc2 := I.c2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_sh1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c r, (eff S o s a).share h c = some r → S.tgt r = c ∧ 3 ≤ (eff S o s a).npc h r ∧ (eff S o s a).recd h c = some (S.key r) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hsh1 := I.sh1
  have hnrec := I.nrec
  have hr3 := I.r3
  have hg2 := I.g2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_nrec (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.src r ≠ none → (eff S o s a).nal h r = true → (eff S o s a).recd h (S.tgt r) = some (S.key r) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hnrec := I.nrec
  have harec := I.arec
  have hrqn := I.rqn
  have hg2n := I.g2n
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_arec (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.src r ≠ none → (eff S o s a).apN h r = true → (eff S o s a).recd h (S.tgt r) = some (S.key r) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have harec := I.arec
  have hrqn := I.rqn
  have hg2n := I.g2n
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_oa (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → (eff S o s a).apO h r = true → 3 ≤ (eff S o s a).npc h q := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hoa := I.oa
  have hsh1 := I.sh1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_ko (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → 1 ≤ (eff S o s a).opc h r → 3 ≤ (eff S o s a).npc h q := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hko := I.ko
  have hsh1 := I.sh1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_r2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, 2 ≤ (eff S o s a).rpc h c → (eff S o s a).keys h c = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hr2 := I.r2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_r3 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, 3 ≤ (eff S o s a).rpc h c → (eff S o s a).share h c = none ∧ (eff S o s a).res h c = none := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hr2 := I.r2
  have hr3 := I.r3
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_rs1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c r, (eff S o s a).res h c = some r → S.tgt r = c ∧ (S.src r ≠ none → (eff S o s a).recd h c = some (S.key r)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrs1 := I.rs1
  have hnrec := I.nrec
  have hr3 := I.r3
  have hg2 := I.g2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_f2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.prot (S.key r) = true → 1 ≤ (eff S o s a).opc h r → S.fit (S.tgt r) = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hf2 := I.f2
  have hf3 := I.f3
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_f3 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.prot (S.key r) = true → (eff S o s a).apO h r = true → S.fit (S.tgt r) = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hf3 := I.f3
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_akf (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → (eff S o s a).apN h r = true → (eff S o s a).kf q = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hakf := I.akf
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_nkf (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → 1 ≤ (eff S o s a).npc h r → (eff S o s a).kf q = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hnkf := I.nkf
  have hakf := I.akf
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

end Lc
