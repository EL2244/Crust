import LcInv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem pres_ob (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c q, (eff S o s a).batch h c = some q → S.tgt q = c ∧ 3 ≤ (eff S o s a).npc h q ∧ (eff S o s a).recd h c = some (S.key q) ∧ ((eff S o s a).share h c = some q ∨ (eff S o s a).lost h q = true) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hob := I.ob
  have hsh1 := I.sh1
  have hrqb := I.rqb
  have hg2 := I.g2
  have hrule1 := W.rule1
  have hrk := I.rk
  have hu2 := I.u2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_oo (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → (eff S o s a).oal h r = true → 3 ≤ (eff S o s a).npc h q ∧ (eff S o s a).recd h (S.tgt q) = some (S.key q) ∧ ((eff S o s a).share h (S.tgt q) = some q ∨ (eff S o s a).lost h q = true) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hoo := I.oo
  have hsh1 := I.sh1
  have hrqo := I.rqo
  have hg2o := I.g2o
  have hrule1 := W.rule1
  have hrk := I.rk
  have hu2 := I.u2
  have hsd_some := @sd_some H D K R _ _ _ _ S
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_rqb (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, 1 ≤ (eff S o s a).rpc h c → (eff S o s a).batch h c = none := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrqb := I.rqb
  have hr0 := I.r0
  have hsh1 := I.sh1
  have hu2 := I.u2
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind

theorem pres_rqo (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → 1 ≤ (eff S o s a).rpc h (S.tgt q) → (eff S o s a).oal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrqo := I.rqo
  have hr0 := I.r0
  have hsh1 := I.sh1
  have hu2 := I.u2
  have hrule1 := W.rule1
  have hkeySrc := W.keySrc
  have hsd_some := @sd_some H D K R _ _ _ _ S
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind

theorem pres_rqn (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.src r ≠ none → 1 ≤ (eff S o s a).rpc h (S.tgt r) → (eff S o s a).nal h r = false ∧ (eff S o s a).apN h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrqn := I.rqn
  have hr0 := I.r0
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, below] at * <;> grind

theorem pres_rqg (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    o.lose = false → ∀ h r, 1 ≤ (eff S o s a).rpc h (S.tgt r) → (eff S o s a).nal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrqg := I.rqg
  have hrqn := I.rqn
  have hr0 := I.r0
  have he1 := I.e1
  have hlz := I.lz
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_rqh (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, 2 ≤ (eff S o s a).rpc h (S.tgt r) → (eff S o s a).nal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrqh := I.rqh
  have hrqg := I.rqg
  have hr2 := I.r2
  have hlz := I.lz
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

end Lc
