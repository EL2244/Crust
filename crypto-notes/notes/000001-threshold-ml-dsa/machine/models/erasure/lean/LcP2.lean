import LcInv
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Lc
variable {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
variable {S : Setting H D K R} {o : Opts}

theorem pres_kr (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, 3 ≤ (eff S o s a).npc h r → (eff S o s a).keys h (S.tgt r) = true → (eff S o s a).recd h (S.tgt r) = some (S.key r) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hkr := I.kr
  have hnrec := I.nrec
  have hr2 := I.r2
  have hg2 := I.g2
  have hsh1 := I.sh1
  have hkn := I.kn
  have hrule1 := W.rule1
  have hrk := I.rk
  have hu2 := I.u2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_kn (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, S.src r ≠ none → 1 ≤ (eff S o s a).npc h r → (eff S o s a).keys h (S.tgt r) = true → (eff S o s a).recd h (S.tgt r) = some (S.key r) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hkn := I.kn
  have harec := I.arec
  have hr2 := I.r2
  have hg2 := I.g2
  have hrule1 := W.rule1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_u2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r r', 3 ≤ (eff S o s a).npc h r → 3 ≤ (eff S o s a).npc h r' → S.tgt r = S.tgt r' → S.key r = S.key r' := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hu2 := I.u2
  have hkr := I.kr
  have hnrec := I.nrec
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> first | grind | (rename_i h r W; by_cases hs : S.src r = none <;> grind)

theorem pres_u1 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r r', 3 ≤ (eff S o s a).npc h r → 3 ≤ (eff S o s a).npc h r' → S.tgt r = S.tgt r' → (eff S o s a).lost h r = false → (eff S o s a).lost h r' = false → r = r' := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hu1 := I.u1
  have he1 := I.e1
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_rk (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c k, (eff S o s a).recd h c = some k → ∃ r0, S.tgt r0 = c ∧ S.key r0 = k ∧ (S.src r0 = none → 3 ≤ (eff S o s a).npc h r0) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hrk := I.rk
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_g2 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, (eff S o s a).gpc h c = 2 → (eff S o s a).keys h c = false ∧ (eff S o s a).share h c = none ∧ (eff S o s a).res h c = none ∧ (eff S o s a).batch h c = none := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hg2 := I.g2
  have hob := I.ob
  have hlz := I.lz
  clear I W
  have hoptbatch : ∀ h c, s.batch h c = none ∨ ∃ q, s.batch h c = some q := fun h c => by cases s.batch h c <;> simp
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_g2n (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r, (eff S o s a).gpc h (S.tgt r) = 2 → (eff S o s a).nal h r = false ∧ (eff S o s a).apN h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hg2n := I.g2n
  have hg2 := I.g2
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_g2o (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h r q, S.src r = some q → (eff S o s a).gpc h (S.tgt q) = 2 → (eff S o s a).oal h r = false := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hg2o := I.g2o
  have hg2 := I.g2
  have hoo := I.oo
  have hlz := I.lz
  have hsd_some := @sd_some H D K R _ _ _ _ S
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false] at * <;> grind

theorem pres_c4 (W : S.WF) (P : o.Primary) {s : St H D K R} {a : Act H D K R} (I : Inv S o s) (g : guard S o s a) :
    ∀ h c, (eff S o s a).adv h c = true → (eff S o s a).share h c ≠ none → (eff S o s a).cap h c = true := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := P
  have hc4 := I.c4
  clear I W
  cases a <;> simp only [eff, guard, writeOK, up2, endOn, endAgain, endToward, putFile, crashH, eraseKeys, eraseShare, p4, Bool.false_eq_true, if_false, hasSecret] at * <;> grind

end Lc
