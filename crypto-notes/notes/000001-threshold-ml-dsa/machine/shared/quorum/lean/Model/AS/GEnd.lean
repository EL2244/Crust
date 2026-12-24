import Model.AS.GDefs
import Model.AL.Main
import Model.AG.Chain
import Model.AB.Stmt
import Model.PH.Legal
/-! The question is legal; the chain below the sealed layer. -/
namespace E2E.AS.Gu
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD E2E.AL E2E.AG E2E.PA
variable {U : Setup} {E : Env} {nC : Nat} {cap : Caps} {s : World} {g : VHA}

theorem safe_guessedA (I : P.Inv U E s (flat g) cap) (o N) :
    SafeA .one E nC cap (liftA N (guessedA o U s)) g fun x g' => x = true → ∃ j, j < cap.kg ∧ WonG j g' := by
  unfold guessedA; split
  · intro x; cases x
  rename_i cor
  unfold guessedC
  split
  case h_2 => intro x; cases x
  rename_i dk e3
  split
  case h_2 => intro x; cases x
  rename_i n e
  rcases Classical.em (AllHold U s o.1.1 dk) with all | all
  case inr => rw [if_neg all]; intro x; cases x
  rw [if_pos all]
  obtain ⟨r, e4, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨hn, e5, _⟩ := List.idxOf?_eq_some_iff.1 e2
  have hr : s.runs[n]? = some r := List.getElem?_eq_some_iff.2 ⟨hn, e5⟩
  obtain ⟨m, j, d, st⟩ := I.1.disk _ _ e3
  obtain ⟨dk', rm, cs, f1, _, g1, g2, g3, _, side, n', r', f2, f3, rt, hk, i, c, hp⟩ := I.1.diskFact st
  rw [e3] at f1; cases f1
  rw [e4] at f2; cases f2
  cases (List.getElem?_inj hn I.1.nodup).1 (hr.trans f3.symm)
  have y := I.general
  obtain ⟨nd, len, lt⟩ := good_facts U o.1.1
  unfold askBit liftA
  refine And.intro ⟨⟨y.1, y.2.1, y.2.2, m, j, _, d, st, rt, fun _ => ⟨rfl, U.par rm.hd, I.1.par g1, ?_, len, nd, fun a ha => ⟨lt a ha, ?_⟩⟩⟩,
    fun m1 j1 k1 d1 st1 => ?_⟩ fun a ha => ?_
  · show (U.com o.1.1).f = if rm.hd.kind = .reshare then (U.com rm.hd.newDesc).f else (U.com rm.hd.desc).f
    rcases side with ⟨x, y, _⟩ | ⟨x, y, _⟩
    · rw [x, y]; rfl
    · rw [x, y]; rfl
  · obtain ⟨d1, a1, a2, a3⟩ := all a ha
    obtain ⟨m1, j1, dd, st1⟩ := I.1.disk _ _ a1
    obtain ⟨d2, r1, cs1, b1, _, b2, b3, b4, _, side1, _⟩ := I.1.diskFact st1
    rw [a1] at b1; cases b1
    rw [a2, g2] at b3
    obtain ⟨x1, x2, x3, x4⟩ := Name.at.inj b3
    have er : r1 = rm := by cases r1; cases rm; simp only [Rid.mk.injEq]; exact ⟨x1.symm, x2.symm, x3.symm⟩
    subst er
    cases (List.getElem?_inj (List.getElem?_eq_some_iff.1 g1).1 I.1.nodup).1 (g1.trans b2.symm)
    have l := lt a ha
    refine ⟨j1, ?_, ?_⟩
    · rcases side1 with ⟨_, _, y, _⟩ | ⟨_, _, y, _⟩ <;> rw [y] <;> simp only [oldId, newId, atId, Fin.val_ofNat] <;> omega
    · rw [g3, x4, ← b4, ← a3]; exact st1
  · obtain ⟨_, r1, _, _, _, b2, _, _, _, side1, _⟩ := I.1.diskFact st1
    refine ⟨_, I.1.par b2, ?_⟩
    rcases side1 with ⟨_, x, y, _⟩ | ⟨_, x, y, _⟩
    · rw [y, par_C_old, ← x, Cmt.bad, Bool.eq_false_iff.2 cor, Bool.and_false]
    · rw [y, par_C_new, ← x, Cmt.bad, Bool.eq_false_iff.2 cor, Bool.and_false]
  · rcases a with (_ | _ | _ | b | _) | _
    case a.bit => intro hb; cases hb; exact I.index hr hk hp
    all_goals exact fun b _ => b.elim
theorem guessedA_bud {c : VQ → Nat} (h : ∀ n p x, c (.guess n p x) = 0) (o U s) : Budget c (guessedA o U s) 0 := by
  unfold guessedA guessedC
  refine PG.bud_ite (fun _ => trivial) fun _ => ?_
  split
  · split
    · exact PG.bud_ite (fun _ => (PG.askBit_bud _ _).mono (Nat.le_of_eq (h ..))) fun _ => trivial
    · trivial
  · trivial
attribute [local irreducible] progA AW.succFS succ3 vaultSysA valA envLaw in
theorem guess_of (e : StmtEA (AB.engV AB.theX)) (bg : StmtBG) (bh : StmtBH) (w : AW.StmtWN) (two : AW.StTwo) : StmtGuess simG := by
  intro U nC cap A qH qM hU hA
  have b : ∀ j E, Budget AW.QS.isHash (simG E j (progA U cap false A guessedA E)) (qH + 384 * qM + 6) ∧
      Budget AW.QS.isMsg (simG E j (progA U cap false A guessedA E)) (8 * qM + 64) := fun j E =>
    have d := bh AB.theX E j _ _ _ _
      (progA_bud cost_hash (by decide) U cap false E A _ (guessedA_bud fun _ _ _ => rfl) (hA E).1 (hA E).2)
      (progA_bud cost_msg (by decide) U cap false E A _ (guessedA_bud fun _ _ _ => rfl) (hA E).1 (hA E).2)
    ⟨d.1.mono (by omega), d.2.mono (by omega)⟩
  refine ⟨fun j E => two _ _ E _ _ _ (b j E).1 (b j E).2,
    fun j => envLaw.E fun E => AW.succFS cap.run E cap.blk (finishN .one E) (simG E j (progA U cap false A guessedA E)), arM ?_,
    fun j => plus_const _ (PF2.poolLoss_nonneg ..) fun E => w _ .one E _ _ _ _ End.one_ok (b j E).1 (b j E).2⟩
  rw [← E_lsum]
  unfold playA
  exact plus_const _ (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) fun E =>
    arL (hopA_of hU false A _ _ (hopA1A .one E nC cap) fun o _ _ I => safe_guessedA I.inv o _) (e .one E nC cap _ _ _)
      (Rat.le_trans (valA_sum _ _ _ _ _ WonG cap.kg (fun _ h => h) _) (lsum_le fun j _ => bg _ E nC cap j _ _))

end E2E.AS.Gu
