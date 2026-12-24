import Model.PH.Defs
import Model.PA.Main
import Model.PG.C
/-! The question is legal, and costs at most one guess. -/
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
variable {U : Setup} {E : Env} {s : World} {h : VH} {cap : Caps}

theorem good_facts (U : Setup) (d : Nat) : (U.good d).Nodup ∧ (U.com d).f < (U.good d).length ∧ ∀ i ∈ U.good d, i.val < 128 := by
  have inj : ∀ a b : Fin 128, oldId a = oldId b → a = b := fun a b e => Fin.ext (congrArg (fun x : Id => x.val) e)
  have nd : (U.com d).parties.Nodup := (List.nodup_finRange 128).sublist List.filter_sublist
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · exact List.Pairwise.map oldId (fun a b ne e => ne (inj a b e)) (nd.sublist List.filter_sublist)
  · obtain ⟨a1, a2, a3, a4⟩ := U.fit d
    have l : (U.com d).parties.length = (U.com d).N := by
      have : ∀ N, N ≤ 128 → ((List.finRange 128).filter fun i : Fin 128 => decide (i.val < N)).length = N := by decide +kernel
      exact this _ a3
    have c := List.length_eq_countP_add_countP (U.com d).cor (l := (U.com d).parties)
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at c
    unfold Setup.good Cmt.f at *
    rw [List.length_map]
    have e : ((U.com d).parties.filter fun i => !(U.com d).cor i) = (U.com d).parties.filter fun a => decide ¬(U.com d).cor a = true :=
      List.filter_congr fun a _ => by cases (U.com d).cor a <;> rfl
    rw [e]; omega
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hi; exact a.isLt

theorem safe_guessedC (I : Inv U E s h cap) (o) : Safe E cap (guessedC U o s) h (Wins cap) := by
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
  have g := I.general
  obtain ⟨nd, len, lt⟩ := good_facts U o.1.1
  refine safe_askBit ⟨g.1, g.2.1, g.2.2, m, j, _, d, st, rt, fun _ => ⟨rfl, U.par rm.hd, I.1.par g1, ?_, len, nd, fun a ha => ⟨lt a ha, ?_⟩⟩⟩
    (I.index hr hk hp)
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
end E2E.PA

namespace E2E
open Skel PA Classical
theorem hopA3 (U : Setup) (cap : Caps) (E : Env) (S : Sys VQ VA) (hS : Sane E cap S) (A) :
    ((prog U cap false A (guessedC U) E).out S).Pr id ≤
      Skel.lsum (List.range cap.kg) fun j => wonAt E cap S j (prog U cap false A (guessedC U) E) :=
  Safe.pr_le hS ((Safe.via (E := E) (cap := cap) (I := fun s h => Inv U E s h cap)
    (fun _ _ q I => safe_ctrl false I q) (A E) {} [] inv_init).bind fun r _ I => safe_guessedC I r.1)
theorem guessedC_bud (U : Setup) (a b g : Nat) (o) (s : World) : Prog.Budget (PG.cv a b g) (guessedC U o s) g := by
  unfold guessedC
  split
  · split
    · exact PG.bud_ite (fun _ => PG.askBit_bud _ _) fun _ => trivial
    · trivial
  · trivial
end E2E
