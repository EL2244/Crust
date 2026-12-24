import Model.AM.ToVB
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD.UB E2E.AB
open E2E.PE (mem_hon IsPass)
attribute [local irreducible] unifT tab Par.step adv FitS KeysCons hidK stored extS zeroN

theorem true_act {s : ZS} {z : VS} {H : Id → Sec} {y : RunIn} (r : RelZ { s with md := some (some H) } z)
    (ky : ∀ w u, blankT u = blankT s.t → KeyOn (adv s.R s.t y (s.R.step w u y).1) z.2.key) (m : s.mode y = some (some H)) :
    Dom RelZ ((drawZ s y).bind fun u => someD (actZ s y u)) (bodyV z y) := by
  obtain ⟨R, v, t, md, O⟩ := s
  obtain ⟨⟨R', v', t', cz, mz, A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, -, f⟩ := r
  dsimp only at e1 e2 e3; subst R' v' t'
  have kp := f.kappa ok
  obtain ⟨rfl, f2, f3, f4, f5, f6, f7⟩ := f
  dsimp only at ok k hon ky f2 f3 f4 f5 f6 f7 kp
  have e := blankT_rekey t fun j => ((Par.keyAt t j).sub (H j)).vec
  have ky := ky v _ e
  have jk := fun j => join_keep (R := R) (w := v) e y (j := j)
  have hon' := hon_blank (adv_blank (R := R) (w := v) e y).symm (hon_adv (hon_blank e hon) y)
  rw [bodyV, go_eq e.symm _ _ (.inr (if c : Par.actor y ∈ R.S then .inr fun J a => by
    obtain ⟨J', b, rfl⟩ := Option.map_eq_some_iff.1 a
    simp only [keys]
    rw [← f4 _ (mem_hon.2 ⟨c, hon _ J' b⟩), ← f5 _ (ok.S_old _ c)]
    exact congrArg Sec.vec (secx (fun n => by simp only [Sec.sub]; grind) fun n => by simp only [Sec.sub]; grind) else .inl c)), adv_blank e]
  simp only [drawZ, ZS.First, actZ, m, f2, _root_.not_true, and_false, if_false, Option.some.injEq, exists_eq_left', ZS.ans]
  generalize (R.step v _ y).1 = o at ky jk hon'
  generalize adv R t y o = u at ky jk hon'
  have jn : Joined R u := fun j hj => (jk j (f2 j hj)).symm ▸ f2 j hj
  have k4 : ∀ j ∈ R.hon R.S, hr.K j = Par.keyAt u j := fun j hj => by
    rw [f4 j hj, Par.keyAt, Par.keyAt, jk j (f2 j (PR.hon_places hj))]
  have al : ∀ j ∈ R.hon R.places, ((blankT u).join j).isSome := fun j hj => (blank_some (blank_blank u) j).trans (jn j hj)
  intro F F' le nn
  cases o with
  | pass o cs x =>
    by_cases a : Par.actor y ∈ R.hon R.N
    case neg => simp only [a, and_false, false_and, if_false, someD, E_bind, E_zero_dist, E_zero]; exact E_nonneg _ nn
    have a' : 128 ≤ (Par.actor y).val := (ok.N_ok k).2.2.1 _ (mem_hon.1 a).1
    simp only [passV, LR.All, LR.side, k, if_true, a, jn, and_true, true_and, Option.some.injEq, Bool.true_eq_false, reduceCtorEq, if_false,
      f6, kp]
    rw [if_neg (c := ¬ _) fun n => n al]
    cases O with
    | some g =>
      simp only [reduceCtorEq, false_and, if_false, Option.isSome_some, if_true, E_bind, E_pure, Option.getD_some]
      split
      · rename_i c
        rw [if_pos (test_wide ok k (f7 g rfl).1 (fun j hj => ((f7 g rfl).2 j hj).1) c), someD, E_pure, E_pure, ((f7 g rfl).2 _ a').1]
        exact le _ _ _ ⟨ok, k, hon', rfl, rfl, rfl, ky, rfl, jn, f3, k4, f5, f6, f7⟩
      · exact dom_zero _ F F' le nn
    | none =>
      rw [if_pos ⟨rfl, _, _, _, rfl⟩]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, E_bind, E_map, Option.getD_none]
      refine E_mono _ fun q => ?_
      have xo : R.outAt v (blankT u) [] = R.outAt v u cs := funext fun j => by rw [(blank_reads R u).2.1, PR.outAt_eq k, PR.outAt_eq k]
      have eo : ∀ j : Id, 128 ≤ j.val → (fixedR (⟨R, v, blankT u, cz, some true, A, lead, Fz⟩, hr) q).2.O j =
          (extS (R.hon R.N) (R.outAt v u cs) j).add (hidN R t q H j) := fun j hj => by
        simp only [fixedR, LR.ext, LR.side, k, if_true, xo, kp, hidN, if_neg (show ¬ j.val < 128 by omega)]
        refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add] <;> grind
      split
      · rename_i c
        rw [if_pos (test_wide ok k (consN_first ok k c) eo c), someD, E_pure, E_pure, eo _ a']
        refine le _ _ _ ⟨ok, k, hon', rfl, rfl, rfl, ky, rfl, jn, f3, k4, fun j hj => ?_, rfl, fun g b => ?_⟩
        · simp only [fixedR, LR.fixR, hidN, if_pos hj]; exact f5 j hj
        · cases b
          refine ⟨consN_first ok k c, fun j hj => ⟨eo j hj, ?_⟩⟩
          simp only [fixedR, LR.fixR, LR.ext, LR.side, k, if_true, xo, if_neg (show ¬ j.val < 128 by omega)]
          refine secx (fun n => ?_) fun n => ?_ <;> simp only [Sec.add, Sec.sub] <;> grind
      · exact dom_zero _ F F' le nn
  | _ =>
    rw [if_neg fun n => nomatch n.2]
    simp only [E_bind, E_pure, someD]
    exact le _ _ _ ⟨ok, k, hon', rfl, rfl, rfl, ky, rfl, jn, f3, k4, f5, f6, f7⟩
theorem false_act {s : ZS} {z : VS} {y : RunIn} (r : RelZ { s with md := some none } z)
    (ky : KeyOn (adv s.R s.t y (s.R.step s.v s.t y).1) z.2.key) (m : s.mode y = some none) :
    Dom RelZ ((drawZ s y).bind fun u => someD (actZ s y u)) (bodyV z y) := by
  obtain ⟨R, v, t, md, O⟩ := s
  obtain ⟨⟨R', v', t', cz, mz, A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, k0, f⟩ := r
  dsimp only at e1 e2 e3; subst R' v' t'
  obtain rfl : mz = some false := f
  dsimp only at ok k hon ky k0
  have hon' := hon_adv (ω := v) hon y
  rw [← hopAdv] at ky
  rw [bodyV, go_eq (u := t) rfl _ _ (.inr (.inr (by exact k0 _)))]
  intro F F' le nn
  simp only [drawZ, ZS.First, actZ, m, Option.some.injEq, reduceCtorEq, false_and, exists_false, and_false, if_false, E_bind, E_pure]
  split
  · exact dom_zero _ F F' le nn
  generalize R.step v t y = q at ky hon'
  obtain ⟨o, u⟩ := q
  split
  · exact dom_zero _ F F' le nn
  rename_i c
  have g : RelZ ⟨R, v, u, some none, O⟩ (⟨R, v, blankT u, cz, some false, A, lead, Fz⟩, hr) := ⟨ok, k, hon', rfl, rfl, rfl, ky, rfl⟩
  cases o with
  | pass o cs x =>
    have c := byContradiction fun n => c ⟨⟨_, _, _, rfl⟩, n⟩
    simp only [passV, LR.All, LR.side, k, if_true]
    rw [if_neg fun n => n ⟨fun j hj => (blank_some (blank_blank u) j).trans (c.1 j hj), c.2⟩]
    exact dom_pure g F F' le nn
  | _ => exact dom_pure g F F' le nn
theorem RelZ.act {s : ZS} {z : VS} (r : RelZ s z) (y : RunIn) : Dom RelZ ((drawZ s y).bind fun u => someD (actZ s y u)) (actV lawV z y) := by
  obtain ⟨k1, k2⟩ := key_load r.et r.key y
  obtain ⟨R, v, t, md, O⟩ := s
  obtain ⟨⟨R', v', t', cz, mz, A, lead, Fz⟩, hr⟩ := z
  obtain ⟨ok, k, hon, e1, e2, e3, -, f⟩ := r
  dsimp only at e1 e2 e3; subst R' v' t'
  dsimp only at ok k hon f k1 k2
  obtain _ | _ | H := md
  · obtain ⟨rfl, rfl, rfl⟩ := f
    have go := go_eq (b := ⟨R, v, blankT t, none, none, A, lead, Fz⟩) (blank_blank t).symm (fun _ => .nil) y (.inr (.inr fun J a => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a; rfl))
    have tn : LR.Turn ⟨R, v, blankT t, none, none, A, lead, Fz⟩ y ↔ ∃ j, 2 ≤ ((R.step v (blankT t) y).2.tr j).length := by
      rw [LR.Turn, go]; exact ⟨fun a => a.2.2, fun a => ⟨k, rfl, a⟩⟩
    by_cases two : ∃ j, 2 ≤ ((R.step v (blankT t) y).2.tr j).length
    · have m : ZS.mode ⟨R, v, t, none, none⟩ y = some (if KeysCons R t then some (hidK R t) else none) := by
        simp only [ZS.mode, Option.orElse_none, if_pos two]
      by_cases jn : Joined R t
      case neg =>
        intro F F' _ nn
        simp only [actZ, m, jn, Option.isSome_some, not_false_eq_true, and_self, if_true, someD, E_bind, E_zero_dist, E_zero]
        exact E_nonneg _ nn
      rw [actV_eq fun a => a.2 fun j hj => (blank_some (blank_blank t) j).trans (jn j hj), load_eq, mode, if_neg fun n => n (tn.2 two)]
      generalize (load _ y).2.key = ky at k1 k2
      have e : ∀ j ∈ R.hon R.S, (ky j).sec = Par.keyAt t j := fun j hj => by
        obtain ⟨J, a⟩ := Option.isSome_iff_exists.1 (jn j (PR.hon_places hj))
        rw [k1 j J a, Par.keyAt, a]; rfl
      have e1 : extS (R.hon R.S) (fun j => (ky j).sec) = extS (R.hon R.S) (Par.keyAt t) := funext fun j => by
        unfold extS
        exact secx (fun n => interp_congr (fun d hd => by simp only [e d hd]) _) fun n => interp_congr (fun d hd => by simp only [e d hd]) _
      have e2 : secOf (R.hon R.S) (fun j => (ky j).sec) = secOf (R.hon R.S) (Par.keyAt t) :=
        secx (fun n => interp_congr (fun d hd => by simp only [e d hd]) _) fun n => interp_congr (fun d hd => by simp only [e d hd]) _
      have pt : ∀ j ∈ R.hon R.S, extS (R.hon R.S) (Par.keyAt t) j = Par.keyAt t j := fun j hj => by
        unfold extS; exact secx (fun n => interp_pt (honS_facts ok big_P).1 _ hj) fun n => interp_pt (honS_facts ok big_q).1 _ hj
      dsimp only
      rw [e1, e2]
      by_cases kc : KeysCons R t
      · have ft := fit_ext ok (by unfold KeysCons at kc; exact kc)
        rw [if_pos ft]
        exact true_act (H := hidK R t) ⟨ok, k, hon, rfl, rfl, rfl, k1, rfl, jn, ⟨_, ft, rfl⟩, pt,
          fun j hj => by unfold hidK; exact (if_pos hj).symm, rfl, nofun⟩ (k2 R) (m.trans (by rw [if_pos kc]))
      · have s : R.hon R.S ⊆ olds := fun j hj => mem_olds.2 (ok.S_old j (mem_hon.1 hj).1)
        rw [if_neg fun ft => kc (by
          unfold FitS at ft; unfold KeysCons
          exact ⟨fun n => ((ft.1 n).subset s).cons.congr fun j hj => by rw [pt j hj],
            fun n => ((ft.2 n).subset s).cons.congr fun j hj => by rw [pt j hj]⟩)]
        exact false_act ⟨ok, k, hon, rfl, rfl, rfl, k1, rfl⟩ (k2 R v t rfl) (m.trans (by rw [if_neg kc]))
    · have m : ZS.mode ⟨R, v, t, none, none⟩ y = none := by simp only [ZS.mode, Option.orElse_none, if_neg two]
      rw [actV_eq fun a => two (tn.1 a.1), load_eq, mode, if_pos fun a => two (tn.1 a), bodyV]
      have ky := k2 R v _ (blank_blank t)
      have hon' := hon_blank (adv_blank (R := R) (w := v) (blank_blank t) y).symm (hon_adv (hon_blank (blank_blank t) hon) y)
      rw [adv_blank (blank_blank t)] at go
      rw [show LR.go _ (keys _) y = _ from go]
      intro F F' le nn
      simp only [drawZ, ZS.First, actZ, m, reduceCtorEq, false_and, exists_false, and_false, if_false, E_bind, E_pure, Option.isSome_none,
        Bool.false_eq_true]
      generalize (R.step v (blankT t) y).1 = o at ky hon'
      split
      · exact dom_zero _ F F' le nn
      rename_i c
      cases o with
      | pass o cs x => exact absurd ⟨_, _, _, rfl⟩ c
      | _ => exact dom_pure ⟨ok, k, hon', rfl, rfl, rfl, ky, rfl, rfl, rfl⟩ F F' le nn
  · obtain rfl : mz = some false := f
    rw [actV_eq (by exact fun a => nomatch a.1.2.1), load_eq, mode, if_pos (by exact fun a => nomatch a.2.1)]
    exact false_act ⟨ok, k, hon, rfl, rfl, rfl, k1, rfl⟩ (k2 R v t rfl) rfl
  · obtain ⟨rfl, f2, f3, f4, f5, f6, f7⟩ := f
    rw [actV_eq (by exact fun a => nomatch a.1.2.1), load_eq, mode, if_pos (by exact fun a => nomatch a.2.1)]
    exact true_act (H := H) ⟨ok, k, hon, rfl, rfl, rfl, k1, rfl, f2, f3, f4, f5, f6, f7⟩ (k2 R) rfl

def RelT : TS → Option VS → Prop
  | none, none => True
  | some (.inl s), some z => RelK s z
  | some (.inr s), some z => RelZ s z
  | _, _ => False
theorem step_toV (X : Explain) (s : TS) (z : Option VS) (q : NQ) (r : RelT s z) : Dom RelT (stT X s q) (stV X z q) := by
  intro F F' le nn
  obtain _ | s | s := s <;> obtain _ | z := z <;> (try exact r.elim) <;> cases q <;> (try exact dom_zero _ F F' le nn)
  · simp only [stT, stV, startV]
    split
    · rename_i ok
      simp only [E_map]
      refine E_mono _ fun v => le _ _ _ ?_
      split
      · exact ⟨ok, ‹_›, nofun, rfl, rfl, rfl, nofun, rfl, rfl, rfl⟩
      · exact ⟨ok, ‹_›, nofun, rfl, rfl, rfl, rfl, rfl⟩
    · exact dom_zero _ F F' le nn
  · rename_i x
    have := RelK.act r x (fun y => F (.out y.1, some (.inl y.2))) (fun y => F' (.out y.1, some y.2)) (fun _ _ _ a => le _ _ _ a) fun _ => nn _
    simp only [stT, stV, E_map, E_bind] at this ⊢
    refine Rat.le_trans (le_of_eq' (E_congr _ fun y => ?_)) this
    cases actS s x fun _ c0 a => fixS s.1 c0 a y.1 y.2 <;> simp only [someD, E_pure, E_zero_dist]
  · rename_i i
    simp only [stT, stV]
    split
    · rename_i c
      rw [if_pos (show CanV z.1 i by rw [CanV, r.eR]; exact c), (RelK.corruption r c).1]
      exact dom_pure (by exact (RelK.corruption r c).2) F F' le nn
    · exact dom_zero _ F F' le nn
  · rename_i x
    have := RelZ.act r x (fun y => F (.out y.1, some (.inr y.2))) (fun y => F' (.out y.1, some y.2)) (fun _ _ _ a => le _ _ _ a) fun _ => nn _
    simp only [stT, stV, E_map, E_bind] at this ⊢
    refine Rat.le_trans (le_of_eq' (E_congr _ fun y => ?_)) this
    cases actZ s x y <;> simp only [someD, E_pure, E_zero_dist]
  · rename_i i
    simp only [stT, stV]
    split
    · rename_i c
      rw [if_pos (show CanV z.1 i by rw [CanV, r.eR]; exact c), (RelZ.corruption r c).1]
      exact dom_pure (by exact (RelZ.corruption r c).2) F F' le nn
    · exact dom_zero _ F F' le nn
theorem toV : SysDom 1 engS (engV moves) := fun α T g hg => by
  simp only [Prog.out, E_map, E_bind, Rat.one_mul]
  show (Dist.pure none).E (fun s => (T.run (stT moves) s).E fun r => g r.1) ≤ (Dist.pure none).E fun s => (T.run (stV moves) s).E fun r => g r.1
  rw [E_pure, E_pure]; exact run_dom (step_toV moves) hg T trivial

end E2E.AD
