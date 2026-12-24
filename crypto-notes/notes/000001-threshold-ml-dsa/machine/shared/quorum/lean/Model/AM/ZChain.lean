import Model.AM.ZAct
set_option linter.unusedSectionVars false
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB E2E.AD.MR
open E2E.PE (mem_hon Inv step_le IsPass PMach)
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' view tab Par.step unifT amtE amtF hidK FitS KeysCons
variable {R₀ R : Par} {ω v : Om} {t : RunSt} {H : Id → Sec} {p : Bool}

abbrev Md := Option (Option (Id → Sec))
def MdOk (R : Par) (t : RunSt) (p : Bool) : Md → Prop
  | none => (∀ j, (t.tr j).length < 2) ∧ p = false
  | some none => True
  | some (some H) => ∃ κ, ShapeZ R t H κ p
def Rel (R : Par) (t : RunSt) (ω v : Om) (p : Bool) : Md → Prop
  | none => LinkZ R t ω v (fun _ => .zero) False
  | some none => v = ω
  | some (some H) => LinkZ R t ω v H (p = true)
def HoldsZ (R : Par) (t : RunSt) (ω : Om) (p : Bool) (md : Md) (O : Option (Id → Sec)) : Prop :=
  O.isSome = p ∧ ∀ H g, md = some (some H) → O = some g → ∀ j ∈ R.hon R.N, ∀ cs, g j = R.outAt ω t cs j
noncomputable def endZ (s : ZS) : Om := match s.md with | some (some _) => plus (amtE s.R s.t) s.v | _ => s.v
theorem out_le (k : R.kind = .reshare) {t' κ} (s : ShapeZ R t H κ p) (le : PE.Le t t') {j} (hj : j ∈ R.hon R.N) (cs) :
    R.outAt ω t' cs j = R.outAt ω t cs j := by
  have a := s.jn j (FB.hon_mono (FB.N_places R) hj)
  obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 a.1
  obtain ⟨r, z⟩ := le.tr j
  have : (t'.tr j).headD .nil = (t.tr j).headD .nil := by rw [← z]; cases x : t.tr j; rw [x] at a; cases a.2; rfl
  have d1 : PR.delP (t'.tr j) = PR.delP (t.tr j) := by funext b c; simp only [PR.delP, this]
  have d2 : PR.delQ (t'.tr j) = PR.delQ (t.tr j) := by funext b c; simp only [PR.delQ, this]
  simp only [PR.outAt_eq k, PR.shP, PR.shQ, PE.viewAt_eq e, PE.viewAt_eq (le.join j J e), d1, d2]
theorem act_true (h : R.Ok) (k : R.kind = .reshare) (hi : Inv R ω t) {κ y u md O} (s : ShapeZ R t H κ p) (nb : ¬ BadNow (R, ω, t) y)
    (m : ZS.mode ⟨R, v, t, md, O⟩ y = some (some H)) (ho : HoldsZ R t ω p (some (some H)) O) {p' H'}
    (e : (p', H') = if IsPass (R.step ω t y).1 ∧ p = false then (true, hidN R t u H) else (p, H))
    (L : LinkZ R (R.step ω t y).2 ω v H' (p' = true)) : ∃ O', HoldsZ R (R.step ω t y).2 ω p' (some (some H')) O' ∧
      actZ ⟨R, v, t, md, O⟩ y u = some ((R.step ω t y).1, ⟨R, v, (R.step ω t y).2, some (some H'), O'⟩) := by
  have le := step_le hi ω y
  have eS : ∀ j ∈ R.S, H' j = H j := fun j hj => by split at e <;> cases e; exact if_pos (h.S_old j hj); rfl
  obtain ⟨o', q⟩ := step_Z k hi y L (fun j => ((Par.keyAt t j).sub (H j)).vec) fun j J a b _ => by
    constructor <;> intro n hn <;> simp only [Sec.vec, Sec.sub, Par.keyAt, a, Option.map_some, Option.getD_some, Vec.sec, getD_tab, if_pos hn,
      eS j b] <;> grind
  have keep : HoldsZ R (R.step ω t y).2 ω p (some (some H)) O := ⟨ho.1, fun _ g a b j hj cs => (ho.2 _ g a b j hj cs).trans (out_le k s le hj cs).symm⟩
  have ad := hopAdv R ω t y
  have jd : Joined R t := fun j hj => (s.jn j hj).1
  simp only [actZ, m, ZS.ans, q, jd, _root_.not_true, and_false, if_false]
  by_cases ps : IsPass (R.step ω t y).1
  · obtain ⟨o, cs, f, x⟩ := ps
    have F := pass_test h k hi s x nb
    have gd := pass_guard k hi ⟨o, cs, f, x⟩
    obtain ⟨i, r, J, rfl, hJ, nS, _, e1, e2, _, e4⟩ := PR.pass_case k x
    have iN : i ∈ R.hon R.N := gd.2
    have eo : o = R.outAt ω (R.step ω t (.reply i r)).2 cs i := by rw [← PR.out_eq k, e4, e1, PE.viewAt_eq (e2 ▸ hJ)]
    have ad' : adv R t (.reply i r) (.pass o' cs f) = (R.step ω t (.reply i r)).2 := by rw [ad, x]; simp only [adv, hJ]
    rw [x] at e ⊢
    simp only [PR.setOut, ad', Par.actor]
    generalize (R.step ω t (.reply i r)).2 = t' at *
    have eH : (if O.isSome then H else hidN R t u H) = H' ∧ p' = true := by
      rw [ho.1]; cases p
      · rw [if_pos ⟨⟨_, _, _, rfl⟩, rfl⟩] at e; cases e; exact ⟨rfl, rfl⟩
      · rw [if_neg nofun] at e; cases e; exact ⟨rfl, rfl⟩
    rw [eH.1]
    have tr : ∀ j ∈ R.hon R.N, ∀ c, O.getD (fun j => (extS (R.hon R.N) (R.outAt v t' cs) j).add (H' j)) j = R.outAt ω t' c j :=
      fun j hj c => by
      cases O with
      | some g => exact keep.2 _ g rfl rfl j hj c
      | none =>
        have M := L.mask eH.2 j hj ((t'.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩) (t'.tr j)
        have e' : H' j = ((R.kappa t).at R.cNew j).add (zeroN R u j) := by
          have := (h.N_ok k).2.2.1 j (mem_hon.1 hj).1
          rw [← eH.1]; exact if_neg (by omega)
        refine secx (fun n => ?_) fun n => ?_ <;> simp only [Option.getD_none, extS, Sec.add,
          interp_pt ((PR.ptsP h k).N.filter _) _ hj, interp_pt ((PR.ptsQ h k).N.filter _) _ hj, PR.outAt_eq k, Par.hon] <;> split
        · exact (M.1 n ‹_›).symm
        · rename_i c; simp only [e', Sec.add, Sec.at, zeroN, PR.kappa_p t c, if_neg c]; grind
        · exact (M.2 n ‹_›).symm
        · rename_i c; simp only [e', Sec.add, Sec.at, zeroN, PR.kappa_q t c, if_neg c]; grind
    generalize O.getD _ = G at tr
    refine ⟨some G, ⟨eH.2.symm, fun _ g _ b j hj c => by cases b; exact tr j hj c⟩, ?_⟩
    rw [if_pos ⟨⟨gd.1, iN⟩, by unfold FitS at F ⊢; exact ⟨fun n => (F.1 n).congr fun j hj => by simp only [tr j hj cs]; rfl,
      fun n => (F.2 n).congr fun j hj => by simp only [tr j hj cs]; rfl⟩⟩, tr i iN cs, eo]
  · rw [if_neg fun z => ps z.1] at e; cases e
    refine ⟨O, keep, ?_⟩
    rw [ad]
    generalize (R.step ω t y).1 = o at ps
    cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ ps
theorem act_false (k : R.kind = .reshare) (hi : Inv R v t) {y u md O} (m : ZS.mode ⟨R, v, t, md, O⟩ y = some none) (g : md = none → Joined R t) :
    actZ ⟨R, v, t, md, O⟩ y u = some ((R.step v t y).1, ⟨R, v, (R.step v t y).2, some none, O⟩) := by
  simp only [actZ, m]
  rw [if_neg fun z => z.2.2 (g z.1), if_neg fun z => z.2 (pass_guard k hi z.1)]

theorem chainZ (u : Raw) (m : List (RQ × EA)) {z md} (h : R.Ok) (k : R.kind = .reshare) (hi : Inv R ω t) (ok : MdOk R t p md)
    (e : runs ((realM R₀).step ω) (R, t) m = some z) (l : z.1.cOld.length = R.f) (l' : z.1.cNew.length = R.f') :
    ∃ v, Agree R.C v ω ∧ Rel R t ω v p md ∧ ∀ w O, HoldsZ R t ω p md O →
      ∃ s, runs ((idealZ R₀).step (w, u)) (some ⟨R, v, t, md, O⟩) m = some (some s) ∧ endZ s = ω := by
  have rf : ∀ C, Agree C ω ω := fun _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  induction m generalizing R t p md with
  | nil =>
    cases e
    obtain _ | _ | H := md
    · exact ⟨ω, rf _, link_short ok.1, fun _ _ _ => ⟨_, rfl, rfl⟩⟩
    · exact ⟨ω, rf _, rfl, fun _ _ _ => ⟨_, rfl, rfl⟩⟩
    · obtain ⟨κ, s⟩ := ok
      have M := link_end h k hi s l l'
      exact ⟨_, agree_trans (fun _ z => z) M.1 (rf _), M.2, fun _ _ _ => ⟨_, rfl, plus_minus _ _⟩⟩
  | cons q m ih =>
    obtain ⟨x, e1, e2⟩ := runs_cons e
    obtain ⟨y | i, b⟩ := q
    · obtain ⟨nb, rfl, rfl⟩ := real_act e1
      have le := step_le hi ω y
      have st : ∀ {w s r}, actZ s y u = some r → (idealZ R₀).step (w, u) (some s) (.inl y) = some (.out r.1, some r.2) := fun a => by
        simp only [idealZ, Option.getD_some, a, Option.map_some]
      have tru : ∀ H κ, ShapeZ R t H κ p → ∃ v, Agree R.C v ω ∧ LinkZ R t ω v H (p = true) ∧ ∀ w O, ZS.mode ⟨R, v, t, md, O⟩ y = some (some H) →
          HoldsZ R t ω p (some (some H)) O → ∃ s, runs ((idealZ R₀).step (w, u)) (some ⟨R, v, t, md, O⟩)
            ((.inl y, .out (R.step ω t y).1) :: m) = some (some s) ∧ endZ s = ω := fun H κ s => by
        obtain ⟨⟨p', H'⟩, eq⟩ : ∃ x, x = if IsPass (R.step ω t y).1 ∧ p = false then (true, hidN R t u H) else (p, H) := ⟨_, rfl⟩
        obtain ⟨v, a1, a2, a3⟩ := ih (p := p') (md := some (some H')) h k (hi.step y)
          ⟨κ, by split at eq <;> cases eq; exact (s.pass h k u).le le; exact s.le le⟩ e2 l l'
        refine ⟨v, a1, LinkZ.weak a2 le.tr (fun j hj _ => ?_) fun c => ?_, fun w O md ho => ?_⟩
        · split at eq <;> cases eq; exact (if_pos (h.S_old j hj)).symm; rfl
        · rw [if_neg (by simp [c])] at eq; cases eq; exact ⟨c, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
        · obtain ⟨O', b1, b2⟩ := act_true h k hi s nb md ho eq a2
          rw [runs_step (st b2)]; exact a3 w O' b1
      obtain _ | _ | H := md
      · obtain ⟨sh, rfl⟩ := ok
        by_cases two : ∃ j, 2 ≤ ((R.step ω t y).2.tr j).length
        · obtain ⟨j, hj⟩ := two
          by_cases kc : KeysCons R t
          · obtain ⟨v, a1, a2, a3⟩ := tru _ _ (shape_first h kc (turn_joined k hi sh hj))
            exact ⟨v, a1, a2.weak (fun _ => List.prefix_rfl) (fun d _ z => by have := sh d; omega) nofun, fun w O ho => a3 w O
              (by simp only [ZS.mode, Option.orElse_none, blank_tr hi sh a2, if_pos kc]; exact if_pos ⟨j, hj⟩)
              ⟨ho.1, fun _ g _ b => by have := ho.1; rw [b] at this; cases this⟩⟩
          · obtain ⟨v, a1, rfl, a3⟩ := ih (p := false) (md := some none) h k (hi.step y) trivial e2 l l'
            refine ⟨v, a1, link_short sh, fun w O ho => ?_⟩
            have md : ZS.mode ⟨R, v, t, none, O⟩ y = some none := by
              simp only [ZS.mode, Option.orElse_none, blank_tr hi sh (link_short (H := fun _ => .zero) sh), if_neg kc]; exact if_pos ⟨j, hj⟩
            have g := st (w := w) (act_false k hi md fun _ d hd => (turn_joined k hi sh hj d hd).1)
            rw [runs_step (st := (idealZ R₀).step (w, u)) (e := (.inl y, .out (R.step v t y).1)) g]; exact a3 w O ⟨ho.1, nofun⟩
        · have sh' : ∀ j, ((R.step ω t y).2.tr j).length < 2 := fun j => Nat.lt_of_not_le fun z => two ⟨j, z⟩
          obtain ⟨v, a1, a2, a3⟩ := ih (p := false) (md := none) h k (hi.step y) ⟨sh', rfl⟩ e2 l l'
          have a2' : LinkZ R t ω v (fun _ => .zero) False := LinkZ.weak a2 le.tr (fun _ _ _ => rfl) nofun
          refine ⟨v, a1, a2', fun w O ho => ?_⟩
          have md : ZS.mode ⟨R, v, t, none, O⟩ y = none := by simp only [ZS.mode, Option.orElse_none, blank_tr hi sh a2', if_neg two]
          obtain ⟨o, q⟩ := step_Z k hi y a2 (fun _ => .nil) fun j _ _ _ z => by have := sh' j; omega
          have np : ¬ IsPass (R.step ω t y).1 := fun ⟨_, _, _, x⟩ => by
            obtain ⟨i, _, _, _, _, _, c, _⟩ := PR.pass_case k x
            have := sh i; omega
          have q : (R.step v (blankT t) y).1 = (R.step ω t y).1 := q.trans (by
            cases x : (R.step ω t y).1 <;> first | rfl | exact absurd ⟨_, _, _, x⟩ np)
          rw [runs_step (st (r := ((R.step ω t y).1, ⟨R, v, (R.step ω t y).2, none, O⟩)) (by
            simp only [actZ, md, q, if_neg np, Option.isSome_none, Bool.false_eq_true, false_and, and_false, if_false]; rw [← hopAdv]))]
          exact a3 w O ⟨ho.1, nofun⟩
      · obtain ⟨v, a1, rfl, a3⟩ := ih (p := p) (md := some none) h k (hi.step y) trivial e2 l l'
        exact ⟨v, a1, rfl, fun w O ho => by
          have g := st (w := w) (act_false (md := some none) (O := O) k hi rfl nofun)
          dsimp only at g
          rw [runs_step g]; exact a3 w O ⟨ho.1, nofun⟩⟩
      · obtain ⟨κ, s⟩ := ok
        obtain ⟨v, a1, a2, a3⟩ := tru H κ s
        exact ⟨v, a1, a2, fun w O ho => a3 w O rfl ho⟩
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1
      have hi' := (hopRel R ω t i f.1 hi).1
      have st : ∀ w v md O, (idealZ R₀).step (w, u) (some ⟨R, v, t, md, O⟩) (.inr i) =
          some (.opened (slice R.C i (corruptionZ ⟨R, v, t, md, O⟩ i).1), some (corruptionZ ⟨R, v, t, md, O⟩ i).2) := fun _ _ _ _ => if_pos f
      have dn : ∀ {v}, Agree (R.addC i).C v ω → Agree R.C v ω := fun {v} => agree_trans (addC_sub R i) ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
      obtain _ | _ | H := md
      · obtain ⟨v, a1, a2, a3⟩ := ih (p := p) (md := none) f.2 k hi'
          ⟨fun j => by simp only [release, upd]; split; exact Nat.succ_pos _; exact ok.1 j, ok.2⟩ e2 l l'
        have sl := slice_agree (C := R.C) a1 (addC_self R i)
        refine ⟨v, dn a1, link_lift h k hi f sl (fun _ => rfl) a2, fun w O ho => ?_⟩
        have g := st w v none O
        simp only [corruptionZ, sl, release_eqs (hon_of_inv hi) sl] at g
        rw [runs_step g]; exact a3 w O ⟨ho.1, nofun⟩
      · obtain ⟨v, a1, rfl, a3⟩ := ih (p := p) (md := some none) f.2 k hi' trivial e2 l l'
        exact ⟨v, dn a1, rfl, fun w O ho => by rw [runs_step (st w v _ O)]; exact a3 w O ⟨ho.1, nofun⟩⟩
      · obtain ⟨κ, s⟩ := ok
        by_cases mvs : i.val < 128 ∨ p = true
        case neg =>
          obtain rfl : p = false := by cases p; rfl; exact absurd (.inr rfl) mvs
          obtain ⟨v, a1, a2, a3⟩ := ih (p := false) (md := some (some H)) f.2 k hi' ⟨κ, s.skip h k f (by omega)⟩ e2 l l'
          have sl := slice_agree (C := R.C) a1 (addC_self R i)
          refine ⟨v, dn a1, link_lift h k hi f sl (fun z => absurd (z.imp (h.S_old i) id) mvs) a2, fun w O ho => ?_⟩
          have g := st w v (some (some H)) O
          simp only [corruptionZ, ho.1, if_neg mvs, sl, release_eqs (hon_of_inv hi) sl] at g
          rw [runs_step g]; exact a3 w O ⟨ho.1, fun _ g _ b => by have := ho.1; rw [b] at this; cases this⟩
        obtain ⟨v', a1, a2, a3⟩ := ih (p := p) (md := some (some (corruptionH H R i))) f.2 k hi' ⟨κ, s.corruption h k f⟩ e2 l l'
        have sl := slice_agree (C := R.C) a1 (addC_self R i)
        obtain ⟨v, b1, b2, b3⟩ := back_Z h k hi f sl a2
        refine ⟨v, agree_trans (addC_sub R i) b2 a1, b3, fun w O ho => ?_⟩
        have g := st w v (some (some H)) O
        simp only [corruptionZ, ho.1, if_pos mvs, amtF_blank, b1, sl, release_eqs (hon_of_inv hi) sl] at g
        rw [runs_step g]
        refine a3 w O ⟨ho.1, fun _ g _ c j hj cs => ?_⟩
        have n := mem_hon_addC.1 hj
        obtain ⟨J, z⟩ := Option.isSome_iff_exists.1 (s.jn j (FB.hon_mono (FB.N_places R) n.1)).1
        have z' : (release R.C ω t i).join j = some (freeze R.C ω i j J) := by simp only [release, if_neg n.2, z, Option.map_some]
        rw [ho.2 _ g rfl c j n.1 cs, addC_eq, (lk_reads (ω := ω) (t := t) (by
          rw [PE.viewAt_eq z, PE.viewAt_eq z', wc_C, AD.view_freeze _ J (mem_hon.1 n.1).2 n.2]; exact .rfl') (upd_other _ _ n.2)).1]

end E2E.AD
