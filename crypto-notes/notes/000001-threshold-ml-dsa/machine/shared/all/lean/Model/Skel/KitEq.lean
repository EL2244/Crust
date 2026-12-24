import Model.Skel.Kit
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

variable {I₀ Res H J Yb W Y C V Z I Msg X W1 F : Type}
  [DecidableEq J] [DecidableEq C] [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]

theorem upd_self' (r : J → Option Y) (j : J) (v : Option Y) : upd r j v j = v := by simp [upd]
theorem upd_ne' (r : J → Option Y) {i j : J} (v : Option Y) (h : i ≠ j) : upd r j v i = r i := by
  simp [upd, h]

namespace Att
variable (M : Att I₀ Res H J Yb W Y V Z) (P : Pubs Msg X Y W1 I (MB Res W V Z) F)
  (chal : Y → C) (filt : C → Bool)

section steps
variable {uJ : List J} (hn : uJ.Nodup) (hJ : ∀ j, j ∈ uJ) (h : H) (st : J → Stage Yb C V)
  (r : J → Option Y)
include hn hJ

theorem at_same (j : J) (G) : (M.cS P uJ h st r).E G = (M.cmp1 P h j (st j) (r j)).E (fun x =>
    (M.rest P uJ h st r j).E (fun e => G (setAt e j x))) :=
  M.E_at P hn hJ h j st st r r (fun _ _ => ⟨rfl, rfl⟩) G

theorem at_both (j : J) (sg v G) : (M.cS P uJ h (setAt st j sg) (upd r j v)).E G
    = (M.cmp1 P h j sg v).E (fun x => (M.rest P uJ h st r j).E (fun e => G (setAt e j x))) := by
  rw [M.E_at P hn hJ h j st (setAt st j sg) r (upd r j v)
    (fun i e => ⟨setAt_ne _ _ e, upd_ne' _ _ e⟩) G, setAt_self, upd_self']

theorem at_left (j : J) (sg G) : (M.cS P uJ h (setAt st j sg) r).E G
    = (M.cmp1 P h j sg (r j)).E (fun x => (M.rest P uJ h st r j).E (fun e => G (setAt e j x))) := by
  rw [M.E_at P hn hJ h j st (setAt st j sg) r r (fun i e => ⟨setAt_ne _ _ e, rfl⟩) G, setAt_self]

theorem at_right (j : J) (v G) : (M.cS P uJ h st (upd r j v)).E G
    = (M.cmp1 P h j (st j) v).E (fun x => (M.rest P uJ h st r j).E (fun e => G (setAt e j x))) := by
  rw [M.E_at P hn hJ h j st st r (upd r j v) (fun i e => ⟨rfl, upd_ne' _ _ e⟩) G, upd_self']

variable (G : (MB Res W V Z × Y) × Option (J → EStage W Y V Z C) → Rat)

theorem step_opn (hop : ∀ b, P.opened b = b.isW) (j : J) (inp : I) :
    ((P.inner (P.told (M.block chal filt))).step ((some h, st), r) (.opn j inp)).E
        (fun x => (M.cmpAll P uJ x.2).E (fun s' => G (x.1, s')))
      = (M.cS P uJ h st r).E
          (fun e => (eStep P chal filt e (.opn j inp : DQ J I (MO I₀ J C))).E
            (fun x => G (x.1, some x.2))) := by
  rw [M.at_same P hn hJ h st r j]
  simp only [block, E_bind, E_map, hop]
  cases hs : st j with
  | fresh =>
    simp only [E_map, MB.isW, ↓reduceIte, E_cmpAll_some, M.at_both P hn hJ h st r j, E_cmp1_fresh,
      E_cmp1_opened, eStep, setAt_self, E_pure, setAt_setAt, Option.map_some]
    rw [E_comm]
  | opened y =>
    simp only [E_pure, MB.isW, Bool.false_eq_true, ↓reduceIte, E_cmpAll_some,
      M.at_same P hn hJ h st r j, hs, E_cmp1_opened, eStep, setAt_self, E_map]
    rw [E_comm]; exact E_congr _ (fun v => E_comm ..)
  | tested y c v =>
    simp only [E_pure, MB.isW, Bool.false_eq_true, ↓reduceIte, E_cmpAll_some,
      M.at_same P hn hJ h st r j, hs, E_cmp1_tested, eStep, setAt_self, E_map]
    rw [E_comm]
  | done =>
    simp only [E_pure, MB.isW, Bool.false_eq_true, ↓reduceIte, E_cmpAll_some,
      M.at_same P hn hJ h st r j, hs, E_cmp1_done, eStep, setAt_self, E_map]
    rw [E_comm]

theorem step_kill (hu : P.unit = .no) (j : J) :
    ((P.inner (P.told (M.block (I := I) chal filt))).step ((some h, st), r) (.kill j)).E
        (fun x => (M.cmpAll P uJ x.2).E (fun s' => G (x.1, s')))
      = (M.cS P uJ h st r).E
          (fun e => (eStep P chal filt e (.kill j : DQ J I (MO I₀ J C))).E
            (fun x => G (x.1, some x.2))) := by
  rw [M.at_same P hn hJ h st r j]
  simp only [E_map, E_pure, hu, E_cmpAll_some, M.at_right P hn hJ h st r j, eStep, setAt_self,
    setAt_setAt]
  cases hs : st j <;>
    simp only [E_cmp1_fresh, E_cmp1_opened, E_cmp1_tested, E_cmp1_done, EStage.kill, Option.map_none]

theorem step_test (j : J) (c : C) :
    ((P.inner (P.told (M.block (I := I) chal filt))).step ((some h, st), r) (.oth (.test j c))).E
        (fun x => (M.cmpAll P uJ x.2).E (fun s' => G (x.1, s')))
      = (M.cS P uJ h st r).E
          (fun e => (eStep P chal filt e (.oth (.test j c) : DQ J I (MO I₀ J C))).E
            (fun x => G (x.1, some x.2))) := by
  rw [M.at_same P hn hJ h st r j]
  simp only [block, E_map]
  cases hs : st j with
  | opened y =>
    cases hf : filt c <;>
      simp only [Bool.false_eq_true, ↓reduceIte, E_pure, E_map, E_cmpAll_some,
        M.at_same P hn hJ h st r j, M.at_left P hn hJ h st r j, hs, E_cmp1_opened, E_cmp1_tested,
        eStep, setAt_self, hf, setAt_setAt]
  | _ =>
    simp only [E_pure, E_cmpAll_some, M.at_same P hn hJ h st r j, hs, E_cmp1_fresh, E_cmp1_tested,
      E_cmp1_done, eStep, setAt_self]

theorem step_release (j : J) :
    ((P.inner (P.told (M.block (I := I) chal filt))).step ((some h, st), r) (.oth (.release j))).E
        (fun x => (M.cmpAll P uJ x.2).E (fun s' => G (x.1, s')))
      = (M.cS P uJ h st r).E
          (fun e => (eStep P chal filt e (.oth (.release j) : DQ J I (MO I₀ J C))).E
            (fun x => G (x.1, some x.2))) := by
  rw [M.at_same P hn hJ h st r j]
  simp only [block, E_map]
  cases hs : st j with
  | tested y c v =>
    cases hr : r j with
    | none =>
      simp only [E_pure, E_cmpAll_some, M.at_same P hn hJ h st r j, hs, hr, E_cmp1_tested, eStep,
        setAt_self, Option.map_none]
    | some cs =>
      by_cases hc : c = chal cs <;>
        simp only [hc, ↓reduceIte, E_pure, E_cmpAll_some, M.at_same P hn hJ h st r j,
          M.at_left P hn hJ h st r j, hs, hr, E_cmp1_tested, E_cmp1_done, eStep, setAt_self,
          Option.map_some, setAt_setAt]
  | _ =>
    simp only [E_pure, E_cmpAll_some, M.at_same P hn hJ h st r j, hs, E_cmp1_fresh, E_cmp1_opened,
      E_cmp1_done, eStep, setAt_self]

end steps

theorem ksim {uJ : List J} (hn : uJ.Nodup) (hJ : ∀ j, j ∈ uJ)
    (hop : ∀ b, P.opened b = b.isW) (hu : P.unit = .no)
    (hY : ∀ h j, (M.DY h j).mass = 1) (hV : M.DV.mass = 1) (hne : P.uY.filter P.pass ≠ []) :
    KSim (P.inner (P.told (M.block chal filt))) (kitSys P chal filt (M.kitLaw P uJ))
      (M.cmpAll P uJ) := by
  refine ⟨fun s => ?_, fun G => by simp [block, E_cmpAll_none], fun s q G => ?_⟩
  · obtain ⟨⟨oh, st⟩, r⟩ := s
    cases oh with
    | none => exact M.E_cmpAll_none P uJ st r _
    | some h =>
      exact (M.E_cmpAll_some P uJ h st r _).trans
        (prodF_mass _ (fun j => M.cmp1_mass P hY hV hne h j (st j) (r j)) uJ)
  · obtain ⟨⟨oh, st⟩, r⟩ := s
    cases oh with
    | some h =>
      rw [E_cmpAll_some]
      simp only [E_map]
      cases q with
      | opn j inp => exact M.step_opn P chal filt hn hJ h st r G hop j inp
      | kill j => exact M.step_kill P chal filt hn hJ h st r G hu j
      | oth o =>
        cases o with
        | block i₀ => simp only [block, E_map, E_pure, E_cmpAll_some, eStep]
        | test j c => exact M.step_test P chal filt hn hJ h st r G j c
        | release j => exact M.step_release P chal filt hn hJ h st r G j
    | none =>
      rw [E_cmpAll_none]
      cases q with
      | opn j inp =>
        simp only [block, eFirst, ePre, hop, MB.isW, E_map, E_bind, E_pure, Bool.false_eq_true,
          ↓reduceIte, E_cmpAll_none]
      | kill j => simp only [eFirst, ePre, hu, E_map, E_pure, E_cmpAll_none]
      | oth o =>
        cases o with
        | block i₀ =>
          simp only [block, eFirst, kitLaw, E_map, E_bind, E_cmpAll_some]
          apply E_congr; intro h
          exact prodF_congr _ (fun j _ => by
            dsimp only; cases M.void i₀ j <;> exact Eqv.refl _) _
        | test j c => simp only [block, eFirst, ePre, E_map, E_pure, E_cmpAll_none]
        | release j => simp only [block, eFirst, ePre, E_map, E_pure, E_cmpAll_none]

theorem kit_eqv {uJ : List J} (hn : uJ.Nodup) (hJ : ∀ j, j ∈ uJ)
    (hop : ∀ b, P.opened b = b.isW) (hu : P.unit = .no)
    (hY : ∀ h j, (M.DY h j).mass = 1) (hV : M.DV.mass = 1) (hne : P.uY.filter P.pass ≠ [])
    {α : Type} (T : Prog (DQ J I (MO I₀ J C)) (MB Res W V Z × Y) α) :
    Eqv (T.out (P.inner (P.told (M.block chal filt))))
      (T.out (kitSys P chal filt (M.kitLaw P uJ))) :=
  (M.ksim P chal filt hn hJ hop hu hY hV hne).out T

end Att
end Skel
