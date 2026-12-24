import Model.Skel.First
import Model.Skel.FSModel
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

/-- Calls of a block other than Open. -/
inductive MO (I₀ J C : Type) where
  | block : I₀ → MO I₀ J C
  | test : J → C → MO I₀ J C
  | release : J → MO I₀ J C

/-- Answers of a block. -/
inductive MB (Res W V Z : Type) where
  | res : Res → MB Res W V Z
  | w : W → MB Res W V Z
  | v : V → MB Res W V Z
  | z : Z → MB Res W V Z
  | no : MB Res W V Z
  deriving DecidableEq

def MB.isW {Res W V Z : Type} : MB Res W V Z → Bool | .w _ => true | _ => false

inductive Stage (Yb C V : Type) where
  | fresh | opened (y : Yb) | tested (y : Yb) (c : C) (v : V) | done

/-- What is left to hand out of one attempt. -/
inductive EStage (W Y V Z C : Type) where
  | fresh (w : W) (cs : Y) (v : V) (z : Z)
  | opened (v : V) (oz : Option (Y × Z))
  | tested (c : C) (oz : Option (Y × Z))
  | done

structure Att (I₀ Res H J Yb W Y V Z : Type) where
  DH : I₀ → Dist H
  res : H → Res
  void : I₀ → J → Bool
  DY : H → J → Dist Yb
  wOf : Yb → W
  DV : Dist V
  rel : H → J → Yb → Y → V → Z

variable {I₀ Res H J Yb W Y C V Z I Msg X W1 F : Type}
  [DecidableEq J] [DecidableEq C] [DecidableEq X] [DecidableEq Y] [DecidableEq Msg]

namespace Att
variable (M : Att I₀ Res H J Yb W Y V Z) (chal : Y → C) (filt : C → Bool)

def block : Block J I (MO I₀ J C) Y (MB Res W V Z) (Option H × (J → Stage Yb C V)) where
  init := Dist.pure (none, fun _ => .done)
  opn := fun s j _ => match s.1, s.2 j with
    | some h, .fresh => (M.DY h j).map (fun y => (.w (M.wOf y), (s.1, setAt s.2 j (.opened y))))
    | _, _ => Dist.pure (.no, s)
  oth := fun s r o => match s.1, o with
    | none, .block i₀ => (M.DH i₀).map (fun h =>
        (.res (M.res h), (some h, fun j => if M.void i₀ j then .done else .fresh)))
    | some _, .test j c => (match s.2 j with
      | .opened y => if filt c then M.DV.map (fun v => (.v v, (s.1, setAt s.2 j (.tested y c v))))
          else Dist.pure (.no, s)
      | _ => Dist.pure (.no, s))
    | some h, .release j => (match s.2 j, r j with
      | .tested y c v, some cs => if c = chal cs then
          Dist.pure (.z (M.rel h j y cs v), (s.1, setAt s.2 j .done)) else Dist.pure (.no, s)
      | _, _ => Dist.pure (.no, s))
    | _, _ => Dist.pure (.no, s)

end Att

def EStage.kill : EStage W Y V Z C → EStage W Y V Z C
  | .opened v _ => .opened v none
  | .tested c _ => .tested c none
  | x => x

section eager
variable (P : Pubs Msg X Y W1 I (MB Res W V Z) F) (chal : Y → C) (filt : C → Bool)

/-- Handing out the parts of a kit.  These rules read no key. -/
def eStep : Step (J → EStage W Y V Z C) (DQ J I (MO I₀ J C)) (MB Res W V Z × Y) := fun e q =>
  match q with
  | .opn j _ => (match e j with
    | .fresh w cs v z => Dist.pure ((.w w, cs), setAt e j (.opened v (some (cs, z))))
    | _ => (condPass P.uY P.pass).map (fun cs => ((.no, cs), e)))
  | .kill j => Dist.pure ((.no, P.tr), setAt e j (e j).kill)
  | .oth (.block _) => Dist.pure ((.no, P.tr), e)
  | .oth (.test j c) => (match e j with
    | .opened v oz => if filt c then Dist.pure ((.v v, P.tr), setAt e j (.tested c oz))
        else Dist.pure ((.no, P.tr), e)
    | _ => Dist.pure ((.no, P.tr), e))
  | .oth (.release j) => (match e j with
    | .tested c (some (cs, z)) => if c = chal cs then Dist.pure ((.z z, P.tr), setAt e j .done)
        else Dist.pure ((.no, P.tr), e)
    | _ => Dist.pure ((.no, P.tr), e))

def eFirst : DQ J I (MO I₀ J C) → Option I₀
  | .oth (.block i₀) => some i₀
  | _ => none

def ePre : DQ J I (MO I₀ J C) → Dist (MB Res W V Z × Y)
  | .opn _ _ => (condPass P.uY P.pass).map (fun cs => (.no, cs))
  | _ => Dist.pure (.no, P.tr)

/-- The system that draws a kit from `D i₀` at the call Block. -/
@[reducible] def kitSys (D : I₀ → Dist ((MB Res W V Z × Y) × (J → EStage W Y V Z C))) :
    Sys (DQ J I (MO I₀ J C)) (MB Res W V Z × Y) :=
  firstSys D eFirst (ePre P) (eStep P chal filt)

end eager

namespace Att
variable (M : Att I₀ Res H J Yb W Y V Z) (P : Pubs Msg X Y W1 I (MB Res W V Z) F)

def cmp1 (h : H) (j : J) : Stage Yb C V → Option Y → Dist (EStage W Y V Z C)
  | .fresh, _ => (M.DY h j).bind (fun y => (condPass P.uY P.pass).bind (fun cs =>
      M.DV.map (fun v => .fresh (M.wOf y) cs v (M.rel h j y cs v))))
  | .opened y, r => M.DV.map (fun v => .opened v (r.map (fun cs => (cs, M.rel h j y cs v))))
  | .tested y c v, r => Dist.pure (.tested c (r.map (fun cs => (cs, M.rel h j y cs v))))
  | .done, _ => Dist.pure .done

def cS (uJ : List J) (h : H) (st : J → Stage Yb C V) (r : J → Option Y) :
    Dist (J → EStage W Y V Z C) :=
  prodF (fun j => M.cmp1 P h j (st j) (r j)) (fun _ => .done) uJ

def rest (uJ : List J) (h : H) (st : J → Stage Yb C V) (r : J → Option Y) (j : J) :
    Dist (J → EStage W Y V Z C) :=
  prodF (setAt (fun i => M.cmp1 P h i (st i) (r i)) j (Dist.pure .done)) (fun _ => .done) uJ

def kitLaw (uJ : List J) (i₀ : I₀) : Dist ((MB Res W V Z × Y) × (J → EStage W Y V Z C)) :=
  (M.DH i₀).bind (fun h =>
    (M.cS P uJ h (fun j => if M.void i₀ j then .done else (.fresh : Stage Yb C V))
      (fun _ => none)).map (fun e => ((.res (M.res h), P.tr), e)))

def cmpAll (uJ : List J) (s : (Option H × (J → Stage Yb C V)) × (J → Option Y)) :
    Dist (Option (J → EStage W Y V Z C)) :=
  match s.1.1 with
  | none => Dist.pure none
  | some h => (M.cS P uJ h s.1.2 s.2).map some

theorem E_cmpAll_some (uJ : List J) (h : H) (st : J → Stage Yb C V) (r : J → Option Y) (G) :
    (M.cmpAll P uJ ((some h, st), r)).E G = (M.cS P uJ h st r).E (fun e => G (some e)) := by
  simp [cmpAll]

theorem E_cmpAll_none (uJ : List J) (st : J → Stage Yb C V) (r : J → Option Y) (G) :
    (M.cmpAll P uJ ((none, st), r)).E G = G none := by
  simp [cmpAll]

theorem E_at {uJ : List J} (hn : uJ.Nodup) (hJ : ∀ j, j ∈ uJ) (h : H) (j : J)
    (st st' : J → Stage Yb C V) (r r' : J → Option Y)
    (ha : ∀ i, i ≠ j → st' i = st i ∧ r' i = r i) (G : (J → EStage W Y V Z C) → Rat) :
    (M.cS P uJ h st' r').E G = (M.cmp1 P h j (st' j) (r' j)).E (fun x =>
        (M.rest P uJ h st r j).E (fun e => G (setAt e j x))) := by
  unfold cS rest
  rw [prodF_extract _ _ hn (hJ j) .done]
  have : setAt (fun i => M.cmp1 P h i (st' i) (r' i)) j (Dist.pure .done)
      = setAt (fun i => M.cmp1 P h i (st i) (r i)) j (Dist.pure .done) := by
    funext i; unfold setAt; split
    · rfl
    · rename_i e; simp only [(ha i e).1, (ha i e).2]
  rw [this]

theorem E_cmp1_fresh (h : H) (j : J) (r : Option Y) (G : EStage W Y V Z C → Rat) :
    (M.cmp1 P h j .fresh r).E G = (M.DY h j).E (fun y => (condPass P.uY P.pass).E (fun cs =>
      M.DV.E (fun v => G (.fresh (M.wOf y) cs v (M.rel h j y cs v))))) := by simp [cmp1]
theorem E_cmp1_opened (h : H) (j : J) (y : Yb) (r : Option Y) (G : EStage W Y V Z C → Rat) :
    (M.cmp1 P h j (.opened y) r).E G
      = M.DV.E (fun v => G (.opened v (r.map (fun cs => (cs, M.rel h j y cs v))))) := by simp [cmp1]
theorem E_cmp1_tested (h : H) (j : J) (y : Yb) (c : C) (v : V) (r : Option Y)
    (G : EStage W Y V Z C → Rat) : (M.cmp1 P h j (.tested y c v) r).E G
      = G (.tested c (r.map (fun cs => (cs, M.rel h j y cs v)))) := by simp [cmp1]
theorem E_cmp1_done (h : H) (j : J) (r : Option Y) (G : EStage W Y V Z C → Rat) :
    (M.cmp1 P h j .done r).E G = G .done := by simp [cmp1]

theorem cmp1_mass (hY : ∀ h j, (M.DY h j).mass = 1) (hV : M.DV.mass = 1)
    (hne : P.uY.filter P.pass ≠ []) (h : H) (j : J) (s : Stage Yb C V) (r : Option Y) :
    (M.cmp1 P h j s r).mass = 1 := by
  have hc : (condPass P.uY P.pass).mass = 1 := mass_unif hne
  unfold mass at *
  cases s <;> simp [cmp1, hV, hc, hY]

end Att
end Skel
