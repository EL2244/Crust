import Moulin.Sound
import Moulin.UType
import Moulin.JCoinsDef
/-! The record of calls over the oracle on Pt, and what it has in the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Classical
noncomputable section

def note {Q σ : Type} (w : World σ) (c : Cmd Q) (r : Threshold.Ans × World σ) : List (Past σ) :=
  match c, r.1 with
  | .call h .., .seen l => w.procs[h]?.toList.map fun P => ⟨P, l, r.2.files.take (r.2.files.length - w.files.length)⟩
  | _, _ => []
/-- A step with the record. -/
def withNote {Q σ X A : Type} (st : World σ → Cmd Q → Prog X A (Threshold.Ans × World σ)) (s : World σ × List (Past σ)) (c : Cmd Q) :
    Prog X A (Threshold.Ans × World σ × List (Past σ)) := (st s.1 c).map fun r => (r.1, r.2, note s.1 c r ++ s.2)
theorem stepL_eq {Q σ : Type} (m : Machine Q σ) (W : Num → Com) : stepL m W = withNote (step m W) := rfl
def gameL (code : Entry → Lang.Proc) (W : Num → Com) (E : Env) (pad : Orc.Pad) {α : Type} (A : Prog (Cmd XQ) Threshold.Ans α) : Prog Pt Big Bool :=
  (A.via (withNote (stepP code W E pad)) (start _, [])).bind fun r => onto (askE E pad) (lost W (codeMachine code) r.2)

/-- The identifier of the key generation of committee d with the description r on the nonces at the start of inp. -/
def ridOf (Ω : Pt → Big) (W : Num → Com) (d : Num) (r inp : Bytes) : Y :=
  (Ω (.ro (.pub (.rid ⟨.keygen, 0, d, Spec.toFin (List.range (W d).N), d, none, 0, num (bytesOf (Ω (.h (255 :: r))).y)⟩ none (tab (W d).N fun k => Spec.yAt inp (64 * k)))))).y
/-- d keeps the name in the task of a resharing. -/
def OldOf {σ : Type} (P : Proc σ) (d : RDisk) : Prop := P.task.e = .join → ∃ y, d.old = some y ∧ bytesOf y = P.task.inp.take 64
/-- The session of a key generation has tagged the name of d. -/
def RidOf {σ : Type} (Ω : Pt → Big) (W : Num → Com) (t : RWorld K) (P : Proc σ) (d : RDisk) : Prop := P.task.e = .keygen →
  ∃ c, P.calls.find? (·.e = .first) = some c ∧ ∃ hd i n, .tagged hd (ridOf Ω W P.who.1 (P.task.msg.drop 1569) c.inp) i n d.name ∈ t.log
/-- The answered calls are among the calls, and a key generation has the description of its committee. -/
def Fixed {σ : Type} (W : Num → Com) (w : World σ) (P : Proc σ) : Prop :=
  P.said <+: P.calls ∧ (P.task.e = .keygen → w.comDescr W P.who.1 = some (P.task.msg.drop 1569))
def Fix {σ : Type} (W : Num → Com) (w : World σ) (past : List (Past σ)) : Prop := (∀ P ∈ w.procs, Fixed W w P) ∧ ∀ x ∈ past, Fixed W w x.P
structure Extra (code : Entry → Lang.Proc) (W : Num → Com) (Ω : Pt → Big) (keys : List Key) (t : RWorld K) (past : List (Past Lang.Store)) :
    Prop where
  filed : Ty.Filed t
  reports : ∀ x ∈ past, ∀ y pk, x.Reports (codeMachine code) y pk → Honest W x.P.who ∧ ∃ nm k, y = bytesOf nm ∧ pk = Key.pk k ∧
    (party x.P.who, nm) ∈ t.marks ∧ ∃ d ∈ t.disk (party x.P.who), d.name = nm ∧ d.key = k ∧ OldOf x.P d ∧ RidOf Ω W t x.P d
  made : ∀ hd p k, .wrote hd p k ∈ t.log → hd.kind = .keygen → ∃ x ∈ past, x.P.task.e = .keygen ∧ ∃ z ∈ x.wrote, keyIn z = k.pk ++ encQ k.t
  wrote : ∀ x ∈ past, ∀ z ∈ x.wrote, ∃ d ∈ t.disk (party x.P.who), nameIn z = bytesOf d.name ∧ keyIn z = d.key.pk ++ encQ d.key.t ∧
    OldOf x.P d ∧ RidOf Ω W t x.P d
  own : ∀ p, ∀ d ∈ t.disk p, ∃ i, Honest W i ∧ p = party i
  keys : ∀ k ∈ keys, ∃ x ∈ past, ∃ y, x.P.task.e = .keygen ∧ x.Reports (codeMachine code) y k.pk
end
end Threshold.Moulin
