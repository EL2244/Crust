import Rime.BoundSessions.Proof.KeyGeneration.Plan
import Rime.Proof.KeyGeneration.EndSpec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Data Fit Last Listing calls imageAt images width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
abbrev End (T : Signer G) := Prog (Dealt.Call T ⊕ (Ora T ⊕ Cell G)) (Two Dealt.Call.Reply (Below T))
def side (p : Low T α) : End T α := p.via fun z => call (Sum.inr z)
def down (x : Dealt.Call T) : End T x.Reply := call (Sum.inl x)
variable (C' : PieceSet G) (ld : Party G)
def padsOf (V : Dig) (l : Listing G) : Low T (Party G → List Wide) :=
  each G.n fun j => (l j).elim (pure []) fun d => List.ofFn <$> cell (.pad V j d.1)
def answerOf (d : Data G) : (z : Ora T) → End T z.Ans
  | .s x => down (.s x) | .f y => down (.f y) | z => side (ask C' ld 13 (d.box T) z)
def finish : (x : Op T) → Last T → End T (x.Reply × Last T)
  | .pub z, s => (·, s) <$> answerOf C' ld s.1.data z
  | .vs a, s => pure (some (s.2 a), s)
  | .tries, s => (fun r => (some r, { s.1 with piece := some (r.map (·, 0)) }, s.2)) <$> down .tries
  | .showSi l, s => match s.1.image with
    | some (V, ims, r) => do
      let x ← side (cell .si); let pad ← side (padsOf V l)
      let t ← down (.deal fun C => if dealer C = some ld then ims.getD ((dealtBy ld).idxOf C) 0 else (imageAt l pad C).getD 0)
      pure (some x, { s.1 with si := x, listed := l, image := some (V, ims.set ((dealtBy ld).idxOf C') (t.getD 0), r) }, s.2)
    | none => pure (none, s)
  | .load i E k, s => (fun r => (some r, s)) <$> down (.load i E k)
  | .name gid vs, s => (fun r => (some r, s)) <$> down (.name gid vs)
  | .request i l free x, s => (fun r => (some r, s)) <$> down (.request i l free x)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> side (answer C' ld 13 x s.1)
def bottom {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) : Bottom T where
  σ := Last T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first i := (fun sid => ((), (⟨i.1, sid, i.2.1, none, none, [], none, none⟩ : Data G).box T, i.2.2)) <$> sample (unif Dig)
  host := finish C' ld
  last o _ := pure (o.getD ([], [], [], []))
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (bottom T C' ld)
def readsOf (d : Data G) : (x : Call T) →
    Prog (Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Two Nothing (Below T))) x.Reply
  | .ora z => right (answerOf C' ld d z) | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none
  | .recover .. => pure (false, [])
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (·.2.1.data) (readsOf C' ld) (max · (width G)) ∧
  ∃ Inv, (∀ s, Inv s → s.2.1.data.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (work G w * (work G w + width G + 1)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
end Rime.BoundSessions.Keygen
