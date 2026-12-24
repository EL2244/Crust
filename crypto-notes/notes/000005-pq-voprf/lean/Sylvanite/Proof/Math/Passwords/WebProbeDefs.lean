import Sylvanite.Spec.Passwords.WebProbe
import Sylvanite.Proof.Math.Passwords.Laws
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! The game of WebProbe with the handles of names without a record read from a private function. -/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden Web

variable {K St SK Leak α : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

abbrev Cells (M : Model Bytes H) := M.Adv Bytes fun _ => Block

def decoyAt (a : Bytes) (k : Block) : Bytes := domain ++ frame "decoy handle" [first 32 k, a]

/-- The private function is the hash function under the secret `k`. -/
def keyedBy (k : Block) (c : Cells M α) : M.Prog α :=
  c.subst fun | .inl q => Comp.ask q | .inr a => hon (Comp.ask (R := H) (decoyAt a k))

def KeyLaw (M : Model Bytes H) (loss : ℕ → ℝ≥0∞) : Prop := ∀ {α} (c : Cells M α) T, Model.Hashes c T →
  Close (loss T) ((PMF.uniformOfFintype Block).bind fun k => M.run (keyedBy k c)) (runP M c)

def blanks : Bytes := List.replicate 32 0

/-- The step with the decoy secret `blanks`, where the hash behind the handle of `a` is `x`. -/
def serveAt (a : Bytes) (x : Block) (c : Cfg) (d : Desk) (e : Event) (s : Box K St) : Hon K St SK (Out × Box K St) :=
  (serve shape c d e s).subst fun
    | .block b => if b = frame "decoy handle" [blanks, a] then pure x else Comp.ask (R := Call.Ans) (.block b)
    | q => Comp.ask q

abbrev Reads (K St SK : Type) := Comp (Call K St SK ⊕ Bytes) (SumR Call.Ans fun _ => Block)
def Reads.hon (p : Hon K St SK α) : Reads K St SK α := p.subst fun q => Comp.ask (R := SumR Call.Ans fun _ => Block) (.inl q)
def Reads.cell (a : Bytes) : Reads K St SK Block := Comp.ask (R := SumR Call.Ans fun _ => Block) (.inr a)

/-- No seeded name has a record. With `own`, its handle is drawn at the seed. -/
noncomputable def cellStep (own : Bool) : ∀ q : Op Bytes, (Watch × Box K St) × (Bytes → Option Block) →
    Reads K St SK (q.Ans × (Watch × Box K St) × (Bytes → Option Block))
  | .step c d e, ((w, s), t) => if !w.lets s c d e then pure (none, (w, s), t) else
    (fun o => (o.1, ({ w with used := e.name.toList ++ w.used }, o.2), t)) <$> match e.tries with
      | some a => (t a).elim (.cell a) pure >>= fun x => .hon (serveAt shape a x c d e s)
      | none => .hon (serve shape c d e s)
  | .seed c a _, ((w, s), t) => match s.ref c.key with
    | some k => if a ∈ w.used ∨ !c.stretch.ok ∨ 256 ≤ k.length then pure ((), (w, s), t) else
      (fun x => ((), ({ w with used := a :: w.used, asked := Function.update w.asked a (some k) }, s),
        if own then Function.update t a (some x) else t)) <$>
        if own then Comp.coin (PMF.uniformOfFintype Block) else .cell a
    | none => pure ((), (w, s), t)

variable (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

noncomputable def lowerC : ∀ q : Call S.CK S.St S.SK ⊕ Bytes, List Leak → Cells M (SumR Call.Ans (fun _ => Block) q × List Leak)
  | .inl q, l => alone (hon (world S hard q l))
  | .inr a, l => (·, l) <$> Model.call (RG := fun _ => Block) a

noncomputable def cellsH (own : Bool) : ∀ q : (M.E ⊕ Bytes) ⊕ (Op Bytes ⊕ Unit),
    ((Watch × Box S.CK S.St) × (Bytes → Option Block)) × List Leak →
    Cells M (Adv.R M Leak Op.Ans q × ((Watch × Box S.CK S.St) × (Bytes → Option Block)) × List Leak)
  | .inl q, s => (·, s) <$> alone (Comp.ask q)
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (cellStep shape own q s.1).sim (lowerC S hard) s.2
  | .inr (.inr _), s => pure (s.2, s)

noncomputable def onCells (own : Bool) (A : Adv M Leak (Op Bytes) Op.Ans Bool) : Cells M Bool :=
  Prod.fst <$> A.sim (cellsH shape S hard own) ((({}, { decoy := blanks }), fun _ => none), [])

noncomputable def keyedRun (own : Bool) (A : Adv M Leak (Op Bytes) Op.Ans Bool) : PMF Bool :=
  (PMF.uniformOfFintype Block).bind fun k => M.run (keyedBy k (onCells shape S hard own A))

end Sylvanite.Pw.Probe
