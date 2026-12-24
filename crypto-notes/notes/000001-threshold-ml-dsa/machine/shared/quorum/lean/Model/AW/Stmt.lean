import Model.AW.Eta
import Model.PF2.TopNum
import Model.PM.End
/-! The games of the proof, and the steps. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.U PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast

/-- fun3 with kits and late coins from the draw of the batch. -/
noncomputable def fun3e (E : Env) (k : FKey) (n : Nat) (s : S3) : Q2 → Prog Bytes Y (A2 × S3)
  | .psi b I M kn ts => match s.1.bats[b]?, s.2.1.e with
    | some B, some sh => if ¬ PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret then Prog.fail else
      let ψ := tab 10 fun e => (B.d.ex (8192 * phNo I + e) : FP)
      ((muProg (k.key E sh) M).bind fun μ => pickSeed E (E.xa k.rho) μ ψ (((nonces I).map fun a m => B.w E k a m + kn a m).zipIdx)).map fun o =>
        (.p ψ, ({ s.1 with phs := s.1.phs ++ [⟨b, I, ts, (o.mapM id).map fun cs => rowsOf k B I ts (ts.map B.d.nonceKit) (flatP cs)⟩] }, s.2.1, M :: s.2.2))
    | _, _ => Prog.fail
  | q => ((fun3 E k n s q).via (fun (_ : Unit) x => match x with | .inl y => (askH y).map fun a => (.inl a, ()) | .inr _ => Prog.fail) ()).map (·.1)
noncomputable def game3e {α : Type} (E : Env) (k : FKey) (n : Nat) (fin : Last α) (A : Prog Q2 A2 α) : Prog Bytes Y Bool :=
  (A.via (fun3e E k n) ({}, {}, [])).bind fun r => fin r.2.2.1 r.1 r.2.2.2
/-- All but the table u, under the oracle O. -/
noncomputable def rest {N : Nat} (E : Env) (k : FKey) (n : Nat) (O : Bytes → Y) (s : S3) :
    (Q2 ⊕ Unit) ⊕ ((Us N → Us N) × (Us N → Ob)) → Prog ((Us N → Us N) × (Us N → Ob)) Ob (((A2 ⊕ Hid) ⊕ Ob) × S3)
  | .inl (.inl q) => .coin (under O (fun3e E k n s q)) fun r => .ret (.inl (.inl r.1), r.2)
  | .inl (.inr _) => .ret (.inl (.inr (k, s.2.1.w.getD fun _ => 0, s.1.bats)), s)
  | .inr q => .ask q fun a => .ret (.inr a, s)
noncomputable def valP {N : Nat} {α : Type} (mv : Bool) (E : Env) (k : FKey) (n : Nat) (fin : Last α) (O : Bytes → Y) (A : AdvS JL α) (u : Us N) :
    Rat :=
  ((((A.via (shareS E) {}).via (rest E k n O) ({}, {}, [])).bind fun r => .coin (under O (fin r.2.2.1 r.1.1 r.2.2.2)) .ret).run
    (peep (unifT (Us N)) mv) (u, [])).E fun r => ind r.1
/-- All but the table: funL on H. -/
noncomputable def below {N : Nat} (E : Env) (k : FKey) (n : Nat) (u : Us N) (z : StS × Table Bytes Y) : QS JL ⊕ (((Lt N → Bool) × Nat) × (Lt N → Ob2)) →
    Prog (((Lt N → Bool) × Nat) × (Lt N → Ob2)) Ob2 ((AS ⊕ Ob2) × StS × Table Bytes Y)
  | .inl q => .coin ((funL E k n u z.1 q).run (lazy (univ Y)) z.2) fun r => .ret (.inl r.1.1, r.1.2, r.2)
  | .inr q => .ask q fun a => .ret (.inr a, z)
noncomputable def flagged {N : Nat} {α : Type} (E : Env) (k : FKey) (n : Nat) (u : Us N) (lt : Lt N) (A : AdvS Job α) : Rat :=
  ever lt ((A.via eta {}).via (below E k n u) ({}, []))

def StEager : Prop := ∀ N α E k n (fin : Last α) A,
  win (gameZ E k n fin N A) [] ≤ (unifT (Us N)).E fun u => (unifT (Lt N)).E fun lt => win (gameS E k n fin u lt A) []
def StEn : Prop := ∀ N α E k n (fin : Last α) (u : Us N) (lt : Lt N) A, (∀ kr o l, Off (fin kr o l)) →
  win (gameS E k n fin u lt A) [] ≤ win (gameL E k n fin u (etaOf lt A)) [] + flagged E k n u lt A
/-- At most 3,072 n strings are ever closed, and each costs 268 in qH. -/
def StHit : Prop := ∀ N α E k n (u : Us N) (A : AdvS Job α) qH qM, Prog.Budget QS.isHash A qH → Prog.Budget QS.isMsg A qM →
  (unifT (Lt N)).E (fun lt => flagged E k n u lt A) ≤ ((2 * qH * (3072 * n) + 128 * qM : Nat) : Rat) * (1 / 2 ^ 339)
def StL1 : Prop := ∀ N α E k n (fin : Last α) O A (u : Us N), Short k.s → k.pass →
  (under O (gameL E k n fin u A)).E ind ≤ valP true E k n fin O A u
def StL2 : Prop := ∀ N α E k n (fin : Last α) O A, (unifT (Us N)).E (valP true E k n fin O A) = (unifT (Us N)).E (valP false E k n fin O A)
def StL3 : Prop := ∀ N α E k n (fin : Last α) O A, (unifT (Us N)).E (valP false E k n fin O A) ≤ (under O (game3e E k n fin (dealt N E A))).E ind
def StL4 : Prop := ∀ α E k n (fin : Last α) O A, (under O (game3e E k n fin A)).E ind ≤ (under O ((pool n).realGame (prog3F E k n fin A))).E ind
def StTwo : Prop := ∀ N α E (A : AdvS Job α) qH qM, Prog.Budget QS.isHash A qH → Prog.Budget QS.isMsg A qM →
  Prog.Budget Q2.isHash (twoS N E A) qH ∧ Prog.Budget Q2.isMsg (twoS N E A) qM
/-- **Hop W**, for a free end. -/
def StmtW : Prop := ∀ N α E n (fin : FKey → Last α) A qH qM, (∀ k kr o l, Off (fin k kr o l)) →
  Prog.Budget QS.isHash A qH → Prog.Budget QS.isMsg A qM → succFS N E n fin A ≤
    fkey.E (fun k => if k.pass then win ((pool n).realGame (prog3F E k n (fin k) (twoS N E A))) [] else 0) + poolLoss n qH qM
def StmtWN : Prop := ∀ N (X : End) E n A qH qM, X.Ok → Prog.Budget QS.isHash A qH → Prog.Budget QS.isMsg A qM →
  succFS N E n (finishN X E) A ≤ succ3 X E n (twoS N E A) + poolLoss n qH qM
end E2E.AW
