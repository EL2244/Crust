import Model.AB.SimE
import Model.AS.Stmt
/-! The guess of a share of a party that is not corrupted, below the sealed layer. -/
namespace E2E.AS.Gu
open Lean.Grind MM Fields Classical Skel E2E.AD E2E.AL E2E.AB
open AW (QS AS)

/-- The messages of all requests, and the guess. -/
abbrev Nt := List Bytes × Option (Party × Gs)
def Nt.after (t : Nt) : VQA → Nt
  | .q (.form _ _ (.psi _ M)) _ => (M :: t.1, t.2)
  | .q (.guess _ p g) _ => (t.1, some (p, g))
  | _ => t
def plainQ : VQA → VQA | .q (.guess n _ g) N => .q (.forge n g.k [] []) N | q => q
def note (t : Nt) (q : VQA) : Prog VQA VAA (VAA × Nt) := .ask (plainQ q) fun a => .ret (a, t.after q)
/-- The places l are corrupted on sharing m. -/
def spare (m : Nat) : List Id → SE → FS' SE
  | [], s => .ret s
  | c :: l, s => .ask (.corruption m c) fun a => match a with
    | .opened o .. => spare m l { s with C := E2E.upd s.C m (c :: s.C m), sh := upd2 s.sh m c o }
    | _ => Prog.fail
/-- Up to f places are corrupted; their shares and the guess give the key, which signs a new message. -/
noncomputable def last (E : Env) (s : SE) : Nt → FS' (Bytes × Bytes)
  | (ms, some (p, g)) => match s.own p with
    | some (x, i) => (spare x.1 ((UB.olds.filter fun c => c ≠ i ∧ c ∉ s.C x.1).take (g.f - (s.C x.1).length)) s).bind fun s =>
      let u := (least (s.C x.1) (fun c => (s.disk x c).sec) i).add ((shiftS (s.e.getD fun _ => 0)).at (s.C x.1) i)
      match (candidates E g.k (s.C x.1) i u.vec g.v).find? fun y => Short y ∧ tOf (E.xa g.k.ρ) y = g.k.t with
      | some y => liftS (signZero E g.k y ms)
      | none => Prog.fail
    | none => Prog.fail
  | _ => Prog.fail
/-- **The adversary against funS.** -/
noncomputable def simX (X : Explain) (E : Env) (j : Nat) {α : Type} (T : Prog VQA VAA α) : AW.AdvS Job (Bytes × Bytes) :=
  ((T.via note ([], none)).via (simE X E j) {}).bind fun r => last E r.2 r.1.2
noncomputable def _root_.E2E.AS.simG : AG.SimB := fun E j _ T => simX theX E j T
def WonG (j : Nat) : VHA → Prop
  | (.q (.guess n ..) _, .a (.bit true)) :: h => (VH.firsts (flat h) .keygen)[j]? = some n
  | _ => False
def StmtBG : Prop := ∀ (X : Explain) (E : Env) (nC : Nat) (cap : Caps) (j : Nat) (α : Type) (T : Prog VQA VAA α),
  valA .one E nC cap (vaultSysA .one E (engV X) cap.run) (WonG j) T ≤ AW.succFS cap.run E cap.blk (finishN .one E) (simX X E j T)
def StmtBH : Prop := ∀ (X : Explain) (E : Env) (j : Nat) (α : Type) (T : Prog VQA VAA α) (a b : Nat),
  Prog.Budget VQA.isHash T a → Prog.Budget VQA.isMsg T b →
    Prog.Budget AW.QS.isHash (simX X E j T) (a + 3) ∧ Prog.Budget AW.QS.isMsg (simX X E j T) b

end E2E.AS.Gu
