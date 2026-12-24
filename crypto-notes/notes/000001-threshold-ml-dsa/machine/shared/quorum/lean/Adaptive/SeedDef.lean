import Adaptive.Seed
import Adaptive.TDef
import Model.AN.Defs
import Model.AG.Sims
/-! The reductions when a corruption reveals the coins of make. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AX E2E.AC E2E.AG E2E.AN E2E.Fig Fields MM Spec Classical
noncomputable section

/-- The first 128 bytes of an opened hedge are set aside. -/
def tap (c : Bytes) (q : RCmdA K) : RCA (RAnsA K × Bytes) := .ask q fun a => .ret (match a with
  | .opened (some y) => (.opened (some (y.1, y.2.1, y.2.2.drop 128)), y.2.2.take 128)
  | a => (a, c))
def Loot.pre {σ : Type} (c : Bytes) (l : Loot σ) : Loot σ := if l.secret = [] then l else { l with secret := c ++ l.secret }
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (C : Clock)
def redFS (E : Env) (pad : Orc.Pad) (x : Shade) (p : Id) : RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade) :=
  ((redF code E pad x p).via tap []).map fun r => (r.1.1.map id (Loot.pre r.2), r.1.2)
def redS (E : Env) (pad : Orc.Pad) (x : Shade) : Adaptive (Cmd XQ) → RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade)
  | .corrupt p => redFS code E pad x p
  | c => redA code room E pad x c
def redTS (E : Env) (pad : Orc.Pad) (s : Shade × Time) : Adaptive (Timed XQ) → CCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade × Time)
  | .corrupt p => (belowA (redFS code E pad s.1 p)).map fun r => (r.1, r.2, s.2)
  | c => redTA code room C E pad s c
def padS (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) (pad : Orc.Pad) : RAdvA K Out := fun E =>
  (A.via (redS code room E pad) { W := W, W0 := W }).map fun r => forgery r.1 r.2.s
def padTS (W : Num → Com) (A : AdvA (Timed XQ) Forgery) (pad : Orc.Pad) : CAdvA K Out := fun E =>
  (A.via (redTS code room C E pad) ({ W := W, W0 := W }, {})).map fun r => forgery r.1 r.2.1.s
/-- **The forgers in the model over mlkemS**, and the three solvers. -/
def advD (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) : RAdvA mlkemS Out := fun E => .coin Orc.padLaw fun pad => tR seedsK (padS code room W A pad E)
def advTD (W : Num → Com) (A : AdvA (Timed XQ) Forgery) : CAdvA mlkemS Out := fun E =>
  .coin Orc.padLaw fun pad => tT seedsK (padTS code room C W A pad E)
def redOfS (W : Num → Com) (z : Size) (B : RAdvA mlkemS Out) : RedS :=
  let F := forgerA (simP mlkemS) simB codec (setupOf W) z.cap ⟨z.n, z.k, z.r⟩ false a1025 B
  ⟨distOf F, solveOf F, kemA codec (setupOf W) z.cap z.n false B⟩
def reduceD (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) (z : Size) : RedS := redOfS W z (advD code room W A)
def reduceTD (W : Num → Com) (C : Clock) (A : AdvA (Timed XQ) Forgery) (z : Size) : RedS := redOfS W z (clockedA C.model (advTD code room C W A))
end
end Threshold.Moulin
