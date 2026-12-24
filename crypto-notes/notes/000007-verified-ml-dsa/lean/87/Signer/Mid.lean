import Signer.RedDef
import Quant.Q.Closed
import Orc.Verify
import Game.Bytes
import Lang.Types
/-! Games between the hops of the proof. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat Sol bytesOf tOf tab abar polysQ unifT envLaw keyLaw)
open Modular (Fq)

noncomputable abbrev uY : List Y := FinSum.univ Y
/-- The inputs that the game hands to an entry. -/
def Fit : Entry → List Bytes → Prop
  | .keygen, l => ∃ ξ, l = [[], [], [], ξ] ∧ ξ.length = 32 ∧ IsBytes ξ
  | .sign .., l => ∃ M sk rnd, l = [[], M, sk, rnd] ∧ IsBytes M ∧ sk.length = 4896 ∧ IsBytes sk ∧ rnd.length = 32 ∧ IsBytes rnd
/-- What the proof of security asks of a program. -/
structure Fine (code : Entry → Lang.Proc) : Prop where
  refines : ∀ (O : Lang.Oracle) e ins, Fit e ins → Gives O (exec e ins) (Lang.marks O (code e) ins)
  checked : ∀ e, (code e).entryChecked = true
  cost : ∀ e, (code e).cost.any (· ≤ 2 ^ 17) = true
  four : ∀ e, (code e).head.params.length = 4

/-- One key: further commands make do nothing, and the key is not given away. -/
noncomputable def step1 (w : World) (c : Cmd) : Orc (Ans × World) :=
  match c with
  | .make => if w.keys = [] then step exec w c else .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail
  | _ => step exec w c
/-- Freshness is judged on μ, and a verifier that runs out refuses. -/
def wonMu (strong : Bool) (o : Forgery) (w : World) : Orc Bool := do
  let (g, M, σ) := (o.1, o.2.1.nat, o.2.2.nat)
  let pk := (w.keys.getD g ([], [])).1
  let tr ← hash .shake256 pk 64
  let μ ← hash .shake256 (tr ++ M) 64
  let l ← w.log.mapM fun (g', ext, m, σ') => do pure (g', ← if ext then pure m else hash .shake256 (tr ++ m) 64, σ')
  if l.any fun (g', m, σ') => g' = g ∧ m = μ ∧ (strong → σ' = σ) then return false
  return (← Fips.verify pk M σ) == some true
variable {G : Reg XQ Y}
noncomputable def gameMu (strong : Bool) (A : AdvQ G) : QP G XQ Y Bool :=
  (A.via step1 (fun _ => []) {}).bind fun r => .ofProg (wonMu strong r.1 r.2)

/-- No attempt was on this μ; strong: z is short, and no attempt showed μ, w1 and z. -/
def Fresh (strong : Bool) (x : Sol) (l : List (Req × View)) : Prop :=
  if strong then (∀ n < 1792, (x.z n).natAbs < 524168) ∧
    ∀ e ∈ l, ¬ (e.1.μ = x.μ ∧ e.2.w1 = Sig.Encode.w1Encode x.w1 ∧ e.2.z = some (tab 1792 x.z))
  else ∀ e ∈ l, e.1.μ ≠ x.μ
abbrev LowQ (G : Reg XQ Y) := QP G Low LowAns Sol
variable (E : Env) (A : Mat)
noncomputable def realGame (s : Nat → Int) (strong : Bool) (B : LowQ G) : QP G XQ Y Bool :=
  (B.via (realStep A E.chal s) (fun _ => []) []).bind fun r =>
    .ofProg (.ask (solPt r.1) fun y => .ret (decide (r.1.Ok A (tOf A s) (E.chal y) ∧ Fresh strong r.1 r.2)))
noncomputable def simRun (t : List Fq) (B : LowQ G) : QP G XQ Y (Sol × Book) := B.via (simStep A E.chal t) Book.ov []
noncomputable def freeGame (t : List Fq) (B : LowQ G) : QP G XQ Y Bool := (simRun E A t B).bind fun r => .ofProg (free E A t r)
def Solves (A : Mat) (x : Nat → Int) : Prop :=
  (∃ n < 3840, x n ≠ 0) ∧ (∀ n < 3840, (x n).natAbs ≤ 1048336) ∧ ∀ i < 8, abar A (polysQ x) i = 0
noncomputable def shortGame (t : List Fq) (B : LowQ G) : QP G XQ Y Bool := (simRun E A t B).map fun r => decide (Solves A (gap E A t r))
/-- Requests without shift and margin. -/
def Low.bare : Low → Prop | .inl _ => True | .inr r => r.v = [] ∧ r.b = 0
/-- The mean over tables, pads, ρ and keys. -/
noncomputable def overKeys (F : Env → Orc.Pad → Rho → (Nat → Int) → Rat) : Rat :=
  envLaw.E fun E => Orc.padLaw.E fun pad => (unifT Rho).E fun ρ => keyLaw.E fun s => F E pad ρ s
end MlDsa.Signer
