import Sylvanite.Spec.Cost.Layer
import Sylvanite.Spec.Cost.Omu
import Sylvanite.Spec.Final.Claims
import Meta.Num
/-!
The parts of the claims with running time (Spec/Cost/Sharp.lean), which have the form of the claims on servers in
Spec/Final/Claims.lean: the reductions as machines with bounded running time (`Machines`, `Run`, `Fair`, `Cheap`), the
adversary's limits `Effort`, and the bound `server`. The adversary may
tick; each machine runs it once and passes its ticks on.
-/
open ENNReal Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Cost
open Final Model Scheme Seeding

/-- The adversary without its ticks. -/
noncomputable def untimed {G α} {RG : G → Type} (A : timed.Adv G RG α) : Rom.Adv G RG α :=
  A.subst fun
    | .inl (.inl _) => .pure ()
    | .inl (.inr b) => alone (Comp.ask (Q := Rom.E ⊕ Bytes) (R := SumR Rom.RE fun _ => Block) (.inr b))
    | .inr g => call g

/-- The calls of `Pw`, where enrolment carries the password. -/
inductive Told
  | pw (q : Pw)
  | set (x : Bytes)

abbrev Told.Out (Leak : Type) : Told → Type
  | .pw q => q.Ans Leak
  | .set _ => Unit

/-- The password guesser that draws the password itself, hands it over and forgets it. -/
noncomputable def drawn {α Leak} (A : timed.Adv Pw (Pw.Ans Leak) α) : timed.Adv Told (Told.Out Leak) α :=
  A.subst fun
    | .inl q => own q
    | .inr (.enrol D) => Comp.coin D >>= fun x => call (RG := Told.Out Leak) (.set x)
    | .inr q => call (RG := Told.Out Leak) (.pw q)

/-- Apart from ticks, no oracle tells the two programs apart. -/
def Alike {G α} {RG : G → Type} (A B : timed.Adv G RG α) : Prop :=
  ∀ (τ : Type) (h : ∀ q, τ → PMF (_ × τ)) (t : τ), (untimed A).run h t = (untimed B).run h t

/-- A forger against one key, given as bytes; `none` is a refusal of one of its layers. -/
abbrev Forger (Z : Suite) := Bytes → timed.Adv (WOQ Z) WOR (Option (WForgery Z))

/-- The constants of `omu::step`, and for each kind of adversary, bound `u` on its keys and key number
`i`, the forger that layers make of it. -/
structure Machines (Z : Suite) (Leak : Type) where
  o : Z.H.Out → Bytes
  cx : params_ctx.Ctx
  /-- By kind (0: `B`, 1: `U` and `V`, 2: the PRF) and column. -/
  conf : ℕ → ℕ → omu.Conf
  omu : (i : ℕ) → timed.Adv Srv (Srv.Ans Leak) Forgery → Forger Z
  prf : ∀ {α : Type}, (u i : ℕ) → timed.Adv Srv (Srv.Ans Leak) α → Forger Z
  pw : (u i : ℕ) → timed.Adv Told (Told.Out Leak) Bytes → Forger Z

namespace Machines
variable {Z : Suite} {Leak : Type} (M : Machines Z Leak) (F : Forger Z)

noncomputable def onB (i : Fin Z.P.m) (A : Matrix (Fin Z.P.n) (Fin Z.P.n) Z.P.Rq) (y : Fin Z.P.n → Z.P.Rq) :=
  mlweMachine M.o (M.conf 0 i) M.cx F A y

noncomputable def onUV (j : Fin ((Z.P.e + 1) * Z.P.m))
    (A : Matrix (Fin Z.P.n ⊕ Fin Z.P.m) (Fin Z.P.n) Z.P.Rq) (y : Fin Z.P.n ⊕ Fin Z.P.m → Z.P.Rq) :=
  mlweMachine M.o (M.conf 1 j) M.cx F (fun r => A (finSumFinEquiv.symm r)) fun r => y (finSumFinEquiv.symm r)

noncomputable def onPrf := prfMachine M.o (M.conf 2 0) M.cx F

/-- The advantages against Module-LWE, one machine for each column, and against the PRF. -/
noncomputable def solves : ℝ≥0∞ :=
  ∑ i, mlweAdv Z.P (Consts.cbdElt Z.P) _ (fun A y => (M.onB F i A y).law.map (· = some true))
    + ∑ j, mlweAdv Z.P (Consts.cbdElt Z.P) _ (fun A y => (M.onUV F j A y).law.map (· = some true))
    + prfAdv Z.P ((· = some true) <$> (M.onPrf F).prog)

/-- On every path these machines return within `t` steps. The PRF is asked at most for the slots of `e`
requests, once for each of `v` tests, and once more. -/
def Run (t e v : ℕ) : Prop :=
  (∀ i A y, (M.onB F i A y).Runs t) ∧ (∀ j A y, (M.onUV F j A y).Runs t) ∧
    (M.onPrf F).Runs t ∧ (M.onPrf F).Calls ((2 * Z.P.nMain + Z.P.nChk) * e + v + 1)

def isStep {X} : Op ⊕ X → Prop | .inl (.tick n) => 1 ≤ n | _ => False

/-- Apart from `Op.word`, these machines draw only uniform words, at one step each. -/
def Fair : Prop :=
  (∀ i A y, Words isStep (M.onB F i A y)) ∧ (∀ j A y, Words isStep (M.onUV F j A y)) ∧
    Words isStep (M.onPrf F)

end Machines

/-- The numbers in a call. -/
def srvNums : Srv → List ℕ
  | .key src => src.toList.map Prod.fst
  | .corrupt i | .upkeep i | .eval i .. | .value i .. | .check i .. | .session i .. | .start i ..
  | .finish i _ => [i]
/-- Corruptions, which `Count` leaves out; `Extra.spare` counts them, and with passwords also enrolments. -/
def corrupts : Srv → ℕ | .corrupt _ => 1 | _ => 0
def Told.spare : Told → ℕ | .pw (.srv q) => corrupts q | .set _ => 1 | _ => 0
def srvStrs : Srv → List Bytes
  | .key src => src.toList.map Prod.snd
  | .corrupt _ | .upkeep _ => []
  | .eval _ t x | .value _ t x => [t, x]
  | .check _ t x y => [t, x, y]
  | .session _ t xs _ | .start _ t xs => t :: xs
  | .finish _ r => [r]
/-- A password counts as a number that is small if the password has fewer than 65535 bytes. Enrolment
without a password is excluded. -/
def toldNums : Told → List ℕ
  | .pw (.srv q) => srvNums q
  | .pw (.steal i _) | .pw (.watch i _) | .pw (.start i _) | .pw (.cli (.start i ..))
  | .pw (.cli (.finish i _)) => [i]
  | .pw (.cli (.load _)) => []
  | .pw (.enrol _) => [2 ^ 128]
  | .set x => [if x.length < 65535 then 0 else 2 ^ 128]
def toldStrs : Told → List Bytes
  | .pw (.srv q) => srvStrs q
  | .pw (.steal _ t) | .pw (.watch _ t) | .pw (.start _ t) | .pw (.cli (.start _ t _))
  | .pw (.cli (.finish _ t)) | .set t => [t]
  | .pw (.cli (.load (.full pk r))) => pk :: r.toList
  | .pw (.cli (.load (.short s r))) => [s, r]
  | .pw (.enrol _) => []
def Told.srvCalls : Told → List Srv | .pw q => q.srvCalls | _ => []
def Told.cliCalls : Told → List (Cli Unit) | .pw q => q.cliCalls | _ => []

def forged (f : Forgery) : List Bytes := f.2.1 :: f.2.2.flatMap fun io => [io.1, io.2]

/-- The limits of the machines. The ticks of `A` add up to at most `t` steps. It writes numbers below 2^128, at most 2^10
strings in a call and strings below 2^30 bytes. It writes at most `l` bytes in all its calls, hash calls included, and
`l` in its output, where each string and each call counts one more. All this holds whatever the answers, so an adversary
that relays answers cuts them to their largest length. -/
structure Effort {G α} {RG : G → Type} (A : timed.Adv G RG α) (nums : G → List ℕ)
    (strs : G → List Bytes) (out : α → List Bytes) (t l : ℕ) : Prop where
  ticks : Ticks A t
  writes :
    let w (m : List Bytes) := if m.length ≤ 2 ^ 10 ∧ ∀ b ∈ m, b.length < 2 ^ 30 then size m + 1 else l + 1
    A.Bound (Sum.elim (Sum.elim (fun _ => 0) fun b => w [b]) fun q =>
      if ∀ i ∈ nums q, i < 2 ^ 128 then w (strs q) else l + 1) l
      fun a => (∀ b ∈ out a, b.length < 2 ^ 30) ∧ size (out a) ≤ l

/-- Hash calls of the adversary and of the code that the layers run, one for each string hashed. -/
def strings (n : Count) : ℕ :=
  n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 24 * n.eval + 2 ^ 31 * n.load + 2 ^ 8 * (n.value + n.check) +
    2 ^ 40 * n.session + 2 ^ 46 * n.start + 2 ^ 14 * (n.close + n.finish) + 2 ^ 21

/-- The steps of the machines for the calls of the game, which have `l` bytes. -/
def overhead (n : Count) (l : ℕ) : ℕ :=
  2 ^ 26 * l + 2 ^ 37 * n.check + 2 ^ 48 * (n.eval + n.value + n.close + n.finish) +
    2 ^ 61 * (n.key + n.upkeep + n.session + n.load + 1) + 2 ^ 75 * n.start

variable {Z : Suite} {Leak : Type} (Γ : Play Rom Leak) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak)
  (L : S.Last) (Y : Simulator Rom Rom Leak) (M : Machines Z Leak) (k : Numbers)

/-- The bound for servers with `u` keys, where `F i` attacks key number `i`. -/
noncomputable def server (F : ℕ → Forger Z) (u T : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range u, (k.K * (M.solves (F i) + T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 5)) + T ^ 2 / 2 ^ num(digestBits - 4) + 1 / 2 ^ 200)

/-- The machines for `F i` are cheap; if the coins of `A` are words, so are theirs. -/
def Cheap {G α} {RG : G → Type} (A : timed.Adv G RG α) (F : ℕ → Forger Z) (u t e v : ℕ) : Prop :=
  ∀ i < u, M.Run (F i) t e v ∧ (Words isTick A → M.Fair (F i))

end Sylvanite.Cost
