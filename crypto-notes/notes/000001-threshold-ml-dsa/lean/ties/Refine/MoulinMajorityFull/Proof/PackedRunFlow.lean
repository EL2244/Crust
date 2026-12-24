import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.OnlineIs
import Refine.MoulinMajorityFull.Proof.PackedRunLaws
open Common Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull
def Prog.settle (m : Prog) : Prog := { m with val := fun ys w => m.val (m.path ys) w }
namespace PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {Self S : Type}

structure Setting (G : Setup) (Self S : Type) where
  (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop)
  (Mid : link.received.Received → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (cls : params.Params) (coord : Option batch.CoordinatorPart)
  (key : Option fips.PublicKey) (party : Bool) (A : Mat) (R : Views G S)
namespace Setting
variable (C : Setting G Self S)
abbrev run : prep.Running Self := C.I.openOpenerInst.prepRunningInst
def keeps : Bool := C.party && decide (C.i ∈ C.t.signers)
def V (s : S) : Dealt := valsOf C.party C.t C.i (C.p.own s)
structure Ok [X : MoulinMajority.Rust.Ext] : Prop where
  laws : Laws C.I C.line C.p C.At C.Mid C.t C.i C.cls C.coord C.party C.A C.R
  task : Packed.Ok C.t
  party : C.i ∈ C.t.parties
  cls : ClassReads C.cls (G.params C.t.committee)
  coord : C.party = true ↔ C.coord = none
  key : (C.party = true ↔ C.key = none) ∧ ∀ k ∈ C.key, ∃ rho T, PublicKeyIs k rho C.A T
  wide : System.Platform.numBits = 64
end Setting

structure Rests (t : MoulinMajority.Task G) (n : ℕ) (c : packed.program.Packed) (mw ms : Prog) : Prop where
  named : 4 ≤ n → c.next.val = c.named.val.length
  reads : ∀ e ∈ c.reads.val, e.1.val < placesTo t n
  count : mw.count = placesTo t (max n 4)
  taken : mw.taken false = start t (min (max n 4) 11) ∧ mw.taken true = 0
  ready : (∀ w, mw.wait w = false) ∧ ∀ w, ms.wait w = false
  room : mw.Fits ((13 - n) * 2 ^ 26) ∧ ms.Fits ((13 - n) * 2 ^ 26) ∧ mw.products ≤ n * 2 ^ 24 ∧ ms.products ≤ 2 ^ 24 ∧
    (n ≤ 6 → mw.kept = []) ∧ ms.kept.length ≤ n * 2 ^ 25
  summed : ms.count = (if 8 ≤ n then 256 * t.attempts else 0) ∧ ms.landed = ms.count ∧ ms.values.length = ms.count ∧
    ms.taken false = 0 ∧ ms.taken true = 2816 + if 8 ≤ n then 256 * t.attempts else 0

structure Stage (C : Setting G Self S) (n : ℕ) (x : Self) (s : S) (γ : ℕ → Broadcast G) (fl : packed.prepare.Flow)
    (mw ms : Prog) : Prop where
  stage : C.At n x s
  pk : Is fl.packed C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms
  rests : Rests C.t n fl.packed mw ms
  r3 : 4 ≤ n → γ 3 = C.R.r3 s ∧ Packed.Test C.t γ 3
  word : 8 ≤ n → (γ 7).word = C.R.word s
  ground : GroundIs C.party C.t (C.R.told s) fl.ground
  on : RoundsOn C.t C.R C.cls s fl.on
  attempts : fl.attempts.val = C.t.attempts
  cx : Audit.Tab IsP (show alloc.vec.Vec field.Fp from fl.cx).val (if C.keeps then 2816 * C.t.candidates else 0)
    fun j => (nonceMask C.t C.i (C.p.own s) j).1
  mq : Audit.Tab IsQ (show alloc.vec.Vec field.Fq from fl.mq).val (if C.keeps then 2816 * C.t.candidates else 0)
    fun j => (nonceMask C.t C.i (C.p.own s) j).2
  m : Circ.Holds ms fl.m 2816 fun _ g => MoulinMajority.read (C.V s) (keptValue C.t g)
  dy : Audit.Tab IsQ fl.dy.val (if C.party = true ∨ n = 3 then 0 else 2816 * C.t.candidates) (C.R.dy s)

variable (t : MoulinMajority.Task G) (V : Dealt)
def SumsAt (mw : Prog) (sums : List (Std.Array program.Masked 3#usize)) : Prop := sums.length = t.attempts / 4 ∧
  ∀ b (hb : b < sums.length), ∀ e (he : e < sums[b].val.length), Circ.Holds mw sums[b].val[e].values (44 * polysPerUnit t)
    fun _ p => MoulinMajority.read V (out t 4 (inBlock t 3 e (44 * polysPerUnit t * b + p)))
def BitsAt (mw : Prog) (bits : program.Wires) : Prop := (∃ B, wv bits = Wv.run B (764 * attemptGroups t)) ∧
  Circ.Holds mw bits (764 * attemptGroups t) fun _ j => MoulinMajority.read V (out t 4 (3 * polysPerVector t + j))
def MadeAt (member : Bool) (r : Broadcast G) (ρ : ℕ → ℕ → Moulin.Fp) (c : program.Program) (ms : Prog) (made : List packed.prepare.Made) :
    Prop := made.length = t.attempts / 4 ∧ ∀ b (hb : b < made.length), IsW c made[b].nx (wv made[b].nx) ∧
  ms.Has (wv made[b].nx) 11264 (fun _ g => MoulinMajority.read V (nonceCoeffs t r (4 * b + g / 2816) (g % 2816))) ∧
  Audit.Tab IsP made[b].revealed.val 11264 fun g => if member then 0 else shownOf t ρ (4 * b + g / 2816) (g % 2816)
def UAt (γ : ℕ → Broadcast G) (ms : Prog) (u : List program.Masked) : Prop := u.length = t.attempts ∧
  (∀ τ (h : τ < u.length), Circ.Holds ms u[τ].values 256
    fun _ j => MoulinMajority.read V (keptValue t (2816 + 256 * τ + j)) + ((γ 7).sum (256 * τ + j)).1) ∧
  ∀ ys, ms.seen (ms.path ys) = (spent t γ).map fun x => ((x.1.1.map fun p => (MoulinMajority.read V p.1, MoulinMajority.read V p.2), MoulinMajority.read V x.1.2), x.2)
structure GoodAt (γ : ℕ → Broadcast G) (c : program.Program) (ms : Prog) (good : List (Usize × program.Wires)) : Prop where
  rising : (good.map (·.1.val)).Pairwise (· < ·)
  cover : ∀ τ, τ ∈ good.map (·.1.val) ↔ (coinOf t γ τ).isSome
  coin : ∀ e ∈ good, IsW c e.2 (wv e.2) ∧ ∃ f, ms.Has (wv e.2) 121 f ∧
    (ms.follows = false → ∀ ys, ∀ j < 121, f ys j = MoulinMajority.read V ((coinOf t γ e.1.val).getD 0 j))

structure OutputsAt (C : Setting G Self S) (s : S) (γ : ℕ → Broadcast G) (outs : batch.Outputs) : Prop where
  attempts : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
    (coinOf C.t γ τ.val).isSome ∧
    Audit.Tab IsP shown.val 2816 (fun g => if C.party then 0 else shownOf C.t (C.R.read s) τ.val g) ∧
    Audit.Tab IsQ tr.image.val 1536 (fun j => if C.party then ((γ 7).word (1536 * τ.val + j)).2
      else nth (imageOf C.A (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s))) j) ∧
    Audit.Tab IsQ tr.z.val (if C.party then 0 else 1280) (after (2816 * candidateOf C.t (γ 3) τ.val) (C.R.dy s)) ∧
    (C.keeps = true → Online.PointsIs tr τ.val ((ended C.t γ).out C.i (C.p.own s)))
  rising : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·)
  cover : ∀ τ, (coinOf C.t γ τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ
  m : Audit.Tab IsP (show alloc.vec.Vec field.Fp from outs.m).val (if C.keeps then 2816 else 0)
    fun k => ((ended C.t γ).out C.i (C.p.own s) .keyMask k).1
end PackedRun
end Refine.MoulinMajorityFull
