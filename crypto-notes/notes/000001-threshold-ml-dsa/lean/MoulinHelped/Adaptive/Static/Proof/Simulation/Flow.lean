-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Flow`.
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Adaptive.Static.Model.Steps
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open Shared.Gauss (Chal)
variable {G : Setup} {β : Type} (g : Oracles)

def Ask.ans : (x : Ask) → x.Ans
  | .matrix rho => g (.a rho)
  | .weights rid ω => g (.tie rid ω)
  | .spend key A m => Up.Table.mu g (key.pk A) m
  | .offsets r A mu wt => fun τ => if τ < 32 then (wt τ).bind (Up.Table.pick g r A mu) else none
  | .store .. => ()
  | .report _ => ()
def State.did (a : OnlineRun G) (s : State G) : Ask → State G
  | .spend key A m => { s with sessions := (key.keyNo, a.transcript, m, Up.Table.mu g (key.pk A) m) :: s.sessions }
  | .store key share => { s with stored := (a.party, key, share a.own.2) :: s.stored }
  | .report key => { s with reports := (a.party, key) :: s.reports }
  | _ => s
def PartySteps.asks : PostCommit G β → List Ask | .ask x k => x :: asks (k (x.ans g)) | _ => []
def PartySteps.head : PostCommit G β → PostCommit G β | .ask x k => head (k (x.ans g)) | p => p

section
variable (t : Task G) (i : Party G)
def spreadRest (n : ℕ × ℕ) (own : Vals) (more : OutputShares → Vals) : PostCommit G (Vals × Vals) := do
  let b := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
  let c ← fitted t.parties t.f (← listing i t.parties t.parties fun o => cat b own (more o))
  pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip b (c 0))
def keyMore (W : Weights) (o : OutputShares) : Vals := cat (2, 0) (o .testBits) (rowsOn W (movedValues o))
def keyEnd (no of : ℕ) (r : Vals) (ω : Omega) (W : Weights) (z : Vals × Vals) : PostCommit G Unit := do
  require ((z.2 0).1 = 1 ∧ (z.2 1).1 = 1 ∧ ∀ c < 1536, (z.1 c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((z.2 (2 + l)).1 - (r (1280 + l)).1).valMinAbs - weigh W (fun k => (r k).1.valMinAbs) l : ℤ) : Fq) =
    (z.2 l).2 + (rowsOn W r l).2)
  tagTest t i of 6 (keyTagged r) (skip (4253, 2597) r) 0
  storing t.parties ⟨no, of, t.committee, rhoOf ω, reduced fun c => (z.1 c).1⟩ (keyTagged r)
def keyMid (rid : Dig) (no of : ℕ) (r v : Vals) : PostCommit G Unit := do
  let ω : Omega := fun l => (v l).1
  let A ← ask (.matrix (rhoOf ω)); let W ← ask (.weights rid ω)
  openBatched t i (1536, 0) (publicVectorShares A) (keyMore W) >>= keyEnd t i no of r ω W
def loadEnd (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) (z : Vals × Vals) : PostCommit G ReadyBatch := do
  let A ← ask (.matrix key.rho)
  pure ⟨key, A, fun k => (z.1 k).1, fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩
def signW (A : Mat) (ts : List ℕ) (o : OutputShares) : Vals := ofQ (byAttempt ts 1536 fun τ => nth (imageOf A fun k => (o (.nonce τ) k).2))
def signZ (c : ℕ → Option Chal) (o : OutputShares) (τ : ℕ) : Vec 5 Fq :=
  fun k => (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k
def signEnd (c : ℕ → Option Chal) (live : List ℕ) (acc : Vals) : PostCommit G Unit := do
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  require (taken ≠ [])
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (signZ c o τ)) } } fun _ _ => .fail
def accPoints (live : List ℕ) (gv : ℕ → Option Fp) (o : OutputShares) : Vals :=
  ofP (byAttempt live 1 fun τ _ => ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1)
def signAcc (c : ℕ → Option Chal) (live : List ℕ) (v : Vals) : PostCommit G Unit :=
  openChecked t i (accPoints t live (gvOf live v)) (.accept (gvOf live v)) >>= signEnd c live
def gvPoints (d : ℕ → Fp) (c : ℕ → Option Chal) (live : List ℕ) (o : OutputShares) : Vals :=
  ofP (byAttempt live 1 fun τ _ => testShare t d ((c τ).getD 0) τ o)
def signGv (p : ReadyBatch) (ts : List ℕ) (mu : Bytes) (z : Vals × Vals) : PostCommit G Unit := do
  let pick ← ask (.offsets t.row p.A mu (tildes p ts z.1))
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  require (live ≠ [])
  openChecked t i (gvPoints t p.maskedKey c live) (.testValue c) >>= signAcc t i c live
def keySum (o : OutputShares) : Vals := let L := weightIn t.dealers.toFinset i
  cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (L • movedValues o - o .wideMask)) (L • tagRelations o) + o .pad)
def handSum (ρ : ℕ) (o : OutputShares) : Vals := if i ∈ t.parties then cut (5912, 2608) (weightIn t.parties i • o .key + o .pad) else
  cat (5912, 2608) 0 (cut (16, 32) (weightIn ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset i • triples o + o .pad))
def handShare (d : Vals) (o : OutputShares) : Vals := cut (5912, 2608) (o .keyMask + d)
def handFit (r : Kp × Kq) (o : OutputShares) : Vals := fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest))
def handCoin (key : KeyInfo) (ρ no : ℕ) (d : Vals) : PostCommit G Unit := do
  require (i ∈ t.receivers)
  tagTest t i key.keyNo 7 (handShare d) (skip (5912, 2608) d) handFit
  storing t.receivers { key with runNo := no, committee := ρ } (handShare d)

theorem signing_eq (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : signing t i p ts m = .ask (.spend p.key p.A m) fun mu =>
    .send { echo := t.parties } fun _ _ =>
      openBatched t i (0, 1536 * ts.length) (signW p.A ts) 0 (.w p.A (p.on ts)) >>= signGv t i p ts mu := rfl
end

structure Crowd (G : Setup) where (no of : ℕ) (base : Transcript G) (told : ℕ → Option (ℕ → Fp)) (E : Party G → OutputShares)
variable (C : Crowd G) (i : Party G) (d : Transcript G)
abbrev Crowd.t : Task G := C.base.task
def Crowd.len : ℕ := C.base.past.length + 1
def Crowd.at : ℕ := d.past.length - C.len
def Crowd.rep (k : ℕ) : Broadcast G := d.reply (C.len + k)
def Crowd.Under : Prop := C.len ≤ d.past.length ∧ d.upto (C.len - 1) = C.base
def Crowd.tot : OutputShares := secretOf C.t.parties C.t.f C.E
def Crowd.totT : OutputShares := secretOf C.t.testers (C.t.degree true) C.E
def Crowd.rid : Dig := (C.base.reply 1).sid
def Crowd.ω : Omega := fun l => (C.tot .seedCoin l).1
def Crowd.A : Mat := g (.a (rhoOf C.ω))
def Crowd.W : Weights := g (.tie C.rid C.ω)
def Crowd.Tz : Vals := cut (1536, 0) (publicVectorShares (C.A g) C.tot)
def Crowd.diff : Vals := cut (2816, 0) (C.tot .key - C.tot .keyMask)
def Crowd.pool (key : KeyInfo) : ReadyBatch := let A := g (.a key.rho)
  ⟨key, A, fun k => (C.diff k).1, fun τ => (C.told τ).map fun x => fun k =>
    ((C.base.reply 4).word (1536 * τ + k)).2 + Common.image A (rounded C.t x 0) k⟩
def Crowd.ts : List ℕ := (C.rep d 3).request.1
def Crowd.msg : Bytes := (C.rep d 3).request.2
variable (key : KeyInfo)
def Crowd.mu : Bytes := Up.Table.mu g (key.pk (g (.a key.rho))) (C.msg d)
def Crowd.w : Vals := cut (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d) C.tot)
def Crowd.pick : ℕ → Option Pick :=
  (Ask.offsets C.t.row (g (.a key.rho)) (C.mu g d key) (tildes (C.pool g key) (C.ts d) (C.w g d key))).ans g
def Crowd.c (τ : ℕ) : Option Chal := (C.pick g d key τ).map (·.c)
def Crowd.live : List ℕ := (C.ts d).filter (C.c g d key · ≠ none)
def Crowd.gv : Vals := gvPoints C.t (C.pool g key).maskedKey (C.c g d key) (C.live g d key) C.tot
def Crowd.acc : Vals := accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key)) C.tot

def Crowd.lag (C : Crowd G) (k : ℕ) : ℕ := match C.t with | .keygen _ => k + 2 | _ => k - 1
def Crowd.keyNo (C : Crowd G) : ℕ := match C.t with | .reshare _ k _ => k.keyNo | _ => C.of
def Crowd.coinAt (C : Crowd G) : ℕ := match C.t with | .reshare .. => 7 | _ => 6
def Crowd.record (C : Crowd G) (d : Transcript G) : OutputShares → Vals :=
  match C.t with | .reshare .. => handShare (C.rep d 1).sum | _ => keyTagged (C.rep d 1).sum
def Crowd.sums (C : Crowd G) (d : Transcript G) : Vals :=
  skip (match C.t with | .reshare .. => (5912, 2608) | _ => (4253, 2597)) (C.rep d 1).sum
def Crowd.more (C : Crowd G) : Kp × Kq → OutputShares → Vals := match C.t with | .reshare .. => handFit | _ => 0
def Crowd.r (C : Crowd G) : Kp × Kq := wide (entryCoin C.coinAt C.totT)
def Crowd.l (C : Crowd G) (d : Transcript G) : Vals := entryKey (C.record d) C.more C.r C.totT
def Crowd.y (C : Crowd G) (d : Transcript G) : Kp × Kq := wide (entryGap (C.record d) (C.sums d) C.r (C.l d) C.totT)
def Crowd.z (C : Crowd G) (d : Transcript G) : Vals := entryTest (C.sums d) (C.y d) C.totT
def Crowd.entry (C : Crowd G) (d : Transcript G) : ℕ → OutputShares → Vals
  | 2 => entryCoin C.coinAt
  | 3 => entryKey (C.record d) C.more C.r
  | 4 => entryGap (C.record d) (C.sums d) C.r (C.l d)
  | _ => entryTest (C.sums d) (C.y d)
def Crowd.testing (C : Crowd G) (i : Party G) (d : Transcript G) : ℕ → PostCommit G Unit
  | 2 => tagTest C.t i C.keyNo C.coinAt (C.record d) (C.sums d) C.more
  | 3 => testedKey C.t i C.keyNo (C.record d) (C.sums d) C.more C.r
  | 4 => testedGap C.t i C.keyNo (C.record d) (C.sums d) C.r (C.l d)
  | 5 => testedTest C.t i C.keyNo (C.record d) (C.sums d) (C.y d)
  | _ => require (wide (C.z d) = 0)
def Crowd.made : KeyInfo := ⟨C.no, C.of, C.t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩
def Crowd.moved (C : Crowd G) (key : KeyInfo) (ρ : ℕ) : KeyInfo := { key with runNo := C.no, committee := ρ }
def Crowd.writes : KeyInfo := match C.t with | .reshare _ key ρ => C.moved key ρ | _ => C.made g
def Crowd.stores : Finset (Party G) := match C.t with | .reshare .. => C.t.receivers | _ => C.t.parties

def Crowd.flow : PostCommit G (Option ReadyBatch) := let t := C.t; let r := (C.rep d 1).sum
  match t with
  | .keygen _ => (fun _ => none) <$> match C.at d with
    | 0 => keygenFinish t i C.rid C.no C.of
    | 1 => openChecked t i (· .seedCoin) >>= keyMid t i C.rid C.no C.of r
    | 2 => keyMid t i C.rid C.no C.of r (C.tot .seedCoin)
    | 3 => spreadRest t i (1536, 0) (codeword t.f (C.Tz g) (G.point i)) (keyMore (C.W g)) >>= keyEnd t i C.no C.of r C.ω (C.W g)
    | 4 => keyEnd t i C.no C.of r C.ω (C.W g) (C.Tz g, keyMore (C.W g) C.tot)
    | 9 => ask (.report (C.made g))
    | n => if n < 9 then C.testing i d (n - 2) >>= fun _ => storing t.parties (C.made g) (keyTagged r) else .fail
  | .batch _ key _ => let p := C.pool g key; let ts := C.ts d; let word := (C.base.reply 4).word
    match C.at d with
    | 0 => some <$> openMaskedKey t i key word C.told
    | 1 => some <$> (spreadRest t i (2816, 0) (codeword t.f C.diff (G.point i)) 0 >>= loadEnd t key word C.told)
    | 2 => some <$> loadEnd t key word C.told (C.diff, 0)
    | n => (fun _ => none) <$> match n with
      | 3 => signing t i p ts (C.msg d)
      | 4 => openBatched t i (0, 1536 * ts.length) (signW p.A ts) 0 (.w p.A (p.on ts)) >>= signGv t i p ts (C.mu g d key)
      | 5 => spreadRest t i (0, 1536 * ts.length) (codeword t.f (C.w g d key) (G.point i)) 0 >>= signGv t i p ts (C.mu g d key)
      | 6 => signGv t i p ts (C.mu g d key) (C.w g d key, 0)
      | 7 => signAcc t i (C.c g d key) (C.live g d key) (C.gv g d key)
      | 8 => signEnd (C.c g d key) (C.live g d key) (C.acc g d key)
      | _ => .fail
  | .reshare _ key ρ => (fun _ => none) <$> match C.at d with
    | 0 => resharing t i key ρ C.no
    | 1 => handCoin t i key ρ C.no r
    | 6 => ask (.report (C.moved key ρ))
    | n => if n < 6 then C.testing i d (n + 1) >>= fun _ => storing t.receivers (C.moved key ρ) (handShare r) else .fail
def Crowd.echo (n : ℕ) : Finset (Party G) := match C.t with
  | .keygen _ => if 1 ≤ n ∧ n ≤ 8 then C.t.parties else ∅
  | .batch .. => if n ≠ 2 ∧ n ≤ 7 then C.t.parties else ∅
  | .reshare .. => if 1 ≤ n ∧ n ≤ 4 then C.t.testers else if n = 5 then C.t.receivers else ∅

def Crowd.pick' : ℕ → Option Pick :=
  (Ask.offsets C.t.row (g (.a key.rho)) (C.mu g d key) (tildes (C.pool g key) (C.ts d) (C.rep d 4).sum)).ans g
def Crowd.c' (τ : ℕ) : Option Chal := (C.pick' g d key τ).map (·.c)
def Crowd.live' : List ℕ := (C.ts d).filter (C.c' g d key · ≠ none)
def Crowd.brief : PostCommit G Unit := match C.at d with
  | 3 => fastSigning C.t i (C.pool g key) (C.ts d) (C.msg d)
  | 4 => shortGv C.t i (C.pool g key) (C.ts d) (C.mu g d key) (C.rep d 4).sum
  | 5 => shortAcc C.t i (C.c' g d key) (C.live' g d key) (C.rep d 5).sum
  | 6 => shortShut C.t i (C.c' g d key) (C.live' g d key) (C.rep d 5).sum (C.rep d 6).sum
  | _ => .fail
def Crowd.briefSent : Outgoing G OutputShares := let c := C.c' g d key; let l := C.live' g d key
  match C.at d with
  | 3 => sentW (g (.a key.rho)) (C.ts d) ((C.pool g key).on (C.ts d))
  | 4 => sentGv C.t (C.pool g key).maskedKey c (C.ts d) l (C.rep d 4).sum
  | 5 => sentAcc C.t i c l (C.rep d 5).sum
  | _ => sentShut C.t i c l (C.rep d 5).sum (C.rep d 6).sum
def Crowd.term : Vals := match C.t with | .batch _ key _ => depositShare C.t i (C.pool g key) (C.E i) | _ => 0
end MoulinHelped.Adaptive
