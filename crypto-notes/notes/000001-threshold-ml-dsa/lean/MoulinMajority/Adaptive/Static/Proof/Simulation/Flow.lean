-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Flow`.
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Adaptive.Static.Model.Steps
open Common Moulin MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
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
def keyStored (r : Vals) (o : OutputShares) : Vals :=
  cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + ((r k).1.valMinAbs : ℤ) + (r k).2)
def keyEnd (no of : ℕ) (r : Vals) (ω : Omega) (W : Weights) (z : Vals × Vals) : PostCommit G Unit := do
  require ((z.2 0).1 = 1 ∧ (z.2 1).1 = 1 ∧ ∀ c < 1536, (z.1 c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((z.2 (2 + l)).1 - (r (1280 + l)).1).valMinAbs - weigh W (fun k => (r k).1.valMinAbs) l : ℤ) : Fq) =
    (z.2 l).2 + (rowsOn W r l).2)
  storing t.parties ⟨no, of, t.committee, rhoOf ω, reduced fun c => (z.1 c).1⟩ (keyStored r)
def keyMid (rid : Dig) (no of : ℕ) (r v : Vals) : PostCommit G Unit := do
  let ω : Omega := fun l => (v l).1
  let A ← ask (.matrix (rhoOf ω)); let W ← ask (.weights rid ω)
  openBatched t i (1536, 0) (publicVectorShares A) (keyMore W) >>= keyEnd t no of r ω W
def loadEnd (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) (z : Vals × Vals) : PostCommit G ReadyBatch := do
  let A ← ask (.matrix key.rho)
  pure ⟨key, A, fun k => (z.1 k).1, fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩
def ReadyBatch.on (p : ReadyBatch) (ts : List ℕ) (τ : ℕ) : Vec 6 Fq := if τ ∈ ts then (p.image τ).getD 0 else 0
def signW (A : Mat) (ts : List ℕ) (o : OutputShares) : Vals := ofQ (byAttempt ts 1536 fun τ => nth (imageOf A fun k => (o (.nonce τ) k).2))
def tildes (p : ReadyBatch) (ts : List ℕ) (w : Vals) (τ : ℕ) : Option Digits :=
  (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + p.on ts τ k
def signZ (c : ℕ → Option Chal) (o : OutputShares) (τ : ℕ) : Vec 5 Fq :=
  fun k => (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k
def signEnd (c : ℕ → Option Chal) (live : List ℕ) (acc : Vals) : PostCommit G Unit := do
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  require (taken ≠ [])
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (signZ c o τ)) } } fun _ _ => .fail
def gvOf (live : List ℕ) (v : Vals) (τ : ℕ) : Option Fp := (live.idxOf? τ).map fun n => (v n).1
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
def handHeld (o : OutputShares) : Vals := if i ∈ t.parties then cat (2944, 1280) (o .key) (o .blind) else o .keyMask
def handShare (d : Vals) (o : OutputShares) : Vals := cut (2944, 1280) (o .keyMask + d)
def handRows (key : KeyInfo) (ρ no : ℕ) (d : Vals) (r : KP × ResharingField.Kq) : PostCommit G Unit := do
  let l ← listing i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers) fun o => ResharingField.fitSum (2944, 1280) r (handHeld t i o)
  require (i ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d))
  storing t.receivers { key with runNo := no, committee := ρ } (handShare d)
def handCoin (key : KeyInfo) (ρ no : ℕ) (d : Vals) : PostCommit G Unit := do
  handRows t i key ρ no d (ResharingField.wide ((← fitted t.parties t.f (← listing i t.parties t.parties (· .checkCoin))) 0))

theorem loading_eq (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) : openMaskedKey t i key word told =
    openBatched t i (2816, 0) (fun o => o .key - o .keyMask) >>= loadEnd t key word told := rfl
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
def Crowd.r : KP × ResharingField.Kq := ResharingField.wide (C.tot .checkCoin)

def Crowd.flow : PostCommit G (Option ReadyBatch) := let t := C.t; let r := (C.rep d 1).sum
  match t with
  | .keygen _ => (fun _ => none) <$> match C.at d with
    | 0 => keygenFinish t i C.rid C.no C.of
    | 1 => openChecked t i (· .seedCoin) >>= keyMid t i C.rid C.no C.of r
    | 2 => keyMid t i C.rid C.no C.of r (C.tot .seedCoin)
    | 3 => spreadRest t i (1536, 0) (codeword t.f (C.Tz g) (G.point i)) (keyMore (C.W g)) >>= keyEnd t C.no C.of r C.ω (C.W g)
    | 4 => keyEnd t C.no C.of r C.ω (C.W g) (C.Tz g, keyMore (C.W g) C.tot)
    | 5 => ask (.report ⟨C.no, C.of, t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩)
    | _ => .fail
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
    | 2 => handRows t i key ρ C.no r C.r
    | 3 => storing t.receivers { key with runNo := C.no, committee := ρ } (handShare r)
    | 4 => ask (.report { key with runNo := C.no, committee := ρ })
    | _ => .fail
def Crowd.echo (n : ℕ) : Finset (Party G) := match C.t with
  | .keygen _ => if 1 ≤ n ∧ n ≤ 4 then C.t.parties else ∅
  | .batch .. => if n ≠ 2 ∧ n ≤ 7 then C.t.parties else ∅
  | .reshare .. => match n with | 1 => C.t.parties | 2 => C.t.parties ∪ C.t.receivers | 3 => C.t.receivers | _ => ∅
def Crowd.Rows (ρ : ℕ) (x : Vals) : Prop := let n := (2944, 1280)
  ∃ y, (∀ j ∈ C.t.receivers \ G.corrupt, ResharingField.fitSum n C.r (C.E j .keyMask) = curve (G.f ρ) y (G.point j)) ∧
    ResharingField.wide (ResharingField.fitSum n C.r (cat n (C.tot .key) (C.tot .blind)) - y 0) = ResharingField.wide (ResharingField.fitSum n C.r x)
end MoulinMajority.Adaptive
