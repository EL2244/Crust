import MoulinCores.Witness.Engine.Signs.Plan
import MoulinCores.Witness.Engine.First.Honest.Plan

/-! # Signing runs on the engine as specified: the first kind

The batches are those of `Signs/Plan`, and helpers take their results after the pool and after the nonces. Private replies come in the strings of the rounds.
The steps after the message are those of `Witness/Wire/FirstCoordinator`. The coordinator names one tag key for all of `C⁺`. -/
noncomputable section
namespace MoulinCores.Run.Signs.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Wire.First.Witness Run.First
open Run.Honest (Meet ReadyAt)
open Run.First.Honest (dealt Zero)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f} (c : p.Crew)

section Ports
variable {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type}
/-- A move of the adversary, for any ports. -/
def ask (β : Type) (Y : Z → Type) (x : Bytes ⊕ Turn F Z) : Player F Z β Y (Two (fun _ => Out) (Turn.Reply β Y) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) β Y)) x
/-- The moves of batches in `Engine/Game`, as moves of the first kind. -/
def lift (β : Type) (Y : Z → Type) : (x : Bytes ⊕ F.Turn Z) → Player F Z β Y (Two (fun _ => Out) (Frame.Turn.Reply β Y) x)
  | .inl z => ask β Y (.inl z)
  | .inr (.draw j) => ask β Y (.inr (.draw j))
  | .inr (.start j x) => ask β Y (.inr (.start j x))
  | .inr (.collect j n) => ask β Y (.inr (.collect j n fun _ => {}))
  | .inr (.fail j n) => ask β Y (.inr (.fail j n))
  | .inr (.engine z) => ask β Y (.inr (.engine z))
  | .inr (.hash _) | .inr (.key ..) => pure none
  | .inr (.late x _) => pure (Wire.Call.refuse x, none)
/-- A move of `Wire/First` after the message. -/
def late (β : Type) (Y : Z → Type) : (x : Bytes ⊕ Wire.First.Move F.rings) → Player F Z β Y (Two (fun _ => Out) Wire.First.Move.Reply x)
  | .inl z => ask β Y (.inl z)
  | .inr (.hash z) => ask β Y (.inr (.hash z))
  | .inr (.call x _ _ reply) => ask β Y (.inr (.late x reply))
  | .inr (.deposit j y named) => ask β Y (.inr (.deposit j y named))
  | .inr (.answer a j e) => ask β Y (.inr (.answer a j e))
/-- The steps after the message, beside the clerk. -/
def after (k : Public) (msg : Bytes) (lead : High) : Wire.First.Player F.rings (Option Sig) :=
  Prod.fst <$> (MoulinCores.Honest.second (p.signers c) 2 k msg).serve (clerk panel c (1, 0) fun _ => {}) { lead := update 0 (2, 0) lead }
variable (ν : Vec 5 Short → PMF Pair) (N : Counts) (H : Bytes → Out) (T : (z : Wire.First.Table F.rings) → z.Val)
/-- The code with `H` and `T` in place of the oracles beside the engine. -/
def plain {α : Type} (m : Run.First.Code F Q A α) : Prog Q A α := m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (T z)
/-- One move, with the memory of the first kind and the state of a host `h` behind the ports. -/
def step (E : Ports F ∅ C' Q A Z β Y) (h : (z : Q) → σ → PMF (A z × σ)) (key : Key) :
    (x : Bytes ⊕ Turn F Z) → Home F ∅ C' × σ → PMF (Two (fun _ => Out) (Turn.Reply β Y) x × Home F ∅ C' × σ) :=
  under h fun x s => plain H T (match x with | .inl z => (·, s) <$> outer (.inr z) | .inr x => turn panel N ν E key x s)
end Ports

/-- The memory at the message, with the points `hd` at `C⁺`. -/
structure Ready (key : Key) (χ : F.Weights) (hd : F.rings.Holds) (s : Home F ∅ C') (V : Vault p) (lead : High) : Prop where
  base : ReadyAt c key 2 none hd s.base V lead
  named : s.more.key = (dealt χ).named ∧ ∀ n < 3, s.more.named n = some fun _ => {}
  fresh : s.more.checked = ∅ ∧ s.more.answered = ∅ ∧ s.more.deposited = ∅ ∧ s.kept = 0
  pool : (desk s.base.toFront s.more).pool 1 = 0
  requests : (∃ r, s.base.desk.book.requests[0]? = some r ∧ r.program = .kits ∧ r.crew = c ∧ r.size = 1) ∧
    ∃ r, s.base.desk.book.requests[1]? = some r ∧ r.program = .nonces ∧ r.crew = c ∧ r.size = 1
  tags : ∀ j ∈ p.signers c, s.masks j (2, 0) = 0 ∧ replies (s.shown j 2) 0 j = 0
  helpers : ∀ j ∈ panel c \ p.signers c, (j, 0) ∈ s.more.taken ∧ (j, 1) ∈ s.more.taken ∧
    let x := Frame.Home.points { s.base with results := s.helped } key j 0 (1, 0) (0, 0)
    let y := hd.zip (Wire.values key ({ lead := update 0 (2, 0) lead } : Wire.Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
    x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells
/-- **After the message,** behind any ports and under any points of `C⁺`. -/
def SignsAt : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (c : p.Crew) ν (N : Counts) H T
  (Q Z β σ : Type) (A : Q → Type) (Y : Z → Type) (E : Ports F ∅ C' Q A Z β Y) (h : (z : Q) → σ → PMF (A z × σ)) (key : Key) (χ : F.Weights) (msg : Bytes)
  (ε : ℝ) hd (s : Home F ∅ C') (u : σ) (V : Vault p) (lead : High), p.Ok → F.Ok → F.tagged → Ok F.rings panel ε → Zero χ → T .tagKeys = (fun _ => χ) →
  1 ≤ N.tries → 1 ≤ N.tests → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → Ready panel c key χ hd s V lead →
  ∀ r ∈ (lawWith (step panel ν N H T E h key) ((after panel c key.pub msg lead).via (late β Y)) (s, u)).support, msg ∈ r.2.1.base.desk.book.signed ∧
    (MoulinCores.Honest.Pass H key msg V → r.1 = some (MoulinCores.Honest.sigOf H key msg V))

variable (K : F.Supply ∅ C') (X : F.Rules ∅ C') {B : Type} {RB : B → Type} (write : ℕ → (F.setting ∅ C').Msg → F.Str)
  (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party)
  (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
/-- The helpers take their results of batch `n`. -/
def helps (n : ℕ) : Supplied.Caller K B RB Unit :=
  (panel c \ p.signers c).toList.forM fun j => do let _ ← ask _ _ (.inr (.collect j (n + 1) fun _ => {}))
/-- The three batches. -/
def prepare (g : F.Dg) : Supplied.Caller K B RB F.Values := do
  let r₀ ← (batch K X c write wrap lead back .kits 0 g).via (lift _ _); helps panel c K 0
  let r₁ ← (batch K X c write wrap lead back .nonces 1 r₀.1).via (lift _ _); helps panel c K 1
  Prod.snd <$> (batch K X c write wrap lead back .attempts 2 r₁.1).via (lift _ _)
/-- The run up to the message. -/
def before (χ : F.Weights) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) (g : F.Dg) : Supplied.Caller K B RB (Option (Public × F.Values)) := do
  (setUp K pre run).via (lift _ _)
  let some k ← ask _ _ (.inr (.key (dealt χ))) | pure none
  (fun e => some (k, e)) <$> prepare panel c K X write wrap lead back g
/-- The honest coordinator. -/
def coordinator (χ : F.Weights) (a₀ : F.Index) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) (g : F.Dg) (msg : Bytes) :
    Supplied.Caller K B RB (Option Sig) := do
  let some y ← before panel c K X write wrap lead back χ pre run g | pure none
  (after panel c y.1 msg (leadOf a₀ y.2)).via (late _ _)
/-- The run of a coordinator that is shown no opened values, with `T` for tag keys and the oracles after the batches. The stock verifier accepts the output on `msg`,
and `msg` counts as signed. -/
def signing (T : (z : Wire.First.Table F.rings) → z.Val) (ν : Vec 5 Short → PMF Pair) (N : Counts) (P : Supplied.Caller K B RB (Option Sig)) (msg : Bytes) :
    Prog (K.Port B) (Frame.Supply.Port.Ans RB) Prop := aside (fun _ => unif Out) <| Prog.via (Run.Honest.answered T) do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := Home F ∅ C') (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N ν (Supplied.ports K B RB) key x s) {}
    match σ with
    | some σ => pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ msg ∈ s.base.desk.book.signed)
    | none => pure False
/-- **An honest run of the first kind signs on the engine as specified,** with positive chance, on keys from a dealer and on a KEM. -/
def SignsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes) (T : (z : Wire.First.Table F.rings) → z.Val),
  Fits K X c write wrap lead back z N d a₀ τ run → Tagged panel X z.k → Ok F.rings panel ε → Zero χ → T .tagKeys = (fun _ => χ) →
  (∀ D : Specified.Dealing K.setup,
    0 < K.onDeal X D (signing panel K T d.draw N (coordinator panel c K X write wrap lead back χ a₀ (dealing K D τ run) run g msg) msg)) ∧
  ∀ (W : K.setup.Wiring) (D : Setup.Setting.Hedging W), loss K D < 1 →
    0 < K.onKem X D (signing panel K T d.draw N (coordinator panel c K X write wrap lead back χ a₀ (relaying K D τ run) run g msg) msg)

end MoulinCores.Run.Signs.First
