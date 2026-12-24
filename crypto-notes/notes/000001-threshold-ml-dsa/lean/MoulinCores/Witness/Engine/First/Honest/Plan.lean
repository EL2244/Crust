import MoulinCores.Witness.Engine.Honest.Claims
import MoulinCores.Witness.Wire.FirstCoordinator
import MoulinCores.Statement.Engine.First.Translator

/-! # An honest coordinator of the first kind on the functionality of the engine

The batches are driven as in `Honest/Plan`, helpers take their results, and the steps after the message are those of `Witness/Wire/FirstCoordinator`.
No party is corrupt. The coordinator hands out zero as each private reply, which is true at the point where tag keys and their masks are zero. -/
noncomputable section
namespace MoulinCores.Run.First.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Wire.First.Witness
open Run.Honest (batch host start places Meet)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)

def ask (x : Bytes ⊕ Turn F (F.setting ∅ C').Adv) : RunPlayer F ∅ C' (Two (fun _ => Out) (Turn.Reply (F.Dg × ℕ) (Adv.Ans _)) x) :=
  call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting ∅ C')))) x
/-- The moves of batches in `Engine/Game`, as moves of the first kind. -/
def lift : (x : Bytes ⊕ F.Turn (F.setting ∅ C').Adv) → RunPlayer F ∅ C' (Two (fun _ => Out) (Frame.Turn.Reply (F.Dg × ℕ) (Adv.Ans _)) x)
  | .inl z => ask (.inl z)
  | .inr (.draw j) => ask (.inr (.draw j))
  | .inr (.start j x) => ask (.inr (.start j x))
  | .inr (.collect j n) => ask (.inr (.collect j n fun _ => {}))
  | .inr (.fail j n) => ask (.inr (.fail j n))
  | .inr (.engine z) => ask (.inr (.engine z))
  | .inr (.hash _) | .inr (.key ..) => pure none
  | .inr (.late x _) => pure (Wire.Call.refuse x, none)
/-- A pool, a batch of nonces that names it, and a batch of attempts. Then the helpers take the first two. -/
def prepare (g : Fin 3 → F.Dg) : RunPlayer F ∅ C' F.Values := do
  ask (.inr (.engine (.fix fun _ _ _ => (default, 0))))
  let _ ← (batch X c .kits 0 (g 0) (g 0)).via lift; let _ ← (batch X c .nonces 1 (g 1) (g 0)).via lift
  let e ← (batch X c .attempts 2 (g 2) (g 1)).via lift
  (panel c \ p.signers c).toList.forM fun j => do
    let _ ← ask (.inr (.collect j 1 fun _ => {})); let _ ← ask (.inr (.collect j 2 fun _ => {}))
  pure e
/-- A move of `Wire/First` after the message. -/
def late : (x : Bytes ⊕ Wire.First.Move F.rings) → RunPlayer F ∅ C' (Two (fun _ => Out) Wire.First.Move.Reply x)
  | .inl z => ask (.inl z)
  | .inr (.hash z) => ask (.inr (.hash z))
  | .inr (.call x _ _ reply) => ask (.inr (.late x reply))
  | .inr (.deposit j y named) => ask (.inr (.deposit j y named))
  | .inr (.answer a j e) => ask (.inr (.answer a j e))
/-- The steps after the message, beside the clerk. -/
def after (k : Public) (msg : Bytes) (lead : High) : RunPlayer F ∅ C' (Option Sig) :=
  (Prod.fst <$> (MoulinCores.Honest.second (p.signers c) 2 k msg).serve (clerk panel c (1, 0) fun _ => {}) { lead := update 0 (2, 0) lead }).via late
/-- The key `χ` for all of `C⁺`, and zero points. -/
def dealt (χ : F.Weights) : Dealt F := ⟨{ tagKey := fun _ => χ }, 0, 0, 0⟩
/-- The honest coordinator. -/
def coordinator (χ : F.Weights) (a₀ : F.Index) (g : Fin 3 → F.Dg) (msg : Bytes) : RunPlayer F ∅ C' (Option Sig) := do
  let some k ← ask (.inr (.key (dealt χ))) | pure none
  let e ← prepare panel X c g
  after panel c k msg fun i => (Frame.Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)

/-! ## Runs under fixed functions -/
variable (N : Counts) (H : Bytes → Out) (T : (z : Wire.First.Table F.rings) → z.Val) (hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z)
/-- The code with `H` and `T` in place of the oracles beside the engine. -/
def plain {α : Type} (m : Code F (F.setting ∅ C').Both (Both.Ans _) α) : Prog (F.setting ∅ C').Both (Both.Ans _) α :=
  m.via fun | .inl (.inl z) => call z | .inl (.inr z) => pure (H z) | .inr z => pure (T z)
/-- One move of the game on runs. -/
def step (key : Key) : (x : Bytes ⊕ Turn F (F.setting ∅ C').Adv) → Home F ∅ C' × (F.setting ∅ C').Func →
    PMF (Two (fun _ => Out) (Turn.Reply (F.Dg × ℕ) (Adv.Ans _)) x × Home F ∅ C' × (F.setting ∅ C').Func) :=
  under (host X.profile X.matching hash) fun x s => plain H T (match x with
    | .inl z => (·, s) <$> outer (.inr z) | .inr x => turn panel N (p.noise · 0) (runPorts F ∅ C') key x s)
/-- All elements of the key are zero. -/
def Zero (χ : F.Weights) : Prop := F.keyLow χ = 0 ∧ F.keyTop χ = 0

/-- The memory at the message. -/
structure Ready (key : Key) (χ : F.Weights) (s : Home F ∅ C') (V : Vault p) (lead : High) : Prop where
  base : Run.Honest.Ready c key s.base V lead
  named : s.more.key = (dealt χ).named ∧ ∀ n < 3, s.more.named n = some fun _ => {}
  fresh : s.more.checked = ∅ ∧ s.more.answered = ∅ ∧ s.more.deposited = ∅ ∧ s.kept = 0
  pool : (desk s.base.toFront s.more).pool 1 = 0
  requests : (∃ r, s.base.desk.book.requests[0]? = some r ∧ r.program = .kits ∧ r.crew = c ∧ r.size = 1) ∧
    ∃ r, s.base.desk.book.requests[1]? = some r ∧ r.program = .nonces ∧ r.crew = c ∧ r.size = 1
  tags : ∀ j ∈ p.signers c, s.masks j (2, 0) = 0 ∧ replies (s.shown j 2) 0 j = 0
  helpers : ∀ j ∈ panel c \ p.signers c, (j, 0) ∈ s.more.taken ∧ (j, 1) ∈ s.more.taken ∧
    let x := Frame.Home.points { s.base with results := s.helped } key j 0 (1, 0) (0, 0)
    let y := (places F).zip (Wire.values key ({ lead := update 0 (2, 0) lead } : Wire.Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
    x.product = y.product ∧ x.mask = y.mask ∧ x.cells = y.cells

/-- **After the message.** From such a memory the message is signed, and if the tests pass on `V` the output is the signature of its values. -/
def SignsAfter : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew)
  (N : Counts) H T hash (key : Key) (χ : F.Weights) (msg : Bytes) (ε : ℝ) (s : Home F ∅ C') (f : (F.setting ∅ C').Func) (V : Vault p) (lead : High),
  p.Ok → F.Ok → F.tagged → Ok F.rings panel ε → Zero χ → T .tagKeys = (fun _ => χ) → 1 ≤ N.tries → 1 ≤ N.tests →
  size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → Ready panel c key χ s V lead →
  ∀ r ∈ (lawWith (step panel X N H T hash key) (after panel c key.pub msg lead) (s, f)).support, msg ∈ r.2.1.base.desk.book.signed ∧
    (MoulinCores.Honest.Pass H key msg V → r.1 = some (MoulinCores.Honest.sigOf H key msg V))
/-- **Before the message.** On some path the three batches pass and the memory is ready, for values on which all tests pass. Tags go before the check. -/
def GetsReady : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew)
  (k : ℕ) (N : Counts) H T (key : Key) (χ : F.Weights) (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes), Tagged panel X k →
  (∀ o, (X.layout o).beside = false) → Zero χ →
  T .tagKeys = (fun _ => χ) → a₀.val = 0 → 1 ≤ N.tries → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → (∀ i, ∃ x, p.Inside i x) →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → ∃ hash t, ∃ r ∈ (lawWith (step panel X N H T hash key)
      (ask (.inr (.key (dealt χ))) >>= fun k => (k, ·) <$> prepare panel X c g) ({}, start t)).support, ∃ V,
    r.1.1 = some key.pub ∧ MoulinCores.Honest.Pass H key msg V ∧
    Ready panel c key χ r.2.1 V fun i => (Frame.Order.sumOfCells a₀ r.1.2 i / 2 ^ (p.r - 4) : ℕ)

/-- Key generation and one honest run on the functionality. The result says that the stock verifier accepts the output, and that the message is signed. -/
def signing (χ : F.Weights) (a₀ : F.Index) (g : Fin 3 → F.Dg) (msg : Bytes) : Prog (F.setting ∅ C').Both (Both.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← (coordinator panel X c χ a₀ g msg).serve (σ := Home F ∅ C')
      (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N (p.noise · 0) (runPorts F ∅ C') key x s) {}
    match σ with
    | some σ => pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ msg ∈ s.base.desk.book.signed)
    | none => pure False
/-- **An honest run of the first kind on the functionality can sign,** beside random oracles and from key generation on. Tags go before the check. -/
def SignsOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew)
  (k : ℕ) (ε : ℝ) (N : Counts) (χ : F.Weights) (a₀ : F.Index) (g : Fin 3 ↪ F.Dg) (msg : Bytes), Tagged panel X k →
  (∀ o, (X.layout o).beside = false) → Ok F.rings panel ε → Zero χ →
  a₀.val = 0 → 1 ≤ N.tries → 1 ≤ N.tests → (∀ i, ∃ x, p.Inside i x) → 0 < (func X.profile X.matching).Pr (signing panel X c N χ a₀ g msg)

end MoulinCores.Run.First.Honest
