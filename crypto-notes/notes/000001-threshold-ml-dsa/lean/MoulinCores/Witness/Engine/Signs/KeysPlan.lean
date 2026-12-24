import MoulinCores.Witness.Engine.Signs.FirstPlan

/-! # Signing runs on keys

The coordinators of `Signs/Plan` and `Signs/FirstPlan`, with one more move. Each holder derives its keys, after the admissions in the second kind and after the
three batches in the first. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Run.Honest (Meet ReadyAt afterAt lateOn)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f} (c : p.Crew) (K : F.Supply ∅ C') (X : F.Rules ∅ C') {B : Type}
  {RB : B → Type} (write : ℕ → (F.setting ∅ C').Msg → F.Str) (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party)
  (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)

/-! ## The second kind -/
namespace Keys
open Run.Keyed
/-- A move of the game on keys. -/
def ask (x : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) : Player K B RB
    (Two (fun _ => Out) (Two (Frame.Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) fun _ => Prop) x) := call x
/-- A move of `Engine/Game`. -/
def lift : (x : Bytes ⊕ F.Turn (K.Post B)) → Player K B RB
    (Two (fun _ => Out) (Frame.Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) x)
  | .inl z => ask K (.inl z) | .inr x => ask K (.inr (.inl x))
/-- The honest coordinator. -/
def coordinator (a₀ : F.Index) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) (g : F.Dg) (msg : Bytes) : Player K B RB (Option Sig) := do
  (setUp K pre run).via (lift K)
  (univ : Finset p.Party).toList.forM fun j => do let _ ← ask K (.inr (.inr j))
  let some k ← ask K (.inr (.inl (.key default 0))) | pure none
  let e ← (prepare K X c write wrap lead back g).via (lift K)
  ((afterAt c 2 k msg (leadOf a₀ e)).via (lateOn _ _)).via (lift K)
variable {K} (L : Later K) (ν : Vec 5 Short → PMF Pair) (N : Counts)
/-- The run of a coordinator that is shown no opened values, with `T` for weights, wraps and locks. The stock verifier accepts the output on `msg`, and `msg` counts as
signed. -/
def signing (T : (z : MoulinCores.Wire.Table F.rings) → z.Val) (P : Player K B RB (Option Sig)) (msg : Bytes) : Prog (K.Port B) (Port.Ans RB) Prop :=
  (show Prog _ (L.Ans RB) Prop from aside (fun _ => unif Out) <| Prog.via (Run.Honest.answered T) do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := Home L) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn L ν N key x s) {}
    match σ with
    | some σ => pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
/-- **An honest run of the second kind signs on keys,** with positive chance, after a deal and after a set-up on a KEM. -/
def SignsKeyed : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (L : Later K) (c : p.Crew)
  write wrap lead back z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) T, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false → F.rings.Ok ε →
  1 < p.N → (∀ D : Specified.Dealing K.setup,
    0 < K.onDeal X D (signing L d.draw N T (coordinator c K X write wrap lead back a₀ (dealing K D τ run) run g msg) msg)) ∧
  ∀ (W : K.setup.Wiring) (D : Setup.Setting.Hedging W), loss K D < 1 →
    0 < K.onKem X D (signing L d.draw N T (coordinator c K X write wrap lead back a₀ (relaying K D τ run) run g msg) msg)
end Keys

/-! ## The first kind -/
namespace FirstKeys
open Run.First Run.First.Keyed
open Run.First.Honest (Zero)
/-- A move of the game on keys. -/
def ask (x : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) : Caller K B RB
    (Two (fun _ => Out) (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) fun _ => Prop) x) := call x
/-- A move of `Engine/First/Game`. -/
def lift : (x : Bytes ⊕ Turn F (K.Post B)) → Caller K B RB (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) x)
  | .inl z => ask K (.inl z) | .inr x => ask K (.inr (.inl x))
/-- The honest coordinator. -/
def coordinator (χ : F.Weights) (a₀ : F.Index) (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) (g : F.Dg) (msg : Bytes) : Caller K B RB (Option Sig) := do
  let some y ← (First.before panel c K X write wrap lead back χ pre run g).via (lift K) | pure none
  (univ : Finset p.Party).toList.forM fun j => do let _ ← ask K (.inr (.inr j))
  ((First.after panel c y.1 msg (leadOf a₀ y.2)).via (First.late _ _)).via (lift K)
variable {K} (L : Later K) (ν : Vec 5 Short → PMF Pair) (N : Counts)
/-- The same for the first kind. -/
def signing (T : (z : MoulinCores.Wire.First.Table F.rings) → z.Val) (P : Caller K B RB (Option Sig)) (msg : Bytes) : Prog (K.Port B) (Port.Ans RB) Prop :=
  (show Prog _ (L.Ans RB) Prop from aside (fun _ => unif Out) <| Prog.via (Run.Honest.answered T) do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := Home L) (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel L ν N key x s) {}
    match σ with
    | some σ => pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ msg ∈ s.base.desk.book.signed)
    | none => pure False).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
/-- **An honest run of the first kind signs on keys,** with positive chance, after a deal and after a set-up on a KEM. -/
def SignsKeyed : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C')
  (L : Later K) (c : p.Crew) write wrap lead back z N d a₀ τ run (ε : ℝ) (χ : F.Weights) (g : F.Dg) (msg : Bytes)
  (T : (z : MoulinCores.Wire.First.Table F.rings) → z.Val), Fits K X c write wrap lead back z N d a₀ τ run → Tagged panel X z.k →
  MoulinCores.Wire.First.Ok F.rings panel ε → Zero χ → T .tagKeys = (fun _ => χ) → 1 < p.N →
  (∀ D : Specified.Dealing K.setup,
    0 < K.onDeal X D (signing panel L d.draw N T (coordinator panel c K X write wrap lead back χ a₀ (dealing K D τ run) run g msg) msg)) ∧
  ∀ (W : K.setup.Wiring) (D : Setup.Setting.Hedging W), loss K D < 1 →
    0 < K.onKem X D (signing panel L d.draw N T (coordinator panel c K X write wrap lead back χ a₀ (relaying K D τ run) run g msg) msg)

variable (H : Bytes → Out) (T : (z : MoulinCores.Wire.First.Table F.rings) → z.Val)
/-- The code with `H`, `T` and the function under keys in place of their calls. -/
def plain {α : Type} (m : Run.First.Keyed.Code B RB L α) : Prog (K.Port B) (Port.Ans RB) α := (First.plain H T m).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
/-- One move, with the state of a host `h` behind the ports. -/
def step {σ : Type} (h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)) (key : Key) : (x : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Home L × σ →
    PMF (Two (fun _ => Out) (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) fun _ => Prop) x × Home L × σ) :=
  Common.under h fun x s => plain L H T (match x with | .inl z => (·, s) <$> outer (.inr z) | .inr x => turn panel L ν N key x s)
/-- What the memory on keys adds at the message: one layer key for each pair, one last digest for each batch, and the pieces of the pool, which are zero
under each seed but that of `C⁺`. -/
structure Held (s : Home L) : Prop where
  keys : ∃ k : Sym2 p.Party → L.Key, ∀ j, ∃ κ, s.keys j = some κ ∧ ∀ i, i ≠ j → κ.1 i = k s(j, i)
  digests : ∃ g : ℕ → F.Dg, (∀ j ∈ p.signers c, ∀ n < 3, (s.base.results j n).map (·.digest) = some (g n)) ∧
    ∀ j ∈ panel c \ p.signers c, ∀ n < 2, (s.helped j n).map (·.digest) = some (g n)
  pool : ∃ v : F.Pool, ∀ j ∈ panel c, s.pool j 0 = fun U => if j ∈ U.1 then none else some (if U = C' then v else 0)
/-- **After the message,** on keys. -/
def SignsAt : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C' : Sets p.Party p.f) (c : p.Crew) (K : F.Supply ∅ C') (L : Later K)
  (B : Type) (RB : B → Type) ν (N : Counts) H T (σ : Type) (h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)) (key : Key) (χ : F.Weights) (msg : Bytes)
  (ε : ℝ) hd (s : Home L) (u : σ) (V : Vault p) (lead : High), p.Ok → F.Ok → F.tagged → MoulinCores.Wire.First.Ok F.rings panel ε → Zero χ →
  T .tagKeys = (fun _ => χ) → 1 ≤ N.tries → 1 ≤ N.tests → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 →
  First.Ready panel c key χ hd s.toHome V lead → Held panel c L s →
  ∀ r ∈ (lawWith (step panel L ν N H T h key) (((First.after panel c key.pub msg lead).via (First.late _ _)).via (lift K)) (s, u)).support,
    msg ∈ r.2.1.base.desk.book.signed ∧ (MoulinCores.Honest.Pass H key msg V → r.1 = some (MoulinCores.Honest.sigOf H key msg V))
end FirstKeys

end MoulinCores.Run.Signs
