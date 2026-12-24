import Graupel.Flat.Statement.Claim
import Graupel.Proof.SignSpec
import Graupel.Proof.Top.RowHop
import Graupel.Statement.LastMessage.Base
/-! # Flat Graupel: the games below the ideal signer, and the hops between them -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Sign (Caps Held Cover placed values phi)
open Graupel.Rejection (idealBlock valueDistribution acceptRate)
variable {β σ : Type} (C : Caps) (name : Published → Digest)

/-- The caps of the claim on blocks and tries, or smaller ones, at 400 bits. -/
structure Sized : Prop where (blocks : C.blocks ≤ 2 ^ 64) (tries : C.tries ≤ 2 ^ 60) (bits : C.bits = 400)
/-- The holder of the dealer's keys. -/
def holderOf (κ : Keys × Table) : Holder :=
  ⟨⟨κ.2.ρ, κ.2.A, κ.2.t, κ.2.wMatrix, κ.2.zMatrix⟩, κ.1.s, κ.1.Γ, κ.1.g⟩
def signing (k : Holder × GeneratorSeed) : Code Top.Ans Top.Ans Named Batch Digest Try Unit :=
  real C k.1 (fun z => call (Top.inner z)) (fun z s => (·, s) <$> call z) (batch C (fun z => call (Top.label z)) k.2)
/-- The ideal signer on the dealer's table. -/
def sign : Game Published TopReply Output := .on Top.dist
  ((fun κ => (κ.2.toPublished, (holderOf κ, seedOf κ.1.sk), Tries.start, ())) <$> keyGen (fun z => call (Sum.inr z)) name)
  (hosting C (signing C) (·.1.pk)) fun o s => (signing C s.1).forges s.1.1.pk o s.2
def coring (k : Holder × GeneratorSeed) : Code Mid.Ans Mid.Ans Named Batch Digest Try Unit :=
  real C k.1 (fun z => call (Sum.inl z)) (fun z s => (·, s) <$> call z) (batch C (fun z => call (Sum.inr z)) k.2)
/-- With no table and a uniform seed. -/
def core : Game Given MidReply Output := .on Mid.dist
  (do let k ← sample holders; let K ← sample (unif GeneratorSeed); pure (k.toGiven, (k, K), Tries.start, ()))
  (hosting C (coring C) (·.1.pk)) fun o s => (coring C s.1).forges s.1.1.pk o s.2
abbrev InCode (β σ : Type) := Code Inner.Ans Inner.Ans β (Fin 8) (Fin 8 → Seed) Try σ
/-- A game on fresh blocks. -/
def tried (code : Holder → InCode β σ) (s : σ) : Game Given InReply Output := .on Inner.dist
  ((fun k => (k.toGiven, k, Tries.start, s)) <$> sample holders) (hosting C code (·.pk))
  fun o s => (code s.1).forges s.1.pk o s.2
/-- The symbols once the last lock secret is gone. -/
def digitsLock (k : Holder) (x : Close) (d : Try) (h : Held) (uk : UnlockKey) : Prog Inner Inner.Ans x.Symbols :=
  if Shut x d h then sample (unif _) else do
    let B ← each 4 fun j => call (Sum.inr ⟨(d.τ, h.1), lockTag j.castSucc x.value⟩)
    sample (placed C (x.ask uk) (digitsMask B k.g x h))
def whole (k : Holder) : InCode Named Unit := real C k call (fun z s => (·, s) <$> call z) (fresh C named)
def lastless (k : Holder) : InCode Named Unit := { whole C k with
  closes x d s := closing C x d (fun h => (·, s) <$> digitsLock C k x d h d.uk) (unlockMasks C.bits k.zMatrix d.uk) s }
def digits (k : Holder) (x : Close) (d : Try) (s : Unit) := sample unlockKeys >>= fun uk =>
  closing C x d (fun h => (·, s) <$> digitsLock C k x d h uk) (unlockMasks C.bits k.zMatrix uk) s
/-- The values of H at the ranked points of the true key, with the real pick. -/
def looked (k : Holder) (d : Try) (set : Cover) : Prog Inner Inner.Ans ((Fin 16 → Out) × Option Held) :=
  each 16 (fun j => read call set (points k.toGiven d.μ d.W d.gk j)) >>= fun o => (o, ·) <$> picked k (read call set) d o
inductive Mode | keyed | set | ideal | hidden | blinded
def lateCode : Mode → Holder → InCode PlainBlock (Cover × Unit)
  | .keyed, k => late C k call (looked k) (fun set => repicked k (read call set)) (digits C k)
  | .set, k => late C k call (drawn k call) (fun set => repicked k (read call set)) (digits C k)
  | .ideal, k => late C k call (drawn k call) (fun set => repicked k (read call set))
      (unlocked C k.zMatrix (unlockKeys.bind (unlockMasks C.bits k.zMatrix)))
  | .hidden, k => late C k call (drawn k call) (fun set => repicked k (read call set)) (unlocked C k.zMatrix (unif _))
  | .blinded, k => late C k call (drawn k call) (fun set => blind k.toGiven (read call set)) (unlocked C k.zMatrix (unif _))
def lateGame (m : Mode) := tried C (lateCode C m) (fun _ => none, ())
def shooting (answer : Rejection.Answer) (G : Given) : InCode PlainBlock Cover :=
  soon C G call (fresh C fun _ => idealBlock) fun x b c u => sample (answer b x.k c x.dev u)
/-- The challenge and the verdict come first. -/
def early := tried C (fun k => shooting C (Rejection.real k.s k.Γ) k.toGiven) fun _ => none
/-- Public data with t from a stock key, and a Gaussian vector. -/
def plains : PMF (Given × (Fin 128 → ℝ)) := (unif (Key × Mat × WMatrix × ZMatrix)).bind fun x => Stock.key.bind fun s =>
  (Rejection.gridGaussian C.bits).map (⟨x.1, x.2.1, Common.image x.2.1 s, x.2.2.1, x.2.2.2⟩, ·)
/-- No step reads the key. -/
def plain : Game Given InReply Output :=
  let code (k : Given × (Fin 128 → ℝ)) := shooting C (Rejection.simulated valueDistribution acceptRate k.2) k.1
  .on Inner.dist ((fun k => (k.1, k, Tries.start, fun _ => none)) <$> sample (plains C)) (hosting C code (·.1.pk))
    fun o s => (code s.1).forges s.1.1.pk o s.2

/-! ## The box for a false key -/
/-- The caller asks for blocks and sees their nonces. Once for each position it sees the noise and the mask bits, or their
sum under a shift of its choice. -/
inductive Peek | more (nb : Fin 8) | whole (no : ℕ) (k : Fin 7) | shifted (no : ℕ) (k : Fin 7) (x : ℤ)
abbrev Peek.Reply : Peek → Type
  | more _ => Option (List (Fin 7 → Pair)) | whole .. => Option (Fin P4 × ℕ) | shifted .. => Option (Fin P4)
def peeks (real : Bool) : Game Unit Peek.Reply Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure ((), ([] : List PlainBlock), ([] : List (ℕ × Fin 7)))) (fun
    | .more nb, s => if s.1.length + nb < C.blocks then
        (fun b => (some (List.ofFn fun i => nonce (b i)), s.1 ++ List.ofFn b, s.2)) <$> sample (each (nb + 1) fun _ => idealBlock)
      else pure (none, s)
    | .whole no k, s => pure <| match s.1[no]? with
      | some b => if (no, k) ∉ s.2 ∧ s.2.length < C.tries then
          (some (modP4 (exponentialNoise b k), maskBits b k), s.1, (no, k) :: s.2) else (none, s)
      | none => (none, s)
    | .shifted no k x, s => match s.1[no]? with
      | some b => if (no, k) ∉ s.2 ∧ s.2.length < C.tries then (fun v => (some v, s.1, (no, k) :: s.2)) <$>
          sample (if real then pure (modP4 (exponentialNoise b k + mask (maskBits b k) + x)) else unif _) else pure (none, s)
      | none => pure (none, s)) fun b _ => pure b

/-! ## Facts on keys and matrices -/
/-- What the games read of the base's block. -/
def view (b : PlainBlock) (k : Fin 7) : Pair × ℤ × ℕ := (nonce b k, exponentialNoise b k, maskBits b k)
/-- The keys are independent of each other and of what the games read
of the block. -/
def Splice : Prop := freshClear.map (fun b => (view b.1, gateKey b.1, unlockKey b.2)) =
  idealBlock.bind fun b => (each 7 fun _ => gateKeys).bind fun g => (each 7 fun _ => unlockKeys).map (view b, g, ·)
/-- No gate key has a chance over 2 ^ (-398.5). -/
def Spread : Prop := ∀ gk, gateKeys gk ≤ .ofReal (2 ^ (-398.5 : ℝ))
/-- No two keys give one w₁ at one offset. -/
def Parting (W : WMatrix) : Prop := ∀ (A : Mat) (x : Rounded) (n : Fin 8192) (gk gk' : GateKey),
  roundedHigh (offsetPoint A (unmasked W x gk) n) = roundedHigh (offsetPoint A (unmasked W x gk') n) → gk = gk'
def Parts : Prop := chance (unif WMatrix) (¬ Parting ·) ≤ .ofReal (1 / 2 ^ 4000)

/-! ## The hops -/
/-- The caller makes at most n oracle calls. -/
def Few {I Z γ ρ : Type} {V : Z → Type} (B : I → Prog (Call Z γ) (Call.Reply V ρ) Output) (n : ℕ) : Prop :=
  ∀ i, Law.Calls Call.isOra (B i) n
def Rows : Prop := ∀ C name B, (sign C name).chance B ≤ splitFactor * ((core C).chance ((toCore name).run B) +
  (advantage openingLwe ((toOpening C name).run B ()) + advantage circular ((toCircular C name).run B ()) + 1 / 2 ^ 1480))
def Blocks : Prop := ∀ C B (n : ℕ), Sized C → Few B n → (core C).chance B ≤ (tried C (whole C) ()).chance (toInner.run B) +
  advantage generator ((toBlocks C).run B ()) + (n + 2 ^ 67) / 2 ^ 319
def Last : Prop := ∀ C B (n : ℕ), Sized C → Few B n → (tried C (whole C) ()).chance B ≤ (tried C (lastless C) ()).chance B +
  Lock.advantage (2 ^ C.bits) ((toLast C).run B ()) + (n + 2 ^ 67) / 2 ^ 320
def Keyed : Prop := Splice → ∀ C B, (tried C (lastless C) ()).chance B ≤ (lateGame C .keyed).chance B
def Fresh : Prop := Spread → Parts → ∀ C B (n : ℕ), Sized C → Few B n →
  (lateGame C .keyed).chance B ≤ (lateGame C .set).chance B + ((n + 2 ^ 67) / 2 ^ 325 + 1 / 2 ^ 199)
def Locks : Prop := ∀ C B (n : ℕ), Sized C → Few B n → (lateGame C .set).chance B ≤ (lateGame C .ideal).chance B +
  ∑ m : Fin 4, Lock.advantage (2 ^ C.bits) ((Lock.reduction (setting C) m.castSucc).run ((toLock C).run B) ()) +
  (n + 2 ^ 67) / 2 ^ 319
def Unlock : Prop := ∀ (C : Caps) [NeZero C.tries] B, Sized C → (lateGame C .ideal).chance B ≤
  (lateGame C .hidden).chance B + C.tries * advantage (unlockProblem C.bits) ((toUnlock C).run B ())
/-- The box for a false key on its own: sums under a shift against uniform values. -/
def Peeks : Prop := ∀ C B, Sized C → (peeks C true).chance B ≤ (1.04 * (peeks C false).chance B) ^ (4095 / 4096 : ℝ)
def False : Prop := Peeks → ∀ C B, Sized C →
  (lateGame C .hidden).chance B ≤ (1.04 * (lateGame C .blinded).chance B) ^ (4095 / 4096 : ℝ)
def Early : Prop := ∀ C B, (lateGame C .blinded).chance B ≤ phi ^ C.tries * (early C).chance B + 1 / 2 ^ 200
def Rejects : Prop := ∀ C B, Sized C → (early C).chance B ≤
  2 ^ (0.115 : ℝ) * (2 ^ (0.0001 : ℝ) / keyTestRate * (plain C).chance B) ^ (449 / 450 : ℝ) + 2 ^ (-136.7 : ℝ)
def Ending : Prop := Spread → Parts → ∀ C B (n : ℕ), Sized C → Few B n → (∀ i, Leaves Key.Hinted (B i)) →
  (plain C).chance B ≤ LastMessage.unseen * (World.rom.nma65 true ((toForger C).run B) + (n + 2 ^ 67) / 2 ^ 325) +
    ((n + 2 ^ 67) / 2 ^ 512 + 1 / 2 ^ 197)
end Graupel.Flat.Signer
