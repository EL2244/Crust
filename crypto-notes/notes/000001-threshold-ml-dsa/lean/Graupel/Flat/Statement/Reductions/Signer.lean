import Graupel.Flat.Statement.Problems
import Graupel.Statement.Reductions.SignAttempts
/-! # Flat Graupel's reductions: one ideal signer

Below the layers that turn the honest parties' messages into sums, a caller talks to one ideal signer. The caller stands
for the adversary with all public work. An attempt has four calls. fix shows the masked w, opens names the message and
the reply W and shows the gate key, tell names a reported key and shows v, and close shows the lock and the masked z.
This file gives the calls, the rules that all games and layers share (Code.serve), and the real code, which computes
blocks in the clear. -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Lock (Picked Symbol)
open Graupel.Proof.Sign (Caps Fine Held raised placed)
open Graupel.Proof.Figures (gaussAt)

/-- The caller's output: a formatted message with a signature, or none. -/
abbrev Output := Option (Bytes × Sig)
/-- A request for extra + 1 blocks. The coin is read at the pieces pre, a piece that the signer draws, and post. -/
structure Batch where (tid : Digest) (commitments : ByParty Digest) (pre post : List Digest) (extra : Fin 8)
/-- A request for the masked w of the attempt τ in block number no. dev holds the widths of the summed noise, and u is
subtracted from the centre of the noisy nonce. -/
structure Fix where (τ : Name) (no : ℕ) (dev : ℝ × ℝ) (wide : Rejection.WideEnough dev) (u : RealPair)
abbrev Fix.k (x : Fix) : Fin 7 := x.τ.2.position
/-- A request for the last sums at the reported value. agreed says that all honest signers sent the lock on one input.
size is the number of signers. rest and u are the width of the last draw and the amount subtracted at each place of
the lock, and width and u' are the same for z. -/
structure Close where
  (τ : Name) (value : Fin P4) (agreed : Prop) (size : ℕ) (rest width : ℝ) (pos : 0 < rest ∧ 0 < width)
  (u : Fin (lockLength size) → ℝ) (u' : Vec 5 ℝ)
/-- The request in the form of the lock's games. The offsets carry the signs of the unlock key. -/
abbrev Close.ask (x : Close) (uk : UnlockKey) : Lock.Request :=
  ⟨x.value, x.rest, lockLength x.size, fun π => signCode x.size uk π - x.u π / 2 ^ 11, x.pos.1,
    (lockLength_le _).trans (by decide)⟩
abbrev Close.Symbols (x : Close) : Type := Fin (lockLength x.size) → Symbol
inductive Use | fix (x : Fix) | opens (τ : Name) (msg : Bytes) (W : Rounded) | tell (τ : Name) (r : Report) | close (x : Close)
abbrev Use.Value : Use → Type | fix _ => Vec 6 Fq | opens .. => GateKey | tell .. => Fin P4 | close x => x.Symbols × Fine
/-- A caller calls an oracle, asks for more blocks, or makes a call of an attempt. -/
inductive Call (Z γ : Type) | ora (z : Z) | more (x : γ) | use (u : Use)
abbrev Call.Reply {Z γ : Type} (V : Z → Type) (ρ : Type) : Call Z γ → Type
  | ora z => V z | more _ => Option ρ | use u => Option u.Value
def Call.isOra {Z γ : Type} : Call Z γ → Bool | ora _ => true | _ => false

/-! ## The rules -/
/-- The stage of an attempt, with the data δ that the code keeps. -/
inductive Stage (δ : Type) | new | fixed (d : δ) | opened (μ : Bytes) (d : δ) | told (μ : Bytes) (d : δ) | over
/-- The blocks, the positions used, the stage of each attempt, and the values μ of released attempts. -/
structure Tries (β δ : Type) where
  (blocks : List β) (used : List (ℕ × Fin 7)) (stage : Name → Stage δ) (freed : List Bytes)
def Tries.start {β δ : Type} : Tries β δ := ⟨[], [], fun _ => .new, []⟩
variable {Q' Z β γ ρ δ σ κ : Type} {R : Q' → Type} {V : Z → Type}
def Tries.put (t : Tries β δ) (τ : Name) (x : Stage δ) : Tries β δ := { t with stage := update t.stage τ x }
/-- The code in which games and layers differ, with a state σ. β is a block, γ a request for blocks and ρ the reply to it.
hash is H as the code reads it, and frees says that a call close releases its attempt. -/
structure Code (R : Q' → Type) (V : Z → Type) (β γ ρ δ σ : Type) where
  ora : (z : Z) → σ → Prog Q' R (V z × σ)
  hash : σ → Bytes → Prog Q' R Out
  more : γ → ℕ → σ → Prog Q' R (Option (ρ × List β × σ))
  fixes : Fix → β → σ → Prog Q' R (Vec 6 Fq × δ)
  opens : δ → Bytes → Rounded → σ → Prog Q' R (GateKey × δ × σ)
  tells : δ → Report → σ → Prog Q' R (Option (Fin P4 × δ))
  closes : (x : Close) → δ → σ → Prog Q' R ((x.Symbols × Fine) × σ)
  frees : Close → δ → Prop
variable (c : Code R V β γ ρ δ σ) (C : Caps) (pub : PK)
/-- The four calls of an attempt are answered once each and in order. fix needs a block that exists, an unused position
and room under the cap on attempts, opens computes μ, and tell needs a well-formed report. An attempt with no good
challenge at the reported key is over. Other calls are refused and change nothing. -/
def Code.serve : (x : Call Z γ) → Tries β δ × σ → Prog Q' R (x.Reply V ρ × Tries β δ × σ)
  | .ora z, (t, s) => (fun r => (r.1, t, r.2)) <$> c.ora z s
  | .more x, (t, s) => (fun | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2) | none => (none, t, s)) <$>
      c.more x t.blocks.length s
  | .use (.fix x), (t, s) => match t.blocks[x.no]?, t.stage x.τ with
    | some b, .new => if (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries then
        (fun r => (some r.1, { t.put x.τ (.fixed r.2) with used := (x.no, x.k) :: t.used }, s)) <$> c.fixes x b s
      else pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .use (.opens τ msg W), (t, s) => match t.stage τ with
    | .fixed d => do
      let μ ← digest (c.hash s) pub msg; (fun r => (some r.1, t.put τ (.opened μ r.2.1), r.2.2)) <$> c.opens d μ W s
    | _ => pure (none, t, s)
  | .use (.tell τ r), (t, s) => match t.stage τ with
    | .opened μ d => if r.Formed then
        (fun y => (y.map (·.1), t.put τ (y.elim .over fun y => .told μ y.2), s)) <$> c.tells d r s else pure (none, t, s)
    | _ => pure (none, t, s)
  | .use (.close x), (t, s) => match t.stage x.τ with
    | .told μ d => (fun r => (some r.1, { t.put x.τ .over with freed := if c.frees x d then μ :: t.freed else t.freed }, r.2)) <$>
        c.closes x d s
    | _ => pure (none, t, s)
/-- The caller has forged: verification accepts, with no limit on the hints, and the μ of the message was not released. -/
def forges (hash : Bytes → Prog Q' R Out) (freed : List Bytes) (o : Output) : Prog Q' R Bool := o.elim (pure false) fun f => do
  let ok ← verify hash pub f.1 f.2; let μ ← digest hash pub f.1; pure (decide (ok ∧ μ ∉ freed))
def Code.forges (o : Output) (s : Tries β δ × σ) : Prog Q' R Bool := Signer.forges pub (c.hash s.2) s.1.freed o
/-- Code.serve for code that reads data κ fixed at the start. -/
def hosting (code : κ → Code R V β γ ρ δ σ) (key : κ → PK) (x : Call Z γ) (s : κ × Tries β δ × σ) :
    Prog Q' R (x.Reply V ρ × κ × Tries β δ × σ) := (fun r => (r.1, s.1, r.2)) <$> (code s.1).serve C (key s.1) x s.2

/-! ## The parts of an attempt -/
/-- The public data once the table is gone. -/
structure Given where (ρ : Key) (A : Mat) (t : Vec 6 Fq) (wMatrix : WMatrix) (zMatrix : ZMatrix)
def Given.pk (G : Given) : PK := ⟨G.ρ, G.A, high G.t⟩
/-- What the ideal signer holds: these, the signing key, Γ and the five lock secrets. -/
structure Holder extends Given where (s : Pair) (Γ : Gamma) (g : Fin 5 → LockSecret)
/-- What the code keeps of an attempt: its name, its block with the identifier, both keys, the noisy nonce y, the 16 hash
values where they are drawn ahead, μ, W, the report, and the pick (held) with the commitment hash, v, the accept bits
and z modulo q. written is false for an attempt that the forger rejects ahead. A code leaves at 0 what it does not read. -/
structure Try where
  (τ : Name) (id : Seed := 0) (block : PlainBlock := 0) (gk : GateKey) (uk : UnlockKey := 0) (y : Pair := 0)
  (values : Fin 16 → Out := 0) (μ : Bytes := []) (W : Rounded := 0) (report : Report := 0) (held : Option Held := none)
  (written : Bool := true)
abbrev Try.k (d : Try) : Fin 7 := d.τ.2.position
variable (G : Given) (k : Holder) (hash : Bytes → Prog Q' R Out) (up : (z : Inner) → Prog Q' R z.Ans)
/-- The amount that is subtracted from κ x: the caller's u, less the fraction of the mask. -/
def Fix.shift (x : Fix) (gk : GateKey) : RealPair := x.u - (0, wFraction G.wMatrix gk)
/-- The noisy nonce. -/
def dither (x : Fix) (b : PlainBlock) (gk : GateKey) : PMF Pair :=
  gaussAt x.dev.1 x.dev.2 (scaledNonce (nonce b x.k) - x.shift G gk)
/-- The real reply to fix: A y₁ + y₂ plus the mask of the gate key. -/
def fixing (x : Fix) (d : Try) : Prog Q' R (Vec 6 Fq × Try) :=
  (fun y => (Common.image G.A y + wMask G.wMatrix d.gk, { d with y := y })) <$> sample (dither G x d.block d.gk)
/-- The 16 inputs of H that the pick ranks for the key gk. -/
def points (μ : Bytes) (W : Rounded) (gk : GateKey) : Fin 16 → Bytes := rankedPoints G.A μ (unmasked G.wMatrix W gk)
/-- The pick among the hash values o, the rejection test on it, and z = y₁ + c s₁. -/
def picked (d : Try) (o : Fin 16 → Out) : Prog Q' R (Option Held) :=
  Option.map (fun c => let v := rejectionTest d.block d.k c.2 k.s k.Γ
    (c.1, ⟨0, v.1, v.2⟩, modq (d.y.1 + scale c.2 k.s.1))) <$> firstPick hash o
/-- On the true key, tell shows the v of the pick that was made at the opening. On a false key it runs other. -/
def telling (other : Try → Prog Q' R (Option (Fin P4 × Try))) (d : Try) (r : Report) : Prog Q' R (Option (Fin P4 × Try)) :=
  let d' := { d with report := r }
  if r.Names d.gk then pure (d.held.map fun h => (h.2.1.v, d')) else other d'
/-- On a false key the real code picks again, and shows the v of that challenge. -/
def repicked (d : Try) : Prog Q' R (Option (Fin P4 × Try)) := do
  let h ← each 16 (fun j => hash (points k.toGiven d.μ d.W d.report.key j)) >>= picked k hash d
  pure (h.map fun h => (h.2.1.v, { d with held := some h }))
/-- The last lock secret leads: the reported key is false, or the test rejects at the reported value. -/
def Shut (x : Close) (d : Try) (h : Held) : Prop := ¬ d.report.Names d.gk ∨ h.2.1.rejected x.value ≠ 0
/-- The attempt is released. -/
def Released (x : Close) (d : Try) : Prop := x.agreed ∧ ∃ h ∈ d.held, ¬ Shut x d h ∧ h.2.1.delta x.value = 0
/-- The terms of the secrets g₀ to g₃ in the lock's mask. -/
def digitsMask (B : Fin 4 → LockMatrix) (g : Fin 5 → LockSecret) (x : Close) (h : Held) : LockPlace → ℝ :=
  Lock.mask (Fin.snoc B 0) g (h.2.1.delta x.value) 0
/-- The real symbols of the lock. -/
def fullLock (x : Close) (d : Try) (h : Held) (uk : UnlockKey) : Prog Q' R x.Symbols := do
  let B ← matrices up d.τ d.id h.1 d.report x.value
  sample (placed C (x.ask uk) (digitsMask B.1 k.g x h + lastTerm B.2 (k.g 4) (h.2.1.rejected x.value) (d.gk - d.report.key)))
/-- 2 ^ 8 z plus a draw around the masks b, scaled to the modulus 2 ^ 8 q, less u'. -/
def covered (x : Close) (z : Vec 5 Fq) (b : Masks C.bits) : PMF Fine :=
  (each _ fun i => gauss x.width (2 ^ 8 * (b i).val / (2 ^ C.bits * P4) - x.u' i)).map fun e i => raised z i + (e i : ℤ)
/-- The reply to close: the symbols that lock gives if the lock was agreed, and z under a draw of masks. -/
def closing (x : Close) (d : Try) (lock : Held → Prog Q' R (x.Symbols × σ)) (masks : PMF (Masks C.bits)) (s : σ) :
    Prog Q' R ((x.Symbols × Fine) × σ) := d.held.elim (pure (0, s)) fun h => do
  let y ← if x.agreed then lock h else pure (0, s)
  (fun z => ((y.1, z), y.2)) <$> sample (masks.bind (covered C x h.2.2))

/-! ## The real code -/
/-- A block with its identifier. -/
abbrev Named := Seed × Clear
/-- The real steps on the holder's secrets, where ora and more are given. The pick on the true key is made at the opening. -/
def real (ora : (z : Z) → σ → Prog Q' R (V z × σ)) (more : γ → ℕ → σ → Prog Q' R (Option (ρ × List Named × σ))) :
    Code R V Named γ ρ Try σ :=
  let H y := up (.inl (.H y))
  { ora := ora, hash _ := H, more := more
    fixes x b _ := fixing k.toGiven x { τ := x.τ, id := b.1, block := b.2.1, gk := gateKey b.2.1 x.k, uk := unlockKey b.2.2 x.k }
    opens d μ W s := (fun h => (d.gk, { d with μ := μ, W := W, held := h }, s)) <$>
      (each 16 (fun j => H (points k.toGiven μ W d.gk j)) >>= picked k H d)
    tells d r _ := telling (repicked k H) d r
    closes x d s := closing C x d (fun h => (·, s) <$> fullLock C k up x d h d.uk) (unlockMasks C.bits k.zMatrix d.uk) s
    frees := Released }
/-- Within the cap on blocks, draws the piece u, reads the coin, the identifiers and the streams, and makes each block in
the clear from the seed K. The reply is u. -/
def batch (label : (z : Label) → Prog Q' R z.Ans) (K : GeneratorSeed) (x : Batch) (n : ℕ) (s : σ) :
    Prog Q' R (Option (Digest × List Named × σ)) := if n + x.extra < C.blocks then do
    let u ← sample (unif Digest); let coin ← label (.coin x.tid x.commitments (x.pre ++ u :: x.post))
    let b ← each (x.extra + 1) fun b => do
      let id ← label (.blockId coin (b.castLE x.extra.2)); (fun α => (id, generate K α)) <$> label (.streams id)
    pure (some (u, List.ofFn b, s))
  else pure none
/-- The replies on all oracles, once the table is gone, and on fresh blocks. In the last form a request names the number
of blocks less one, and the reply holds identifiers, of which block b takes entry b. -/
abbrev TopReply : Call Top Batch → Type := Call.Reply Top.Ans Digest
abbrev MidReply : Call Mid Batch → Type := Call.Reply Mid.Ans Digest
abbrev InReply : Call Inner (Fin 8) → Type := Call.Reply Inner.Ans (Fin 8 → Seed)
end Graupel.Flat.Signer
