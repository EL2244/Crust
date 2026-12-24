import MoulinHelped.Counted.Codes
/-! # Helped Moulin with counted reductions: the library, the caps and the formulas for steps

The claims of this folder restate those of Model/Bytes with reductions that are programs of the step machine
(Cost.Statement.Machine and Circuit). proofs/counted-reductions.md lists the general premises. The reductions may
depend on the setup, the kit, the sampler and the caps, within a stated length. They are chosen before the prices and
the adversary. The claims take the table c of numbers as a parameter, and say something only at the numbers that are
proved.

Premises of this library.
- The prices σ (setup), κ (ML-KEM, for each bit of input) and γ (one draw of the sampler, with its coins) are read at
their true values on all inputs. σ grows with the largest committee, and γ may grow as ε falls. ζ counts calls of the
games on ML-KEM alone, and g is the price of one Keccak permutation.
- The text of the setup, the kit and the sampler is not counted in the length c 0. It could hold a table at inputs
that the game never uses, so the claims say something only where this text is short.
- A uniform number below a bound that is no power of two is drawn exactly. A reduction stops on an input past the
stated length.
- The sampler is within ε of each Gaussian that Samples lists, with ε at least 2^-1000. So each lattice term gains 4 ε
T, for T the reduction's own steps. -/
open Cost MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinHelped.Counted
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped Cost.Val
open Cost.Data (code)
open Common (Layer Gains Nothing Closed Sends)
open Moulin.Proof.Box (X)
open MoulinHelped.ManyKeys (Hosts Ask)
variable {G : Setup} {α : Type}

/-- Calls with G and Prf read by blocks of 64 bytes. Among the claims, only witnesses use this form. -/
inductive BlockCall (G : Setup)
  | h (y : Bytes) | a (rho : Shared.Gauss.Key) | hash (y : Bytes) | g (w y : Bytes) (j : Fin (2 ^ 19)) | prf (key w y : Bytes) (j : Fin (2 ^ 19))
  | committee (ρ : ℕ) (data : Bytes) | outside (h : Party G) (ct : Bytes) (y : Bytes ⊕ List Bytes) (i j low high : Bytes)
  | start (j : Party G) (task : Bytes) | reply (c : ℕ) (common private' : Bytes) | abort (c : ℕ) | sign (c : ℕ) (opening : Bytes)
  | hedge (y : Bytes) (n : ℕ)
abbrev BlockCall.Reply : BlockCall G → Type | h _ => Out | a _ => Mat | hash _ | g .. | prf .. => Dig | _ => Option Bytes
def BlockCall.kind : BlockCall G → ℕ | h _ => 0 | a _ => 1 | hash _ => 2 | g .. => 3 | prf .. => 4 | _ => 5
def BlockCall.isOra (z : BlockCall G) : Bool := z.kind < 5
def block (j : ℕ) (s : Stream) : Dig := fun i => Moulin.Engine.nth s (64 * j + i)
def BlockCall.read : (z : BlockCall G) → Prog (ByteMove G) ByteMove.Reply z.Reply
  | h y => call (ByteMove.ora (.h y)) | a rho => call (ByteMove.ora (.a rho)) | hash y => call (ByteMove.fn (.hash y))
  | g w y j => block j <$> call (ByteMove.fn (.g w y)) | prf key w y j => block j <$> call (ByteMove.fn (.prf key w y))
  | committee ρ d => call (ByteMove.committee ρ d) | outside s ct y i j u v => call (ByteMove.outside s ct y i j u v)
  | start j d => call (ByteMove.start j d) | reply c u v => call (ByteMove.reply c u v) | abort c => call (ByteMove.abort c)
  | sign c d => call (ByteMove.sign c d) | hedge y n => call (ByteMove.hedge y n)
/-- The layer for calls by blocks, used by witnesses alone, as are Brief and win below. -/
def byBlocks (α : Type) : Layer (Party G → Bytes) (BlockCall.Reply (G := G)) α (Party G → Bytes) (ByteMove.Reply (G := G)) α :=
  ⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun z s => (·, s) <$> z.read.via fun y => call (Sum.inl y), fun a _ => pure a⟩
abbrev BlockAdversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (BlockCall G) BlockCall.Reply α

instance : Data (BlockCall G) := ⟨fun
  | .committee ρ d => code (2, ρ, d) | .outside h ct y i j u v => code (3, h, ct, y, i, j, u, v) | .start j d => code (4, j, d)
  | .reply c u v => code (5, c, u, v) | .abort c => code (6, c) | .sign c d => code (7, c, d) | .hedge y n => code (8, y, n)
  | .h y => code (9, y) | .a rho => code (10, rho) | .hash y => code (11, y) | .g w y j => code (12, w, y, j)
  | .prf key w y j => code (13, key, w, y, j)⟩
instance : ∀ z : BlockCall G, Data z.Reply := fun z => by cases z <;> infer_instance
variable (k : Kit G)

/-- The widths that the sampler serves: the wide mask (0), the two parts of the response (1 to 4) and the dither of the
ideal signer (5 to 8) in each parameter set, and the excess of f + 1 dithers for f from 1 to 63 (7 + 2 f and 8 + 2 f). -/
def width (i : ℕ) : ℝ := let d := [Class.c32.row.d1, Class.c32.row.d2, Class.c128.row.d1, Class.c128.row.d2].getD
  if i = 0 then sW else if i < 5 then Chain.width (d (i - 1) 0) else if i < 9 then dev (d (i - 5) 0) else
    √((((i - 7) / 2 : ℕ) + 1) * dev (narrowChain ((i - 7) / 2) (d ((i - 7) % 2) 0)) ^ 2 - dev (d ((i - 7) % 2) 0) ^ 2)
/-- The sampler lies within ε of the discrete Gaussian around u / P, with values within 64 widths of it. -/
def Samples (D : Val → PMF ℤ) (ε : NNReal) : Prop := ∀ (i : Fin 135) (u : ℤ), |u| < 2 ^ 80 → let s := width i; let m : ℝ := u / Moulin.P
  (∀ z ∈ (D (code (i, u))).support, |z - m| ≤ 64 * s) ∧ ∀ S, (gauss s m).toOuterMeasure S ≤ (D (code (i, u))).toOuterMeasure S + ε
/-- The prices, in steps. They are chosen after the reductions. -/
structure Prices where (γ σ κ g ζ : ℕ)
/-- A function as a subroutine on codes. -/
def lent {β γ : Type} [Data β] [Data γ] (f : β → γ) := boxed fun b => (pure (f b) : Closed γ)
/-- Uniform numbers at the bits of their bound, bits at one step each, matrices at 25 steps an entry, the sampler at γ
steps a draw, the setup at σ steps beside one for each bit of its input, and ML-KEM at κ steps for each bit of its
input. Subroutine 6 gives the bound f of a committee modulo 256, as its byte holds it. The claims replace the toll by
that of Forgery. -/
def library (D : Val → PMF ℤ) (y : Prices) : Library where
  law
    | 0, v => (unif (Fin (v.snd.nat + 1))).map fun i => num i.val
    | 1, v => (unif (Fin (2 ^ v.snd.nat))).map fun i => num i.val
    | 2, _ => (unif Mat).map code | 4, v => (D v).map code | _, _ => pure (num 0)
  box
    | 6 => lent fun ρ => G.f ρ % 256
    | 7 => lent fun j => (G.committee j, G.point j, j ∈ G.corrupt, k.host j) | 8 => lent fun ρ => (G.threshold ρ, G.params ρ, (G.members ρ).sort (· ≤ ·))
    | 9 => lent k.K.gen | 10 => lent fun x : _ × _ => k.K.enc x.1 x.2 | 11 => lent fun x : _ × _ => k.K.dec x.1 x.2
    | 12 => lent k.K.key | 13 => lent k.K.ct | _ => fun _ => pure (num 0)
  fee | 0, v => v.snd.size | 1, v => v.snd.nat | 2, _ => 7680 * 25 | 4, _ => y.γ | 6, v | 7, v | 8, v => y.σ + v.size | _, v => y.κ * v.size
  toll | .inl (.pair ..) => y.ζ | _ => y.g
/-- Fixed before the reductions: M messages, B bits for each message and for the output, and the distance ε of the
sampler. -/
structure Caps where (M B : ℕ) (ε : NNReal)
variable (x : Caps)
def Brief [Data α] (A : BlockAdversary G α) : Prop := Sends BlockCall.isOra A x.M ∧ ∀ i,
  Law.Calls (fun z => !z.isOra ∧ x.B < (code z).size) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B

/-- The terms for ML-KEM, with the advantage z. -/
def kemTerms (z : ℝ) : ℝ := k.m * #{h | k.host h = h} * (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) + z
/-- The step from real to ideal channels, for the chance w. -/
def Close (v : Gains) (w z r : ℝ) : Prop := let n := calls x.M
  Near w (r + kemTerms k z) (max 0 (v.hideX 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideX 2 n (n / 2 ^ 512)))
    (max 0 (v.hideE 2 n (2 / 2 ^ 256)) + 3 * max 0 (v.hideE 2 n (n / 2 ^ 512)) + max 0 (v.collide 2 n (1 / 2 ^ 512)) +
      3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512)
open Moulin.Proof.Chain in
/-- The bound for the ideal signer at the caps of G, where Y κ is the sum of the advantages for key number κ with their
terms 4 ε T. -/
def latticeBound (G : Setup) (a : ℝ) (v : Gains) (M : ℕ) (Y : ℕ → ℝ) : ℝ := let n := 34 * (G.maxAttempts + M) + 74; let N := min (8 * G.maxBatches) G.maxAttempts
  ∑ κ ∈ range G.maxKeys, let Y7 := (√(swapped ^ G.maxAttempts * (Y κ + eKey) + v.freshE 1 n G.maxAttempts eCell) + max 0 (v.freshX 1 n G.maxAttempts eCell)) ^ 2
    eTable + psibar a ^ (1 / a) * (eMatrix + dithered ^ (32 * G.maxBatches) *
      ((law21.s0 ^ N * law21.σ ^ G.maxAttempts) ^ (1 / 512 : ℝ) * Y7 ^ (511 / 512 : ℝ) + N * law21.eps)) ^ (1 - 1 / a)
def win (last : α → State G → X Bool) (A : BlockAdversary G α) : ℝ := (onBytes k last).chance ((byBlocks α).run A)

variable (y : Prices)
section
variable (c : ℕ → ℕ)
/-- Steps, and uses of each price, from place i of the table. -/
def priced (i : ℕ) : ℕ := c i + c (i + 1) * y.σ + c (i + 2) * y.κ + c (i + 3) * y.γ + c (i + 4) * y.g + c (i + 5) * y.ζ
/-- The own steps and tolls: once, for each party, for each message or output, and for the cap B and its square at each
party, message and output. -/
def ownSteps (G : Setup) : ℕ := priced y c 8 + G.n * priced y c 16 + (x.M + 1) * priced y c 32 +
  (G.n + x.M + 1) * ((c 40 + c 42 * x.B) * x.B)
/-- The bits of the tables that a query reads in superposition, written out. -/
def room : ℕ := c 4 + c 5 * (x.M + 1)
end

/-- kem b serves the verdict b, consistent serves key consistency, and mlwe and sis serve each key number. -/
structure Family where (kem : Bool → Reduction) (consistent : Reduction) (mlwe sis : ℕ → Reduction)
/-- A solution of SelfTargetMSIS. -/
abbrev Solution := Bytes × Vec 6 (ZMod 16) × Vec 5 Fq
/-- The hypotheses on the setup, the kit, the sampler and the caps. All counts lie under 2^256, and keys of ML-KEM have at
most 4,096 bytes. -/
def Given (claim : ∀ G : Setup, Kit G → Caps → (Prices → Library) → Prop) : Prop :=
  ∀ (G : Setup) (k : Kit G) D (x : Caps), k.Ok → 1 / 2 ^ 1000 ≤ x.ε → Samples D x.ε →
  G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + x.M + x.B < 2 ^ 256 → (∀ j, G.committee j < 2 ^ 256) → (∀ ρ, G.threshold ρ < 2 ^ 256) →
  (∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096) → claim G k x (library k D)
end MoulinHelped.Counted
