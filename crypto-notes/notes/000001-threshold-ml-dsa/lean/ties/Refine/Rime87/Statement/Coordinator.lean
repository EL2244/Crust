import Refine.Rime87.Statement.Blame
import Refine.Mldsa.Abs
/-! # The honest coordinator

The forgery game gives the coordinator's part to the adversary, so the model has no such steps. These are the steps of the
code's coordinator, on the model's values and functions. Its last test is FIPS 204's Verify on the same streams. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
open Classical Common Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-! ## Key generation -/
/-- What the coordinator keeps before round 1, 2, 3 or 4, or before the certifications. -/
inductive Board (φ : Fns) {ρ : Row} (κ : Caps ρ.n)
  | one | two (vw₁ : Dig) (e₁ : Party (G φ κ) → FirstEntry) | three (vw₂ : Dig) (rho : Key) (sid : Dig)
  | four (vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (G φ κ) → ThirdEntry (G φ κ)) | five (vw₄ : Dig) (pub : Public (G φ κ))
/-- The messages of all parties in one round. x j l is the private message from j to l. -/
inductive Heard (φ : Fns) {ρ : Row} (κ : Caps ρ.n)
  | one (e : Party (G φ κ) → FirstEntry) | two (e : Party (G φ κ) → SecondEntry (G φ κ) × B 4627)
  | three (e : Party (G φ κ) → ThirdEntry (G φ κ)) (x : Party (G φ κ) → Party (G φ κ) → Parcel (G φ κ))
  | four (e : Party (G φ κ) → Option Seed)
def Heard.message : Heard φ κ → Party (G φ κ) → Model.Message ρ (φ.world87 κ)
  | one e, j => .one (e j) | two e, j => .two (e j) | three e x, j => .three (e j) ((above j).map (x j)) | four e, j => .four (e j)
def Heard.reply : Heard φ κ → Party (G φ κ) → Reply (G φ κ)
  | one e, _ => .one e | two e, _ => .two e | three e x, i => .three e (x · i) | four e, _ => .four e
/-- The bytes b are a message of party j in the board's round. -/
def Board.Takes : Board φ κ → Party (G φ κ) → Heard φ κ → Bytes → Prop
  | one, j, y@(.one e), b => Shaped j (.one (e j)) ∧ messageBytes (y.message j) = b
  | two .., j, y@(.two _), b => messageBytes (y.message j) = b
  | three .., j, y@(.three e x), b => Shaped j (.three (e j)) ∧ (∀ l ∈ above j, (x j l).2.length = (sent j l).length) ∧
      messageBytes (y.message j) = b
  | four .., j, y@(.four e), b => Shaped j (.four (e j)) ∧ messageBytes (y.message j) = b
  | _, _, _, _ => False
variable (O : Oracles φ κ)
def viewOf (V : Dig) (k : ℕ) (es : Party (G φ κ) → Entry (G φ κ)) : Dig := hk O (.view V k ((parties _).map fun j => hk O (.entry (es j))) [])
/-- The checks of a round on messages that decode, and the next board. -/
def Board.close (p : Description (G φ κ)) : Board φ κ → Heard φ κ → Except Why (Board φ κ)
  | one, .one e => (firstBlame O p e).elim (.ok (two (viewOf O (pid O p) 1 fun j => .one (e j)) e)) .error
  | two vw₁ e₁, .two e => let x := hk O (.rho vw₁ fun j => (e j).1.coin)
    (secondBlame O p vw₁ e₁ e).elim (.ok (three (viewOf O vw₁ 2 fun j => .two (e j).1) x.1 x.2)) .error
  | three vw₂ rho sid, .three e _ => .ok (four vw₂ (viewOf O vw₂ 3 fun j => .three (e j)) rho sid e)
  | four vw₂ vw₃ rho sid e₃, .four e =>
    (fourthBlame O vw₂ e₃ e).elim (.ok (five (viewOf O vw₃ 4 fun j => .four (e j)) (published O vw₂ e₃ e rho sid))) .error
  | _, _ => .error .refused
/-- The bytes b are a certification of party j for the key with this view and these public values. -/
def Certifies (p : Description (G φ κ)) (vw : Dig) (pub : Public (G φ κ)) (j : Party (G φ κ)) (s : Box × B 4627) (b : Bytes) : Prop :=
  s.1.1.length = 32 * secretLength j ∧ certBytes s = b ∧ φ.verify (p.keys j) (context "certify")
    (hk O (.certify (hk O (.group (pid O p) vw (hk O (.publicValues pub)))) (number j) s.1)).bytes s.2

/-! ## Signing -/
/-- What the coordinator keeps of a session: the step that it took last, the signers with their handles, commitments and
padded cells, the context and message, the pads, two counts, the attempts that it wants, and under the option of wanted
attempts the seeds and the signer beside it. -/
structure Desk (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where
  (stage : ℕ) (S : SignerSet (G φ κ)) (hd cm : Fin ρ.n → Dig) (sw : Fin ρ.n → Masked.Wraps ρ) (ctx msg : Bytes)
  (pad : Masked.Wraps ρ) (made passed : ℕ) (want : Fin ρ.K → Bool) (sd : Fin ρ.n → Seed) (near : ℕ)
variable (g : Group (G φ κ)) (d : Desk φ κ)
def Desk.sum : Masked.Wraps ρ := ∑ j ∈ d.S.1, d.sw j
/-- FIPS 204's hash as the model reads it. -/
def hf (y : Bytes) : X (T φ κ) Out := call (Ora.f y)
def Desk.mu : Bytes := value (oracle O) () (digest hf g.pk (format d.ctx d.msg))
/-- The opened sum of attempt k, and its pick. -/
def Desk.opened (k : Fin ρ.K) : Vec 8 Fq := openSum ρ.t (d.sum k - d.pad k)
def Desk.pick (k : Fin ρ.K) : Option Pick := value (oracle O) () (steer hf g.A g.key ρ.hidden (d.mu O g) (d.opened k))
def polys {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n := .ofFn fun l => .ofFn fun i => v (finProdFinEquiv (l, i))
/-- The encoding of a signature. -/
def sigBytes (s : Sig) : Bytes := Fips204.sigEncode Fips204.ml87 s.ct (polys (centred s.z)) (polys s.h)
/-- Combine on the pick x of attempt k and the sum z of the responses, moved by the attempt's offset. -/
def Desk.combined (k : Fin ρ.K) (x : Pick) (z : Vec 7 Fq) : Option Sig :=
  let C := cells g.A ρ.hidden (d.opened k)
  ((List.finRange 8).find? fun j => decide (x.point = d.mu O g ++ w1Encode (C.w1 j))).bind fun j =>
    combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)
/-- Its encoding, if FIPS 204's Verify accepts it within the bounds of the crate mldsa. -/
def Desk.signature (k : Fin ρ.K) (x : Pick) (z : Vec 7 Fq) : Option Bytes := ((d.combined O g k x z).map sigBytes).filter fun s =>
  Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode d.msg s d.ctx = some (some true)
/-- The first four attempts that pass. -/
def firstFour {K : ℕ} (all : Fin K → Prop) (k : Fin K) : Bool := decide (all k ∧ (Finset.univ.filter fun j => j < k ∧ all j).card < 4)
/-- All signers answered attempt k. -/
def Desk.Every (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) (k : Fin ρ.K) : Prop := ∀ j ∈ d.S.1, (z j k).isSome
/-- The signature of the first attempt that all signers answered and that combines. -/
def Desk.first (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) : Option Bytes :=
  (List.finRange ρ.K).findSome? fun k => if d.Every z k then
    (d.pick O g k).bind fun x => d.signature O g k x (∑ j ∈ d.S.1, (z j k).getD 0) else none
/-- The model's verifier accepts s, which has at most ω hints. -/
def accepts {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (ω : ℕ) (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  pure ((← verify hash k msg s) ∧ (Finset.univ.filter (s.h ·)).card ≤ ω)
/-- The model's verifier accepts what Combine gives on a pick. So does FIPS 204's, unless ExpandA exceeds the bound of mldsa.
No clause says that honest responses combine. -/
def Assembles : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) (g : Group (G φ κ)) (d : Desk φ κ) k x z,
  g.A = O.matrix g.rho → d.ctx.length < 256 → d.pick O g k = some x →
    (∀ s ∈ d.combined O g k x z, value (oracle O) () (accepts hf 75 g.pk (format d.ctx d.msg) s)) ∧
    ((Fips204.expandA Fips204.ml87 (xof O) Refine.Mldsa.used g.rho.bytes).isSome →
      d.signature O g k x z = (d.combined O g k x z).map sigBytes)
end Rime.Mldsa87.MaskedForm.Tie
