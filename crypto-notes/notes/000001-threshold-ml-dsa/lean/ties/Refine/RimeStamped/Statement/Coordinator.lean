import Refine.RimeStamped.Statement.Blame
import Refine.Mldsa.Abs
/-! # The honest coordinator

The forgery game gives the coordinator's part to the adversary, so the model has no such steps. These are the steps of the
code's coordinator, on the model's values and functions. Its last test is FIPS 204's Verify on the same streams. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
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
open Stamped Finset
variable (g : Group (G φ κ)) (S : SignerSet (G φ κ))
/-- The total of the signers' commitments, place by place. The moduli times 2^13 and 2^nu are q - 1. -/
def totalOf (x : Fin ρ.n → Wh ρ) : Wh ρ :=
  (fun k i => .ofNat _ ((∑ j ∈ S.1, ((x j).1 k i).val) % 1023), fun a i => .ofNat _ ((∑ j ∈ S.1, ((x j).2 a i).val) % 261888))
/-- FIPS 204's hash as the model reads it. -/
def hf (y : Bytes) : X (T φ κ) Out := call (Ora.f y)
variable (c : Batch ρ) (y : Asked ρ)
/-- The digest of the batch, the context with the stamp at its head, the message hash and the name of the session. -/
def digestOf : Dig := hs O (.stamp g.gid S (c.cms ·) c.total fun j => (hs O (.commit g.gid j (y.sd j))).2)
def stamped : Bytes := (digestOf O g S c y).bytes ++ y.ctr.bytes ++ y.ctx
def muAt : Dig := value (oracle O) () (muOf hf g.pk (format (stamped O g S c y) y.msg))
def sessionOf : Dig := hs O (.session (digestOf O g S c y) (muAt O g S c y))
/-- The digits and the fresh offset of attempt k, the value that it steers, and its pick. -/
def digitsAt (k : Fin ρ.K) : Digits ρ := Streamed.digitsOf (hs O (.digits (digestOf O g S c y) (muAt O g S c y) k))
def offsetAt (k : Fin ρ.K) : Offsets := Streamed.offsetOf (hs O (.offset (digestOf O g S c y) (muAt O g S c y) k))
def aimAt (k : Fin ρ.K) : Vec 8 Fq := aim g.A (partsOf c.total) k (offsetAt O g S c y k) (digitsAt O g S c y k)
def pickAt (k : Fin ρ.K) : Option Pick :=
  value (oracle O) () (pick hf ρ.filt (pointAt g.A ρ.hidden (muAt O g S c y) (aimAt O g S c y k)))
/-- The content passes its two tests. -/
def Passes : Prop := low ρ.wb (sessionOf O g S c y) ∧ narrow (digitsAt O g S c y)
/-- Combine on the pick x of attempt k and the sum z of the responses, moved by the two offsets of the attempt. -/
def combined (k : Fin ρ.K) (x : Pick) (z : Vec 7 Fq) : Option Sig := let C := cells g.A ρ.hidden (aimAt O g S c y k)
  combine g.A g.key C.w1 x.ctilde x.c (modq (offsetAt O g S c y k).vec + z + shiftOf C.shift)
/-- Its encoding, if FIPS 204's Verify accepts it within the bounds of the crate mldsa. -/
def signature (k : Fin ρ.K) (x : Pick) (z : Vec 7 Fq) : Option Bytes := ((combined O g S c y k x z).map sigBytes).filter fun s =>
  Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode y.msg s (stamped O g S c y) = some (some true)
/-- The signature of the first attempt that all signers answered and that combines. -/
def firstSignature (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) : Option Bytes :=
  (List.finRange ρ.K).findSome? fun k => if ∀ j ∈ S.1, (z j k).isSome then
    (pickAt O g S c y k).bind fun x => signature O g S c y k x (∑ j ∈ S.1, (z j k).getD 0) else none
/-- The counter n in two bytes. -/
def counter (n : ℕ) : B 2 := fun i => .ofNat 256 (n / 256 ^ i.val)
/-- The model's verifier accepts what Combine gives on a pick. So does FIPS 204's, unless ExpandA exceeds the bound of mldsa.
No clause says that honest responses combine. -/
def Assembles : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) (g : Group (G φ κ)) S c (y : Asked ρ) k x z,
  g.A = O.matrix g.rho → y.ctx.length ≤ 189 → ρ.filt ≤ 3042 → pickAt O g S c y k = some x →
    (∀ s ∈ combined O g S c y k x z, value (oracle O) () (verify hf g.pk (format (stamped O g S c y) y.msg) s) ∧ #{p | s.h p} ≤ 75) ∧
    ((Fips204.expandA Fips204.ml87 (xof O) Refine.Mldsa.used g.rho.bytes).isSome →
      signature O g S c y k x z = (combined O g S c y k x z).map sigBytes)
end Rime.Mldsa87.StampedTie
