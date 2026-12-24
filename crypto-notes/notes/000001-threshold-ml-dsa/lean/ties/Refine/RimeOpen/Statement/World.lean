import Refine.Rime.Statement.Outside
import Rime.Model.OpenForm
import Rime.Model.HashBytes
/-! # The open form's steps at fixed functions

The open form (suite 9) sends responses in the clear. Its model is Rime/Model/OpenForm.lean, with the key generation and
Load of Rime/Model/Protocol.lean at its own setting. As for the masked form, this file evaluates the model's programs at
fixed functions F, ML-DSA-87 and ML-KEM-1024 and at fixed streams of SHAKE256 and SHAKE128. -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Common Rime.Encoding

/-- A row with the sizes of a line, so that the oracles and the laws of the masked tie serve the open form too. The
protocol reads no other field of it. -/
abbrev rowOf (ℓ : Line) : Row := ⟨ℓ.t, ℓ.n, ℓ.dist, ℓ.K, 0, ℓ.hidden, 0, 0, 0, ℓ.off, ℓ.tilt⟩
variable (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) {α δ : Type}
abbrev G := Open.setting ℓ (φ.world κ)
abbrev T := Open.signer ℓ (φ.world κ)
/-- The suite's byte, the prefix of the form, and the encodings of keys and ciphertexts. -/
abbrev wire : Wire (G φ κ) := ⟨9, "rime/open-65/", B.bytes, B.bytes, B.bytes, none⟩
abbrev coding : Whole.Coding (T φ κ) := Whole.codeOpen (wire φ κ)
variable {φ κ} (O : Oracles φ κ)
/-- What the model's code reads at a point of its oracles. -/
def oracle : (z : Ora (T φ κ)) → z.Ans
  | .a rho => O.matrix rho
  | z => (coding φ κ).reading (O.shake256 ((coding φ κ).code z)) z
abbrev hk (x : Point (G φ κ)) : x.Ans := oracle O (.h x)
abbrev hs (x : Open.Point ℓ (φ.world κ)) : x.Ans := oracle O (.s x)
def run (v : δ) (y : Y (T φ κ) α) : Option α := value (oracle O) v y.run
def runAs (a : Held (G φ κ)) (v : δ) (z : Open.Z ℓ (φ.world κ) α) : α := value (oracle O) v (z.via (a.answer (T := T φ κ)))
/-- A step of a signer that holds a, on the link s and the fresh bytes v, where the caps of the world allow every step. -/
def step (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (x : Open.Req ℓ (φ.world κ)) (s : Open.Link ℓ (φ.world κ)) :=
  runAs O a v (Open.step g a.toShare ⟨true, true, fun _ => true⟩ x s)
def Names (p : Description (G φ κ)) : Prop := p.name.length < 256 ∧ Function.Injective p.keys
def Lists (p : Description (G φ κ)) (i : Party (G φ κ)) (seed : Key) : Prop :=
  φ.made (hk O (.identity seed)) ∧ p.keys i = φ.pub (hk O (.identity seed))
end Rime.Tie.OpenTie
