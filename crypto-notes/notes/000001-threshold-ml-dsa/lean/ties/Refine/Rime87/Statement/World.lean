import Refine.Rime.Statement.Outside
import Rime.Mldsa87.Model.Game
import Rime.Mldsa87.Masked.Statement.Bytes
import Fips204.Statement.Algorithms
import Rime.Mldsa87.Model.FewerAttempts
import Rust.Std.Bytes
/-! # The model's steps at fixed functions, at ML-DSA-87

This is Refine/Rime/Statement/World at the sizes of ML-DSA-87. The functions, the caps, the modes and the value of a program
are those of that file. The modes have the suite bytes 3 and 6, then 4, then 67 and 70, and 32 more under fewer attempts, whose
number is fixed before the game. Nothing here reads the field bound of Form, and bound sessions have no claim at this level. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
open Classical Common Rime.Mldsa87.Encoding

export Rime.Tie (Fns Caps Mode Form Form.mode Form.fewer value key seed dig Room)
export Joined (wraps wrapAt)
abbrev _root_.Rime.Tie.Fns.world87 (φ : Fns) {n : ℕ} (κ : Caps n) : World n :=
  ⟨κ.C, κ.h, ⟨B 2592, Key, B 4627, fun k => (φ.pub k, k), φ.sign, φ.verify⟩,
    ⟨B 1568, Dig, B 1568, fun d => (φ.ek d, d), φ.valid, φ.enc, φ.dec⟩, φ.F, κ.qG, κ.qRun, κ.qOff, κ.qC, κ.qS⟩

/-- The rows of the masked form of ML-DSA-87, with stock or Gaussian pieces. -/
def masked : List Row := stockRows ++ gaussRows
variable [Form]
/-- The rows of the mode. -/
def listed : List Row := match Form.mode with | .plain => masked | .flags => flagRows | .wanted => masked.filter (3 ≤ ·.t)
/-- Under fewer attempts each row stands with each K from T + 1 to its own. -/
def served : List Row := if Form.fewer then listed.flatMap Row.fewer else listed
/-- The byte that names a row's suite in a group description, the number of attempts if the description carries it, and the
prefix of the form's hash. -/
def suite (ρ : Row) : Fin 256 :=
  (if Form.mode = .flags then 4 else (if ρ.dist = .uniform then 3 else 6) + if Form.mode = .wanted then 64 else 0) +
    if Form.fewer then 32 else 0
def attempts (ρ : Row) : Option ℕ := if Form.fewer then some ρ.K else none
def pre : String := if Form.mode = .flags then "rime/flags-87/" else "rime/masked-87/"

def wrapBytes {t : ℕ} (x : Wrap t) : Bytes := bitPack (bits t) fun i => (x i).val

variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α δ : Type}
abbrev G := Model.setting ρ (φ.world87 κ)
abbrev T := Model.signer ρ (φ.world87 κ)
abbrev wire : Wire (G φ κ) := ⟨suite ρ, pre, B.bytes, B.bytes, B.bytes, attempts ρ⟩
abbrev coding : Whole.Coding (T φ κ) := Joined.code (wire φ κ)
/-- SHAKE256 and SHAKE128, which the game draws at random, as functions from an input to a stream of bytes. -/
structure Oracles (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where (shake256 shake128 : Bytes → Stream)
variable {φ κ} (O : Oracles φ κ)
/-- The input of SHAKE128 for an entry of the matrix: rho, the column and the row. -/
def spotBytes (p : Wide.Spot) : Bytes := p.1.bytes ++ [.ofNat 256 p.2.2, .ofNat 256 p.2.1]
def Oracles.matrix (rho : Key) : Mat := fun r s => Wide.intt (Wide.rej ((O.shake128 (spotBytes (rho, r, s))).cut 0 1344))
/-- The two streams as FIPS 204 reads them. -/
def xof : Fips204.Xof := ⟨O.shake256, O.shake128⟩
/-- What the model's code reads at a point of its oracles. -/
def oracle : (z : Ora (T φ κ)) → z.Ans
  | .a rho => O.matrix rho
  | z => (coding φ κ).reading (O.shake256 ((coding φ κ).code z)) z
/-- The hash at a point of key generation, and at a point of a session. -/
abbrev hk (x : Point (G φ κ)) : x.Ans := oracle O (.h x)
abbrev hs (x : Masked.Point ρ (φ.world87 κ)) : x.Ans := oracle O (.s x)
/-- A step of key generation or recovery on the fresh bytes v. -/
def run (v : δ) (y : Y (T φ κ) α) : Option α := value (oracle O) v y.run
/-- A step of a signer that holds a, on the fresh bytes v. -/
def runAs (a : Held (G φ κ)) (v : δ) (z : Masked.Z ρ (φ.world87 κ) α) : α := value (oracle O) v (z.via (a.answer (T := T φ κ)))
/-- The checks that the code runs: that on empty deals, and none on zero outputs. -/
def tests : Model.Tests := ⟨false, true⟩
/-- The tests of the game on a description alone: a name of under 256 bytes, and distinct keys. The game accepts only one description, and only with each honest party's key at its place. -/
def Names (p : Description (G φ κ)) : Prop := p.name.length < 256 ∧ Function.Injective p.keys
/-- The seed gives an identity key, which the description lists for party i. -/
def Lists (p : Description (G φ κ)) (i : Party (G φ κ)) (seed : Key) : Prop :=
  φ.made (hk O (.identity seed)) ∧ p.keys i = φ.pub (hk O (.identity seed))
end Rime.Mldsa87.MaskedForm.Tie
