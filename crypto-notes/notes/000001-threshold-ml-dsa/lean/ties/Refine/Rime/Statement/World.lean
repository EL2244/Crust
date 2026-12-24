import Rime.Model.Game
import Fips204.Statement.Algorithms
import Rime.Model.FewerAttempts
import Rust.Std.Bytes
/-! # The model's steps at fixed functions

The code calls SHAKE256, SHAKE128, F, ML-DSA-87 and ML-KEM-1024 as fixed functions, and takes its fresh bytes as
arguments. This file evaluates the model's programs in the same way, so that each step of the model becomes a function
that a call of the code can be compared with. -/
noncomputable section
namespace Rime.Tie
open Classical Common Rime.Encoding

/-- F, ML-DSA-87 and ML-KEM-1024. A signing key is its seed, and a decapsulation key its 64 bytes. made says whether
KeyGen ends within the bounds on its loops. -/
structure Fns where
  (F : Prf)
  (made : Key → Bool) (pub : Key → B 2592) (sign : Key → (ctx msg : Bytes) → Key → Option (B 4627)) (verify : B 2592 → (ctx msg : Bytes) → B 4627 → Bool)
  (ek : Dig → B 1568) (valid : B 1568 → Bool) (enc : B 1568 → Key → B 1568 × Key) (dec : Dig → B 1568 → Key)
/-- The corrupt parties, the party h and the caps of a world, which no step reads. -/
structure Caps (n : ℕ) where (C : Finset (Fin n)) (h : Fin n) (qG qRun qOff qC qS : ℕ)
abbrev Fns.world (φ : Fns) {n : ℕ} (κ : Caps n) : World n :=
  ⟨κ.C, κ.h, ⟨B 2592, Key, B 4627, fun k => (φ.pub k, k), φ.sign, φ.verify⟩,
    ⟨B 1568, Dig, B 1568, fun d => (φ.ek d, d), φ.valid, φ.enc, φ.dec⟩, φ.F, κ.qG, κ.qRun, κ.qOff, κ.qC, κ.qS⟩

/-- The rows of the masked form of ML-DSA-65, with stock or Gaussian pieces. -/
def masked : List Row := stockRows ++ gaussRows
/-- A key sends its responses with the accept bits (suites 1 and 5), sends the accept bits first (suite 2), or answers the
attempts that a Sign request wants (suites 1 and 5 with the option 64). The claims hold for each of these modes,
and under wanted attempts the bounds hold for the weak win alone. Each mode stands with or without the option 32 of fewer
attempts. The option 128 of bound sessions has claims of its own (Statement/Gated), in the first two modes alone. -/
inductive Mode | plain | flags | wanted deriving DecidableEq
class Form where
  mode : Mode
  fewer : Bool := false
  bound : Bool := false
variable [Form]
/-- The rows of the mode. -/
def listed : List Row := match Form.mode with | .plain => masked | .flags => flagRows | .wanted => masked.filter (3 ≤ ·.t)
/-- Under fewer attempts each row stands with each K from T + 1 to its own. -/
def served : List Row := if Form.fewer then listed.flatMap Row.fewer else listed
/-- The byte that names a row's suite in a group description, the number of attempts if the description carries it, and the
prefix of the form's hash. -/
def suite (ρ : Row) : Fin 256 :=
  (if Form.mode = .flags then 2 else (if ρ.dist = .uniform then 1 else 5) + if Form.mode = .wanted then 64 else 0) +
    (if Form.fewer then 32 else 0) + if Form.bound then 128 else 0
def attempts (ρ : Row) : Option ℕ := if Form.fewer then some ρ.K else none
def pre : String := if Form.mode = .flags then "rime/flags-65/" else "rime/masked-65/"

/-- The value of a program whose calls g answers, and whose draw, if it makes one, gives v. -/
def value {Z α δ : Type} {V : Z → Type} (g : (z : Z) → V z) (v : δ) : Prog Z V α → α
  | .ret a => a
  | .draw (β := β) p k => value g v (k (if h : δ = β then h ▸ v else p.support_nonempty.some))
  | .ask z k => value g v (k (g z))

variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α δ : Type}
abbrev G := Model.setting ρ (φ.world κ)
abbrev T := Model.signer ρ (φ.world κ)
abbrev wire : Wire (G φ κ) := ⟨suite ρ, pre, B.bytes, B.bytes, B.bytes, attempts ρ⟩
abbrev coding : Whole.Coding (T φ κ) := Whole.codeMasked (wire φ κ)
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
abbrev hs (x : Masked.Point ρ (φ.world κ)) : x.Ans := oracle O (.s x)
/-- A step of key generation or recovery on the fresh bytes v. -/
def run (v : δ) (y : Y (T φ κ) α) : Option α := value (oracle O) v y.run
/-- A step of a signer that holds a, on the fresh bytes v. -/
def runAs (a : Held (G φ κ)) (v : δ) (z : Masked.Z ρ (φ.world κ) α) : α := value (oracle O) v (z.via (a.answer (T := T φ κ)))
/-- The checks that the code runs: that on empty deals, and none on zero outputs. -/
def tests : Model.Tests := ⟨false, true⟩
/-- The tests of the game on a description alone: a name of under 256 bytes, and distinct keys. The game accepts only one description, and only with each honest party's key at its place. -/
def Names (p : Description (G φ κ)) : Prop := p.name.length < 256 ∧ Function.Injective p.keys
/-- The seed gives an identity key, which the description lists for party i. -/
def Lists (p : Description (G φ κ)) (i : Party (G φ κ)) (seed : Key) : Prop :=
  φ.made (hk O (.identity seed)) ∧ p.keys i = φ.pub (hk O (.identity seed))
end Rime.Tie
