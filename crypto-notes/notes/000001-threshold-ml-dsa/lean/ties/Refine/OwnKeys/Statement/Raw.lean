import Refine.OwnKeys.Game
import Refine.OwnKeysHash.Statement
/-! # The secrecy game on the bytes of cSHAKE256

Refine.OwnKeys.Game draws one random function for each of seven hashes, three of which give values of the field. Here
the oracle is one random function on a customization string and an input, and it gives bytes. The parties read it under
the strings of hash.rs and through its sampler, and the adversary reads the bytes under any string. This game is the
game on seven functions (Reads), so the bound on secrecy holds for it (Hidden), and at the bytes of cSHAKE256 the seven
functions are those of hash.rs (Real).

A value of the oracle has 2^16 bytes. At an input of one of the seven hashes it is uniform among those on which the
reading ends within these bytes. All do but a share under 2^-65000, since a step of three bytes keeps no candidate with
chance under 0.036, so a run with n calls meets another value with chance under n 2^-65000 (arithmetic outside Lean).
That each reading of cSHAKE256 ends so is the premise of Real. It is a heuristic on at most 2^1600 streams, one for each
state of the sponge. Labels of 2^61 bytes or more, which no call of the crate takes, read a table apart. Calls are
classical. As written, plain draws its private blocks whole, and reads one for each call. -/
noncomputable section
namespace Refine.OwnKeys.Raw
open Aeneas Aeneas.Std Rust Classical own_key_timelock
open Common (Bytes Prog Two call sample unif)
open OnBytes (Call Secrets State Computes answer reduction)
open OwnKeysHash (Input strings crate Kems)
variable {N : ℕ}

/-! ## Reading a stream -/
abbrev Stream := ℕ → Fin 256
/-- Candidate k of 12 bits, two in each step of three bytes from place a on. -/
def cand (f : Stream) (a k : ℕ) : ℕ := let j := a + 3 * (k / 2)
  if k % 2 = 0 then (f j).val + 256 * ((f (j + 1)).val % 16) else (f (j + 1)).val / 16 + 16 * (f (j + 2)).val
def keeps (f : Stream) (a k : ℕ) : Prop := cand f a k < 3329
/-- The step at which value t starts, where p marks the candidates that are kept. A value ends with the step of its 21st
kept candidate. -/
def start (p : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | t + 1 => start p t + Nat.nth (fun k => p (2 * start p t + k)) 20 / 2 + 1
/-- The candidate that gives entry e of value t. -/
def place (p : ℕ → Prop) (t e : ℕ) : ℕ := 2 * start p t + Nat.nth (fun k => p (2 * start p t + k)) e
/-- A hash reads a bytes, then n values, then b bytes. -/
structure Shape where (a n b : ℕ)
/-- The place after the values. -/
def Shape.mid (h : Shape) (f : Stream) : ℕ := h.a + 3 * start (keeps f h.a) h.n
/-- The first bytes, the values and the bytes after them. -/
abbrev Parts := Stream × (ℕ → Value) × Stream
def Shape.out (h : Shape) (f : Stream) : Parts :=
  (f, fun t e => cand f h.a (place (keeps f h.a) t e), fun j => f (h.mid f + j))
/-- The parts o in their places. Skipped and left-over candidates and all later bytes stay. -/
def Shape.mend (h : Shape) (o : Parts) (f : Stream) : Stream := fun j =>
  let c k := if e : ∃ x : Fin h.n × Fin 21, place (keeps f h.a) x.1 x.2 = k then (o.2.1 e.choose.1 e.choose.2).val
    else cand f h.a k
  let s := (j - h.a) / 3
  if j < h.a then o.1 j else if j < h.mid f then .ofNat 256 (if (j - h.a) % 3 = 0 then c (2 * s)
    else if (j - h.a) % 3 = 1 then c (2 * s) / 256 + 16 * (c (2 * s + 1) % 16) else c (2 * s + 1) / 16)
  else if j < h.mid f + h.b then o.2.2 (j - h.mid f) else f j

/-! ## The seven hashes -/
inductive Ask (N : ℕ)
  | announce (y : Fin N × Word) | seed (y : Word × Fin N × Word) | expand (y : Value) | mask (y : Place × Value)
  | wrap (y : (Place × Word × Long) × Fin N × Key × Word)
  | secret (y : Place × Word × Long) | release (y : Word × Long × Fin N)
abbrev Ask.call : Ask N → Call N
  | .announce y => .announce y | .seed y => .seed y | .expand y => .expand y | .mask y => .mask y | .wrap y => .wrap y
  | .secret y => .secret y | .release y => .release y
def number (j : Fin N) : U64 := ⟨BitVec.ofNat _ j.val⟩
/-- The input of hash.rs, in the view's context cx. -/
def Ask.input (cx : Long) : Ask N → Input
  | .announce (j, r) => .announce cx (number j) r
  | .seed (salt, j, r) => .seed cx salt (number j) r
  | .expand σ => .expand cx σ
  | .mask ((d, l), σ) => .mask d l σ
  | .wrap (((d, l), w, v), j, c, κ) => .wrap d l w v (number j) c κ
  | .secret ((d, l), M, fresh) => .secret d l M fresh
  | .release (root, c, j) => .release root c (number j)
def Ask.shape : Ask N → Shape
  | .announce _ | .release _ => ⟨32, 0, 0⟩ | .seed _ => ⟨64, 0, 0⟩ | .mask _ => ⟨96, 0, 0⟩
  | .secret _ => ⟨0, 1, 0⟩ | .wrap _ => ⟨32, 1, 0⟩ | .expand _ => ⟨0, N, 32 * N⟩
/-- The value of a hash from the parts of its stream. -/
def Ask.reply : (y : Ask N) → Parts → y.call.Reply
  | .announce _, o | .release _, o => arr 32#usize fun j => o.1 j
  | .seed _, o => arr 64#usize fun j => o.1 j
  | .mask _, o => (arr 32#usize fun j => o.1 j, arr 64#usize fun j => o.1 (32 + j))
  | .secret _, o => o.2.1 0
  | .wrap _, o => (o.2.1 0, arr 32#usize fun j => o.1 j)
  | .expand _, o => (fun t => o.2.1 t, fun t => arr 32#usize fun j => o.2.2 (32 * t + j))
def spelt {n : Usize} (w : Array U8 n) : Stream := fun j => (bytes w.val).getD j 0
/-- The parts that give a value. -/
def Ask.parts : (y : Ask N) → y.call.Reply → Parts
  | .announce _, w | .release _, w | .seed _, w => (spelt w, 0, 0)
  | .mask _, w => (fun j => if j < 32 then spelt w.1 j else spelt w.2 (j - 32), 0, 0)
  | .secret _, v => (0, fun _ => v, 0)
  | .wrap _, v => (spelt v.2, fun _ => v.1, 0)
  | .expand _, v => (0, fun t => if h : t < N then v.1 ⟨t, h⟩ else 0,
      fun j => if h : j / 32 < N then spelt (v.2 ⟨j / 32, h⟩) (j % 32) else 0)
/-- The draws of the game on seven functions. -/
abbrev Draws (N : ℕ) := Oracles N × Secrets N
def look (g : Draws N) : (y : Ask N) → y.call.Reply
  | .announce y => g.1.announce y | .seed y => g.1.seed y | .expand y => g.1.expand y | .mask y => g.1.mask y
  | .wrap y => g.1.wrap y | .secret y => g.2.secret y | .release y => g.2.release y

/-! ## The oracle on bytes -/
/-- A customization string and an input. -/
abbrev Point := {x : Bytes × Bytes // x.1.length ≤ 2 ^ 65 ∧ x.2.length ≤ 2 ^ 65}
instance : Finite Point :=
  ((List.finite_length_le (Fin 256) (2 ^ 65)).prod (List.finite_length_le (Fin 256) (2 ^ 65))).to_subtype
abbrev Block := Fin (2 ^ 16) → Fin 256
def stream (f : Block) : Stream := fun j => if h : j < 2 ^ 16 then f ⟨j, h⟩ else 0
section
variable (cx : Long)
/-- The hash y calls cSHAKE256 on the strings x. -/
def At (y : Ask N) (x : Point) : Prop := (y.input cx).Short ∧ strings (y.input cx).parts.1 (y.input cx).parts.2 = x.1
def Ends (h : Shape) (f : Block) : Prop := h.mid (stream f) + h.b ≤ 2 ^ 16
abbrev Cell (N : ℕ) (x : Point) := {f : Block // N ≤ 128 → ∀ y : Ask N, At cx y x → Ends y.shape f}
instance (x : Point) : Nonempty (Cell cx N x) := ⟨⟨0, fun hN y _ => by
  have z : stream 0 = 0 := funext fun j => by simp [stream]
  have p a : keeps 0 a = fun _ => True := funext fun j => by simp [keeps, cand]
  have s t : start (fun _ => True) t = 11 * t := by induction t <;> simp [start, *]; omega
  cases y <;> simp only [Ends, Shape.mid, Ask.shape, z, p, s] <;> omega⟩⟩
abbrev Oracle (N : ℕ) := (x : Point) → Cell cx N x
instance : Fintype (Oracle cx N) := .ofFinite _
end
variable (hN : N ≤ 128) (k : MlKem) (cx : Long)
/-- The seven functions that the parties read from the oracle r. Roots, fresh bytes and long labels are those of g. -/
def read (g : Draws N) (r : Oracle cx N) : Draws N :=
  let F (y : Ask N) : y.call.Reply :=
    if h : ∃ x, At cx y x then y.reply (y.shape.out (stream (r h.choose).1)) else look g y
  (⟨fun y => F (.announce y), fun y => F (.seed y), fun y => F (.expand y), fun y => F (.mask y), fun y => F (.wrap y)⟩,
    ⟨g.2.root, g.2.fresh, fun y => F (.secret y), fun y => F (.release y)⟩)

abbrev Reply (N : ℕ) := Two (Call.Reply (N := N)) (Cell cx N)
abbrev Adversary (N : ℕ) := Prog (Call N ⊕ Point) (Reply cx N) Bool
/-- The host of OnBytes.guess on the draws d, which also gives the bytes of r. -/
def host (X : Draws N → Ext) (β : Bool) (d : Draws N) (r : Oracle cx N) :
    (u : Call N ⊕ Point) → State N → Reply cx N u × State N
  | .inl u, s => (@answer N hN cx (X d) β d.1 d.2 (u.step s) u, u.step s)
  | .inr x, s => (r x, s)
/-- OnBytes.guess, with the seven functions read from the oracle. -/
def guess (X : Oracles N → Secrets N → Ext) (𝒜 : Adversary cx N) (β : Bool) : ℝ :=
  Seed.chance (fun d : Draws N × Oracle cx N => host hN cx (fun g => X g.1 g.2) β (read cx d.1 d.2) d.2) {} 𝒜
    fun b _ _ => b

/-! ## The adversary on seven functions -/
/-- The value v of the hash y inside the block t. -/
def inside {x : Point} (y : Ask N) (v : y.call.Reply) (t : Cell cx N x) : Cell cx N x :=
  let f : Block := fun j => y.shape.mend (y.parts v) (stream t.1) j
  if h : N ≤ 128 → ∀ y : Ask N, At cx y x → Ends y.shape f then ⟨f, h⟩ else t
/-- A call for bytes reads a private block, and at the input of a hash one value of this hash. The strings of an input
are parsed by their lengths. -/
def relay (t : Oracle cx N) : (u : Call N ⊕ Point) → Prog (Call N) Call.Reply (Reply cx N u)
  | .inl u => call u
  | .inr x => if h : ∃ y, At cx y x then (fun v => inside cx h.choose v (t x)) <$> call h.choose.call else pure (t x)
def plain (𝒜 : Adversary cx N) : OnBytes.Adversary N := do
  let t ← sample (unif (Oracle cx N))
  𝒜.via (relay cx t)

/-! ## The claims -/
/-- The game on the bytes of the hash is the game on seven functions. -/
def Reads : Prop := ∀ X 𝒜 β, guess hN cx X 𝒜 β = OnBytes.guess hN cx X (plain cx 𝒜) β
/-- At the first bytes of cSHAKE256, the crate's hash functions are the seven that the parties read. -/
def Real : Prop := ∀ K valid (g : Draws N) (r : Oracle cx N), Kems K k valid →
  (∀ x j, (r x).1 j = Fips204.Keccak.cshake256 x.1.1 x.1.2 j) → Computes k cx (crate K) (read cx g r).1 (read cx g r).2
/-- The bound of OnBytes.Hidden, where q also counts the calls for bytes. -/
def Hidden : Prop := ∀ X, (∀ H z, Computes k cx (X H z) H z) → ∀ (𝒜 : Adversary cx N) (q : ℕ),
  𝒜.Calls (Sum.elim (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .secret _ | .release _ | .verdict ..)
    fun _ => true) q →
    |guess hN cx X 𝒜 true - guess hN cx X 𝒜 false| ≤
      ∑ j, (k.cca (Seed.OwnKeys.toCca point k (reduction cx (plain cx 𝒜)) j) true -
        k.cca (Seed.OwnKeys.toCca point k (reduction cx (plain cx 𝒜)) j) false) + N * k.fails +
        (3 * N + 2) * q / 2 ^ 256 + q / 3329 ^ 21 + (q + 3329 ^ 21) / 2 ^ 512
end Refine.OwnKeys.Raw
