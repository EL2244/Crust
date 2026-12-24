import Sylvanite.Spec.Tokens.DeskSim
import Sylvanite.Spec.Tokens.DeskSwap
import Sylvanite.Spec.Tokens.Sizes
/-! The claims on the game of Spec/Tokens/Desk.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Λ : Keys.Lists} (F : Feed Λ) (l : Limits) (D P : ℕ) (k : Kind) (ok : accept.Config → Prop)

abbrev Game (M : Model Q R) (Λ : Keys.Lists) := M.Adv (Query Λ) Query.Ans

/-- The calls of engine.rs that an input can cause. -/
def cost : Query Λ → ℕ | .start .. => 1 | .go .. => 18 | _ => 0

noncomputable def deskBy {T K St Sk E α} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8)
    [sylvanite_core.Hasher] (A : Game M Λ α) : PMF α :=
  keying l fun _ => M.run (Prod.fst <$> serve (σ := Unit) nofun (play F l D P k ok I code A) ())

noncomputable def idealized {Leak α} {S : Scheme Q R Leak} (X : S.ClientSim) (code : U8)
    (short : Bytes → Comp Q R (Option Bytes)) (A : Game M Λ α) : PMF α :=
  Sylvanite.Ind.withCore X false (l.stores * l.failures * l.windows : ℕ)
    ((simulation l D P k ok code X.one short M Leak).play F l D P k A)

/-! ### Key consistency -/

inductive Feed.Reached : ℕ × Λ.H → Prop
  | init : Feed.Reached (0, Λ.init)
  | next {p} (x) : Feed.Reached p → Feed.Reached (F.pass x p)

/-- A file that arrives at time `p.1`, for a refill that began at the reading `n` of any clock, holds a list that may be read at
`n` if the file is then at most a window old. -/
def Feed.Sound (w : ℕ) : Prop := ∀ p, F.Reached p → ∀ n, p.1 ≤ n + 3600 → n ≤ p.1 + D + 300 → ∀ d x δ rest, F.file p.2 p.1 x →
  bytes.get64 x.deref = .ok (some (δ, rest)) → json.read_directory rest = .ok (.Ok d) → n ≤ δ.val + w → Λ.Read p.2 d n

/-- **The hypothesis**: common lists, one window, and a period of a day or more (which desk.rs tests). -/
def Consistent (w o : ℕ) : Prop :=
  Λ.Sound w o (typ k) ∧ F.Sound D w ∧ o ≤ P ∧ 86400 ≤ P ∧ ∀ c, ok c → c.window.val = w

/-- Files are short, parse, and keep the rules at the window `w`. -/
def Feed.Lawful (w : ℕ) : Prop := ∀ p, F.Reached p → ∀ x, F.file p.2 p.1 x → x.length ≤ 65536 ∧ ∃ δ rest d c, ∃ v : U64,
  bytes.get64 x.deref = .ok (some (δ, rest)) ∧ json.read_directory rest = .ok (.Ok d) ∧ v.val = w ∧ directory.shipped d v = .ok (.Ok c)

/-! ### How many kinds of clients there are -/

noncomputable def batch (c : accept.Config) : ℕ := k.outputs * (cfgV (completed c)).count

open _root_.Classical in
/-- `A` names clients with the same settings, for `n` cells and `b` tokens a refill, and a number `q` of visits. It wins if they fall
into more than `(min b q + 1) ^ n` classes for the exchange of visits or, away from a `Turn` and without a lease, into more
than `2 * 3 ^ n` classes for the exchange of the rest. -/
noncomputable def spread (A : Game M Λ (List ℕ × ℕ)) : Game M Λ Bool := do
  let (ns, q) ← A
  let p : (ℕ × Λ.H) × Issued ← call (RG := Query.Ans) (.ask (.inl 0))
  let s : List (Option (accept.Config × Mem)) ← ns.mapM fun n => call (RG := Query.Ans) (.look n)
  pure (decide (∃ c, ∃ ms : List Mem, s = ms.map (fun m => some (c, m)) ∧ let n := c.cells.length
    ((min (batch k c) q + 1) ^ n < (ms.map (·.now q)).toFinset.card ∨
      ¬ Turn D P p.1.1 ∧ (∀ m ∈ ms, m.lease = 0) ∧ 2 * 3 ^ n < (ms.map (·.rest)).toFinset.card)))

/-- `fits A x`: the counts `x` bound the adversary `A`. -/
structure Indistinct {ι} (w : ℕ) (real ideal : Game M Λ Bool → ℝ≥0∞) (fits : Game M Λ Bool → ι → Prop) (ε : ι → ℝ≥0∞) : Prop where
  obs : ∀ A x, fits A x → gap (real A) (ideal A) ≤ ε x
  swap : ∀ A x, (∀ b, fits (exchanged Λ D P b A) x) → gap (real (exchanged Λ D P false A)) (real (exchanged Λ D P true A)) ≤ 2 * ε x
  single : ∀ A x, (∀ b, fits (single Λ D P b A) x) → gap (real (single Λ D P false A)) (real (single Λ D P true A)) ≤ 2 * ε x
  /-- The same if the adversary also picks the list file for each world, as when the file goes with the client. -/
  builds : F.Lawful w →
    let two (A B : Game M Λ Bool) := ∀ x, fits A x → fits (carried P F w B) x →
      gap (real A) (real (carried P F w B)) ≤ 2 * ε x
    (∀ A, two (exchanged Λ D P false A) (exchanged Λ D P true A)) ∧ ∀ A, two (Desk.single Λ D P false A) (Desk.single Λ D P true A)
  spread : ∀ A x, fits (spread D P k A) x → real (spread D P k A) ≤ ε x

end Sylvanite.Tok.Desk

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Ind Sylvanite.Tok.Desk Final Final.Model Code sylvanite_core

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8) (k : Kind) (x : Numbers)
  {M : Model Bytes (Bridge.RB Bytes Block)} (X : M.Slices) {Λ : Keys.Lists} (φ : Feed Λ) (l : Gate.Limits) (d per : ℕ)
  (ok : accept.Config → Prop)

noncomputable def deskIn {𝒪} [Hashing 𝒪] {N : Model Bytes (Bridge.RB Bytes Block)} (A : Game N Λ Bool) : PMF Bool :=
  deskBy φ l d per k ok Impl.Scheme.plain id A

noncomputable def deskIdealIn (A : Game M Λ Bool) : PMF Bool :=
  idealized φ l d per k ok (D.sim.mapLeak noAttempt) id D.lazySpec.shorten A

/-- Averaged over the hash function. -/
def DeskShip (ε κ : Count → ℕ → ℝ≥0∞) (δ μ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (h : ∀ O, Hashing O) Λ (φ : Feed Λ) (l : Gate.Limits) d per ok w o, l.skew = 3600 → Consistent φ d per k ok w o →
    Indistinct (M := M) φ d per k w (fun A => mean fun O => letI := h O; deskIn (N := X.slice O) id k φ l d per ok A true)
      (deskIdealIn D id k φ l d per ok · true) (Sized cost l 1 (2 ^ 14)) (loss ε κ δ μ l 1)

def TokensInd : Prop := DeskShip D id k .rom (fun n => x.client n.start) (fun _ => x.client 0)
  (fun r _ => r / 2 ^ x.e) fun h m => h / 2 ^ 256 + m / 2 ^ num(digestBits)

def TokensQInd (Y : Quantum.Reg Bytes) (w : ℕ) : Prop := DeskShip (M := Qrom Y) D id k (Slices.rom.extend ..)
  (fun n => x.qsessions n.start (n.light w)) (fun n => x.qsessions 0 (n.light w)) (fun r _ => x.qtries r)
  fun h m => MacRom.qErr h m + m / 2 ^ num(digestBits)

end Sylvanite.Impl.Tok
