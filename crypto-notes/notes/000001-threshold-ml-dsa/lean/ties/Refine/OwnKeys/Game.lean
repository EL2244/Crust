import Rust.Std.Spec
import Refine.OwnKeys.Finite
import Seed.OwnKeys.Statement.Game
/-! # The secrecy game on bytes, played by the translated code

This is the game of Seed.OwnKeys.Statement.Game for one view, with the code in place of the scheme. Each party has a
root of 32 uniform bytes, and the translated release, digest_of and key_of give its release, digest and key. The
challenge is what the translated seal returns on 64 uniform fresh bytes. A verdict is what the translated open returns
on bytes that the adversary picks, with the true releases of the parties that it names and any releases that it
supplies. The code runs over any outside calls that compute the KEM k and seven hash functions, which the game draws
as random oracles with classical calls: the five of the scheme, and those of the secret and of the release.

The adversary has the moves of the model's game, so it picks one salt and one table, once. To open a party shows its
root. The adversary also sees the release that each root gives at its own index in every other context, and it names
the table's digest in each call, where the protocol hashes the table. A threshold is at most the number of slots, as
in each table of for_rule, a reader's list of releases has N places, and a label is shorter than 2^61 bytes: a longer
one gets no answer.

Left outside: several views and messages under attack, a second salt or table for the view, collisions of contexts and
of table digests, signed batches, the source of the salt, and quantum calls. -/
noncomputable section
namespace Refine.OwnKeys.OnBytes
open Aeneas Aeneas.Std Result Rust Classical Finset own_key_timelock
open Common (Bytes Prog call sample unif)
variable {N : ℕ}

abbrev ModelCall (N : ℕ) := Seed.OwnKeys.Call N Value Word Long Place Key Key
abbrev State (N : ℕ) := Seed.OwnKeys.State N Word Place Key
/-- A program that plays the model's game. -/
abbrev Model (N : ℕ) := Prog (ModelCall N) (Seed.OwnKeys.Call.Reply Long)

/-- The roots, the sender's fresh bytes, and the hash functions of the secret and of the release. -/
structure Secrets (N : ℕ) where
  (root : Fin N → Word) (fresh : Long) (secret : Place × Word × Long → Value) (release : Word × Long × Fin N → Word)
instance : Finite (Secrets N) := .of_injective (fun z => (z.root, z.fresh, z.secret, z.release))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h
instance : Fintype (Secrets N) := .ofFinite _
instance : Nonempty (Secrets N) := ⟨0, default, 0, 0⟩

inductive Call (N : ℕ)
  | digests | keys (salt : Word) | corrupt (j : Fin N) | fix (tb : Fin N → Seed.OwnKeys.Entry Word Key) (t : ℕ)
  | challenge (l : Place) (M₀ M₁ : Word)
  | verdict (l : Place) (x : Slice U8) (S : Finset (Fin N)) (g : Fin N → Option Word) (reading : Reading)
  | other (j : Fin N) (c : Long)
  | announce (y : Fin N × Word) | seed (y : Word × Fin N × Word) | expand (y : Value) | mask (y : Place × Value)
  | wrap (y : (Place × Word × Long) × Fin N × Key × Word)
  | secret (y : Place × Word × Long) | release (y : Word × Long × Fin N)
abbrev Call.Reply : Call N → Type
  | .digests => Fin N → Word | .keys _ => Fin N → Option Key | .corrupt _ => Option Word | .fix .. => Unit
  | .challenge .. => Option Bytes | .verdict .. => Option Verdict | .other .. => Option Word
  | .announce _ => Word | .seed _ => Long | .expand _ => (Fin N → Value) × (Fin N → Word) | .mask _ => Word × Long
  | .wrap _ => Value × Word | .secret _ => Value | .release _ => Word
abbrev Adversary (N : ℕ) := Prog (Call N) Call.Reply Bool

/-- The rules of the model's game, with the limits on thresholds and labels. A call that breaks them changes nothing. -/
def Call.step : Call N → State N → State N
  | .keys a, s => (Seed.OwnKeys.Call.keys a : ModelCall N).step s
  | .corrupt j, s => (Seed.OwnKeys.Call.corrupt j : ModelCall N).step s
  | .fix tb t, s => if t ≤ #{j | tb j ≠ .none} then (Seed.OwnKeys.Call.fix tb t : ModelCall N).step s else s
  | .challenge l M₀ M₁, s => if Short l.2 then (Seed.OwnKeys.Call.challenge l M₀ M₁ : ModelCall N).step s else s
  | _, s => s

/-- What a call of the code returns, or none if it panics or runs for ever. -/
def returned {α : Type} (c : Result α) : Option α := if h : ∃ a, c = ok a then some (choose h) else none
def index (j : Fin N) : Usize := ⟨BitVec.ofNat _ j.val⟩

variable (hN : N ≤ 128) (k : MlKem) (cx : Long)
/-- The outside calls compute k, the five hash functions H in the view's context cx, and the two hash functions of z.
Nothing is asked of them elsewhere. -/
structure Computes (X : Ext) (H : Oracles N) (z : Secrets N) : Prop extends Runs X cx k H where
  secret : ∀ d l M fresh, Short l → ∃ a, X.hash_secret d l M fresh = ok a ∧ Holds a (z.secret ((d, l), M, fresh))
  release : ∀ root c (i : U64) (j : Fin N), i.val = j → X.hash_release root c i = ok (z.release (root, c, j))
/-- The crate's table with the model's table tb, the context cx and the digest d. -/
def codeTable (tb : Seed.OwnKeys.Table N Word Key) (d : Long) : table.Table where
  cx := cx
  salt := tb.salt
  entry := .from (List.ofFn fun j => (tb.entry j).map fun e => ⟨e.1, e.2⟩) (by have := usize_big; simp; omega)
  slots := ⟨BitVec.ofNat _ #{j | (tb.entry j).isSome}⟩
  t := ⟨BitVec.ofNat _ tb.t⟩
  d := d
def given (g : Fin N → Option Word) : Slice (Option Word) := .from (List.ofFn g) (by have := usize_big; simp; omega)

/-- The answer to a call in the state s that it leaves. The challenge seals M₁ if β holds and else M₀. -/
def answer [Ext] (β : Bool) (H : Oracles N) (z : Secrets N) (s : State N) : (u : Call N) → u.Reply :=
  let release j c := (returned (table.release (z.root j) c (index j))).getD 0
  let digest j := (returned (table.digest_of cx (index j) (release j cx))).getD 0
  let key j := (returned (table.key_of cx ((s.salt.map (·.1)).getD 0) (index j) (release j cx))).getD default
  let view := s.view fun j => (key j, digest j)
  let sealed := view.bind fun tb => s.held.bind fun h =>
    (returned («seal» (codeTable hN cx tb h.1.1) h.1.2 (if β then h.2.2 else h.2.1) z.fresh)).map fun out =>
      (h.1, bytes out.val)
  fun
  | .digests => digest
  | .keys _ => fun j => if ∀ a ∈ s.salt, j ∉ a.2 then some (key j) else none
  | .corrupt j => if j ∈ s.opened then some (z.root j) else none
  | .fix .. => ()
  | .challenge .. => sealed.map (·.2)
  | .verdict l x S g rd => if ¬ Short l.2 ∨ sealed = some (l, bytes x.val) then none else view.bind fun tb =>
      returned («open» (codeTable hN cx tb l.1) l.2
        (given hN fun j => if j ∈ S ∧ s.Owns j then some (release j cx) else g j) x rd)
  | .other j c => if c = cx then none else some (release j c)
  | .announce y => H.announce y | .seed y => H.seed y | .expand y => H.expand y | .mask y => H.mask y
  | .wrap y => H.wrap y | .secret y => z.secret y | .release y => z.release y
/-- The chance that 𝒜 returns true when the challenge follows the bit β, over the outside calls X. -/
def guess (X : Oracles N → Secrets N → Ext) (𝒜 : Adversary N) (β : Bool) : ℝ :=
  Seed.chance (fun (d : Oracles N × Secrets N) u s => (@answer N hN cx (X d.1 d.2) β d.1 d.2 (u.step s) u, u.step s)) {}
    𝒜 fun b _ _ => b

/-! ## The reduction to the model's game -/
/-- The bytes x encode the message b, which has the slots of the state's table. -/
def Fits (s : State N) (x : Slice U8) (b : Message N) : Prop :=
  bytes x.val = encode b ∧ ∃ y ∈ s.table, ∀ j, (b.1 j).isSome = decide (y.1 j ≠ .none)
def unverdict : Seed.OwnKeys.Verdict Word → Verdict | .accept M => .Accept M | .refuse => .Refuse | .wait => .Wait
/-- Makes the call v in the model's game, passes its answer on through f, and follows the game's state. -/
def forward {α : Type} (v : ModelCall N) (f : v.Reply Long → α) (s : State N) : Model N (α × State N) :=
  (fun o => (f o, v.step s)) <$> call v
/-- What the reduction draws: roots and two hash functions of its own, and the releases of other contexts. -/
abbrev Own (N : ℕ) := Secrets N × (Fin N × Long → Word)
/-- The reduction's answer to one call. It makes at most one call in the model's game, of the same kind, but for a hash
at the root of an opened party, where it asks again for that party's release. -/
def host (y : Own N) : (u : Call N) → State N → Model N (u.Reply × State N)
  | .digests, s => forward .digests id s
  | .keys a, s => forward (.keys a) id s
  | .corrupt j, s => forward (.corrupt j) (Option.map fun _ => y.1.root j) s
  | .fix tb t, s => if t ≤ #{j | tb j ≠ .none} then forward (.fix tb t) id s else pure ((), s)
  | .challenge l M₀ M₁, s => if Short l.2 ∨ s.held.isSome then forward (.challenge l M₀ M₁) (Option.map encode) s
      else pure (none, s)
  | .verdict l x S g rd, s => if h : Short l.2 ∧ ∃ b, Fits s x b then
      forward (.verdict l (choose h.2) S g (rd = .Deciding)) (Option.map unverdict) s
      else pure (if Short l.2 ∧ s.salt.isSome ∧ s.table.isSome then some .Refuse else none, s)
  | .other j c, s => pure (if c = cx then none else some (y.2 (j, c)), s)
  | .announce p, s => forward (.announce p) id s | .seed p, s => forward (.seed p) id s
  | .expand p, s => forward (.expand p) id s | .mask p, s => forward (.mask p) id s
  | .wrap p, s => forward (.wrap p) id s
  | .secret p, s => pure (y.1.secret p, s)
  | .release (root, c, j), s => if j ∈ s.opened ∧ root = y.1.root j then
      if c = cx then forward (.corrupt j) (Option.getD · 0) s else pure (y.2 (j, c), s)
      else pure (y.1.release (root, c, j), s)
/-- The adversary of the model's game that runs 𝒜 once. It reads its tables at one point for each call, so it can draw
them as it goes. -/
def reduction (𝒜 : Adversary N) : Model N Bool := do
  let y ← sample (unif (Own N))
  Prod.fst <$> 𝒜.serve (host cx y) {}

/-- Secrecy of the code. q bounds the calls of the seven oracles together with the verdicts. The bound is the model's
for the reduction, and 2 q / 2^256 more for a call of a hash at a root or at the fresh bytes, in either world. -/
def Hidden : Prop := ∀ X, (∀ H z, Computes k cx (X H z) H z) → ∀ (𝒜 : Adversary N) (q : ℕ),
  𝒜.Calls (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .secret _ | .release _ | .verdict ..) q →
    |guess hN cx X 𝒜 true - guess hN cx X 𝒜 false| ≤
      ∑ j, (k.cca (Seed.OwnKeys.toCca point k (reduction cx 𝒜) j) true -
        k.cca (Seed.OwnKeys.toCca point k (reduction cx 𝒜) j) false) + N * k.fails +
        (3 * N + 2) * q / 2 ^ 256 + q / 3329 ^ 21 + (q + 3329 ^ 21) / 2 ^ 512
/-- A good table can be fixed in the game if its unopened slots hold the parties' own keys and digests and fewer than t
of its slots are opened, and the code then runs on that very table. -/
def Covers : Prop := ∀ tb, Good N tb → codeTable hN tb.cx (model N tb) tb.d = tb ∧
  ∀ (s : State N) own early, s.salt = some (tb.salt, early) → early ⊆ s.opened → s.table = none →
    (∀ j ∉ s.opened, ∀ e ∈ (model N tb).entry j, e = own j) → #{j ∈ s.opened | ((model N tb).entry j).isSome} < tb.t.val →
    ∃ E, ((Call.fix E tb.t.val).step s).view own = some (model N tb)
end Refine.OwnKeys.OnBytes
