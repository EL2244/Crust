import Nunatak.Engine.Statement.Sim
/-! # The simulator's hops: statements

The simulator of the engine answers each step of signing from the game with ideal preprocessing. In that game, nonces and
attempts are numbered in the order in which the simulator asked for them, and a batch that never joins signing still has
numbers there. The forger of the real game numbers attempts in the order in which their batches joined signing. The proof
that the simulator shows the forger what the real game shows passes through a host that keeps a compact state of signing:
only the nonces and attempts that joined, numbered in the order in which they joined.

This file states the parts of that proof that concern the simulator alone.

* **Renaming.** A renaming lists, in order, the numbers in the full state of the nonces and of the attempts that the compact
  state keeps (`rename`). If it fits the full state (`Fits`), each step of signing on the full state, under the full number of
  its attempt, gives the answer that the same step gives on the compact state under the compact number, and the renamed
  results agree (`Rename`).
* **Swaps.** When the simulator plants a hidden seed, the ideal preprocessing's hidden values come first and the seed is
  fitted to them; in the host that the proof compares with, the seed comes first. A draw and a redraw given its image may
  change places (`SwapGiven`), and the keys and tags of the seed and of the ideal preprocessing fit each other
  (`BatchTagsUniform`, `FitBatchKey`, `AttemptTagsUniform`, `FitAttemptKey`).
-/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol

variable {M : EtaMac}

/-! ## Renaming a state of signing -/

/-- A nonce record with the attempt that each signer serves renumbered by its place in the list `na` of attempts. -/
def renameNonce (na : List ℕ) (n : Protocol.NonceRec) : Protocol.NonceRec := { n with live := fun i => (n.live i).bind fun j => na.idxOf? j }
/-- An attempt record with its nonce renumbered by its place in the list `nn` of nonces. -/
def renameAttempt (nn : List ℕ) (t : Protocol.AttemptRec M) : Protocol.AttemptRec M := { t with nonce := nn.idxOf t.nonce }
/-- The compact state of signing that a renaming gives: the nonces listed by `nn` and the attempts listed by `na`, in
these orders and renumbered, and the same log. It keeps no batches, since no step of signing reads them. -/
def rename (nn na : List ℕ) (st : Protocol.State M) : Protocol.State M :=
  ⟨[], nn.filterMap fun k => st.nonces[k]?.map (renameNonce na), na.filterMap fun j => st.attempts[j]?.map (renameAttempt nn),
    st.log⟩
/-- The renaming fits the state: the two lists name distinct nonces and attempts of the state, each attempt listed is on a
nonce listed, and each nonce listed is served, by either signer, only by attempts listed. -/
structure Fits (nn na : List ℕ) (st : Protocol.State M) : Prop where
  nonces_nodup : nn.Nodup
  attempts_nodup : na.Nodup
  attempt : ∀ j ∈ na, ∃ t ∈ st.attempts[j]?, t.nonce ∈ nn
  nonce : ∀ k ∈ nn, ∃ n ∈ st.nonces[k]?, ∀ i j, n.live i = some j → j ∈ na
/-- The asks of signing that the engine passes on: the five steps, a close, a skip and the end of a session. -/
def IsStep : Protocol.Ask M → Prop
  | .batch .. | .nonce .. | .prepare .. => False
  | _ => True

/-- **Renaming commutes with signing.** Let a renaming fit a state of signing. A step whose compact number names an attempt
(`toIdeal` turns it into the step under the full number) gives, on the full state, the answer that it gives on the compact
state, and the renamed result is the result on the compact state; the renaming still fits the result. A step whose compact
number names no attempt is refused on the compact state and changes nothing, as the simulator refuses it. The claim is
exact, for every host of the calls of signing. It says nothing of the asks `batch`, `nonce` and `prepare`, which create
records, nor of the nonces and attempts that the renaming leaves out. -/
def Rename : Prop := ∀ [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (nn na : List ℕ) (st : Protocol.State M), Fits nn na st →
  (∀ x y, toIdeal (fun j => na[j]?) x = some y →
    (fun r => ((fromIdeal x y r.1).getD (refuse x), rename nn na r.2)) <$> Protocol.parties W c a s piece (.inr y) st =
      Protocol.parties W c a s piece (.inr x) (rename nn na st) ∧
    Leaves (fun r => Fits nn na r.2) (Protocol.parties W c a s piece (.inr y) st)) ∧
  (∀ x, IsStep x → toIdeal (fun j => na[j]?) x = none →
    Protocol.parties W c a s piece (.inr x) (rename nn na st) = pure (refuse x, rename nn na st))

/-! ## Swapping a draw and its redraw

When the simulator plants the hidden seed of a batch, the ideal preprocessing draws the hidden values of the batch and the
simulator fits the seed to what the corrupt signer sees of them. The host that the proof compares with draws the seed first
and the hidden values of the batch later, fitted to what the seed shows. These claims say that the two orders give one law. -/

/-- **A draw and its redraw may change places.** Let two draws `p` and `q` have images under `f` and `g` with one law.
Drawing `x` from `p`, and then `y` from `q` given that its image is that of `x`, gives the pair `(x, y)` the law that
drawing `y` from `q`, and then `x` from `p` given that its image is that of `y`, gives it. The swaps of the simulator's
planting are instances: a nonce piece and its redraw among the pieces with its rounding, a key and the key fitted to its
tags, and a value `η` and the value fitted to the masked high bits. -/
def SwapGiven : Prop := ∀ {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ), p.map f = q.map g →
  p.bind (fun x => (given q fun y => g y = f x).map fun y => (x, y)) =
    q.bind (fun y => (given p fun x => f x = g y).map fun x => (x, y))

/-- **The key tags of a uniform key of a batch are uniform**, on any piece of the key. -/
def BatchTagsUniform : Prop := ∀ s : ModPair, (unif BatchKey).map (fun κ => keyTags κ s) = unif (Fin 256 → Tag)

/-- **The keys of a batch that give key tags.** A uniform key of a batch, given its key tags `U` on a piece `s` of the key,
is a uniform matrix `χ` with the masks that `keyMasks` fits to `U`. This is how the simulator sets the key of the
hidden seed. -/
def FitBatchKey : Prop := ∀ (s : ModPair) (U : Fin 256 → Tag),
  given (unif BatchKey) (fun κ => keyTags κ s = U) = (unif Chi).map fun χ => ((χ, keyMasks χ s U) : BatchKey)

/-- **The tags of an attempt under a uniform one-time key are uniform**, under any matrix `χ`, on any values. -/
def AttemptTagsUniform : Prop := ∀ (M : EtaMac) (χ : Chi) (v : ModPair) (η : Eta),
  (unif (AttemptKey M)).map (fun κ => attemptTags χ κ v η) = unif (AttemptTags M)

/-- **The one-time keys of an attempt that give its tags.** A uniform one-time key of an attempt, given its tags `T` under a
matrix `χ` on the values `v` and `η`, is the key that `keyFor` fits to `T` with a uniform `Δ`. This is how the
simulator sets the keys of the hidden seed. -/
def FitAttemptKey : Prop := ∀ (M : EtaMac) (χ : Chi) (v : ModPair) (η : Eta) (T : AttemptTags M),
  given (unif (AttemptKey M)) (fun κ => attemptTags χ κ v η = T) = (unif M.F).map (keyFor χ v η T)
end Nunatak.Engine.SimHop
