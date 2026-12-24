import MoulinCores.Statement.Engine.Specified

/-! # Serac on the engine as specified: keys for the steps after the message

What both kinds of key share when pads come from keys. A signer derives one *layer key* for each other holder from their pair key, under a label of
another step. Its pads are values of a keyed function under these keys, on the pair, the use and a digest. The digest is a fixed function of the
view, in which each batch is named by the last digest that the signer got at its own pass. A pad also reads the crew, since the specification lays pads
out by the blocks that both signers open and by rank among the signers. The input of `F` in the specification lacks the crew, so two calls that differ in the
crew alone tell its pads from random ones. So the PRF term is not one for KMAC. It is small only if no digest meets two crews and streams do not run
out, and no claim splits these two chances off.

A title holds `w₁` and `ψ'` with their public parts. The specification hashes the replies without them and does not hash `J` again, so its chain is no
instance of `digest`. In one run the two forms are known shifts of each other, and this step is not covered. `digest` and `name` are fixed functions and not
calls of `H'`, so the chance of a collision is a term of its own. No claim bounds it, and no finder is written. The labels hold `kid` as a string that is fixed before the key is
drawn. The specification hashes it from `ρ`, `t`, a salt, the dealer and the name of the set-up. The step between the two forms is not covered.

**Limits.** The limits at the head of `Engine/Specified` stay, but for pads, hand pads, keys and blinds of Release, keys of an answer, blinds, screens and
factors. So the bound is not one for the signer as specified or built. Messages keep the forms of `Wire/Game` and `Wire/First`, and the steps of
`Wire/Built` are not joined. One set-up serves one key, and all labels of releases belong to it. Time shows nothing of these steps. The claims have content only if `cut`, `pieces`, `pad`,
`digest`, `name` and the test that a label lies in the range of `release` are cheap, and if the terms of the solvers and the chance of a collision are small. No claim gives these
terms in numbers. The solvers and the run for this chance draw all pages and hidden streams at their start (`exposed`), as the forger does, and no claim says that they read few
entries. The counts cover the challenge calls of a solver alone. The forger sums over all seeds at each Release and for each named point of a pool. With AES
and an assumed length of streams the bound of the second kind is void inside the caps (`reads` in `Engine/KeyedSecond`). Written runs sign on keys at one point, with
the limits that `Engine/Specified` gives (a constant `H` accepts a guess, and the bound is void on the rows), and in the first kind at zero tag keys, blinds, screens
and factors (`Witness/Engine/Signs`). No rate is shown.

**Against Theorem 3** of proofs/serac-keys.md, the bound now also holds the terms for layer keys and for `F` under own keys. It leaves out the
second hidden seed, own keys from fresh bytes, private seeds of the noise, the hash of a dealer of the signing key, the stored digest of the keys, calls
that hold a later digest and `n_key`. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
namespace Frame.Supply
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}

instance (x : K.streams.Other) : Fintype (K.streams.long.Out x) := K.streams.long.out x
instance (x : K.streams.Other) : Nonempty (K.streams.long.Out x) := K.streams.long.out' x
/-- Layer keys: the label under which a pair key gives one, and the bytes that are kept. -/
structure Layer where
  (Key : Type) [key : Fintype Key] [key' : Nonempty Key]
  label : K.streams.Other
  cut : K.streams.long.Out label → Key
attribute [instance] Layer.key Layer.key'
/-- A party reads a key that it has, under a label of another step. -/
def read (j : p.Party) (a : (F.setting C C').KeyName) (x : K.streams.Other) : Prog (K.Port B) (Port.Ans RB) (Option (K.streams.long.Out x)) :=
  call (R := Port.Ans RB) (.top (.inr (.stream j a x)))
variable {K} in
/-- Party `j` derives its layer keys, if it has admitted its run of the set-up. The entry for `j` itself serves nothing. A lone holder has no pair and derives nothing. So no signer
sends at `N = 1`, which is no row. -/
def Layer.derive (L : K.Layer) (j : p.Party) : Prog (K.Port B) (Port.Ans RB) (Option (p.Party → L.Key)) := do
  let k ← each p.N fun i => K.read j (.inr (.inl s(j, i))) L.label
  pure (if 1 < p.N ∧ ∀ i, i ≠ j → (k i).isSome then some fun i => (k i).elim (Classical.arbitrary _) L.cut else none)
variable (B RB) in
/-- The ports of `Engine/Specified`, where the adversary's reads under the labels in `own` are refused under all keys. A key that a corrupt holder has is known
to the adversary from the set-up, so it computes these streams itself. -/
def barring (own : Set K.streams.Other) : Ports F C C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB :=
  { K.ports B RB with pass := fun
      | .stream j a x => if x ∈ own then pure none else K.read j a x
      | z => call z.port }
/-- The pairs of two honest holders. -/
def quiet (C : Finset p.Party) : Finset (Sym2 p.Party) := {a | (∀ j ∈ a, j ∉ C) ∧ ¬ a.IsDiag}

/-! ## Beside the functionality -/
variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
/-- The stream under a named key, as the memory of `stack` gives it. -/
def known (w : K.Lots Z) (s : K.Memory Z) (a : (F.setting C C').KeyName) (x : K.streams.Other) : K.streams.long.Out x :=
  Specified.given (F.hidden C C') (Classical.arbitrary _) w.2.1 w.2.2 (s.1.2.2.getD (Classical.arbitrary _)) (.inr (a, x))
/-- A game in the ideal world, with a further family of calls that stays open. -/
def exposed {L : Type} {Y : L → Type} (G : Prog (K.Port B ⊕ L) (Two (Port.Ans RB) Y) α) :
    Prog ((F.setting C C').Both ⊕ L) (Two (Both.Ans _) Y) α := do
  let w ← sample (K.lots Z)
  Prod.fst <$> G.serve (σ := K.Memory Z) (fun
    | .inl c, s => (K.stack X opens Z w c s).via fun c => call (R := Two (Both.Ans _) Y) (.inl c)
    | .inr l, s => (·, s) <$> call (R := Two (Both.Ans _) Y) (.inr l)) (K.first Z w)
end Frame.Supply

namespace Frame
variable {p : Profile} (F : Frame p) {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (C C') in
/-- What an adversary of the functionality notes of batches. Requests, salts, runs and the batch of a digest follow the memory of the signers. `name` holds
the name of a batch, `judged` the digest of the first verdict on a run that is `open`, `digest` the last digest of a batch at a party that has taken its
pass, and `known` the streams that were named. -/
structure Track extends F.Front where
  «open» : Set (p.Party × ℕ) := ∅
  name : ℕ → Option F.Dg := fun _ => none
  (judged digest : p.Party → ℕ → Option F.Dg := fun _ _ => none)
  known : Option ((F.setting C C').Program → F.Dg → F.Streams) := none
namespace Track
variable {F} (t : F.Track C C')
/-- A call of the functionality with its answer. -/
def see : (c : (F.setting C C').Both) → Both.Ans _ c → F.Track C C'
  | .inl (.draw j), some _ => { t with salts := update t.salts j (t.salts j + 1) }
  | .inl (.start j x _), some y =>
    let t := { t with «open» := insert (j, y.2) t.open }
    match x with
    | .inl o => if j ∈ p.signers o.crew then { t with
        toFront := { t.list o with runs := update t.runs j (update (t.runs j) (t.salts j) (some (t.number o))) }
        name := update t.name (t.number o) (some y.1) } else t
    | .inr _ => t
  | .inr (.judge j m o), _ => if (j, m) ∈ t.open then
      { t with «open» := t.open \ {(j, m)}, judged := update t.judged j (update (t.judged j) m (o.map (·.1))) } else t
  | .inr (.fix k), _ => { t with known := some (t.known.getD k) }
  | _, _ => t
/-- Party `j` has taken the pass of its run `m`, for batch `n`. -/
def take (j : p.Party) (m n : ℕ) : F.Track C C' := { t with digest := update t.digest j (update (t.digest j) n (t.judged j m)) }
/-- The same for a signer, whose pass also names the batch of the digest. -/
def pass (j : p.Party) (m : ℕ) : F.Track C C' := match t.runs j m, t.judged j m with
  | some n, some g => { t.take j m n with batch := update t.batch g (some ((t.batch g).getD n)) }
  | _, _ => t
end Track
end Frame

end MoulinCores.Run
