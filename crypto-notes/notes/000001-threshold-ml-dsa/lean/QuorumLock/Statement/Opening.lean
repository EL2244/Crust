import Common.Oracle
/-! # The quorum lock: opening beside wrong rows

Any `T = N - f` true rows for one message give the polynomial `Φ(0, ·)` of all keys. Corrupt voters may send wrong rows, so
each vote also carries a tag for every row and a check for its own key. A voter `i` *rejects* `j` if the row of `j` does not
fit the tag of `i`, and two voters *conflict* if one rejects the other. A receiver with votes from `W0` tests sets of `T` rows:
it interpolates them at 0 and keeps the result if the checks of `T` voters pass. The sets come from this search.

* Test any `T` rows.
* Trim `W`: while some voter rejects itself or has more than `|W| - T` conflicts, remove it.
* A leaf on `W`: set aside the voters that reject a row of `W`, and test `T` of the others if that many are left.
* Trim `W0`. While some voter `u` has `r0` rejecters, make a leaf on `W` without the conflicts of `u`, trimmed, and go on with
  `W` without `u`, trimmed. End with a leaf. The design takes `r0 = ⌊f/2⌋ + 1`.

Every free choice of the search is left open, so the claims hold for each run.

What the model leaves out.
* The claims on the search are deterministic. `FindsKeys` takes as premises that no wrong row fits the tags of more than
  `T - r0` honest voters, and that no test makes an honest check pass under a key other than its own. Rejection and checks are abstract: that honest voters send true rows, reject no true row and pass their own checks is assumed too, and `Refine.QuorumLock.Rows.LocksStand` derives it for the code.
* The chance that the first premise fails is not bounded here. Its bound in Lemma 3 of `proofs/quorum-lock.md` is the weakest of the lock: it has a
  term `Q / 2^128` for salts of 16 bytes. For tags of 32 bits at 200 parties and a failure of `2^-40`, it allows about
  `2^43` calls at each pair of parties in a slot.
* `ChecksBind` bounds the second premise in a model of its own, with one random function for the checks. Its count `Q` holds
  the receivers' own calls, up to `N (⌈f/2⌉ + 2)` for each receiver and slot.
* The claims are not joined to each other or to the hiding game in one experiment. -/
open Polynomial
namespace QuorumLock.Opening

section Search
variable {M : Type} [DecidableEq M] (rej : M → M → Prop) [DecidableRel rej] (T r0 : ℕ)

/-- The voters of `W` that conflict with `u`. -/
def conflicts (W : Finset M) (u : M) : Finset M := W.filter (fun x => rej x u ∨ rej u x)
/-- The voters of `W` that reject the row of `u`. -/
def rejecters (W : Finset M) (u : M) : Finset M := W.filter (fun x => rej x u)
/-- One removal while trimming. -/
def TrimStep (W W' : Finset M) : Prop :=
  T ≤ W.card ∧ ∃ u ∈ W, (rej u u ∨ W.card < T + (conflicts rej W u).card) ∧ W' = W.erase u
/-- Trimming has stopped. -/
def Trimmed (W : Finset M) : Prop := W.card < T ∨ ∀ u ∈ W, ¬ rej u u ∧ T + (conflicts rej W u).card ≤ W.card
/-- `W'` is a result of trimming `W`. -/
def Trims (W W' : Finset M) : Prop := Relation.ReflTransGen (TrimStep rej T) W W' ∧ Trimmed rej T W'
/-- The voters of `W` that reject a row of `W`. -/
def accusers (W : Finset M) : Finset M := W.filter (fun x => ∃ j ∈ W, rej x j)

/-- A leaf on `W`, with the list of the sets that it tests: none, or one set of `T` voters that reject no row. -/
inductive Leaf (W : Finset M) : List (Finset M) → Prop
  | skip : (W \ accusers rej W).card < T → Leaf W []
  | test (J : Finset M) : T ≤ (W \ accusers rej W).card → J ⊆ W \ accusers rej W → J.card = T → Leaf W [J]

/-- The loop of the search from `W`, with the sets that it tests. -/
inductive Loop : Finset M → List (Finset M) → Prop
  | stop (W : Finset M) (L : List (Finset M)) : ¬ (T ≤ W.card ∧ ∃ u ∈ W, r0 ≤ (rejecters rej W u).card) →
      Leaf rej T W L → Loop W L
  | step (W : Finset M) (u : M) (W1 W2 : Finset M) (L1 L : List (Finset M)) : T ≤ W.card → u ∈ W →
      r0 ≤ (rejecters rej W u).card → Trims rej T (W \ conflicts rej W u) W1 → Leaf rej T W1 L1 →
      Trims rej T (W.erase u) W2 → Loop W2 L → Loop W (L1 ++ L)

/-- A whole run on the voters `W0`: the first test, trimming and the loop. -/
inductive Run (W0 : Finset M) : List (Finset M) → Prop
  | mk (J0 W : Finset M) (L : List (Finset M)) : J0 ⊆ W0 → J0.card = T → Trims rej T W0 W → Loop rej T r0 W L →
      Run W0 (J0 :: L)

/-- The premises on the votes received, where `wrong j` says that the row of `j` is not the true one. -/
structure Premises (W0 Corrupt : Finset M) (wrong : M → Prop) (f : ℕ) : Prop where
  /-- At most `f` parties are corrupt. -/
  few : Corrupt.card ≤ f
  /-- At most `N = T + f` parties vote. -/
  size : W0.card ≤ T + f
  /-- At least `T` honest parties vote. -/
  quorum : T ≤ (W0 \ Corrupt).card
  /-- Honest parties send true rows. -/
  honestTrue : ∀ j, j ∉ Corrupt → ¬ wrong j
  /-- Honest parties reject no true row. -/
  acceptsTrue : ∀ i j, i ∉ Corrupt → ¬ wrong j → ¬ rej i j
  /-- A wrong row fits the tags of at most `T - r0` honest voters. -/
  wrongCaught : ∀ j ∈ W0, wrong j → ((W0 \ Corrupt).filter (fun i => ¬ rej i j)).card + r0 ≤ T
end Search

section Tests
variable {F ι : Type} [Field F] [DecidableEq ι]
/-- The row at the point `x` of the polynomial `Φ(a, ·) = ∑ aᵐ cₘ`, of degree below `T` in `a`. The keys are the values of `c₀`. -/
noncomputable def row {T : ℕ} (c : Fin T → F[X]) (x : F) : F[X] := ∑ m : Fin T, C (x ^ (m : ℕ)) * c m
/-- The Lagrange weight of `j` at 0 for the points of `J`. -/
noncomputable def weight (J : Finset ι) (x : ι → F) (j : ι) : F := (Lagrange.basis J x j).eval 0
/-- The rows of `J`, interpolated at 0. -/
noncomputable def interp (J : Finset ι) (x : ι → F) (rows : ι → F[X]) : F[X] := ∑ j ∈ J, C (weight J x j) * rows j
/-- The test keeps `φ`: the checks of `T` voters of `V` pass at their values `φ(xᵢ)`. -/
def Kept (T : ℕ) (x : ι → F) (pass : ι → F → Prop) [∀ i v, Decidable (pass i v)] (V : Finset ι) (φ : F[X]) : Prop :=
  T ≤ (V.filter (fun i => pass i (φ.eval (x i)))).card
end Tests

/-- **A quorum of true rows gives every key.** -/
def QuorumOpens : Prop :=
  ∀ (F ι : Type) [Field F] [DecidableEq ι] (T : ℕ) (hT : 0 < T) (J : Finset ι) (x : ι → F) (c : Fin T → F[X]),
    J.card = T → Set.InjOn x J → interp J x (fun j => row c (x j)) = c ⟨0, hT⟩

/-- **The search finds the keys, whatever corrupt voters send.** Let all rows have degree at most `f`, with `2f < T` and
`f/2 < r0 ≤ f + 1`. Let each honest check pass at the voter's own key, and at no other value that a test of the run tries.
Then the run makes at most `f + 3 - r0` tests, which is `⌈f/2⌉ + 2` for `r0 = ⌊f/2⌋ + 1`. One test keeps the polynomial of
the keys, and no test keeps another polynomial. -/
def FindsKeys : Prop :=
  ∀ (F ι : Type) [Field F] [DecidableEq ι] (T r0 f : ℕ) (hT : 0 < T) (rej : ι → ι → Prop) [DecidableRel rej]
    (W0 Corrupt : Finset ι) (x : ι → F) (c : Fin T → F[X]) (rows : ι → F[X]) (pass : ι → F → Prop)
    [∀ i v, Decidable (pass i v)] (L : List (Finset ι)),
    Function.Injective x → (c ⟨0, hT⟩).natDegree ≤ f → (∀ j, (rows j).natDegree ≤ f) →
    Premises rej T r0 W0 Corrupt (fun j => rows j ≠ row c (x j)) f → f < 2 * r0 → r0 ≤ f + 1 → 2 * f < T →
    (∀ J ∈ L, ∀ i ∈ W0, i ∉ Corrupt → pass i ((interp J x rows).eval (x i)) →
      (interp J x rows).eval (x i) = (c ⟨0, hT⟩).eval (x i)) →
    (∀ i ∈ W0, i ∉ Corrupt → pass i ((c ⟨0, hT⟩).eval (x i))) → Run rej T r0 W0 L →
    L.length + r0 ≤ f + 3 ∧ (∃ J ∈ L, Kept T x pass W0 (interp J x rows) ∧ interp J x rows = c ⟨0, hT⟩) ∧
      ∀ J ∈ L, Kept T x pass W0 (interp J x rows) → interp J x rows = c ⟨0, hT⟩

/-- **The search always has a run** on a set of at least `T` voters. -/
def RunExists : Prop :=
  ∀ (M : Type) [DecidableEq M] (rej : M → M → Prop) [DecidableRel rej] (T r0 : ℕ) (W0 : Finset M),
    T ≤ W0.card → ∃ L, Run rej T r0 W0 L

/-- **An honest row is rejected by corrupt voters alone**, so by at most `f` voters. This only restates three premises together
(`honestTrue`, `acceptsTrue` and `few`), and it says nothing on tags or on the search. -/
def HonestRowsStand : Prop :=
  ∀ (M : Type) [DecidableEq M] (rej : M → M → Prop) [DecidableRel rej] (T r0 : ℕ) (W0 Corrupt : Finset M)
    (wrong : M → Prop) (f : ℕ), Premises rej T r0 W0 Corrupt wrong f →
    ∀ j ∈ W0, j ∉ Corrupt → rejecters rej W0 j ⊆ Corrupt ∧ (rejecters rej W0 j).card ≤ f

section Checks
open Common
variable {I O J α : Type} [Fintype I] [DecidableEq I] [Fintype O] [Nonempty O]
/-- The game on checks. The hash for checks is a uniform function `G`. The check of the honest vote `j` is `G (own j)`, where
the input `own j` holds its true key, and `names x` is the vote that an input `x` names. A vote is named by its slot, message,
salt and party, and `J` may hold all votes that could be cast. The adversary sees all checks and then calls `G`. It wins if it calls an input that names some `j`, differs from `own j` and gives the check of `j`. -/
noncomputable def secondKey (own : J → I) (names : I → Option J) (A : (J → O) → Prog I (fun _ => O) α) : PMF Prop := do
  let G ← unif (I → O)
  let r ← lawWith (R := fun _ => O) (fun x calls => PMF.pure (G x, x :: calls)) (A fun j => G (own j)) []
  pure (∃ x ∈ r.2, ∃ j, names x = some j ∧ x ≠ own j ∧ G x = G (own j))
end Checks

/-- **No call finds a second key for a check**, except with probability `Q / |O|` after `Q` calls, for checks in a set `O`.
Second keys exist when checks are shorter than keys, and the claim is that calls do not find them. The honest inputs
are fixed before `G` is drawn, as keys and salts do not depend on the hash for checks. -/
def ChecksBind : Prop :=
  ∀ (I O J α : Type) [Fintype I] [DecidableEq I] [Fintype O] [Nonempty O] [Fintype J] [DecidableEq J]
    (own : J → I) (names : I → Option J) (A : (J → O) → Common.Prog I (fun _ => O) α) (Q : ℕ),
    Function.Injective own → (∀ j, names (own j) = some j) → (∀ c, (A c).Calls (fun _ => true) Q) →
    (secondKey own names A True).toReal ≤ Q / Fintype.card O

end QuorumLock.Opening
