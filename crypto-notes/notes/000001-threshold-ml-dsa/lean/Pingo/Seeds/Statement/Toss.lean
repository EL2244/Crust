import Pingo.Seeds.Statement.Sharing

/-! # Pingo: the toss

In the step Toss (step 4 in section 3 of proofs/pingo.md) each signer hashes the list of roots to a digest `lst`, called a *label* in this file, and
sends its point of the value `τ` with this label. The
coordinator returns `f + 1` coefficients, and a signer that finds its own point on them hashes them into `tr` by a call of
the hash `turn` and is *ready*. Lemma 5 of that file hands the adversary all pieces of `τ` but that of one hidden set `U*`.

* `f + 1` points fix the polynomial (`Fixes`). Points of signers in `U*` read nothing of its piece, and the value at 0 is uniform
  beside them (`Unread`).
* Part (a) (`Early`): no call under `turn` holds the true polynomial before a signer outside `U*` has sent its point, except
  with chance `2⁻²⁵⁴` for each call.
* Part (b) (`Agreed`): off this event, a `tr` that all honest signers hold is the true one of a live name.

**Model.** The program stands for the adversary and the rest of the game. `N` holds the inputs of the hash that gives a name,
so a name fixes its corrupt places and `U*`. `L` holds the digests `lst`. The piece of `U*` under each label is read from a uniform
string of its own (fact P3 of the proof). The program *lists* a label once, with its name and all other pieces, which it may
choose as it likes. `E` holds the digest of the engine and the masked coins, which a signer holds when it sends its point.
An honest signer sends one point under a name (P1) and is ready at most once. A signer that refuses coefficients may be asked
again here, which only helps the adversary.

**Premises and what is left out.** The hash is not modelled. A digest stands for its one preimage (P2), so `tr` is the triple
of label, values and coefficients. A call under `turn` that names a label with no listing is not counted as a hit, since
by P2 such a label never gets one. The last claims of part (a), that `tr` is drawn at the opening or later and that no input under
`twist` is older, are P2 applied to the claim here, and are not proved. Part (c) is not in this file. Corruption is static: the
corrupt places of each name are those of one fixed set of at most `f` parties, and real seeds serve many names, so the claims
say nothing on sets that change. Calls are classical. -/
noncomputable section
namespace Pingo.Seeds
open Finset Function Classical Common
open scoped ENNReal

section Polynomials
variable {T f : ℕ} {F : Type} [Field F]

/-- The `f + 1` coefficients of the true polynomial of a value. -/
def coeffs (π : Places T F) (p : Sets T f → F) : Fin (f + 1) → F := fun k => (poly π p).coeff k

/-- The test of the toss: signer `j` finds its point `y` on the polynomial with the coefficients `a`. -/
def Passes (π : Places T F) (a : Fin (f + 1) → F) (j : Fin T) (y : F) : Prop := ∑ k, a k * π.x j ^ (k : ℕ) = y
end Polynomials

/-- **`f + 1` points fix the polynomial.** The true coefficients pass at each place, and coefficients that pass at `f + 1` places
are the true ones. -/
def Fixes : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (p : Sets T f → F),
  (∀ j, Passes π (coeffs π p) j (π.point p j)) ∧
  ∀ (S : Finset (Fin T)) (a : Fin (f + 1) → F), f + 1 ≤ #S → (∀ j ∈ S, Passes π a j (π.point p j)) → a = coeffs π p

/-- **The piece of `U` is unread.** Fix all other pieces. The points of the signers in `U` do not depend on the piece of `U`. The
coefficient at 0 is the value, and for a uniform piece it is uniform. -/
def Unread : Prop := ∀ (T f : ℕ) (F : Type) [Field F] [Fintype F] (π : Places T F) (p : Sets T f → F) (U : Sets T f),
  (∀ x, ∀ j ∈ U.1, π.point (update p U x) j = π.point p j) ∧ coeffs π p 0 = value p ∧
  (unif F).map (fun x => value (update p U x)) = unif F

namespace Toss
variable {N L E F : Type} {T f : ℕ} [Field F]

/-- What a name fixes: its corrupt places, and the hidden set `U*` whose piece is kept back. -/
structure Names (N : Type) (T f : ℕ) where
  corrupt : N → Finset (Fin T)
  star : N → Sets T f
  hidden : ∀ n, Hidden (corrupt n) (star n)

/-- The calls. `list` gives a label its name and the pieces that are handed out, `send` has signer `j` send its point, `deliver`
brings coefficients to `j`, and `turn` is a call under that label by anyone else. -/
inductive Call (N L E F : Type) (T f : ℕ)
  | list (ℓ : L) (n : N) (p : Sets T f → F)
  | send (j : Fin T) (ℓ : L) (e : E)
  | deliver (j : Fin T) (n : N) (a : Fin (f + 1) → F)
  | turn (ℓ : L) (a : Fin (f + 1) → F)

/-- The calls that can lead to a call under `turn`. A delivery that is refused counts too. A program can leave it out, since it
knows the point. -/
def Call.turns : Call N L E F T f → Bool
  | .deliver .. => true
  | .turn .. => true
  | _ => false

/-- What the game records. -/
structure Log (N L E F : Type) (T f : ℕ) where
  list : L → Option (N × (Sets T f → F))
  /-- The label and the values with which a signer sent its point under a name. -/
  sent : N → Fin T → Option (L × E)
  /-- The input of `tr` at a signer that is ready. -/
  ready : N → Fin T → Option (L × E × (Fin (f + 1) → F))
  /-- The label and the values of the first opener of a name. -/
  first : N → Option (L × E)
  /-- An honest signer was ready before the first opening of the name. -/
  early : N → Prop
  /-- A call under `turn` held the true polynomial of its label before the opening of the label. -/
  hit : Prop

/-- The log at the start. -/
def Log.empty : Log N L E F T f := ⟨fun _ => none, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => False, False⟩

variable (π : Places T F) (D : Names N T f) (t : L → F) (g : Log N L E F T f)

/-- All pieces under a label: those that were handed out, and `t ℓ` for the set `U*`. -/
def pieces (ℓ : L) : Sets T f → F := (g.list ℓ).elim 0 fun x => update x.2 (D.star x.1) (t ℓ)

/-- The label is opened: a signer outside `U*` has sent its point on it. -/
def Opened (ℓ : L) : Prop := ∃ n e, ∃ j ∉ (D.star n).1, g.sent n j = some (ℓ, e)

/-- The label is listed, and `a` holds the coefficients of its true polynomial. -/
def IsTrue (ℓ : L) (a : Fin (f + 1) → F) : Prop := g.list ℓ ≠ none ∧ a = coeffs π (pieces D t g ℓ)

/-- The record of hits after a call under `turn` on `ℓ` and `a`. -/
def hitAfter (ℓ : L) (a : Fin (f + 1) → F) : Prop := g.hit ∨ ¬ Opened D g ℓ ∧ IsTrue π D t g ℓ a

/-- The answer to a call and the next log, where `t ℓ` is the piece of `U*` under the label `ℓ`. Only `send` has an answer. -/
def step : Call N L E F T f → Option F × Log N L E F T f
  | .list ℓ n p => (none, if g.list ℓ = none then { g with list := update g.list ℓ (some (n, p)) } else g)
  | .send j ℓ e => (g.list ℓ).elim (none, g) fun x =>
      if j ∉ D.corrupt x.1 ∧ g.sent x.1 j = none then
        (some (π.point (pieces D t g ℓ) j), { g with
          sent := update g.sent x.1 (update (g.sent x.1) j (some (ℓ, e)))
          first := if j ∉ (D.star x.1).1 ∧ g.first x.1 = none then update g.first x.1 (some (ℓ, e)) else g.first })
      else (none, g)
  | .deliver j n a => (g.sent n j).elim (none, g) fun x =>
      if g.ready n j = none ∧ Passes π a j (π.point (pieces D t g x.1) j) then
        (none, { g with
          ready := update g.ready n (update (g.ready n) j (some (x.1, x.2, a)))
          early := fun n' => g.early n' ∨ n' = n ∧ g.first n = none
          hit := hitAfter π D t g x.1 a })
      else (none, g)
  | .turn ℓ a => (none, { g with hit := hitAfter π D t g ℓ a })

/-- The last log of a run of the program `A` on the pieces `t`. -/
def run {α : Type} (A : Prog (Call N L E F T f) (fun _ => Option F) α) : PMF (Log N L E F T f) :=
  (lawWith (fun x g => .pure (step π D t g x)) A Log.empty).map Prod.snd

/-- The name is *live*: it has an opening, and no honest signer was ready before the first one. -/
def Live (n : N) : Prop := g.first n ≠ none ∧ ¬ g.early n

/-- The chance of a hit, when the piece of `U*` under each label is read by `fe` from a uniform string. -/
def hitChance {B α : Type} [Fintype L] [Fintype B] [Nonempty B] (fe : B → F)
    (A : Prog (Call N L E F T f) (fun _ => Option F) α) : ℝ≥0∞ :=
  ((unif (L → B)).bind fun s => (run π D (fe ∘ s) A).map Log.hit) True

/-- **Lemma 5 (a).** Let no value of a piece have a mass above `γ`. A program with at most `m` calls under `turn` and
deliveries to honest signers holds a true polynomial before its opening with chance at most `m γ`. -/
def Early : Prop := ∀ (N L E F B α : Type) (T f : ℕ) [Field F] [Fintype L] [Fintype B] [Nonempty B] (π : Places T F)
  (D : Names N T f) (fe : B → F) (γ : ℝ≥0∞) (A : Prog (Call N L E F T f) (fun _ => Option F) α) (m : ℕ),
  (∀ x, piece fe x ≤ γ) → Law.Calls Call.turns A m → hitChance π D fe A ≤ m * γ

/-- **The same at the prime of the check:** `m · 2⁻²⁵⁴`. -/
def EarlyPrime : Prop := ∀ (N L E α : Type) (T f : ℕ) [Fintype L] (π : Places T (ZMod prime))
  (D : Names N T f) (A : Prog (Call N L E (ZMod prime) T f) (fun _ => Option (ZMod prime)) α) (m : ℕ),
  Law.Calls Call.turns A m → hitChance π D reduced A ≤ m / 2 ^ 254

/-- **Lemma 5 (b).** Take any pieces and any run with no hit, for `T ≥ 2 f + 1`. If all honest signers of a name hold one `tr`,
then the name is live, and this `tr` holds the label and values of the first opener and the true polynomial. -/
def Agreed : Prop := ∀ (N L E F α : Type) (T f : ℕ) [Field F] (π : Places T F) (D : Names N T f) (t : L → F)
  (A : Prog (Call N L E F T f) (fun _ => Option F) α), 2 * f + 1 ≤ T → ∀ g ∈ (run π D t A).support, ¬ g.hit →
  ∀ n ℓ e a, (∀ j ∉ D.corrupt n, g.ready n j = some (ℓ, e, a)) →
    Live g n ∧ g.first n = some (ℓ, e) ∧ IsTrue π D t g ℓ a
end Toss

end Pingo.Seeds
