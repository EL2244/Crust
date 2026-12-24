import Pingo.Seeds.Statement.Sharing

/-! # Pingo: the key of a lock

In the step Answer (step 9 of the proof) each signer holds its point `Δ(j)` of the check value of a view. For each keeper `i` there are a key `ξ` known to `i`
and a blind `λ` drawn over all sets. Signer `j` sends the *part* `L_j (ξ(j) + λ(j) Δ(j))` plus one pad for each other signer. The
parts of all signers sum to `ξ + λ Δ`, which is the key if the check passes and hides it if not.

**Lemma 6 (d)** is stated as two environments. In `real` honest signers send their parts. In `simulated` a part is uniform until
the last honest one under a label, which completes the sum to a known term plus the key if `Δ = 0`, and to a uniform value
otherwise. The key of an honest keeper is drawn uniformly when it is first needed. A program may also ask for a key, so the
claim is on the joint distribution with the keys, and it may test a guess of a key, as a call of the hash `lock` does. The
simulator rejects each guess at an honest keeper's key that it has not drawn. After a call `key` it accepts a right guess, so the stop at a key
in Lemma 6 concerns programs that ask for no key (`Stop`). Such a program draws the lock of an honest keeper itself and hands it
out at a test that hits.

**Model.** A *label* in `W` is a pair of a view and a keeper, since each keeper has its own part of the streams under a view.
A signer of the protocol sends its parts for all keepers of a view at once, which is a row of calls here. The program
stands for the adversary and the rest of the game. It *names* a label once, with a `Scene`: the corrupt places, the keeper,
the points of the check value, and all pieces and pads whose seed has a corrupt holder, which it may choose as it likes.
All other pieces and pads are read from uniform strings, one for each label and set or pair (fact P3 of the proof).
A test on a label that has not been named is refused, so the program names a label at the call that gives the view, before
any other call holds it (P2). The simulator keeps of a scene only its `Public` part (the honest places, the term, and whether
`Δ = 0`) and the key of a corrupt keeper (`PublicOnly`). It reads the term and that bit at the last part alone (`ReadsLate`).

**Premises.** One view gives all honest signers points on one polynomial of degree `f`, which is a field of `Scene` (P2 and
Lemma 1 (a)). A signer answers once under a label (Lemma 6 (a)), and a second request is refused in both environments.
Honest holders of a seed read one piece (K1). The term is known (`TermKnown`). Whether `Δ = 0` is known in a view that closes,
since the proofs in honest places are then their owners' own (Lemma 6 (c)) and have the check value zero (Lemmas 2 (b) and
4 (b)), which is not claimed here. Corruption is static: the corrupt places of each label are those of one fixed set of at
most `f` parties, and real seeds serve many labels, so the claims say nothing on sets that change. Calls are classical, and
no hash is modelled.

**The count.** The bound pays the distance `δ` of a piece from uniform once for each part and each key that is asked for.
The last part under a label pays for the blind or the key that it uses up. The proof in `proofs/pingo.md` pays for each value sent and each key
and blind, so its count is not smaller. -/
noncomputable section
namespace Pingo.Seeds
open Finset Function Classical Common
open scoped ENNReal

section Steps
variable {T f : ℕ} {F Γ : Type} [Field F] [AddCommGroup Γ]

/-- What signer `j` adds for the pairs with the members of `A`: the pad of a pair is added toward a higher place and subtracted
toward a lower one. The entry of `m` at `j < l` serves the pair, and the others are never read. -/
def pads (A : Finset (Fin T)) (m : Fin T → Fin T → Γ) (j : Fin T) : Γ :=
  ∑ l ∈ A, if j < l then m j l else if l < j then -m l j else 0

/-- The part that signer `j` sends toward the keeper `i`, for its point `d` of the check value. -/
def part (π : Places T F) (i : Fin T) (key blind : Sets T f → F) (pad : Fin T → Fin T → F) (j : Fin T) (d : F) : F :=
  π.weight j * (π.point (without i key) j + π.point blind j * d) + pads univ pad j

/-- The pieces that honest signers read: from `secret` for the hidden sets, and from `known` for the others. -/
def mixSets {R : Type} (C : Finset (Fin T)) (known secret : Sets T f → R) : Sets T f → R :=
  fun U => if Hidden C U then secret U else known U

/-- The pads that honest signers read: from `secret` for honest pairs, and from `known` for the others. -/
def mixPairs {R : Type} (C : Finset (Fin T)) (known secret : Fin T → Fin T → R) : Fin T → Fin T → R :=
  fun j l => if j ∉ C ∧ l ∉ C then secret j l else known j l
end Steps

/-- **The parts of all signers sum to `ξ + λ Δ`**, for `T ≥ 2 f + 1` and points of `Δ` on one polynomial of degree `f`. -/
def PartsSum : Prop := ∀ (T f : ℕ) (F : Type) [Field F] (π : Places T F) (i : Fin T) (key blind : Sets T f → F)
  (pad : Fin T → Fin T → F) (d : Fin T → F) (Δ : F), 2 * f + 1 ≤ T → π.Shares univ f d Δ →
  ∑ j, part π i key blind pad j (d j) = value (without i key) + value blind * Δ

namespace Lock
variable {W F : Type} {T f : ℕ} [Field F] {π : Places T F}

/-- What a view and a keeper fix, beside the streams of honest groups. -/
structure Scene (π : Places T F) (f : ℕ) where
  corrupt : Finset (Fin T)
  few : #corrupt ≤ f
  keeper : Fin T
  /-- The points of the check value. At a corrupt place this is the point that the rules give. -/
  check : Fin T → F
  delta : F
  shared : π.Shares univ f check delta
  /-- Pieces of the key and of the blind, read at sets with a corrupt holder only. -/
  key : Sets T f → F
  blind : Sets T f → F
  /-- Pads, read at pairs with a corrupt member only. -/
  pad : Fin T → Fin T → F

/-- The places in the streams under a label: a piece of the key or of the blind for each set, and a pad for each pair. -/
abbrev Cell (W : Type) (T f : ℕ) := W × (Sets T f ⊕ Sets T f ⊕ Fin T × Fin T)

namespace Scene
variable (s : Scene π f) (t : Cell W T f → F) (w : W)

/-- The pieces of the key under the label `w`, when honest groups read `t`. -/
def keys : Sets T f → F := mixSets s.corrupt s.key fun U => t (w, .inl U)
/-- The pieces of the blind. -/
def blinds : Sets T f → F := mixSets s.corrupt s.blind fun U => t (w, .inr (.inl U))
/-- The pads. -/
def pairs : Fin T → Fin T → F := mixPairs s.corrupt s.pad fun j l => t (w, .inr (.inr (j, l)))
/-- The key `ξ` of the keeper. -/
def secret : F := value (without s.keeper (s.keys t w))
/-- The part of signer `j`. -/
def sends (j : Fin T) : F := part π s.keeper (s.keys t w) (s.blinds t w) (s.pairs t w) j (s.check j)
/-- The known term: less the parts that the rules give at the corrupt places. It reads no stream of an honest group. -/
def term : F := -∑ j ∈ s.corrupt, part π s.keeper s.key s.blind s.pad j (s.check j)
end Scene

/-- **The closing, with no chance in it.** The parts of the honest signers sum to `ξ + λ Δ` plus the term. -/
def Closing : Prop := ∀ (W F : Type) (T f : ℕ) [Field F] (π : Places T F) (s : Scene π f) (t : Cell W T f → F) (w : W),
  2 * f + 1 ≤ T → ∑ j ∈ s.corruptᶜ, s.sends t w j = s.term + s.secret t w + value (s.blinds t w) * s.delta

/-- **The term is known.** It reads pieces of sets with a corrupt holder, pads of pairs with a corrupt member, and the check
value at corrupt places, and nothing else of the scene. -/
def TermKnown : Prop := ∀ (F : Type) (T f : ℕ) [Field F] (π : Places T F) (s s' : Scene π f),
  s.corrupt = s'.corrupt → s.keeper = s'.keeper → (∀ U, ¬ Hidden s.corrupt U → s.key U = s'.key U ∧ s.blind U = s'.blind U) →
  (∀ j l, j ∈ s.corrupt ∨ l ∈ s.corrupt → s.pad j l = s'.pad j l) → (∀ j ∈ s.corrupt, s.check j = s'.check j) →
  s.term = s'.term

/-- The calls: name a label, have signer `j` send its part, ask for the key, or test a guess of it. -/
inductive Call (W : Type) (π : Places T F) (f : ℕ)
  | name (w : W) (s : Scene π f)
  | part (w : W) (j : Fin T)
  | key (w : W)
  | test (w : W) (x : F)

/-- The calls that show a value: parts and keys. -/
def Call.shows : Call W π f → Bool
  | .part .. => true
  | .key .. => true
  | _ => false

/-- The calls that test a guess. -/
def Call.tests : Call W π f → Bool
  | .test .. => true
  | _ => false

/-- The record of the protocol: the scene of each named label, and who has sent under it. -/
structure Record (W : Type) (π : Places T F) (f : ℕ) where
  scene : W → Option (Scene π f)
  sent : W → Finset (Fin T)

/-- The answer of the protocol to a call and the next record, when honest groups read `t`. -/
def step (t : Cell W T f → F) (r : Record W π f) : Call W π f → Option F × Record W π f
  | .name w s => (none, if r.scene w = none then { r with scene := update r.scene w (some s) } else r)
  | .part w j => (r.scene w).elim (none, r) fun s =>
      if j ∉ s.corrupt ∧ j ∉ r.sent w then
        (some (s.sends t w j), { r with sent := update r.sent w (insert j (r.sent w)) })
      else (none, r)
  | .key w => ((r.scene w).map fun s => s.secret t w, r)
  | .test w x => ((r.scene w).bind fun s => if s.secret t w = x then some x else none, r)

/-- The protocol on streams with the distribution `streams`. -/
def realOn (π : Places T F) (f : ℕ) (streams : PMF (Cell W T f → F)) : Env (Call W π f) fun _ => Option F where
  σ := (Cell W T f → F) × Record W π f
  start := streams.map fun t => (t, ⟨fun _ => none, fun _ => ∅⟩)
  answer x u := .pure ((step u.1 u.2 x).1, u.1, (step u.1 u.2 x).2)

/-- **The protocol.** Each place in a stream of an honest group holds a uniform string of its own, which `fe` reads. -/
def real (W : Type) [Fintype W] {B : Type} [Fintype B] [Nonempty B] (π : Places T F) (f : ℕ) (fe : B → F) :
    Env (Call W π f) fun _ => Option F :=
  realOn π f ((unif (Cell W T f → B)).map (fe ∘ ·))

/-- What the simulator keeps of a scene. -/
structure Public (T : ℕ) (F : Type) where
  honest : Finset (Fin T)
  term : F
  passes : Prop

/-- The record of the simulator: the public part of each scene, the parts sent, and the keys that are known or drawn. -/
structure Book (W : Type) (T : ℕ) (F : Type) where
  scene : W → Option (Public T F)
  parts : W → Fin T → Option F
  keys : W → Option F

namespace Book
variable (b : Book W T F) (w : W)

/-- The book after the part `a` of signer `j`. -/
def noted (j : Fin T) (a : F) : Book W T F := { b with parts := update b.parts w (update (b.parts w) j (some a)) }
/-- The book after the key `x` is drawn. -/
def keyed (x : F) : Book W T F := { b with keys := update b.keys w (some x) }
/-- The key of a label: the one in the book, or a fresh uniform value. -/
def draw [Fintype F] : PMF F := (b.keys w).elim (unif F) .pure
/-- The sum of the parts that were sent under a label. -/
def earlier : F := ∑ l, (b.parts w l).getD 0
end Book

/-- The answer of the simulator. -/
def simulate [Fintype F] : Call W π f → Book W T F → PMF (Option F × Book W T F)
  | .name w s, b => .pure (none, if b.scene w = none then { b with
      scene := update b.scene w (some ⟨s.corruptᶜ, s.term, s.delta = 0⟩)
      keys := update b.keys w (if s.keeper ∈ s.corrupt then some (value (without s.keeper s.key)) else none) } else b)
  | .part w j, b => (b.scene w).elim (.pure (none, b)) fun p =>
      if j ∈ p.honest ∧ b.parts w j = none then
        if ∀ l ∈ p.honest, l ≠ j → b.parts w l ≠ none then
          if p.passes then (b.draw w).map fun x =>
            (some (p.term + x - b.earlier w), (b.keyed w x).noted w j (p.term + x - b.earlier w))
          else (unif F).map fun z => (some (z - b.earlier w), b.noted w j (z - b.earlier w))
        else (unif F).map fun a => (some a, b.noted w j a)
      else .pure (none, b)
  | .key w, b => if b.scene w = none then .pure (none, b) else (b.draw w).map fun x => (some x, b.keyed w x)
  | .test w x, b => .pure (if b.keys w = some x then some x else none, b)

/-- **The simulator.** -/
def simulated (W : Type) [Fintype F] (π : Places T F) (f : ℕ) : Env (Call W π f) fun _ => Option F where
  σ := Book W T F
  start := .pure ⟨fun _ => none, fun _ _ => none, fun _ => none⟩
  answer := simulate

/-- **Lemma 6 (d), with the stop at a key.** Let a piece be within `δ` of uniform, with no mass above `γ`, and let `T ≥ 2 f + 1`.
A program that asks for at most `n` parts and keys and tests at most `m` guesses gets results from the protocol and from the
simulator within the distance `n δ + m γ`. -/
def Near : Prop := ∀ (W F B α : Type) (T f : ℕ) [Fintype W] [Field F] [Fintype F] [Fintype B] [Nonempty B]
  (π : Places T F) (fe : B → F) (δ γ : ℝ) (A : Prog (Call W π f) (fun _ => Option F) α) (n m : ℕ), 2 * f + 1 ≤ T →
  statDist (piece fe) (unif F) ≤ δ → (∀ x, (piece fe x).toReal ≤ γ) → Law.Calls Call.shows A n → Law.Calls Call.tests A m →
  statDist ((real W π f fe).law A) ((simulated W π f).law A) ≤ n * δ + m * γ

/-- **With uniform pieces**, a program that tests no guess gets one distribution of results from both, however many parts and
keys it asks for. -/
def Exact : Prop := ∀ (W F α : Type) (T f : ℕ) [Fintype W] [Field F] [Fintype F] (π : Places T F)
  (A : Prog (Call W π f) (fun _ => Option F) α), 2 * f + 1 ≤ T → Law.Calls Call.tests A 0 →
  (real W π f id).law A = (simulated W π f).law A

/-- **At the prime of the check:** `19 · 2⁻²⁵⁵` for each part and key, and `2⁻²⁵⁴` for each guess. -/
def NearPrime : Prop := ∀ (W α : Type) (T f : ℕ) [Fintype W] (π : Places T (ZMod prime))
  (A : Prog (Call W π f) (fun _ => Option (ZMod prime)) α) (n m : ℕ), 2 * f + 1 ≤ T →
  Law.Calls Call.shows A n → Law.Calls Call.tests A m →
  statDist ((real W π f reduced).law A) ((simulated W π f).law A) ≤ n * (19 / 2 ^ 255) + m / 2 ^ 254

/-- **The simulator reads a scene through its public part** and the key of a corrupt keeper. -/
def PublicOnly : Prop := ∀ (W F : Type) (T f : ℕ) [Field F] [Fintype F] (π : Places T F) (s s' : Scene π f) (w : W)
  (b : Book W T F), s.corrupt = s'.corrupt → s.keeper = s'.keeper → s.term = s'.term → (s.delta = 0 ↔ s'.delta = 0) →
  (s.keeper ∈ s.corrupt → value (without s.keeper s.key) = value (without s.keeper s'.key)) →
  simulate (.name w s) b = simulate (.name w s') b

/-- The book with the term and the bit `Δ = 0` of the label `v` struck out. -/
def Book.blur (b : Book W T F) (v : W) : Book W T F :=
  { b with scene := fun w => if w = v then (b.scene w).map fun p => ⟨p.honest, 0, False⟩ else b.scene w }

/-- **The simulator reads the term and the bit `Δ = 0` of a label at its own last part alone.** Take any call but a part under `v`
for which all other honest signers have sent. Then the answer and the next book, apart from these two entries of `v`, do not
depend on them, also if the call closes another label. -/
def ReadsLate : Prop := ∀ (W F : Type) (T f : ℕ) [Field F] [Fintype F] (π : Places T F) (v : W) (x : Call W π f)
  (b : Book W T F), (∀ j p, x = .part v j → b.scene v = some p → ∃ l ∈ p.honest, l ≠ j ∧ b.parts v l = none) →
  (simulate x b).map (fun u => (u.1, u.2.blur v)) = (simulate x (b.blur v)).map fun u => (u.1, u.2.blur v)

/-- The label has an honest keeper and no release: `Δ ≠ 0`, or some honest signer has not sent. -/
def Record.Guards (r : Record W π f) (w : W) : Prop :=
  ∃ s, r.scene w = some s ∧ s.keeper ∉ s.corrupt ∧ ¬ (s.delta = 0 ∧ s.corruptᶜ ⊆ r.sent w)

/-- Refuses each call `key`, passes the other calls on, follows the record, and notes whether a test has hit a guarded key. -/
def watch : Call W π f → Record W π f × Prop → Prog (Call W π f) (fun _ => Option F) (Option F × Record W π f × Prop)
  | .key _, u => .ret (none, u)
  | .test w x, u => .ask (.test w x) fun a => .ret (a, u.1, u.2 ∨ a ≠ none ∧ u.1.Guards w)
  | x, u => .ask x fun a => .ret (a, (step 0 u.1 x).2, u.2)

/-- **The stop at a key.** If no key is given out, a test hits the key of an honest keeper before its release with chance at most
`n δ + m γ`, for `n` parts and `m` tests. -/
def Stop : Prop := ∀ (W F B α : Type) (T f : ℕ) [Fintype W] [Field F] [Fintype F] [Fintype B] [Nonempty B]
  (π : Places T F) (fe : B → F) (δ γ : ℝ) (A : Prog (Call W π f) (fun _ => Option F) α) (n m : ℕ), 2 * f + 1 ≤ T →
  statDist (piece fe) (unif F) ≤ δ → (∀ x, (piece fe x).toReal ≤ γ) → Law.Calls Call.shows A n → Law.Calls Call.tests A m →
  (real W π f fe).Pr ((·.2.2) <$> A.serve watch (⟨fun _ => none, fun _ => ∅⟩, False)) ≤ n * δ + m * γ
end Lock

end Pingo.Seeds
