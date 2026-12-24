import Graupel.Adaptive.Keys.Statement.Claim
import Graupel.Adaptive.Keys.Statement.Clear
import Graupel.Adaptive.Whole.Witness.Spec
import Graupel.Witness.IdealKeygen.Spec
import Graupel.Witness.Tamper.GameSpec
/-! # Graupel under adaptive corruption, after influenced keys: the game can be played and won, and two of its limits are needed

The programs below are adversaries of the game in three stages. The claims tie the game after the dealer to Adaptive.Game,
show what a corruption gives before and after the change, and show that the goal can be reached for both sources. Two
controls vary the game. With T corruptions over all stages in place of T - 1, an adversary with no search forges. If the
change read the form whole, one corruption after it would give such a forgery.

The choice and the change are fixed ones, which read neither the view nor the halves c0. The witnesses for the two premises
on the evaluator are those of Witness/Tamper and Witness/IdealKeygen. An honest run to a signature is shown after the change
that moves nothing alone (Quantum/Witness/StrongAfterSpec). No control takes out the test on errors or the bound on the move of Γ in this game, or lets the adversary pick the
key of two honest parties. MoreSpec has the size of the bounds for the thief and the counts after a change.
The forger with unbounded time is that of Witness/RunSpec. -/
noncomputable section
namespace Graupel.Adaptive.After.Control
export Graupel.Adaptive.Control (History falls lifted loose readKey)
open Classical Finset Function Common Common.Threshold
open Graupel.Control (breaker asks)
open Graupel.Tamper (away)
open Graupel.Tamper.Release (Test Opens Clear)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

abbrev Player (α : Type) := Prog (Call S F T N) (Reply S F T N) α
/-- A program of Adaptive.Game, run in this game. -/
def moves (p : Adaptive.Control.Player F T N α) : Player S F T N α := p.via fun x => call (Sum.inl (Sum.inl x))
/-- Corrupts the parties of C, makes the choice c and the change d, and runs p on the changed table and the replies. -/
def around (C : Finset Party) (c : S.Choice) (d : Change) (p : Table → ByParty (History E) → Adaptive.Control.Player F T N α)
    (y : Given E) : Player S F T N α := do
  let r ← moves S F T N (falls F T N C.toList)
  let b : Option Bodies ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  moves S F T N (p (d.table (fill (b.getD 0) y.1)) r)
/-- The chance that the keys pass the test on errors after the choice c and the change d. -/
def passes (c : S.Choice) (d : Change) : ℝ :=
  ((keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ)).toOuterMeasure {κ | Short (d.moved κ)}).toReal
/-- For the two sources this is the chance of the static games, which Often bounds there. -/
def Passes : Prop := (∀ d, passes dealer () d = Tamper.Control.passes d) ∧ ∀ c d, passes ideal c d = IdealKeygen.Control.passes c d

/-! ## The tie to the game with a dealer -/
/-- The change that moves nothing. -/
def nothing : Change := ⟨0, 0, 0, ⟨0, by simp⟩, false, 0, 0, none⟩
/-- Makes the empty choice and this change at once, and then runs the adversary A of Adaptive.Game. -/
def plain (A : Adaptive.Adversary F T N) : Adversary dealer F T N := around dealer F T N ∅ () nothing fun t _ => A (t, fun _ => none)
/-- At each of the four counts, A keeps its chance up to that of long errors of the dealer, and it gains nothing. -/
def Covers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (A : Adaptive.Adversary F T N),
  let Near (new old : ℝ) := new ≤ old ∧ old ≤ new + 2 ^ (-993 : ℝ)
  (∀ moment, Near (forge dealer F T N moment (plain F T N A)) (Adaptive.forge F T N moment A)) ∧
  Near (forgeBy dealer F T N Clear (plain F T N A)) (forgeClear F T N A) ∧
  (1 ≤ T → Near (forgeBy dealer F T N Opens (plain F T N A)) (forgeUnreleased F T N A))

/-! ## Corruptions before and after the change -/
/-- Party j is asked for a batch, i is corrupted, the choice and the change are made, j is asked again, and j is corrupted. -/
def probe (c : S.Choice) (d : Change) (i j : Party) (t : Task) : Player S F T N (Prop × Option (History E) × Option (History E)) := do
  let ask := call (R := Reply S F T N) (Sum.inl (Sum.inl (Move.step j 0 (.inl (.other (.inl t))))))
  let y ← ask; let r ← call (Sum.inl (Sum.inl (Move.corrupt i)))
  let _ ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  let _ ← ask; let r' ← call (Sum.inl (Sum.inl (Move.corrupt j)))
  pure (y = none, r, r')
/-- The step before the change is refused. The first corruption shows the dealt share, and no key, handle or half c0. After the
change j holds the changed table, the handle, its share plus the named vector, the picked key with i and its dealt keys with
all others, and it begins the batch under this handle. -/
def Served : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N c d i j (t : Task), 3 ≤ T → i ≠ j → T ≤ #t.signers → j ∈ t.signers →
  (∀ k ∈ t.signers, k.val < N) → (Env.random Query.law).Pr (do
    let y ← opening F T N
    let r ← (probe S F T N c d i j t).serve (answer S F T N Opens) ⟨false, false, y.2.1, y.2.2, []⟩
    let dealt (k : Party) : Secrets := (y.2.2.state k : History E).1.secrets; let h := handle F T N d r.2.κ.table
    pure (r.1.1 ∧ (∃ s, r.1.2.1 = some (s, []) ∧ s.secrets = { dealt i with table := fill 0 y.2.1.table, handle := 0, keys := 0 }) ∧
      ∃ s s₀, r.1.2.2 = some (s, [s₀]) ∧ s.secrets.table = r.2.κ.table ∧ s.secrets.handle = h ∧
        s.secrets.share = (dealt j).share + d.shares j ∧ s.secrets.keys i = d.keys (min j i, max j i) ∧
        (∀ k, k ≠ i → s.secrets.keys k = (dealt j).keys k) ∧ ∃ u o x, s.run 0 = .coinCommitted t u (F.hash (.task h t)) o x)) = 1
/-- After corruptions before and after the change, fewer than T in all, the forger with unbounded time wins at each count
exactly if the keys pass the test. It gives up if a corruption is refused, so each of them is served. -/
def Won : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) c d msg, Disjoint C C' → #C + #C' < T →
  let A : Adversary S F T N := around S F T N C c d fun t r => do
    let r' ← falls F T N C'.toList
    (fun f => if (∀ j ∈ C, (r j).isSome) ∧ ∀ j ∈ C', (r' j).isSome then f else { f with sig := Reuse.void }) <$>
      lifted F T N (breaker F T N t.pk msg)
  Bounded F T N A 4 (#C + #C' + 2) ∧ (∀ moment, forge S F T N moment A = passes S c d) ∧ ∀ test, forgeBy S F T N test A = passes S c d
/-- On T or more signers with dealt shares, Opens is the test of Adaptive.Game. After a change their shares of a phase add up to
the phase under the opening key plus an amount that reads the named vectors and the half c1 alone. A last message adds one
entry for each attempt that it answers and that meets the test. -/
def Readings : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (κ : Keys) (g : Config (scheme F T N)),
  let state (g : Config (scheme F T N)) (j : Party) : State E := (g.state j : History E).1
  (∀ (a : Fin (T - 1) → RQ) Z, 1 ≤ T → T ≤ #Z → (∀ j ∈ Z, (state g j).secrets.id = j ∧
      (state g j).secrets.share = ringElement κ.ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k) →
    (∀ p b k v, Opens κ p b k v ↔ Release.Opens (state g) Z p b k v) ∧ ∀ (d : Change) ct,
      ∑ j ∈ Z, phaseShare (state (changed F T N d κ g) j).secrets Z ct = phase κ.ok ct + ct.2 * ∑ j ∈ Z, lagrange Z j • d.shares j) ∧
  ∀ test i r t rid view live v' y notes, (state g i).run r = .told t rid view live → ∀ e,
    e ∈ entries F T N test κ g (.step i r (.inr (.values v'))) (some (.responseShares y, notes)) ↔ ∃ b k v, live b = some k ∧ v' b = some v ∧
      test κ (state g i).secrets b k v ∧ e = (i, r, Release.padInputs F (state g i).secrets (F.hash (.values view v')) b k v)

/-! ## Two variants of the game -/
section
variable (M : Model (scheme F T N)) (move : Change → Keys → Config (scheme F T N) → Config (scheme F T N))
/-- The answers of the game under the model M, where move gives the states after the change. There is no record. -/
def varied : (x : Call S F T N) → Play F T N → Prog Query Query.Ans (Reply S F T N x × Play F T N)
  | .inl (.inl x), s => (fun r => (r.1, { s with g := r.2 })) <$> if s.changed then M.answer x s.g else match x with
      | .step .. => pure (none, s.g)
      | .corrupt i => (fun r => (r.1.map bare, r.2)) <$> M.answer (.corrupt i) s.g
      | x => M.answer x s.g
  | .inl (.inr d), s => pure ((), if s.chosen ∧ ¬ s.changed then { s with changed := true, κ := d.moved s.κ, g := move d s.κ s.g } else s)
  | .inr c, s => answer S F T N Opens (.inr c) s
/-- The chance of a change that passes and a valid signature on a message for which no party was given a request. This goal is
TS-UF-0 at approval. The goals of the claims cannot serve, since T corrupted signers make each message count as signed. -/
def unasked (A : Adversary S F T N) : ℝ := (Env.random Query.law).Pr do
  let y ← opening F T N
  let r ← (A y.1).serve (varied S F T N M move) ⟨false, false, y.2.1, y.2.2, []⟩
  (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> M.unapproved 0 r.1 r.2.g
end
/-- In the real game this goal is reached no more often than the goal at the opening, so the claims bound it. -/
def Weaker : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N),
  unasked S F T N (model F T N) (changed F T N) A ≤ forge S F T N .opened A
/-- Signs with the nonce 0 under the key s1 that y decrypts from the table, or gives up. It makes no search. -/
def signWith (t : Table) (msg : Bytes) (y : Option RQ) : Adaptive.Control.Player F T N (Forgery types) :=
  (⟨⟨t.pk, committee T N⟩, msg, ·⟩) <$> lifted F T N (asks F T N (y.elim (pure Reuse.void) fun y => Reuse.signZero t.pk msg (readKey t y)))
/-- Corrupts C before the change and C' after it, takes the named vectors off the later shares, and joins all shares. -/
def thief (C C' : Finset Party) (c : S.Choice) (d : Change) (msg : Bytes) : Adversary S F T N := around S F T N C c d fun t r => do
  let r' ← falls F T N C'.toList
  signWith F T N t msg (if (∀ j ∈ C, (r j).isSome) ∧ ∀ j ∈ C', (r' j).isSome then some (∑ j ∈ C ∪ C', lagrange (C ∪ C') j •
    if j ∈ C then (r j).elim 0 (·.1.secrets.share) else (r' j).elim 0 (·.1.secrets.share) - d.shares j) else none)
/-- With T corruptions over all stages the thief wins exactly if the keys pass the test. In the real game the T-th corruption
is refused, at whichever stage it comes, and the thief wins at no count. -/
def Steals : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) c d msg, Disjoint C C' → 1 ≤ T → #C + #C' = T →
  let A := thief S F T N C C' c d msg
  unasked S F T N (loose F T N) (changed F T N) A = passes S c d ∧ (∀ moment, forge S F T N moment A = 0) ∧
    (∀ test, forgeBy S F T N test A = 0) ∧ Bounded F T N A 4 (T + 2)
/-- The states after a change that is read in the form whole: each share is the named vector plus a multiple of the opening key. -/
def wholly (d : Change) (κ : Keys) (g : Config (scheme F T N)) : Config (scheme F T N) := let g' := changed F T N d κ g
  { g' with state := fun i => let s : History E := g'.state i
      ({ s.1 with secrets := { s.1.secrets with share := away {j | g.log.Corrupt j} i • ringElement κ.ok + d.shares i } }, s.2) }
/-- If the change were read in this form, then within the limit of T - 1 corruptions one corruption after it would show the
opening key, and an adversary with no search would win exactly if the keys pass the test. -/
def Whole : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (C : Finset Party) j c d msg, j ∉ C → #C + 1 < T →
  unasked S F T N (model F T N) (wholly F T N) (around S F T N C c d fun t _ => do
    let r ← call (Move.corrupt (S := scheme F T N) j)
    signWith F T N t msg (r.map fun (s : History E) => Ring.inverse (away C j) • (s.1.secrets.share - d.shares j))) = passes S c d
end Graupel.Adaptive.After.Control
