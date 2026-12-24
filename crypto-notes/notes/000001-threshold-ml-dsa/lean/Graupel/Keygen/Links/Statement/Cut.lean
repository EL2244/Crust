import Graupel.Keygen.Program.Statement.Fixed
import MoulinUnaided.Statement.EngineApart
/-! # Rounds 0 to 22 when the two sides of a pair hold different keys in a session

The game of MoulinUnaided.Statement.EngineApart from the start of Program.Statement.Fixed, where a key serves one session. The adversary
may cut a side, which is a party with a session and a pair, before that party reads there. The party then reads a random function
of its own. This gives the adversary nothing but one more guess of a tag for each test. A set of sides is any proposition, which the
guard decides at no count, and Made cuts one side at a time. All else is as these two files list it. -/
noncomputable section
namespace Graupel.Keygen.Links.Cut
open Classical Finset Function Common Common.Channels MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α)

/-- The name of a session with a pair, and the session that an input serves. -/
abbrev Session (G : Setup) := Name G × Moulin.Engine.Party G × Moulin.Engine.Party G
def session : Plain G → Session G
  | .inl (.inl (_, i, j, d, _)) => (nameOf d, min i j, max i j) | .inl (.inr (s, i, j)) => (s, min i j, max i j)
  | .inr (i, j, d) => (nameOf d, i, j)
/-- The game that leaves further calls and all streams open, where each stream names its reader. -/
def opened (A : Named.Beside F Γ RX α) : Named.Open K Γ RX Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (Named.host Φ ρ L s K) (Program.Fixed.start L s, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret

/-! ## The game -/
abbrev Sides (G : Setup) := Moulin.Engine.Party G → Session G → Prop
abbrev Cutter (F : Face G) (Γ : Suite G) (α : Type) := Named.Beside F Γ (fun _ : Sides G => Unit) α
/-- The sides that are cut, those that have read, and whether a side was cut after it read. -/
structure Marks (G : Setup) where (cut read : Sides G) (late : Prop)
def marking {O : Type} {RO : O → Type} : (y : O ⊕ Sides G ⊕ Read G) → Marks G →
    Prog (O ⊕ Read G) (Two RO fun _ => Wide.Ans Γ) (Two RO (Two (fun _ => Unit) fun _ => Wide.Ans Γ) y × Marks G)
  | .inl y, T => .ask (.inl y) fun r => .ret (r, T)
  | .inr (.inl p), T => pure ((), ⟨T.cut ⊔ p, T.read, T.late ∨ ∃ i h, p i h ∧ T.read i h⟩)
  | .inr (.inr (i, x)), T => .ask (.inr (i.filter (T.cut · (session x)), x)) fun r =>
      .ret (r, { T with read := fun j h => T.read j h ∨ i = some j ∧ h = session x })
/-- A side that is cut reads under its own name. The adversary wins only if each cut comes before the side reads. -/
def game (A : Cutter F Γ α) : Prog (K.Z ⊕ Read G) (Two K.V fun _ => Wide.Ans Γ) Prop :=
  (fun r => r.1 ∧ ¬ r.2.late) <$> (opened Φ ρ L K A).serve marking ⟨⊥, ⊥, False⟩
def chance (A : Cutter F Γ α) : ℝ := (Env.random K.ν).Pr (aside (fun _ => unif _) (game Φ ρ L K A))

/-! ## The adversary with no cuts -/
/-- The sides that are cut, the party and task of each run, its nonces, and the runs that took their first reply. -/
structure Guard (G : Setup) where
  (cut : Sides G) (runs : List (Moulin.Engine.Party G × Moulin.Engine.Task G)) (nonces : ℕ → Option (Moulin.Engine.Party G → ℕ ⊕ ℕ)) (moved : ℕ → Prop)
/-- In run c, the party is cut from these honest peers. -/
def Guard.alone (w : Guard G) (c : ℕ) (j : Moulin.Engine.Party G) : Prop := ∃ y ∈ w.runs[c]?, ∃ ns ∈ w.nonces c,
  j ∈ (y.2.old ∪ y.2.new).erase y.1 \ G.C ∧ w.cut y.1 ((y.2, ns), min y.1 j, max y.1 j)
/-- Fresh values in place of those for the receivers in T from which the party is cut. -/
def afresh {Q Y : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (w : Guard G) (c : ℕ) (T : Moulin.Engine.Task G → Finset (Moulin.Engine.Party G))
    (l : List Y) : Prog Q R (List Y) := ((w.runs[c]?.elim [] fun y => ((T y.2).erase y.1).sort (· ≤ ·)).zip l).mapM fun y =>
  if w.alone c y.1 then sample (unif Y) else pure y.2
/-- A cut party takes its first reply, with fresh tags and ciphertexts toward these peers, and no later one. -/
def guard : (x : (Move F Γ ⊕ Small Γ) ⊕ Sides G) → Guard G → Apart.Moves F Γ (Two (Asking F Γ) (fun _ => Unit) x × Guard G)
  | .inr p, w => pure ((), { w with cut := w.cut ⊔ p })
  | .inl (.inl (.start j t)), w => (fun r => (r, if r then { w with runs := w.runs ++ [(j, t)] } else w)) <$> Apart.pass (.start j t)
  | .inl (.inl (.begin c ns)), w => (fun r => (r, if r.isSome then { w with nonces := update w.nonces c ns } else w)) <$> Apart.pass (.begin c ns)
  | .inl (.inl (.reply c r held sum tags)), w => if ¬ ∃ j, w.alone c j then
      (fun m => (m, if m.isSome then { w with moved := fun k => w.moved k ∨ k = c } else w)) <$> Apart.pass (.reply c r held sum tags)
    else if w.moved c then pure (none, w) else do
      let some m ← Apart.pass (.reply c r held sum tags) | pure (none, w)
      let ts ← afresh w c (fun t => t.old ∪ t.new) m.tags; let ys ← afresh w c (·.new) m.sealed
      pure (some { m with tags := ts, sealed := ys }, { w with moved := fun k => w.moved k ∨ k = c })
  | .inl (.inl (.pass c v tags)), w => if ∃ j, w.alone c j then pure (none, w) else (·, w) <$> Apart.pass (.pass c v tags)
  | .inl (.inl (.base x)), w => (·, w) <$> Apart.pass (.base x)
  | .inl (.inl (.G x)), w => (·, w) <$> Apart.pass (.G x)
  | .inl (.inl (.key n i j k)), w => (·, w) <$> Apart.pass (.key n i j k)
  | .inl (.inr y), w => .ask (.inr y) fun r => .ret (r, w)
/-- The layer of pads, which draws their streams by side. -/
def padded : (x : (Move F Γ ⊕ Small Γ) ⊕ Sides G) → Book Γ × Sides G →
    Prog (((Move F Γ ⊕ Small Γ) ⊕ Sides G) ⊕ Read G) (Two (Two (Asking F Γ) fun _ => Unit) fun _ => Wide.Ans Γ)
      (Two (Asking F Γ) (fun _ => Unit) x × Book Γ × Sides G)
  | .inl x, b => (fun r => (r.1, r.2, b.2)) <$> (Named.padding Φ x b.1).via fun
      | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (y.1.filter (b.2 · (session y.2)), y.2)) .ret
  | .inr p, b => .ask (.inl (.inr p)) fun r => .ret (r, b.1, b.2 ⊔ p)
/-- The adversary with no cuts. It runs A once, names the pads and guards the runs of cut parties. -/
def guarded (A : Cutter F Γ α) : Asker F Γ α := fun x => Prod.fst <$>
  (aside (fun _ => unif _) (Prod.fst <$> (A x).serve (padded Φ) (.init, ⊥))).serve guard ⟨⊥, [], fun _ => none, fun _ => False⟩

/-! ## Claims -/
/-- The adversary hands n messages to honest parties and makes q calls of G of both kinds at most. Cuts are not counted. -/
structure Asks (A : Cutter F Γ α) (n q : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) n
  hashes : ∀ x, (A x).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q
  tosses : n ≤ G.R
/-- **An adversary that cuts sides gives one in the engine's network.** -/
def Compiles : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Cutter K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → let P := K.after ρ.lay
  chance Φ ρ L P A ≤ (MoulinUnaided.Engine.Shared.game (naming L G) ρ P).chance (Program.Fixed.compileParts L (guarded Φ A)) +
    guesses Γ n q + 256 * n / Fintype.card Γ.Tag
/-- **That adversary makes the same moves or fewer**, for each mark that does not read the pad. -/
def SameMoves : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (A : Cutter F Γ α) (o : Move F Γ ⊕ Small Γ → Bool) m,
  (∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) →
  (∀ x, Law.Calls (Sum.elim o fun _ => false) (A x) m) → ∀ x, Law.Calls o (guarded Φ A x) m
end Graupel.Keygen.Links.Cut
