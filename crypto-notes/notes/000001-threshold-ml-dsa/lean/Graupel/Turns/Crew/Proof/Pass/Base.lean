import Graupel.Turns.Crew.Proof.MasksEntry
import Graupel.Turns.Crew.Proof.WrapsPlan
import Graupel.Turns.Crew.Statement.Pass.Claim
/-! # Graupel by turns, the count at a pass: hosts with the record, the games and the hops -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (map_twice map_then then_map leaves_then)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β γ Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Noted := List Release.Entry
abbrev Host {Q : Type} (R : Q → Type) (σ : Type) := (x : Move (scheme F Z)) → Conf F Z × σ → Prog Q R (x.Reply × Conf F Z × σ)
variable {F Z}
/-- The host h, with the record. -/
def keeping (h : Host F Z R σ) (x : Move (scheme F Z)) (s : (Conf F Z × σ) × Noted) : Prog Q R (x.Reply × (Conf F Z × σ) × Noted) :=
  (fun y => (y.1, y.2, entries F Z s.1.1.state x y.1 ++ s.2)) <$> h x s.1
theorem keeping_via (h : Host F Z R σ) (f : (x : Q) → Prog Q' R' (R x)) (x s) :
    (keeping h x s).via f = keeping (fun x s => (h x s).via f) x s := Hop.via_map ..
/-- A host below the game's code joins its state to the side state. -/
theorem keeping_serve (ora act) (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (x g) (u : σ) (l t) :
    (keeping (hosting F Z ora act) x ((g, u), l)).serve h t = (fun y => ((y.1, (y.2.1.1, y.2.1.2.1), y.2.2), y.2.1.2.2)) <$>
      keeping (hosting F Z (fun z s (v : σ × τ) => (fun y => (y.1.1, y.1.2, y.2)) <$> (ora z s v.1).serve h v.2)
        fun r x s s' v => (fun y => (y.1.1, y.1.2, y.2)) <$> (act r x s s' v.1).serve h v.2) x ((g, u, t), l) := by
  rw [keeping, keeping, Proof.Text.serve_map, hosting_serve, map_twice, map_twice]
/-- A simulation between two hosts holds with the record, if related states give the same entries. -/
theorem keeping_le {g : (z : Q) → R z} {g' : (z : Q') → R' z} {h : Host F Z R σ} {h' : Host F Z R' τ}
    {Rel : Conf F Z × σ → Conf F Z × τ → Prop} (same : ∀ c c', Rel c c' → entries F Z c.1.state = entries F Z c'.1.state)
    (step : ∀ x c c' (G G' : _ → ℝ≥0∞), Rel c c' → (∀ r d d', Rel d d' → G (r, d) ≤ G' (r, d')) →
      avg (fixed g (h x c)) G ≤ avg (fixed g' (h' x c')) G') (x c c') (G G' : _ → ℝ≥0∞) (rel : Rel c.1 c'.1 ∧ c.2 = c'.2)
    (le : ∀ r d d', Rel d.1 d'.1 ∧ d.2 = d'.2 → G (r, d) ≤ G' (r, d')) :
    avg (fixed g (keeping h x c)) G ≤ avg (fixed g' (keeping h' x c')) G' := by
  rw [keeping, keeping, fixed_map, fixed_map, avg_map, avg_map]
  exact step x c.1 c'.1 _ _ rel.1 fun r d d' u => le _ _ _ ⟨u, by rw [same _ _ rel.1, rel.2]⟩
/-- The entries read each party's number, table and share, and the runs that wait for their last round. -/
theorem entries_congr {s s' : Party → State E} (a : ∀ j, ∃ k, (s j).secrets = { (s' j).secrets with keys := k })
    (b : ∀ j r t rid v live, (s j).run r = .told t rid v live ↔ (s' j).run r = .told t rid v live) :
    entries F Z s = entries F Z s' := by
  funext x y
  have o : Release.Opens s = Release.Opens s' := by
    funext S p a' k l
    have e (m ct) : Release.plaintext s S m ct = Release.plaintext s' S m ct :=
      congrArg (fun u => Release.nearest m (coefficients u 0)) (Finset.sum_congr rfl fun j _ => by
        obtain ⟨k, e⟩ := a j; rw [e]; rfl)
    simp only [Release.Opens, e]
  rcases x with _ | ⟨i, r, _ | (_ | _ | _ | _ | _ | _ | v')⟩ | _ | _ <;> try rfl
  rcases y with _ | ⟨_ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), _⟩ <;> try rfl
  obtain ⟨k, e⟩ := a i
  simp only [entries, meeting]
  split
  · next u => rw [(b ..).1 u, o, e]; rfl
  · next u =>
    split
    · next w => exact (u _ _ _ _ ((b ..).2 w)).elim
    · rfl
theorem mem_entries {state : Party → State E} {i r v x n z} :
    z ∈ entries F Z state (.step i r (.inr (.values v))) (some (.other (.responseShares x), n)) ↔
      ∃ t rid view live a k b, (state i).run r = .told t rid view live ∧ live a = some k ∧ v a = some b ∧
        Release.Opens state t.signers (state i).secrets a k b ∧
        z = (i, r, Release.padInputs F.toPrimitives (state i).secrets (F.hash (.values view v)) a k b) := by
  simp only [entries, meeting]
  split
  · next h =>
    simp only [h, List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨fun ⟨a, k, hk, b, hb, o, e⟩ => ⟨_, _, _, _, a, k, b, rfl, hk, hb, o, e.symm⟩,
      fun ⟨_, _, _, _, a, k, b, e', hk, hb, o, e⟩ => by cases e'; exact ⟨a, k, hk, b, hb, o, e.symm⟩⟩
  · next h => exact ⟨nofun, fun ⟨_, _, _, _, _, _, _, e, _⟩ => (h _ _ _ _ e).elim⟩
/-- Means may be compared on the supports alone. -/
theorem avg_within {p : PMF α} {p' : PMF β} {P : α → Prop} {P' : β → Prop} (hp : ∀ a ∈ p.support, P a) (hp' : ∀ b ∈ p'.support, P' b)
    {G : α → ℝ≥0∞} {G' : β → ℝ≥0∞}
    (h : avg p (fun a => if P a then G a else 0) ≤ avg p' fun b => if P' b then G' b else ⊤) : avg p G ≤ avg p' G' :=
  (avg_le_avg fun a m => (if_pos (hp a m)).ge).trans (h.trans (avg_le_avg fun b m => (if_pos (hp' b m)).le))
/-- A move changes no state of a corrupt party. -/
theorem hosting_keeps (ora act) (x) (c : Conf F Z × σ) :
    Leaves (fun y => ∀ j, c.1.log.Corrupt j → y.2.1.state j = c.1.state j) (hosting (R := R) F Z ora act x c) := by
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ _ _ => rfl
  · rw [hosting_step]
    split_ifs with a
    swap; · exact fun _ _ => rfl
    exact leaves_map _ fun y j c => update_of_ne (fun e : j = i => a.1 (e ▸ c)) ..
  · exact fun _ _ => rfl
  · exact x.elim

/-! ## The games -/
variable (F Z)
def gameOf (u : σ) (h : Host F Z Cells.Ans σ) (last : α → (Conf F Z × σ) × Noted → Here Bool) : Game (Given E) (Moves F Z) α :=
  .on Cells.dist ((fun y => (y.1, (y.2, u), [])) <$> opening F Z C oraCell) (keeping h) last
variable (aim : Aim F Z (α × Noted))
def judged (a : α) (g : (Conf F Z × σ) × Noted) : Here Bool := verdict F Z aim (a, g.2) g.1.1.log
abbrev tabledHost (named : Bool) : Host F Z Cells.Ans Unit := hosting F Z (fun z _ u => (·, u) <$> oracles z)
  fun r x s _ u => (·, u) <$> (step Z s r x).via (answers F C named s.secrets)
def tabled (named : Bool) : Game (Given E) (Moves F Z) α := gameOf F Z C () (tabledHost F Z C named) (judged F Z aim)
abbrev guardedHost (guard : Bool) : Host F Z Cells.Ans Late :=
  hosting F Z (Late.answer F C) fun r x s _ => Late.act F Z C guard r x s
def late (guard : Bool) : Game (Given E) (Moves F Z) α := gameOf F Z C Late.start (guardedHost F Z C guard) (judged F Z aim)
def placed : Game (Given E) (Moves F Z) α := gameOf F Z C (Late.start, Ghost.start)
  (hosting F Z (Ghost.answer F C call) fun r x s _ => Ghost.act F Z C call lowCell r x s)
  fun a g => Ghost.last F Z call aim (a, g.2) g.1
/-- The goal reads the log, the record and H alone. -/
def passing : Aim F Z (Forgery types × Noted) := fun y w => do
  pure ((← accepts call 55 y.1.origin.key y.1.msg y.1.sig) ∧ (model F Z).Protects w (strictAt 4) y.1.origin ∧ Unsigned F Z y.2 w y.1)
end Graupel.Turns.Crew.Pass
