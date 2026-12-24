import Ml87.Glaze.Centred.Proof.Plants.FollowsUnder
-- A copy of `Glaze.Centred.Proof.Plants.FollowsCore` at the constants of ML-DSA-87.
/-! # What ties the game to the machine at level 0 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ}

variable (π D) in
/-- The parts of the machine's state that the proof reads. -/
structure Seen where
  (register : Register Γ π) (signed : Texts Γ) (secrets : Party Γ.ρ × Dig → Secrets Γ.ρ) (stored : Party Γ.ρ → Stored D)
  (opened : Dig → Party Γ.ρ → Option (Dig × Run π Γ.ρ)) (count : ℕ) (tossed : Set (Party Γ.ρ × Dig)) (twice : Prop) (owner : Dig × Party Γ.ρ → Option Dig)
def seen (m : Mach π D R) : Seen π D := ⟨m.register, m.signed, m.secrets, m.stored, m.opened, m.count, m.tossed, m.twice, m.owner⟩
abbrev Runs (π : Primitives) (Γ : Setting) := Party Γ.ρ → ℕ → Option (Run π Γ.ρ × Secrets Γ.ρ)
abbrev Openings (Γ : Setting) := List (Party Γ.ρ × (Party Γ.ρ → Dig))
variable (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)
/-- The run `cm` of `i`, with what the party keeps, at a stage and on a name. -/
structure Here (i : Party Γ.ρ) (cm : Dig) (stage : ℕ) (sid : Option Dig) (K : Kept π Γ.ρ) (S : Secrets Γ.ρ) (v : Seen π D) (t : Safe π Γ R₀) : Prop where
  secrets : v.secrets (i, cm) = S
  holds : Holds C z u K (t.1.sec (i, cm))
  stage : (t.1.sec (i, cm)).stage = stage
  rooted : ∀ s ∈ sid, Rooted i K (t.1.sec (i, cm)) s t.2
def stageOf (r : Run π Γ.ρ) : ℕ := if r.round = 2 then 1 else if r.round = 3 then 3 else 4
def sidOf (r : Run π Γ.ρ) : Option Dig := if r.round = 2 then none else some r.sid
def Live (i : Party Γ.ρ) (y : Run π Γ.ρ × Secrets Γ.ρ) (v : Seen π D) (t : Safe π Γ R₀) : Prop := Here C z u i y.1.cm (stageOf y.1) (sidOf y.1) (Kept.of (some y.1)) y.2 v t
/-- The lists on which all honest parties opened. -/
def full (O : Openings Γ) : Finset (Party Γ.ρ → Dig) := {v ∈ (O.map (·.2)).toFinset | ∀ l ∉ C, (l, v) ∈ O}
structure Core (runs : Runs π Γ) (O : Openings Γ) (v : Seen π D) (t : Safe π Γ R₀) : Prop where
  live : ∀ i run y, runs i run = some y → Live C z u i y v t
  apart : ∀ i run run' y y', runs i run = some y → runs i run' = some y' → y.1.cm = y'.1.cm → run = run'
  owner : v.owner = t.1.owner
  tossed : ∀ y, (t.1.sec y).stage ≠ 0 → y ∈ v.tossed
  once : ¬ v.twice
  opened : ∀ sid l y, v.opened sid l = some y → (l, y.2.cms) ∈ O ∧ v.owner (sid, l) ≠ none
  counted : ∃ S ⊆ full C O, #S = v.count ∧ ∀ c ∈ S, ∃ sid, t.2 (.pub (.view c)) = some sid ∧ ∀ l ∉ C, v.opened sid l ≠ none
/-- No other run of `i` has the first digest `cm`. -/
def Away (runs : Runs π Γ) (i : Party Γ.ρ) (cm : Dig) : Prop := ∀ run y, runs i run = some y → y.1.cm ≠ cm
variable {C z u} {runs : Runs π Γ} {O : Openings Γ} {v v' : Seen π D} {t t' : Safe π Γ R₀} {i : Party Γ.ρ} {cm : Dig}
theorem stageOf_ne (r : Run π Γ.ρ) : stageOf r ≠ 0 := by unfold stageOf; split_ifs <;> simp
theorem Here.move {stage sid K S} (h : Here C z u i cm stage sid K S v t) (a : v'.secrets (i, cm) = v.secrets (i, cm)) (b : t'.1.sec (i, cm) = t.1.sec (i, cm))
    (c : Le t.2 t'.2) : Here C z u i cm stage sid K S v' t' :=
  ⟨a.trans h.secrets, b ▸ h.holds, b ▸ h.stage, fun s e => b ▸ ⟨(h.rooted s e).1, fun j => c _ _ ((h.rooted s e).2 j)⟩⟩
theorem Core.change (h : Core C z u runs O v t) (keep : ∀ i run y, runs i run = some y → v'.secrets (i, y.1.cm) = v.secrets (i, y.1.cm) ∧ t'.1.sec (i, y.1.cm) = t.1.sec (i, y.1.cm))
    (le : Le t.2 t'.2) (owner : v'.owner = t'.1.owner) (more : ∀ y, v.owner y ≠ none → v'.owner y ≠ none) (tossed : ∀ y, (t'.1.sec y).stage ≠ 0 → y ∈ v'.tossed)
    (once : ¬ v'.twice) (opened : v'.opened = v.opened) (count : v'.count = v.count) : Core C z u runs O v' t' := by
  obtain ⟨S, a, b, c⟩ := h.counted
  exact ⟨fun i run y e => (h.live i run y e).move (keep i run y e).1 (keep i run y e).2 le, h.apart, owner, tossed, once,
    fun sid l y e => let k := h.opened sid l y (opened ▸ e); ⟨k.1, more _ k.2⟩, S, a, count ▸ b, fun x m => let ⟨sid, d, e⟩ := c x m; ⟨sid, le _ _ d, opened ▸ e⟩⟩
/-- A change at the run `cm` of `i` alone. -/
theorem Core.at (h : Core C z u runs O v t) (away : Away runs i cm) {s} (sec : t'.1.sec = update t.1.sec (i, cm) s) (secrets : ∀ y ≠ (i, cm), v'.secrets y = v.secrets y)
    (le : Le t.2 t'.2) (owner : v'.owner = t'.1.owner) (more : ∀ y, v.owner y ≠ none → v'.owner y ≠ none) (mem : (i, cm) ∈ v'.tossed) (tossed : v.tossed ⊆ v'.tossed)
    (once : ¬ v'.twice) (opened : v'.opened = v.opened) (count : v'.count = v.count) : Core C z u runs O v' t' := by
  have ne (l run y) (e : runs l run = some y) : (l, y.1.cm) ≠ (i, cm) := fun c => by cases c; exact away run y e rfl
  refine h.change (fun l run y e => ⟨secrets _ (ne l run y e), by rw [sec, update_of_ne (ne l run y e)]⟩) le owner more (fun y a => ?_) once opened count
  by_cases c : y = (i, cm)
  · exact c ▸ mem
  · rw [sec, update_of_ne c] at a; exact tossed (h.tossed y a)
theorem Core.clear (h : Core C z u runs O v t) (run : ℕ) : Core C z u (update runs i (update (runs i) run none)) O v t ∧
    ∀ y, runs i run = some y → Away (update runs i (update (runs i) run none)) i y.1.cm := by
  have old {l k y} (e : update runs i (update (runs i) run none) l k = some y) : runs l k = some y ∧ (l = i → k ≠ run) := by
    by_cases a : l = i
    · subst a
      rw [update_self] at e
      by_cases b : k = run
      · subst b; simp at e
      · exact ⟨by rwa [update_of_ne b] at e, fun _ => b⟩
    · exact ⟨by rwa [update_of_ne a] at e, fun c => absurd c a⟩
  exact ⟨{ h with live := fun l k y e => h.live l k y (old e).1, apart := fun l k k' y y' e e' => h.apart l k k' y y' (old e).1 (old e').1 },
    fun y e k y' e' c => (old e').2 rfl (h.apart i k run y' y (old e').1 e c)⟩
theorem Core.fill (h : Core C z u runs O v t) (run : ℕ) {x} (new : ∀ y ∈ x, Away runs i y.1.cm ∧ Live C z u i y v t) :
    Core C z u (update runs i (update (runs i) run x)) O v t := by
  have old {l k y} (e : update runs i (update (runs i) run x) l k = some y) : runs l k = some y ∨ l = i ∧ k = run ∧ x = some y := by
    by_cases a : l = i
    · subst a
      rw [update_self] at e
      by_cases b : k = run
      · subst b; exact .inr ⟨rfl, rfl, by simpa using e⟩
      · exact .inl (by rwa [update_of_ne b] at e)
    · exact .inl (by rwa [update_of_ne a] at e)
  refine { h with live := fun l k y e => ?_, apart := fun l k k' y y' e e' c => ?_ }
  · obtain a | ⟨rfl, -, a⟩ := old e
    exacts [h.live l k y a, (new y a).2]
  · obtain a | ⟨rfl, rfl, a⟩ := old e <;> obtain b | ⟨b₁, rfl, b⟩ := old e'
    exacts [h.apart l k k' y y' a b c, ((new y' b).1 k y (b₁ ▸ a) c).elim, ((new y a).1 k' y' b c.symm).elim, rfl]
theorem full_mono (x) : full C O ⊆ full C (x :: O) := fun c m => by
  simp only [full, mem_filter, List.mem_toFinset, List.map_cons, List.mem_cons] at m ⊢
  exact ⟨.inr m.1, fun l hl => .inr (m.2 l hl)⟩
theorem Core.more (h : Core C z u runs O v t) (x) : Core C z u runs (x :: O) v t :=
  let ⟨S, a, b⟩ := h.counted
  { h with opened := fun sid l y e => ⟨List.mem_cons_of_mem _ (h.opened sid l y e).1, (h.opened sid l y e).2⟩, counted := ⟨S, a.trans (full_mono x), b⟩ }
/-- A coin opens. A list that is now full is new. -/
theorem Core.opens (h : Core C z u runs O v t) (hi : i ∉ C) {r : Run π Γ.ρ} {c} (fresh : v.opened r.sid i = none) (own : v.owner (r.sid, i) ≠ none)
    (view : t.2 (.pub (.view r.cms)) = some r.sid) : let op := update v.opened r.sid (update (v.opened r.sid) i (some (c, r)))
    Core C z u runs ((i, r.cms) :: O) { v with opened := op } t ∧ ((∀ l ∉ C, ∃ y ∈ op r.sid l, y.2.cms = r.cms) →
      v.count < #(full C ((i, r.cms) :: O)) ∧ Core C z u runs ((i, r.cms) :: O) { v with opened := op, count := v.count + 1 } t) := by
  intro op
  have old {sid l y} (e : op sid l = some y) : v.opened sid l = some y ∨ sid = r.sid ∧ l = i ∧ y = (c, r) := by
    by_cases a : sid = r.sid
    · subst a
      simp only [op, update_self] at e
      by_cases b : l = i
      · subst b; exact .inr ⟨rfl, rfl, by simpa using e.symm⟩
      · exact .inl (by rwa [update_of_ne b] at e)
    · exact .inl (by simpa only [op, update_of_ne a] using e)
  have stay {sid l} (e : v.opened sid l ≠ none) : op sid l ≠ none := by
    by_cases a : sid = r.sid
    · subst a; by_cases b : l = i
      · subst b; simp [op]
      · simpa [op, update_of_ne b] using e
    · simpa [op, update_of_ne a] using e
  have opened (sid l y) (e : op sid l = some y) : (l, y.2.cms) ∈ (i, r.cms) :: O ∧ v.owner (sid, l) ≠ none := by
    obtain a | ⟨rfl, rfl, rfl⟩ := old e
    exacts [(h.more _).opened sid l y a, ⟨List.mem_cons_self, own⟩]
  obtain ⟨S, a, b, d⟩ := h.counted
  have d' (x) (m : x ∈ S) : ∃ sid, t.2 (.pub (.view x)) = some sid ∧ ∀ l ∉ C, op sid l ≠ none := let ⟨sid, e, f⟩ := d x m; ⟨sid, e, fun l hl => stay (f l hl)⟩
  refine ⟨{ h with live := fun i k y e => (h.live i k y e).move rfl rfl (.refl _), opened, counted := ⟨S, a.trans (full_mono _), b, d'⟩ }, fun all => ?_⟩
  have new : r.cms ∉ S := fun m => let ⟨sid, e, f⟩ := d _ m; f i hi (Option.some.inj (e.symm.trans view) ▸ fresh)
  have sub : insert r.cms S ⊆ full C ((i, r.cms) :: O) := insert_subset (by
    simp only [full, mem_filter, List.mem_toFinset, List.map_cons, List.mem_cons_self, true_and]
    exact fun l hl => let ⟨y, e, f⟩ := all l hl; f ▸ (opened _ l y e).1) (a.trans (full_mono _))
  have card : #(insert r.cms S) = v.count + 1 := by rw [card_insert_of_notMem new, b]
  refine ⟨card.ge.trans (card_le_card sub), { h with live := fun i k y e => (h.live i k y e).move rfl rfl (.refl _), opened, counted := ⟨_, sub, card, fun x m => ?_⟩ }⟩
  obtain rfl | m := mem_insert.1 m
  exacts [⟨_, view, fun l hl => let ⟨y, e, _⟩ := all l hl; by simp [show op r.sid l = some y from e]⟩, d' x m]

end Glaze.Game.Generated.Plants.Follow
