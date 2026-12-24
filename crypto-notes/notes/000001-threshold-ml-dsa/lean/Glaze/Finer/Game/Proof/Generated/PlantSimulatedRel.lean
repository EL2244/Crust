import Glaze.Finer.Game.Proof.Generated.PlantSimulatedTools
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedRel` for cells of 11 bits and more signers.
/-! # What ties the last level to the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing
variable {Γ : Setting} {R : ℕ} (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ)

def own (d : Deal Γ.ρ) (i : Party Γ.ρ) : Deal Γ.ρ := ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩
def blank (z : Board Γ) : Board Γ := { z with coins := fun _ => {} }
def lab (m : Mach Γ R) : Lab Γ R := { m.toLab with board := blank m.board }
def secs (m : Mach Γ R) (p : Party Γ.ρ × ℕ) : Secrets Γ.ρ := { seeds := (m.secrets p).seeds }
abbrev Plays (Γ : Setting) (R : ℕ) := Fin R → Option (Config (scheme₃ Γ))
/-- The identifier that the openings `p` give. -/
def target (m : Mach Γ R) (v : Entries Γ.ρ) (p : Party Γ.ρ → Part) : Ident Γ.ρ :=
  let y := (m.echo v).elim 0 (·.2) + ∑ l ∈ Cᶜ, trim Γ.ρ (p l)
  ⟨v, (m.seed v).1, ((m.seed v).2, y.2 - image (m.seed v).2.2 (centredPair y.1)), y.1⟩
def Named (m : Mach Γ R) (x : Ident Γ.ρ) : Prop := ∃ p, m.parts x.first = some p ∧ x = target C m x.first p
/-- The game under the deal `d` holds what the machine holds under the key `x`. -/
structure Match (m : Mach Γ R) (x : Ident Γ.ρ) (d : Drawn Γ.ρ) (c : Config (scheme₃ Γ)) : Prop where
  pub : c.log.pub.1 = x.k
  events : c.log.events = m.logs x ++ corrupts C
  shared : c.shared = m.board.coins x
  state : ∀ i ∉ C, ∃ u, c.state i = reset u ((m.keys i x).getD ((dealt x.k d.2.1 d.2.2 i, fun _ => none), 0, fun _ => none))
structure Ties (X : Fin R → Full Γ) (m : Mach Γ R) (g : Plays Γ R) : Prop where
  number : ∀ v r, m.number v = some r → r < m.count ∧ (∀ v', m.number v' = some r → v' = v) ∧
    ∃ salt, m.table (.salt v (m.coins v)) = some (salt, (X r).1.1.1) ∧ m.table (.matrix (X r).1.1.1) = some (X r).1.1.2
  owner : ∀ v i run, m.owner (v, i) = some run → m.sent (i, run) ≠ none ∧ ∀ v', m.owner (v', i) = some run → v' = v
  seeds : ∀ p, m.sent p = none → (m.secrets p).seeds = fun _ => none
  made : ∀ v i, m.made (v, i) ≠ none → ∃ r run, m.number v = some r ∧ (m.seed v).2 = (X r).1.1 ∧ m.owner (v, i) = some run ∧
    (m.secrets (i, run)).key = own (X r).1.2.1 i ∧ (m.secrets (i, run)).pair = fun l => (X r).1.2.2 (min i l) (max i l)
  early : ∀ v, m.parts v = none → m.echo v = none ∧ ∀ l, m.shown (v, l) = none
  late : ∀ v p, m.parts v = some p → m.echo v ≠ none ∧ (∀ l ∉ C, m.made (v, l) ≠ none) ∧ ∀ l q, m.shown (v, l) = some q → q = p l
  idle : ∀ x, m.parts x.first = none → m.logs x = [] ∧ m.board.coins x = {}
  keys : ∀ i x, ((i, x) ∈ m.loaded ↔ m.keys i x ≠ none) ∧ (m.keys i x ≠ none → m.board.Certified x ∧ Named C m x)
  plain : ∀ x, Plain (m.logs x)
  passed : ∀ i x, (i, x) ∈ m.passed → ∃ r, m.number x.first = some r ∧ Clear Γ.Δ test (X r).1.2.1 i
  free : ∀ r, g r ≠ none → ∃ v, m.number v = some r ∧ m.parts v ≠ none
  tied : ∀ x r, Named C m x → m.number x.first = some r → ∃ c, g r = some c ∧ Match C m x (X r).1 c
def After {α : Type} (X : Fin R → Full Γ) (a : α × Mach Γ R) (b : (α × Desk Γ R) × Plays Γ R) : Prop :=
  a.2.stop ∨ a.1 = b.1.1 ∧ b.1.2 = (secs a.2, lab a.2) ∧ Ties test C X a.2 b.2
def offers (X : Fin R → Full Γ) : (x : Offer Γ R) → Plays Γ R → OnHash Γ (x.Reply × Plays Γ R) := offering test C n Qr fun r => (X r).1
/-- One call that comes in order. -/
def Turn (X : Fin R → Full Γ) (y : Inner Γ) : Prop := ∀ m g, Ties test C X m g → m.Allows C n Qr R₀ y →
  Side (After test C X) (machine test C n Qr R₀ 5 X y m)
    ((feign test C (fun r => early C (X r).1) y (secs m, lab m)).serve (offers test C n Qr X) g)
/-- Salts and matrices stay in the table. -/
def Lasts (T T' : Tab (Ora₅.Ans (ρ := Γ.ρ))) : Prop :=
  (∀ v c a, T (.salt v c) = some a → T' (.salt v c) = some a) ∧ ∀ rho a, T (.matrix rho) = some a → T' (.matrix rho) = some a
/-- Only tables, signatures and channels have changed. -/
def Frame (m m' : Mach Γ R) : Prop := ∃ T s ml mk d,
  m' = { m with table := T, board := { m.board with signed := s, mail := ml, masks := mk }, hidden := d } ∧
  Lasts m.table T ∧ ∀ l, m.board.signed l ⊆ s l
def Low {α : Type} (m : Mach Γ R) (g : Plays Γ R) (a : α × Mach Γ R) (b : (α × Lab Γ R) × Plays Γ R) : Prop :=
  a.1 = b.1.1 ∧ b.1.2 = lab a.2 ∧ b.2 = g ∧ Frame m a.2

variable {test C n Qr R₀} {X : Fin R → Full Γ} {m m' m'' : Mach Γ R} {g : Plays Γ R}
theorem Lasts.refl (T : Tab (Ora₅.Ans (ρ := Γ.ρ))) : Lasts T T := ⟨fun _ _ _ => id, fun _ _ => id⟩
theorem Lasts.put {T : Tab (Ora₅.Ans (ρ := Γ.ρ))} {z} (h : T z = none ∨ z matches .coin .. | .commit ..) (a) : Lasts T (update T z a) := by
  refine ⟨fun v c b e => (update_of_ne ?_ ..).trans e, fun rho b e => (update_of_ne ?_ ..).trans e⟩ <;> rintro rfl <;> simp_all
theorem Frame.refl (m : Mach Γ R) : Frame m m := ⟨_, _, _, _, _, rfl, .refl _, fun _ => le_rfl⟩
theorem Frame.trans (h : Frame m m') (h' : Frame m' m'') : Frame m m'' := by
  obtain ⟨T, s, ml, mk, d, rfl, a, b⟩ := h
  obtain ⟨T', s', ml', mk', d', rfl, a', b'⟩ := h'
  exact ⟨T', s', ml', mk', d', rfl, ⟨fun v c x e => a'.1 v c x (a.1 v c x e), fun r x e => a'.2 r x (a.2 r x e)⟩, fun l => (b l).trans (b' l)⟩
theorem Ties.frame (h : Ties test C X m g) (f : Frame m m') : Ties test C X m' g := by
  obtain ⟨T, s, ml, mk, d, rfl, a, b⟩ := f
  exact { h with
    number := fun v r e => let ⟨x, y, salt, z, w⟩ := h.number v r e; ⟨x, y, salt, a.1 _ _ _ z, a.2 _ _ w⟩
    keys := fun i x => ⟨(h.keys i x).1, fun e => ⟨fun l => b l (((h.keys i x).2 e).1 l), ((h.keys i x).2 e).2⟩⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem Ties.named (h : Ties test C X m g) {i x} (hi : i ∉ C) (s : m.Settled C x) : Named C m x := by
  cases e : m.parts x.first with
  | none => exact (s.1 i hi ((h.early _ e).2 i)).elim
  | some p =>
    refine ⟨p, e, s.2.trans ?_⟩
    have : ∑ l ∈ Cᶜ, trim Γ.ρ ((m.shown (x.first, l)).getD 0) = ∑ l ∈ Cᶜ, trim Γ.ρ (p l) := sum_congr rfl fun l hl => by
      obtain ⟨q, c⟩ := Option.ne_none_iff_exists'.1 (s.1 l (mem_compl.1 hl))
      rw [c, (h.late _ p e).2.2 l q c]; rfl
    simp only [Mach.ident, target, this]
theorem Ties.game (h : Ties test C X m g) {i x} (hi : i ∉ C) (s : Named C m x) :
    ∃ r c, m.number x.first = some r ∧ g r = some c ∧ Match C m x (X r).1 c := by
  obtain ⟨p, e, -⟩ := id s
  obtain ⟨r, -, a, -⟩ := h.made _ i ((h.late _ p e).2.1 i hi)
  obtain ⟨c, b⟩ := h.tied x r s a
  exact ⟨r, c, a, b⟩
theorem Named.unique {x x'} (h : Named C m x) (h' : Named C m x') (e : x'.first = x.first) : x' = x := by
  obtain ⟨p, a, b⟩ := h; obtain ⟨p', a', b'⟩ := h'
  rw [e, a] at a'; cases a'; rw [b', e, ← b]

/-! ## Calls of tables, signatures and channels -/
theorem board_serve {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} (k : (x : Q) → σ → Prog Q' A' (A x × σ)) (bad c) (x : Ask₅ Γ) (z s) :
    (board bad c x z).serve k s = (·, s) <$> board bad c x z := by
  cases x with
  | mask v l =>
    cases c; · rfl
    simp only [board, Option.elim_some, cell]; generalize z.masks (v, _) = o; cases o <;> rfl
  | coins x y => simp only [board]; split <;> rfl
  | _ => rfl
theorem board_blank {Q : Type} {A : Q → Type} (bad c) {x : Ask₅ Γ} (h : ¬ x matches .coins ..) (z) :
    (board bad c x (blank z) : Prog Q A _) = (fun r => (r.1, blank r.2)) <$> board bad c x z := by
  cases x with
  | sign x => cases c <;> rfl
  | send v U l s => simp only [board]; split <;> rfl
  | mask v l =>
    cases c; · rfl
    simp only [board, Option.elim_some, Functor.map_map]; rfl
  | coins x y => exact (h rfl).elim
  | _ => rfl
theorem board_leaves {Q : Type} {A : Q → Type} (bad c) {x : Ask₅ Γ} (h : ¬ x matches .coins ..) (z) :
    Leaves (fun r => ∃ s ml mk, r.2 = { z with signed := s, mail := ml, masks := mk } ∧ ∀ l, z.signed l ⊆ s l) (board bad c x z : Prog Q A _) := by
  have same : ∃ s ml mk, z = { z with signed := s, mail := ml, masks := mk } ∧ ∀ l, z.signed l ⊆ s l := ⟨_, _, _, rfl, fun _ => le_rfl⟩
  cases x with
  | sign x =>
    cases c; · exact same
    refine ⟨_, _, _, rfl, fun l => ?_⟩
    rw [update_apply]; split
    · next e => exact e ▸ Set.subset_insert ..
    · rfl
  | send v U l s => simp only [board]; split; exacts [⟨_, _, _, rfl, fun _ => le_rfl⟩, same]
  | mask v l =>
    cases c; · exact same
    exact leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ⟨_, _, _, rfl, fun _ => le_rfl⟩
  | coins x y => exact (h rfl).elim
  | _ => exact same
theorem ask_side (c hon) {x : Ask₅ Γ} (h : ¬ x matches .coins ..) (m : Mach Γ R) (g) :
    Side (Low m g) (m.ask C c x) ((below₅ C c hon (.inr x) (lab m)).serve (offers test C n Qr X) g) := by
  have : below₅ C c hon (.inr x) (lab m) = (fun r => (r.1, { lab m with board := r.2 })) <$> board (· ∈ C) c x (blank m.board) := by
    cases x <;> first | rfl | exact (h rfl).elim
  rw [this, serve_map, board_serve, board_blank _ _ h]
  simp only [Functor.map_map]
  refine .maps (board_leaves _ c h m.board) ?_
  rintro ⟨a, _⟩ ⟨s, ml, mk, rfl, e⟩
  exact ⟨rfl, rfl, rfl, _, s, ml, mk, _, rfl, .refl _, e⟩
theorem read_side {z : Ora₅ Γ.ρ} (m : Mach Γ R) (g) : Side (Low m g) (m.read z) (Prog.serve (offers test C n Qr X)
    ((m.table z).elim ((fun v => (v, { lab m with table := update m.table z (some v) })) <$> sample z.law) fun v => pure (v, lab m)) g) := by
  unfold Mach.read
  cases e : m.table z with
  | none => exact .both _ fun a _ => .ret ⟨rfl, rfl, rfl, _, _, _, _, _, rfl, .put (.inl e) _, fun _ => le_rfl⟩
  | some a => exact .ret ⟨rfl, rfl, rfl, .refl _⟩
theorem ora_side (c) {hon : Prop} {z : Ora₅ Γ.ρ} (h : hon → ¬ z matches .digest ..) (m : Mach Γ R) (g) :
    Side (Low m g) (m.read z) ((below₅ C c hon (.inl (.inr z)) (lab m)).serve (offers test C n Qr X) g) := by
  cases z with
  | digest v U s => simp only [below₅]; rw [if_neg fun e => h e.1 rfl]; exact read_side m g
  | _ => exact read_side m g
theorem digest_side (i v v' U s) (m : Mach Γ R) (g) : Side (Low m g) (low C 5 i v' (.inl (.inr (.digest v U s))) m)
    ((below₅ C (some i) True (.inl (.inr (.digest v U s))) (lab m)).serve (offers test C n Qr X) g) := by
  simp only [below₅, low, true_and, show 3 ≤ 5 by decide]; split
  · rw [show (lab m).hidden = m.hidden from rfl, cell, cell]
    cases m.hidden (v, U)
    · exact .both _ fun a _ => .ret ⟨rfl, rfl, rfl, _, _, _, _, _, rfl, .refl _, fun _ => le_rfl⟩
    · exact .ret ⟨rfl, rfl, rfl, .refl _⟩
  · exact read_side (z := .digest v U s) m g

end Glaze.Game.Generated.Plant.Simulating
