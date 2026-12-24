import Glaze.Game.Proof.RimeKeys.SimulatedBase
/-! # What ties the last level to the simulator -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
variable {Γ : Setting} {R : ℕ} (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (runs : Party Γ.ρ → ℕ)

abbrev Keys (Γ : Setting) := Dig × Party Γ.ρ × Party Γ.ρ → Option B32
def lab (m : Mach Γ R) (κ : Keys Γ) : Lab Γ R := { m.toLab with board := ⟨m.board.signed, κ, fun _ => {}⟩ }
def secs (m : Mach Γ R) (p : Party Γ.ρ × ℕ) : Secrets := { coin := m.coin p, op := m.op p }
/-- The tables agree where a corrupt party reads. -/
def Agree (κ κ' : Keys Γ) : Prop := ∀ s a b, a ≤ b → a ∈ C ∨ b ∈ C → κ (s, a, b) = κ' (s, a, b)
abbrev Plays (Γ : Setting) (R : ℕ) := Fin R → Option (Config (scheme₃ Γ))
/-- The game under the draws `d` holds what the machine holds under the data `x`. -/
structure Match (m : Mach Γ R) (x : Data Γ.ρ) (d : Drawn Γ.ρ) (c : Config (scheme₃ Γ)) : Prop where
  pub : c.log.pub.1 = x.k
  events : ∃ l, c.log.events = l ++ corrupts C ∧ Thins (m.logs x) l
  shared : c.shared = m.board.coins x
  state : ∀ i ∉ C, ∃ u, c.state i = reset u ((m.merged (i, x)).getD ((dealt x.k d.2.1 d.2.2 i, fun _ => none), 0, fun _ => none))
/-- The tables hold matrix and pair keys of `x` for the view `v`. -/
def Planted (m : Mach Γ R) (v : Entries Γ.ρ) (x : Made Γ.ρ) (salt : Dig) : Prop := m.table (.salt v (m.coins v)) = some (salt, x.1.1) ∧
  m.table (.matrix x.1.1) = some x.1.2 ∧ ∀ a b, a ≤ b → m.board.keys (salt, a, b) = some (x.2.2 a b)
/-- The game at the shift. -/
def outset (x : Made Γ.ρ) (w : Pair) : Config (scheme₃ Γ) := ⟨⟨(begun₃ x.drawn w).1, corrupts C⟩, (begun₃ x.drawn w).2.1, {}⟩
structure Ties (X : Fin R → Made Γ.ρ) (m : Mach Γ R) (g : Plays Γ R) : Prop where
  number : ∀ v r, m.number v = some r → r < m.count ∧ (∀ v', m.number v' = some r → v' = v) ∧ m.owner (v, j) ≠ none ∧ ∃ salt, Planted m v (X r) salt
  owner : ∀ v i run, m.owner (v, i) = some run → m.sent (i, run) ≠ none ∧ ∀ v', m.owner (v', i) = some run → v' = v
  fresh : ∀ p, m.sent p = none → m.op p = 0
  made : ∀ v i t h, m.made (v, i) = some (t, h) → ∃ r run, m.number v = some r ∧ m.owner (v, i) = some run ∧ (m.seed v).2 = (X r).1 ∧
    Planted m v (X r) (m.seed v).1 ∧ (h ≠ none → (X r).2.1 i = some (m.piece (i, run)))
  shown : ∀ v i, (v, i) ∈ m.shown → ∃ t h, m.made (v, i) = some (t, some h)
  boxes : ∀ i x s, m.boxes (i, x) = some s → (x.first, i) ∈ m.shown ∧
    ∃ r, m.number x.first = some r ∧ (X r).2.1 i = some s ∧ Planted m x.first (X r) x.salt
  once : ∀ x x', m.boxes (j, x) ≠ none → m.boxes (j, x') ≠ none → x'.first = x.first → x' = x
  idle : ∀ x, m.boxes (j, x) = none → m.logs x = [] ∧ m.board.coins x = {} ∧ ∀ i, m.merged (i, x) = none
  loaded : ∀ i x p, (i, x, p) ∈ m.loaded → m.merged (i, x) ≠ none ∧ m.board.Certified x ∧ m.boxes (j, x) ≠ none
  plain : ∀ x, Plain (m.logs x)
  free : ∀ r, g r ≠ none → ∃ v, m.number v = some r ∧ (v, j) ∈ m.shown
  opened : ∀ v r, (v, j) ∈ m.shown → m.number v = some r → (∀ x : Data Γ.ρ, x.first = v → m.boxes (j, x) = none) → ∃ e w, m.echo v = some e ∧
    g r = some (outset C (X r) w) ∧ (begun₃ (X r).drawn w).1.1 = ((X r).1, image (X r).1.2 (((X r).2.1 j).getD 0) + ∑ l ∈ univ.erase j, e.2 l)
  tied : ∀ x r, m.boxes (j, x) ≠ none → m.number x.first = some r → ∃ c, g r = some c ∧ Match C m x (X r).drawn c
def After {α : Type} (X : Fin R → Made Γ.ρ) (a : α × Mach Γ R) (b : (α × Desk Γ R) × Plays Γ R) : Prop :=
  a.2.stop ∨ a.1 = b.1.1 ∧ (∃ κ, b.1.2 = (secs a.2, lab a.2 κ) ∧ Agree C κ a.2.board.keys) ∧ Ties C j X a.2 b.2
def offers (X : Fin R → Made Γ.ρ) : (x : Offer Γ R) → Plays Γ R → OnHash Γ (x.Reply × Plays Γ R) :=
  offering (fun _ => True) C n Qr fun r => (X r).drawn
/-- One call that comes in order. -/
def Turn (X : Fin R → Made Γ.ρ) (y : Inner Γ) : Prop := ∀ m κ g, Ties C j X m g → Agree C κ m.board.keys → m.Allows C j n Qr runs y →
  Side (After C j X) (machine test C j n Qr runs 4 X y m)
    ((feign test C j (fun r => shown C j (X r)) y (secs m, lab m κ)).serve (offers C n Qr X) g)
/-- Salts and matrices stay in the table. -/
def Lasts (T T' : Tab (Ora₇.Ans (ρ := Γ.ρ))) : Prop :=
  (∀ v c a, T (.salt v c) = some a → T' (.salt v c) = some a) ∧ ∀ rho a, T (.matrix rho) = some a → T' (.matrix rho) = some a
/-- Only tables and signatures have changed. -/
def Frame (m m' : Mach Γ R) : Prop := ∃ T s k, m' = { m with table := T, board := { m.board with signed := s, keys := k } } ∧
  Lasts m.table T ∧ (∀ l, m.board.signed l ⊆ s l) ∧ ∀ z a, m.board.keys z = some a → k z = some a
def Low {α : Type} (m : Mach Γ R) (g : Plays Γ R) (a : α × Mach Γ R) (b : (α × Lab Γ R) × Plays Γ R) : Prop :=
  a.1 = b.1.1 ∧ (∃ κ, b.1.2 = lab a.2 κ ∧ Agree C κ a.2.board.keys) ∧ b.2 = g ∧ Frame m a.2

variable {test C j n Qr runs} {X : Fin R → Made Γ.ρ} {m m' : Mach Γ R} {g : Plays Γ R} {κ : Keys Γ}
theorem Lasts.refl (T : Tab (Ora₇.Ans (ρ := Γ.ρ))) : Lasts T T := ⟨fun _ _ _ => id, fun _ _ => id⟩
theorem Lasts.put {T : Tab (Ora₇.Ans (ρ := Γ.ρ))} {z} (h : T z = none ∨ z matches .coin .. | .pad ..) (a) : Lasts T (update T z a) := by
  refine ⟨fun v c b e => (update_of_ne ?_ ..).trans e, fun rho b e => (update_of_ne ?_ ..).trans e⟩ <;> rintro rfl <;> simp_all
theorem Frame.refl (m : Mach Γ R) : Frame m m := ⟨_, _, _, rfl, .refl _, fun _ => le_rfl, fun _ _ => id⟩
theorem Frame.secs (f : Frame m m') : secs m' = secs m := by obtain ⟨_, _, _, rfl, -⟩ := f; rfl
theorem Ties.frame (h : Ties C j X m g) (f : Frame m m') : Ties C j X m' g := by
  obtain ⟨T, s, k, rfl, a, b, c⟩ := f
  have p {v x salt} (e : Planted m v x salt) : Planted { m with table := T, board := { m.board with signed := s, keys := k } } v x salt :=
    ⟨a.1 _ _ _ e.1, a.2 _ _ e.2.1, fun y z l => c _ _ (e.2.2 y z l)⟩
  exact { h with
    number := fun v r e => let ⟨x, y, z, salt, w⟩ := h.number v r e; ⟨x, y, z, salt, p w⟩
    made := fun v i t y e => let ⟨r, run, x, y, z, w, u⟩ := h.made v i t y e; ⟨r, run, x, y, z, p w, u⟩
    boxes := fun i x y e => let ⟨u, r, x, y, z⟩ := h.boxes i x y e; ⟨u, r, x, y, p z⟩
    loaded := fun i x q e => let ⟨u, y, z⟩ := h.loaded i x q e; ⟨u, fun l => b l (y l), z⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem Ties.write (h : Ties C j X m g) {z : Ora₇ Γ.ρ} (e : z matches .coin .. | .pad ..) (a) : Ties C j X (m.write z a) g :=
  h.frame ⟨_, _, _, rfl, .put (.inr e) _, fun _ => le_rfl, fun _ _ => id⟩
theorem Ties.game (h : Ties C j X m g) {x} (s : m.boxes (j, x) ≠ none) :
    ∃ r c, m.number x.first = some r ∧ (X r).2.1 j ≠ none ∧ g r = some c ∧ Match C m x (X r).drawn c := by
  obtain ⟨p, e⟩ := Option.ne_none_iff_exists'.1 s
  obtain ⟨-, r, a, b, -⟩ := h.boxes j x p e
  obtain ⟨c, d⟩ := h.tied x r s a
  exact ⟨r, c, a, by rw [b]; nofun, d⟩

/-! ## Calls of tables and signatures -/
theorem cell_eq {M : Type → Type 1} [Monad M] {ι β : Type} [DecidableEq ι] (t : ι → Option β) (i) (p : M β) :
    cell t i p = (t i).elim ((fun a => (a, update t i (some a))) <$> p) fun a => pure (a, t) := by
  unfold cell; congr!
theorem read_side (c) (z : Ora₇ Γ.ρ) (k : Agree C κ m.board.keys) (g) :
    Side (Low C m g) (m.read z) ((below₇ C c (.inl (.inr z)) (lab m κ)).serve (offers C n Qr X) g) := by
  simp only [Mach.read, below₇, show (lab m κ).table = m.table from rfl]
  cases e : m.table z with
  | none => exact .both _ fun a _ => .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, _, _, _, rfl, .put (.inl e) _, fun _ => le_rfl, fun _ _ => id⟩
  | some a => exact .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, .refl _⟩
theorem sign_side (c x) (k : Agree C κ m.board.keys) (g) :
    Side (Low C m g) (m.ask C c (.sign x)) ((below₇ C c (.inr (.sign x)) (lab m κ)).serve (offers C n Qr X) g) := by
  cases c with
  | none => exact .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, .refl _⟩
  | some i =>
    refine .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, _, _, _, rfl, .refl _, fun l => ?_, fun _ _ => id⟩
    rw [update_apply]; split
    · next e => exact e ▸ Set.subset_insert ..
    · rfl
theorem check_side (c l x) (k : Agree C κ m.board.keys) (g) :
    Side (Low C m g) (m.ask C c (.check l x)) ((below₇ C c (.inr (.check l x)) (lab m κ)).serve (offers C n Qr X) g) :=
  .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, .refl _⟩
theorem key_side {c} (hc : ∀ i ∈ c, i ∈ C) (salt l) (k : Agree C κ m.board.keys) (g) :
    Side (Low C m g) (m.ask C c (.key salt l)) ((below₇ C c (.inr (.key salt l)) (lab m κ)).serve (offers C n Qr X) g) := by
  cases c with
  | none => exact .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, .refl _⟩
  | some i =>
    have e := k salt (min i l) (max i l) min_le_max (by
      rcases le_total i l with h | h
      exacts [.inl ((min_eq_left h).symm ▸ hc i rfl), .inr ((max_eq_left h).symm ▸ hc i rfl)])
    simp only [Mach.ask, below₇, board, Option.elim_some, cell_eq, show (lab m κ).board.keys = κ from rfl, e]
    cases e' : m.board.keys (salt, min i l, max i l) with
    | some a => exact .ret ⟨rfl, ⟨κ, rfl, k⟩, rfl, .refl _⟩
    | none =>
      refine .both _ fun a _ => .ret ⟨rfl, ⟨update κ (salt, min i l, max i l) (some a), rfl, fun s y z u w => ?_⟩, rfl, _, _,
        update m.board.keys (salt, min i l, max i l) (some a), rfl, .refl _, fun _ => le_rfl, fun z b e => ?_⟩
      · simp only [update_apply, k s y z u w]
      · exact (update_of_ne (by rintro rfl; exact nomatch e.symm.trans e') ..).trans e
theorem of_low {α : Type} {p : OnHash Γ (α × Mach Γ R)} {p' : OnOffer Γ R (α × Lab Γ R)} (h : Ties C j X m g)
    (l : Side (Low C m g) p (p'.serve (offers C n Qr X) g)) : Side (After C j X) ((fun r => (r.1, r.2)) <$> p)
      (((fun r => (r.1, secs m, r.2)) <$> p').serve (offers C n Qr X) g) := by
  rw [serve_map]
  exact l.map fun a b r => .inr ⟨r.1, let ⟨κ, e, k⟩ := r.2.1; ⟨κ, Prod.ext r.2.2.2.secs.symm e, k⟩, r.2.2.1 ▸ h.frame r.2.2.2⟩

end Glaze.Game.RimeKeys.Plant.Simulating
