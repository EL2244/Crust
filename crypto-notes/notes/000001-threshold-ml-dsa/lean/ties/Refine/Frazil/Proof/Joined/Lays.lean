import Refine.Frazil.Proof.Joined.Eleven
import Refine.Frazil.Proof.Joined.Engine
/-! # What a plan of a batch holds -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open Refine.Frazil.Batch hiding node

section
variable (G : Plan)
/-- A source of the caller, which stands from the start. -/
def Source (w : Wire) (ring : Ring) (count : ℕ) : Prop := IsWire G w.val ring count ∧ w.val < G.own_wires.val ∧ StandsBy G w.val 0 ∧
  ∃ r a, (node G w.val).op = .Drawn r a
/-- The reply of a place of round r at most, which is stored. -/
def Told (u : Public) (ring : Ring) (count r : ℕ) : Prop := IsShown G u.val ring count ∧ ∃ p < G.steps.val.length,
  (step G p).public = some u ∧ (step G p).round.val ≤ r ∧ ((step G p).mask = none ∨ (step G p).read = true)
/-- A lift on count lanes, all of which stands after round r. -/
def Lifted (count r : ℕ) (l : Lift) : Prop := ∃ n : Usize, Source G l.drawn (.Z n) count ∧ (∀ s ∈ l.square, Told G s (.Z n) count r) ∧
  ∀ e ∈ l.kept, Told G e .Bit count r
/-- A source of bits that all holders but j know. -/
def Known (w : Wire) (count j : ℕ) : Prop := IsWire G w.val .Bit count ∧ w.val < G.own_wires.val ∧ DrawnFrom G w.val .Source ∧
  ∀ i < G.terms.n.val, i ≠ j → Knows G w.val i
/-- Bits that the caller reads at the end. -/
def Output (w : Wire) (count : ℕ) : Prop := IsWire G w.val .Bit count ∧ w.val < G.own_wires.val ∧ StandsBy G w.val (rounds G) ∧
  (node G w.val).op = .Shown ∧ (node G w.val).output = true
end
/-- The plan G has the parts that the layout L names. -/
structure Lays (p : Profile) (o : Order) (L : Layout) (G : Plan) : Prop where
  laid : Laid p o L G
  fits : Serves G.terms p ∧ Admits p o ∧ preparers G = everyone p ∧ G.parties.outsiders.val = 0
  held : ∀ n, Batch.held G n = heldAt p o n
  nonces : ∀ x ∈ L.nonces.val.zipIdx, let r := (node G x.1.x.val).ready.val
    r < rounds G ∧ (∀ a < 2, ∀ l ∈ ofNonces x.1 a, Lifted G (places a * tries p o x.2) r l) ∧
    Told G x.1.shown (.Z (Script.word (ringBits p 0))) (256 * tries p o x.2) (rounds G)
  kits : ∀ x ∈ L.kits.val.zipIdx, (∀ l ∈ ofKits x.1, Lifted G (kitsIn p o x.2) (node G x.1.covered.val).ready.val l) ∧
    Told G x.1.shown (.Z 22#usize) (kitsIn p o x.2) (rounds G) ∧ ∀ w ∈ x.1.verdicts.val, Output G w (kitsIn p o x.2)
  closed : Build.Binds G ∧ G.link = none
  gammas : ∀ g ∈ L.gammas.val, Told G g.2 .Large 128 (rounds G)
  named : Named L G
  added : ∀ x ∈ L.nonces.val.zipIdx, ∀ a < 2, (∀ e ∈ shownOf x.1 a, Told G e .Bit (places a * tries p o x.2) (node G x.1.x.val).ready.val) ∧
    ∀ u ∈ (piecesOf x.1 a).zipIdx, Known G u.1 (places a * tries p o x.2) (u.2 % p.n.val)
  seals : G.seals.map (·.lean) = if Guarded p then some false else none
theorem Lays.due {p o L G} (h : Lays p o L G) : ∀ l ∈ L.nonces.val, (Frazil.Batch.node G l.x.val).ready.val ≤ G.rounds.val.length := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have m : (L.nonces.val[i], i) ∈ L.nonces.val.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hi])
  obtain ⟨y, e, -⟩ := (h.laid.nonces _ m).1
  have := (h.nonces _ m).1
  simp only [Frazil.Batch.node, node, List.getElem!_eq_getElem?_getD, e, Option.getD_some] at this ⊢
  exact this.le
variable [X : Ext]
/-- What the proof on the script gives. -/
def LaysOut : Prop := Words64 → ∀ p t o without, Eleven p → batch.Layout.new p t o without ⦃ r =>
  ∀ L G, r = .Ok (L, G) → G.terms = t ∧ RunOk G ∧ FlowOk G ∧ Lays p o L G ⦄
/-- The same, with the guards. -/
def LaysGuarded : Prop := Words64 → ∀ p t o without, Eleven p → batch.Layout.new p t o without ⦃ r =>
  ∀ L G, r = .Ok (L, G) → (G.terms = t ∧ RunOk G ∧ FlowOk G ∧ Lays p o L G) ∧
    G.seals.map (fun S => (S.guards.val, S.lean)) = if Guarded p then some (guardsOf p 0, false) else none ⦄
theorem plans_of (h : LaysGuarded) : Plans := fun W p t o v a => spec_mono (h W p t o v a) fun _ e L G r =>
  let ⟨⟨a, b, c, d⟩, g⟩ := e L G r
  ⟨a ▸ d.fits.1, d.fits.2.1, ⟨a, d.fits.2.2.1, d.fits.2.2.2, d.closed.2, b, c, d.closed.1, g⟩, d.laid, d.named, d.due⟩
omit X in
/-- The parts of a plan do not depend on the signers that the profile names. -/
theorem Lays.unnamed {p : Profile} {S o L G} (c : Naming p) (h : Lays { p with guards := .Signers S } o L G) : Lays p o L G :=
  have s := h.laid.shaped
  ⟨⟨⟨s.slots, s.nonces, s.added, s.kits⟩, h.laid.nonces, h.laid.kits, h.laid.gammas, h.laid.lifts, h.laid.added, h.laid.level, h.laid.held⟩,
    h.fits, h.held, h.nonces, h.kits, h.closed, h.gammas, h.named, h.added,
    h.seals.trans ((if_pos (by simp [Guarded])).trans (if_pos c.guarded).symm)⟩

end Refine.Frazil.Joined
