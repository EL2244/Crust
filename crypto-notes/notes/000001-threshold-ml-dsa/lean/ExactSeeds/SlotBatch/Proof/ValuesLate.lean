import ExactSeeds.SlotBatch.Proof.ValuesSpoil
import ExactSeeds.SlotBatch.Proof.ValuesHands
import ExactSeeds.SlotBatch.Proof.ValuesLaw
/-! # Notes on a batch: true ties, the wires that it leaves, and the forward draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.SlotBatch.Batch
open Common hiding law
open LowerBounds.Exact (law)
open ExactSeeds.Proof
open scoped ENNReal

variable {N : ℕ} {G : Program N} {Δ : Dealing G}
/-- The named numbers meet their ties, and the note fits the openings `o`. -/
structure Fit (z : Note Δ) (o : Opened) : Prop where
  ties : ∀ F y, z.named F = some y → Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0)
  round : z.Has .round → z.Has .nonce ∧ z.seen.diff = o.diff
/-- The families that are entered have true ties. -/
theorem run_true (hG : G.Sound) {z : Note Δ} {o : Opened} (h : Fit z o) {y : ℕ → Vec 5 ℤ} {ξ : Residues} (κ : Δ.Rest)
    (e : openedBy (z.start y) ξ = o) (F : Family) (hF : z.Has F) : (z.run y ξ κ).True F := by
  have base (F : Family) (hF : z.Has F) : (z.run y ξ κ).T.True z.r ξ z.seen.diff F := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hF
    exact Δ.sound _ _ _ _ _ _ F v hv (h.ties F v hv)
  cases F with
  | round =>
    have := base .round hF
    rw [(h.round hF).2, ← e] at this
    rw [Run.True, diff_eq (x := z.run y ξ κ) hG (base .nonce (h.round hF).1)]
    exact this
  | nonce | digit | mask => exact base _ hF

theorem upTo_diff (o : Opened) {has : Family → Prop} (h : has .nonce) : (o.upTo has).diff = o.diff := if_pos h
/-- New parts from the circuits where they give output, and spare parts elsewhere. -/
def mixed {α : Type} (z : Note Δ) (P : Part) (new spare : ℕ → α) (i : ℕ) : α := if z.Gives P i then new i else spare i
section Circuit
variable {z : Note Δ} {h : Held Δ.rule} {ξ : Residues} {κ : Δ.Rest}
theorem nonce_mixed (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) {a : ℕ} (ha : z.Gives .low a) :
    noncesOf h z.b z.r (mixed z .kept (z.run (heldParts h z.r) ξ κ).kept k) (mixed z .fresh (z.run (heldParts h z.r) ξ κ).fresh f) a =
      (z.run (heldParts h z.r) ξ κ).nonce a := by
  have hi : a < z.r.attempts.length := ha.2.1.1
  have := ha.2.2 rfl
  rw [nonces_eq _ _ _ _ _ hi]
  funext t
  simp only [join, here, mixed, Run.nonce, Run.whole, Note.run, Note.start, carried, heldParts]
  by_cases c : t.val < 768
  · by_cases c' : (z.r.attempts.getD a default).1.1 = z.b
    · simp only [c, c', dif_pos, if_true, if_pos (show z.Gives .kept _ from ⟨ha.1, this.1 c', nofun⟩)]; rfl
    · simp only [c, c', dif_pos, if_true, if_false, hi, true_and, ne_eq, not_false_eq_true]
  · by_cases c' : (z.r.attempts.getD a default).2.1 = z.b
    · simp only [c, c', dif_neg, not_false_eq_true, if_true, if_false,
        if_pos (show z.Gives .fresh _ from ⟨ha.1, this.2 c', nofun⟩)]; rfl
    · simp only [c, c', dif_neg, if_true, if_false, hi, true_and, ne_eq, not_false_eq_true]
end Circuit
/-- The wires after a batch with the note `z`, from its parts, summands, residues, rest and masks. -/
def leaves (z : Note Δ) (h : Held Δ.rule) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate) (ξ : Residues) (κ : Δ.Rest)
    (ζ : ℕ → PerSlot Fp) : Held Δ.rule := put G.slots z.A h z.b z.r k f (Δ.known z.pieces).named g
  (z, ⟨k, f, noncesOf h z.b z.r k f, g⟩, { ξ with mask := 0 }, κ) ζ
theorem run_done (hG : G.Sound) {z : Note Δ} {o : Opened} (seen : z.seen = o.upTo z.Has) (fit : Fit z o) {y : ℕ → Vec 5 ℤ}
    {ξ : Residues} (κ : Δ.Rest) (e : openedBy (z.start y) ξ = o) (d : ∀ F, z.Has F) :
    (∀ F, (z.run y ξ κ).True F) ∧ (z.run y ξ κ).opened = z.seen := by
  have t (F) := run_true hG fit κ e F (d F)
  exact ⟨t, by rw [opened_eq hG t, seen, upTo_all _ d]; exact e⟩
theorem mean_coins (z : Note Δ) (o : Opened) (m : Made) (φ : Note Δ × Made × Residues × Δ.Rest → ℝ≥0∞) :
    mean (Δ.rule.coins (z, o) m) φ =
    mean (many z.r.kept (nonce 3) 0) fun k => mean (many z.r.fresh (nonce 2) 0) fun f => mean (redraw G (z.start m.nonces) o
      (if ∀ F, z.Has F then o.parts G z.r m.kept m.fresh m.gates else o.parts G z.r k f m.gates)) fun ξ =>
      mean (Δ.rest z.r) fun κ => φ (z, m, { ξ with mask := 0 }, κ) := by
  refine (mean_bind' (β := Note Δ × Made × Residues × Δ.Rest) (ideal G z.r) _ φ).trans ?_
  simp only [ideal_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const]

theorem near_eq (s : Start G) (y : ℕ → Fq) (P : Part) (i : ℕ) : (fun t => if (if P = .low then
    ∃ h : t < 6 * 256, kindW (s.A.app (modq (nonceBy s y i)) ⟨t, h⟩) ≠ .far else kindY (partOf G s.r y id P i t) ≠ .far)
    then 1 else 0) = flagBy s y P i := by
  funext t
  cases P with
  | low =>
    simp only [flagBy]
    by_cases c : t < 6 * 256 <;> simp [c]
  | kept | fresh =>
    simp only [flagBy, partOf, reduceCtorEq, if_false]
    cases lineAt G s.r (topOf G s.r y) _ i t with
    | none => exact if_neg (show ¬ kindY 0 ≠ .far by decide)
    | some l => exact if_congr Iff.rfl rfl rfl
theorem opensOn_eq (s : Start G) (ξ : Residues) : opensOn s ξ = openedBy s ξ := by
  unfold opensOn openedBy
  rw [Opened.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  funext u i j
  refine congrArg (Option.map · _) (funext fun l => ?_)
  rw [num_plus _ (Nat.mod_lt _ (by positivity)), ← near_eq]
  rfl
theorem opensOn_law (hG : G.Sound) (s : Start G) : (draw G s.r).map (opensOn s) = openings G s.r := ext_mean fun φ => by
  simpa only [mean_map, opensOn_eq, mean_const] using mean_plain SlotBatch.Proof.batchLaw hG s fun o _ => φ o
end ExactSeeds.SlotBatch.Proof.Batch

namespace ExactSeeds.SlotBatch.Proof
open Batch
theorem forward : SlotBatch.Batch.Forward := fun _ _ s hG =>
  ⟨fun _ _ h => (opened_eq hG h).trans (opensOn_eq ..).symm, opensOn_law hG s⟩
end ExactSeeds.SlotBatch.Proof
