import Refine.LargeEngine.Proof.Run.Stages
/-! Terms of values under pads, and the messages of gates and lifts. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends

/-- What a party reads while it forms a message. -/
structure Seen (r : run.Run) (s : Party) : Prop where
  plan : r.plan = s.plan
  me : r.me.val = s.me
  points : AreData r.points.val s.points
  drafts : List.Forall₂ (fun a b => AreData a.val b) r.drafts.val s.drafts
  ready : s.Ready
  going : ¬ s.Passed
/-- The text has taken at most n bits more, and the pads have moved on. -/
def Gave (l : Bits) (n : ℕ) (y : Party.Sending) (pads : Slice mldsa.keccak.Stream) (t : Text) : Prop :=
  AreFrom pads.val y.2 ∧ Wrote t (l ++ y.1) ∧ y.1.length ≤ n
theorem values_le {t : Terms} (h : Valid t) (ρ : Ring) : 1 ≤ lanes ρ ∧ lanes ρ ≤ t.slots.val * lanes ρ ∧ t.slots.val * lanes ρ ≤ 340 := by
  have := h.corrupt; have := h.slots; have := h.majority; have := h.apart
  unfold deg at *
  cases ρ <;> simp only [lanes] <;> omega
theorem coords_le (ρ : Ring) : coords ρ ≤ 8 := by cases ρ <;> simp [coords]
theorem width_le {ρ : Ring} {bits : ℕ} (e : ρ ≠ .Huge) (h : Width ρ bits) : bits ≤ 64 := by cases ρ <;> simp_all [Width, bitsOf]; omega
theorem text_le {ρ : Ring} {bits : ℕ} {g : Grid} (hb : bits ≤ 64) (hp : g.planes ≤ 340) : (g.text ρ bits).length ≤ 2 ^ 15 * g.count := by
  rw [Pairs.text_length, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul hb hp).trans (by norm_num))
theorem small {planes count : ℕ} (hp : planes ≤ 340) (hc : count < 2 ^ 35) : planes * count < 2 ^ 44 :=
  (Nat.mul_le_mul hp hc.le).trans_lt (by norm_num)
variable {r : run.Run} {s : Party}
theorem padded_some {ρ : Ring} {bits : ℕ} {g : Grid} {S : List Source} {y : Party.Sending} (e : s.padded ρ bits g S = some y) :
    ∃ z, underPads ρ s.me S g = some z ∧ z.1.planes = g.planes ∧ z.1.count = g.count ∧ y = (z.1.text ρ bits, z.2) := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨_, hz, rfl, rfl, rfl⟩
theorem Seen.valid (h : Seen r s) : Valid s.plan.terms := h.ready.plan.1.terms
theorem weights_length (t : Terms) (ρ : Ring) (j : ℕ) : (weightsOf t ρ j).length = t.slots.val * 1 := by simp [weightsOf, slotsAt]
theorem terms_rows (ρ : Ring) : (s.terms ρ).rows = s.plan.terms.slots.val * lanes ρ := rfl
theorem terms_cols (h : Seen r s) (ρ : Ring) : (s.terms ρ).cols = coords ρ := by
  have := h.valid.slots
  simp [Party.terms, reader, weights_length, Nat.div_self this.1]
/-- A wire of an earlier round stands. -/
theorem Seen.stands (h : Seen r s) (hr : 2 ≤ s.round) {w : Usize} {ρ : Ring} {n : ℕ} {σ : Shape} (hw : Has s.plan w ρ n σ)
    (e : (nodeAt s.plan w.val).ready.val < s.round) : StandsAt s.points w.val ρ n := by
  have := (h.ready.points.2 w.val (h.ready.points.1 ▸ hw.1)).resolve_left fun c => c.2 ⟨e, by omega⟩
  rwa [hw.2.1, show (nodeAt s.plan w.val).count.val = n from hw.2.2.1] at this

section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ] (h : Seen r s) (e : ρ ≠ .Huge)
include h e
theorem weights_spec : supply.weights B r.plan.terms r.me ⦃ v => AreElems ρ v.deref.val (weightsOf s.plan.terms ρ s.me) ⦄ := by
  rw [h.plan, ← h.me]
  simpa only [deref_val] using ((weighs_holds B ρ _ h.valid).2.2 e).1 r.me (h.me ▸ h.ready.plan.2.1)
theorem reader_spec (a : Slice Element) (ha : AreElems ρ a.val (weightsOf s.plan.terms ρ s.me)) :
    supply.reader B r.plan.terms a ⦃ m => IsMat ρ m (s.terms ρ) ⦄ := by
  rw [h.plan]
  exact spec_mono (((weighs_holds B ρ _ h.valid).2.2 e).2.2 a _ 1 ha (weights_length ..) le_rfl (by omega)) fun _ k => k.1
variable (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (bits : Usize) (hw : Width ρ bits.val) {n : ℕ} (hn : g.count = n)
  (hc : n < 2 ^ 35) (pads : Slice mldsa.keccak.Stream) (S : List Source) (hS : AreFrom pads.val S) (t : Text) (l : Bits) (ht : Wrote t l) (hl : l.length < 2 ^ 60)
  (y : Party.Sending)
include hx hw hn hc hS ht hl
omit h in
theorem plain_spec (hp : g.planes = coords ρ) : (do let t' ← Text.put_all B t x bits; ok (pads, t')) ⦃ pads' t' =>
    Gave l (2 ^ 15 * n) (g.text ρ bits.val, S) pads' t' ⦄ := by
  subst hn
  have p : g.planes ≤ 340 := by have := coords_le ρ; omega
  have := small p hc
  step with Calls.Text.put_all_spec B t l ht x g hx bits hl hw (by omega) as ⟨t', ht'⟩
  exact ⟨hS, ht', text_le (width_le e hw) p⟩
/-- Pads, and then the text. -/
theorem under_spec (hp : g.planes ≤ 340) (hy : s.padded ρ bits.val g S = some y) :
    macs.add_pads B r.me pads x ⦃ pads' x' => Text.put_all B t x' bits ⦃ t' => Gave l (2 ^ 15 * n) y pads' t' ⦄ ⦄ := by
  subst hn
  obtain ⟨z, hz, p, c, rfl⟩ := padded_some hy
  have := small hp hc
  refine spec_mono (Calls.macs.add_pads_spec B r.me pads S hS x g hx z (h.me ▸ hz) this) ?_
  rintro ⟨pads', x'⟩ ⟨a, b⟩
  exact spec_mono (Calls.Text.put_all_spec B t l ht x' _ b bits hl hw (by rw [p, c]; omega)) fun t' k =>
    ⟨a, k, c ▸ text_le (width_le e hw) (p ▸ hp)⟩
theorem values_spec (hp : g.planes = coords ρ) (hy : s.padded ρ bits.val ((s.terms ρ).times g) S = some y) :
    run.Run.values B r x bits pads t ⦃ pads' t' => Gave l (2 ^ 15 * n) y pads' t' ⦄ := by
  unfold run.Run.values
  step with weights_spec B h e as ⟨v, hv⟩
  step with reader_spec B h e _ hv as ⟨m, hm⟩
  step with Calls.Matrix.times_spec B m _ hm x g hx (hp.trans (terms_cols h ρ).symm) as ⟨x1, h1⟩
  step with under_spec B h e x1 _ h1 bits hw hn hc pads S hS t l ht hl y (values_le h.valid ρ).2.2 hy as ⟨pads', x2, h2⟩
  step with h2 as ⟨t', k⟩
  exact k
end

end Sends
end Refine.LargeEngine
