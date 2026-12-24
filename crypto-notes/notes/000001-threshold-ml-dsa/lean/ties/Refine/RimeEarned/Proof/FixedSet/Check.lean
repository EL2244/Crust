import Refine.RimeEarned.Proof.FixedSet.Check.Hits
/-! # The key check -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem norms_spec (h : IsRow x ρ) (v : Slice SignedPoly) {X} (hv : Holds (ρ.l + ρ.k) v.val X) (hX : Within (256 * (ρ.l + ρ.k)) (2 ^ 19) X) :
    check.norms x v ⦃ r => (r = true ↔ Short ρ X) ⦄ := Check.norms h v hv hX
/-- s is what Sampled::new makes of a piece that passed line 1. -/
def IsSampled (s : check.Sampled) (ρ : Row) (X : ℕ → ℤ) (key label : Bytes) : Prop := ∃ x v k l, IsRow x ρ ∧ Holds (ρ.l + ρ.k) v.val X ∧ Short ρ X ∧
  bytes k.val = key ∧ bytes l.val = label ∧ check.Sampled.new x v k l = ok s
theorem sampled_new_spec (h : IsRow x ρ) (v : Slice SignedPoly) {X} (hv : Holds (ρ.l + ρ.k) v.val X) (hX : Short ρ X) (k l) :
    check.Sampled.new x v k l ⦃ (IsSampled · ρ X (bytes k.val) (bytes l.val)) ⦄ := by
  obtain ⟨s, e, -⟩ := spec_imp_exists (Check.new_spec h v hv hX k l)
  rw [e]; exact (spec_ok _).2 ⟨x, v, k, l, h, hv, hX, rfl, rfl, e⟩
def IsTally (u : check.Tally) (t : Tally) : Prop := bytes u.label.val = t.label ∧ u.from.val = t.start ∧ u.to.val = t.stop ∧
  NatsAre t.ρ.counts.length u.hits.val t.hits ∧ ∀ z, t.hits z ≤ t.stop - t.start
theorem sampled_part_spec (C : Computes φ) {s X key label t} (h : IsSampled s ρ X key label) (ht : spectrum.Tables.new = ok t) (a e : U64)
    (hae : a.val ≤ e.val ∧ e.val ≤ ρ.nc) :
    check.Sampled.part s t a e
      ⦃ (IsTally · ⟨ρ, label, a.val, e.val, hits φ ρ X key label a.val e.val⟩) ⦄ := by
  obtain ⟨x, v, k, l, hx, hv, hX, rfl, rfl, q⟩ := h
  obtain ⟨s', q', hs, rfl, rfl⟩ := spec_imp_exists (Check.new_spec hx v hv hX k l)
  obtain rfl : s' = s := by
    have : (ok s : Result _) ⦃ r => s' = r ⦄ := by rw [q'.symm.trans q |>.symm]; exact (spec_ok _).2 rfl
    exact (spec_ok _).1 this
  exact spec_mono (Check.part_spec C hs ht a e hae) fun r ⟨r1, r2, r3, r4⟩ =>
    ⟨by rw [r1], by rw [r2], by rw [r3], r4, fun _ => hits_le⟩
theorem check_passes_spec (h : IsRow x ρ) (v : Slice check.Tally) {l : List Tally} (hv : List.Forall₂ IsTally v.val l) (hρ : ∀ t ∈ l, t.ρ = ρ)
    (hs : (l.map fun t => t.stop - t.start).sum ≤ ρ.nc) :
    check.passes x v ⦃ r => (r = true ↔ ∀ z < ρ.counts.length, (l.map (·.hits z)).sum ≤ ρ.counts[z]!) ⦄ := by
  refine Check.passes_spec' h v ?_ hs
  refine List.forall₂_iff_get.2 ⟨hv.length_eq, fun i h1 h2 => ?_⟩
  have := hv.get h1 h2
  exact ⟨hρ _ (List.get_mem l ⟨i, h2⟩) ▸ this.2.2.2.1, this.2.2.2.2⟩
end Refine.RimeEarned.FixedSet
