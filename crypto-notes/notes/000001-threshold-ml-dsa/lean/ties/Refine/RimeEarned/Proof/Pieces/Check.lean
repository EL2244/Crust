import Refine.RimeEarned.Proof.Pieces.Check.Hits
import Refine.RimeEarned.Proof.Pieces.Check.New
/-! # The key check: check.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Check

/-- The rests of a search, in the order of the signer sets. -/
def rests (z : Search) : List (ℕ → ℤ) := ((z.g.ρ.sets z.g.ρ.T).filter (z.u.i ∈ ·)).map (z.s.rest z.g.ρ z.u.i)
/-- s is what Sampled::new makes of the shares of the search z. -/
def IsSampled (s : check.Sampled) (z : Search) : Prop := Laid s z.g.ρ (rests z) (rests z).length ∧
  bytes s.key.val = z.s.own ∧ ∃ x gid i sx, Checked x z.g.ρ ∧ bytes gid.val = z.g.gid ∧ i.val = z.u.i ∧ IsShares sx x gid z.g.ρ z.u.i z.s ∧
    check.Sampled.new x gid i sx = ok s
theorem sampled_new_spec (C : Computes φ) {z : Search} (h : IsRow x z.g.ρ) (hn : z.g.ρ.nc ≠ 0) (gid) (i : U16) (sx) (hg : bytes gid.val = z.g.gid)
    (hi : i.val = z.u.i) (hs : IsShares sx x gid z.g.ρ z.u.i z.s) : check.Sampled.new x gid i sx ⦃ (IsSampled · z) ⦄ := by
  obtain ⟨s, e, a, b, -⟩ := spec_imp_exists (new_spec C (.of h hn) gid i (hi ▸ hs))
  rw [e]; rw [hi] at a
  exact (spec_ok _).2 ⟨a, b, x, gid, i, sx, .of h hn, hg, hi, hs, e⟩
theorem IsSampled.label (C : Computes φ) {s z} (h : IsSampled s z) : bytes s.label.val = z.label φ := by
  obtain ⟨-, -, x, gid, i, sx, hx, hg, hi, hs, e⟩ := h
  have := new_spec C hx gid i (hi ▸ hs)
  rw [e, spec_ok, hg, hi] at this
  exact this.2.2
/-- The hits are exact on each rest that passes line 2. -/
def IsTally (φ : Fns) (u : check.Tally) (t : Tally) : Prop := let ρ := t.s.g.ρ
  (bytes u.label.val = t.s.label φ ∧ u.from.val = t.start ∧ u.to.val = t.stop) ∧ Tallied ρ (rests t.s) u.hits.val
    fun a => hits φ ρ (ρ.rounded (rests t.s)[a]!) t.s.s.own (t.s.label φ) t.start t.stop
theorem sampled_part_spec (C : Computes φ) {s z t} (h : IsSampled s z) (ht : spectrum.Tables.new = ok t) (a e : U64)
    (hae : a.val ≤ e.val ∧ e.val ≤ z.g.ρ.nc) : check.Sampled.part s t a e ⦃ (IsTally φ · ⟨z, a.val, e.val⟩) ⦄ :=
  spec_mono (Check.part_spec C h.1 ht a e hae) fun _ ⟨r1, r2, r3, r4⟩ =>
    ⟨⟨r1 ▸ h.label C, by rw [r2], by rw [r3]⟩, by unfold tally at r4; rw [h.2.1, h.label C] at r4; exact r4⟩
theorem tiled_spec (C : Computes φ) {s z} (h : IsSampled s z) (v : Slice check.Tally) {l} (hv : List.Forall₂ (IsTally φ) v.val l) :
    check.Sampled.tiled s v ⦃ b => b = true ↔ z.Tiles φ 0 l ⦄ :=
  Check.tiled_spec h.1.row (h.label C) v (hv.imp fun _ _ => And.left)
omit [rime_earned.Ext] in
theorem tiles_label {z : Search} {l : List Tally} {a : ℕ} (h : z.Tiles φ a l) : ∀ t ∈ l, t.s.label φ = z.label φ := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => exact List.forall_mem_cons.2 ⟨h.1, ih h.2.2.2⟩
theorem check_passes_spec (_C : Computes φ) {s z} (h : IsSampled s z) (v : Slice check.Tally) {l} (hv : List.Forall₂ (IsTally φ) v.val l)
    (ht : z.Tiles φ 0 l) (hl : ∀ t ∈ l, t.s.label φ = z.label φ → t.s = z) :
    check.Sampled.passes s v ⦃ b => b = true ↔ KeyCheck φ z.g.ρ z.g.gid z.u.i z.s ⦄ := by
  let F (t : Tally) (a : ℕ) := hits φ z.g.ρ (z.g.ρ.rounded (rests z)[a]!) z.s.own (z.label φ) t.start t.stop
  have sum (a k) : ((l.map F).map (· a k)).sum =
      hits φ z.g.ρ (z.g.ρ.rounded (rests z)[a]!) z.s.own (z.label φ) 0 z.g.ρ.nc k := by
    rw [List.map_map]; exact (tiles_sum ht _ _ _ k).2
  have e (t) (m : t ∈ l) : t.s = z := hl t m (tiles_label ht t m)
  refine spec_mono (passes_spec' h.1 v (l := l.map F) ?_ fun a k => (sum a k).trans_le hits_le) fun b hb => hb.trans ?_
  · rw [List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.2 ⟨hv.length_eq, fun i h1 h2 => ?_⟩
    have := (hv.get h1 h2).2
    rwa [e _ (List.get_mem l ⟨i, h2⟩)] at this
  · simp only [sum]
    have m (X) : X ∈ rests z ↔ ∃ S ∈ z.g.ρ.sets z.g.ρ.T, z.u.i ∈ S ∧ z.s.rest z.g.ρ z.u.i S = X := by simp [rests, and_assoc]
    refine ⟨fun k S h1 h2 => ?_, fun k a ha => ?_⟩
    · obtain ⟨a, ha, ea⟩ := List.getElem_of_mem ((m _).2 ⟨S, h1, h2, rfl⟩)
      have := k a ha
      rwa [getElem!_pos (rests z) a ha, ea] at this
    · obtain ⟨S, h1, h2, ea⟩ := (m _).1 (List.getElem_mem ha)
      rw [getElem!_pos (rests z) a ha, ← ea]; exact k S h1 h2
end Refine.RimeEarned.Pieces
