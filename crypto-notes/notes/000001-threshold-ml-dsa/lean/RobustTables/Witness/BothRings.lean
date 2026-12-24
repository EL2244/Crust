import RobustTables.Witness.SwornLedger
import RobustTables.Witness.Run.Met

/-! # Rings for accounts and the run together

Points modulo `2^17` lie in a Galois ring of degree 8, and points modulo `2^16` in its quotient by `2^16`. Both enter one Galois ring of degree 256 with no loss, which serves
as the check ring of the run and as the ring of words. -/
noncomputable section
namespace RobustTables.Witness.Joining
open Common Common.KeyOnly SeedEngine SeedEngine.Witness MoulinTables MoulinTables.Wire Finset Function Classical Firm Run
open MoulinCores (bits)
open MoulinCores.Run.Witness (Cover exists_tower)
open MoulinTables.Wire.Witness (AsInText coord_linear coord_one)
variable {p : Profile}

theorem double_injective {E : Type} [Field E] (G : Cover 16 E) : Injective (double G) := (injective_iff_map_eq_zero _).2 fun y e => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (Ledgers.half_zero G).2 (Ledgers.dvd_of_twice G e)

/-- The rings can be chosen so that the run has its data, both ways into the check ring are injective, and the points modulo `P` stay residues. -/
theorem rings_joined {κ : ℕ} {ε : ℝ} (R : Rings p) (ok : R.Ok ε) (text : AsInText R 256 (κ + 1)) (hN : p.N + (κ + 1) ≤ 2 ^ 8)
    (res : ∀ j, R.ptsL.x j ∈ R.up.range) : ∃ R' : Rings p, R'.Ok ε ∧ AsInText R' 256 (κ + 1) ∧ (∀ j, R'.ptsL.x j ∈ R'.up.range) ∧
      ∃ D : Checked R', Injective D.emb ∧ Injective D.twice := by
  have fin : Finite R.Slot := Nat.finite_of_card_ne_zero (by rw [text.slots.1]; omega)
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := R.Slot) (GaloisField 2 8)
    (by rw [GaloisField.card 2 8 (by norm_num), text.slots.1]; simpa using hN) default
  obtain ⟨ι⟩ := exists_embedding 2 8 256 (by norm_num)
  obtain ⟨T⟩ := exists_tower ι 16
  let s₁ := T.low.spots s
  let s₂ := s₁.map (Ideal.Quotient.mk (Ideal.span {(2 ^ 16 : T.low.R)}))
  have z : s₁.slots.a default = 0 := (congrArg T.low.lift s0).trans (sub_self _)
  have large : residues T.high.R = 2 ^ 256 := T.high.residues_eq.trans (GaloisField.card 2 256 (by norm_num))
  obtain ⟨ν, hν, -⟩ := exists_nodes T.high.R (by rw [large]; norm_num)
  refine ⟨{ R with
      R₁ := T.low.R, R₂ := Half T.low, ring₁ := inferInstance, ring₂ := inferInstance, pts₁ := s₁.points, pts₂ := s₂.points, slot₁ := s₁.slots.a, slot₂ := s₂.slots.a
      up₁ := algebraMap _ _, pr₁ := (T.low.basis.coord T.low.first).toAddMonoidHom, up₂ := upHalf _, pr₂ := prHalf _ },
    ⟨ok.majority, ok.zero, fun t => ⟨(ok.slots t).1, s₁.slots.slot t, s₂.slots.slot t⟩, ok.lanes,
      ⟨coord_linear T.low, coord_one T.low, prHalf_linear _, prHalf_one _⟩, ok.back, ok.enc, ok.large⟩,
    ⟨text.fields, ⟨text.slots.1, fun a b h => ⟨(text.slots.2 a b h).1, s₁.slots.apart a b h, s₂.slots.apart a b h⟩⟩,
      ⟨text.first.1, z, (congrArg (Ideal.Quotient.mk _) z).trans (map_zero _)⟩, text.lanes, text.coin⟩, res,
    { slots := Fintype.ofFinite R.Slot, points := inferInstanceAs (Fintype T.low.R), twice := double _
      doubles := ⟨fun _ => double_mul _ _, fun _ => double_mul _ _, double_int _⟩
      Λ := T.high.R, emb := T.emb, node := ν, faithful := T.inj.comp T.low.faithful, nodes := hν, residues := large }, T.inj, double_injective _⟩

variable {X : Firm p} {ε : ℝ}
/-- The data of the run with 36 groups and 4 levels, whose ways into the check ring are injective. -/
structure Faithful (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] : Prop where
  met : RunMet Y
  (emb : Injective Y.emb) (twice : Injective Y.twice)
  sizes : Y.most = 36 ∧ Y.deep = 4
theorem course_faithful (ok : X.Ok ε) (D : Checked X.R) (inj : Injective D.emb ∧ Injective D.twice)
    (apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)) (slots : Nat.card X.R.Slot = p.f + 1)
    (few : ∀ b, (X.attempts b).length ≤ 36) : ∃ (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course), Faithful Y := by
  let := D.slots; let := D.points
  have card : Fintype.card X.R.Slot = p.f + 1 := Nat.card_eq_fintype_card.symm.trans slots
  let e := (Fintype.equivFinOfCardEq card).symm
  have zone (b) : #((course ok D apart e).zone b) = lanes X b := by
    simp only [course, card_map]; rw [Fin.card_filter_val_lt, min_eq_right (lanes_bound ok b).2.1]
  refine ⟨‹_›, ‹_›, course ok D apart e, ⟨⟨D.doubles, ⟨D.faithful, D.nodes, D.residues.ge⟩, fun b => ⟨(zone b ▸ (lanes_bound ok b).2.2).le, fun a ha => ?_⟩,
    fun b => ?_, fun x y h => ?_⟩, ⟨rfl, D.residues⟩, ?_, card, fun b => zone b ▸ (lanes_bound ok b).2.2, fun b => by rw [zone]; rfl, fun _ => rfl⟩,
    inj.1, inj.2, rfl, rfl⟩
  · obtain ⟨pos, le, -⟩ := lanes_bound ok b
    have at' {a} (ha : a ∈ X.attempts b) : place X a = (X.attempts b).idxOf a ∧ place X a < (X.attempts b).length ∧
        ((course ok D apart e).group a).val = place X a / lanes X b ∧ (e.symm ((course ok D apart e).slotOf a)).val = place X a % lanes X b := by
      have h := (mem_attempts ok).1 ha
      have lt : place X a < (X.attempts b).length := by rw [place, h]; exact List.idxOf_lt_length_of_mem ha
      refine ⟨by rw [place, h], lt, ?_, ?_⟩ <;> simp only [course, h, Equiv.symm_apply_apply, Fin.val_ofNat]
      exacts [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (lt.trans_le (few b))), Nat.mod_eq_of_lt ((Nat.mod_lt _ pos).trans_le le)]
    obtain ⟨i, lt, g, s⟩ := at' ha
    refine ⟨mem_map.2 ⟨e.symm _, by simpa [s] using Nat.mod_lt _ pos, e.apply_symm_apply _⟩, ?_, fun a' ha' hg hs => ?_⟩
    · rw [g]
      exact (Nat.add_div_right _ pos).ge.trans (Nat.div_le_div_right (by omega))
    · obtain ⟨i', -, g', s'⟩ := at' ha'
      rw [hg, g'] at g; rw [hs, s'] at s
      refine (List.idxOf_inj ha).1 ?_
      rw [← i, ← i', ← Nat.div_add_mod (place X a) (lanes X b), ← g, ← s, Nat.div_add_mod]
  · by_cases h : #(X.crew b) < 3 * p.f + 1
    · simp only [course, if_pos h]; decide
    · simp only [course, if_neg h]; omega
  · simp only [course, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  · show Fintype.card Dig = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 64).symm

/-- A row that meets the premises, with points modulo `P` that are residues, has rings on which the run has such data. -/
theorem met_joined {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) :
    ∃ (X' : Firm p) (_ : Fintype X'.R.Slot) (_ : Fintype X'.R.R₁) (Y : X'.Course),
      X'.digits = X.digits ∧ Met p d X' ∧ (∀ j, X'.R.ptsL.x j ∈ X'.R.up.range) ∧ Faithful Y := by
  obtain ⟨R, hR, text, res', D, inj⟩ := rings_joined X.R h.ok.rings h.rings (by have := h.ok.holders.1; omega) res
  have ok : Firm.Ok { X with R := R } (bits 256) := ⟨h.ok.profile, h.ok.holders, hR, le_rfl, h.ok.items, h.ok.crews, h.ok.panels, h.ok.nested⟩
  have laid : Laid { X with R := R } := ⟨h.laid.field, h.laid.items, h.laid.often, h.laid.panels⟩
  obtain ⟨a, b, Y, hY⟩ := course_faithful ok D inj (fun s t e => (text.slots.2 s t e).2.1) text.slots.1 fun b => by simp [laid.attempts]
  exact ⟨_, a, b, Y, rfl, ⟨h.seeds, h.rank, h.fit, h.dev, h.picked, ok, text, laid, fun C hC => (h.sets C hC).imp fun _ e => ⟨ok, e.sub, e.card⟩⟩, res', hY⟩

end RobustTables.Witness.Joining
