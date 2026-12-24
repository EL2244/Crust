import RobustTables.Witness.Run.Rings
import RobustTables.Witness.Rows.Firm

/-! # The premises of the run for `u` are met among 4 and among 25 holders

A batch among `M` preparers has `M - 2f` slots. Its attempts fill these slots in order, group by group. The check has four levels, of 8, 8, 8 and 6 blocks, where `M < 3f + 1`,
and no fold at `3f + 1`. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (bits)
variable {p : Profile}

/-- All that the data of the run meets. -/
structure RunMet {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] : Prop where
  ok : Y.Ok
  least : Y.least = 2 ^ 256 ∧ residues Y.Λ = 2 ^ 256
  digests : Fintype.card Y.Dg = 2 ^ 512
  slots : Fintype.card X.R.Slot = p.f + 1
  zone : ∀ b, #(Y.zone b) + 2 * p.f = #(X.crew b)
  /-- A batch has as few groups as its slots allow. -/
  width : ∀ b, Y.width b = ((X.attempts b).length + #(Y.zone b) - 1) / #(Y.zone b)
  folds : ∀ b, Y.blocks b = if #(X.crew b) < 3 * p.f + 1 then some [8, 8, 8, 6] else none

namespace Run
variable (X : Firm p)
/-- The index of an attempt in its batch. -/
def place (a : Name) : ℕ := (X.attempts (X.batch (.attempt a))).idxOf a
/-- The number of slots of a batch. -/
def lanes (b : Name) : ℕ := #(X.crew b) - 2 * p.f
variable {X} {ε : ℝ}
theorem mem_attempts (ok : X.Ok ε) {a b : Name} : a ∈ X.attempts b ↔ X.batch (.attempt a) = b := by
  rw [← (ok.items b).2, Firm.attempts, List.mem_filterMap]
  exact ⟨fun ⟨y, hy, e⟩ => by cases y <;> simp_all, fun h => ⟨_, h, rfl⟩⟩
theorem lanes_bound (ok : X.Ok ε) (b : Name) : 0 < lanes X b ∧ lanes X b ≤ p.f + 1 ∧ lanes X b + 2 * p.f = #(X.crew b) := by
  have := ok.crews b; have := ok.holders.1; have := ok.holders.2.1
  have : #(X.crew b) ≤ p.N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold lanes; omega

/-- The data of the run, on the order `e` of the slots. -/
def course (ok : X.Ok ε) (D : Checked X.R) (apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)) (e : Fin (p.f + 1) ≃ X.R.Slot) : X.Course where
  apart := apart
  isSlot s := (ok.rings.slots s).2.1
  twice := D.twice
  Λ := D.Λ
  emb := D.emb
  node := D.node
  most := 36
  deep := 4
  zone b := ({i | i.val < lanes X b} : Finset (Fin (p.f + 1))).map e.toEmbedding
  slotOf a := e (.ofNat _ (place X a % lanes X (X.batch (.attempt a))))
  group a := .ofNat _ (place X a / lanes X (X.batch (.attempt a)))
  width b := ((X.attempts b).length + lanes X b - 1) / lanes X b
  blocks b := if #(X.crew b) < 3 * p.f + 1 then some [8, 8, 8, 6] else none
  A := Fin 36 × Fin (p.f + 1)
  B := Fin 256
  pair x := ((x.1, e.symm x.2.1), x.2.2)
  Dg := Dig
  least := 2 ^ 256
  large := D.residues ▸ (Nat.card_le_card_of_surjective _ IsLocalRing.residue_surjective).trans_eq Nat.card_eq_fintype_card

/-- **The data of the run exists** on rings with a check ring and `f + 1` slots apart, if no batch has more than 36 attempts. -/
theorem course_exists (ok : X.Ok ε) (D : Checked X.R) (apart : ∀ s t, s ≠ t → IsUnit (X.R.slot₁ s - X.R.slot₁ t)) (slots : Nat.card X.R.Slot = p.f + 1)
    (few : ∀ b, (X.attempts b).length ≤ 36) : ∃ (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course), RunMet Y := by
  let := D.slots; let := D.points
  have card : Fintype.card X.R.Slot = p.f + 1 := Nat.card_eq_fintype_card.symm.trans slots
  let e := (Fintype.equivFinOfCardEq card).symm
  have zone (b) : #((course ok D apart e).zone b) = lanes X b := by
    simp only [course, card_map]; rw [Fin.card_filter_val_lt, min_eq_right (lanes_bound ok b).2.1]
  refine ⟨‹_›, ‹_›, course ok D apart e, ⟨D.doubles, ⟨D.faithful, D.nodes, D.residues.ge⟩, fun b => ⟨(zone b ▸ (lanes_bound ok b).2.2).le, fun a ha => ?_⟩, fun b => ?_,
    fun x y h => ?_⟩, ⟨rfl, D.residues⟩, ?_, card, fun b => zone b ▸ (lanes_bound ok b).2.2, fun b => by rw [zone]; rfl, fun _ => rfl⟩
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

/-- A row that meets the premises has rings on which the run has its data. -/
theorem met_run {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) :
    ∃ (X' : Firm p) (_ : Fintype X'.R.Slot) (_ : Fintype X'.R.R₁) (Y : X'.Course), X'.digits = X.digits ∧ Met p d X' ∧ RunMet Y := by
  obtain ⟨R, hR, text, ⟨D⟩⟩ := rings_checked X.R h.ok.rings h.rings (by have := h.ok.holders.1; omega)
  have ok : Firm.Ok { X with R := R } (bits 256) := ⟨h.ok.profile, h.ok.holders, hR, le_rfl, h.ok.items, h.ok.crews, h.ok.panels, h.ok.nested⟩
  have laid : Laid { X with R := R } := ⟨h.laid.field, h.laid.items, h.laid.often, h.laid.panels⟩
  obtain ⟨a, b, Y, hY⟩ := course_exists ok D (fun s t e => (text.slots.2 s t e).2.1) text.slots.1 fun b => by simp [laid.attempts]
  exact ⟨_, a, b, Y, rfl, ⟨h.seeds, h.rank, h.fit, h.dev, h.picked, ok, text, laid, fun C hC => (h.sets C hC).imp fun _ e => ⟨ok, e.sub, e.card⟩⟩, hY⟩
end Run

/-- **The premises of the run are met** among 4 holders beside 1 and among 25 beside 8, together with all premises of the rows. The check ring has `2^256` residues, digests have
64 bytes, a batch among `M` has `M - 2f` slots, and its check folds exactly if `M < 3f + 1`. -/
theorem run_premises_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (Y : X.Course),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ RunMet Y := fun x hx => by
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have hf : p.f ≤ 8 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  obtain ⟨X', a, b, Y, e', h', hY⟩ := Run.met_run h hf
  exact ⟨p, d, X', a, b, Y, e' ▸ e, h', hY⟩

end RobustTables.Witness
