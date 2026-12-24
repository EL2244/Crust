import RobustTools.Statement.BatchFigures
import SeedEngine.Witness.ProgramExactRules
import SeedEngine.Witness.PackedHonest
/-! # The premises of the claim on batches can be met

Strings are numbers. One part of a number names the reply to a round, and the other part the notes. Two programs meet all
premises: one with a link, folds, a bare place and a sum place, and one whose places are all packed. -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Witness

/-- All premises of the claim on batches, and each reply can stand beside each list of notes. -/
structure Met (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  (entry : Subsingleton G.Entry) (read : Subsingleton G.Read) (ok : G.Ok) (profile : X.Ok M)
  (robust : ∀ x y, X.parse x = some y → Extra.Robust y.prog) (some : ∃ x y, X.parse x = some y)
  (one : 1 ≤ E.least) (least : ∀ c, E.least ≤ residues (G.ring c).Λ)
  (notes : ∀ P r m h, ∃ e, X.read P r e = .some m ∧ E.notes e = h)

variable {G : Setting} [G.Chosen]
/-- The rules do not read how strings are read. -/
theorem ok_read {X : G.Profile} {M : G.Program → G.Matching} (h : X.Ok M) (read) : ({ X with read := read } : G.Profile).Ok M :=
  ⟨fun x y e => ⟨{ (h.good x y e).1 with shape := { (h.good x y e).1.shape with } }, (h.good x y e).2⟩, h.two, h.used, h.rowed⟩

/-- Salts and strings of 32 bytes, with notes in the second part of a number. -/
def extra (G : Setting) (str : G.Str → ℕ) (entry : G.Entry) (large : ∀ c, Common.q ^ 11 ≤ residues (G.ring c).Λ) : Extra G where
  Salt := Fin 256 → ZMod 2
  Seed := Fin 256 → ZMod 2
  entry := entry
  notes e := (Wide.decode (G.H → G.Dg) (str e).unpair.2).getD fun _ => Classical.arbitrary _
  least := Common.q ^ 11
  large c := (large c).trans (Nat.card_le_card_of_surjective _ IsLocalRing.residue_surjective |>.trans_eq Nat.card_eq_fintype_card)

theorem odd : residues FieldF = Common.q ^ 11 := residues_galoisField SeedEngine.q 11

/-- **A program with a link, folds, a bare place and a sum place** meets all premises, for `2f + 1` to 255 holders with at most `f` corrupt. -/
theorem linkedMet (Z : Witness.Sizes) : (Exact.program Z).Linked ∧ ∃ E X M, Met (Exact.G Z) E X M ∧ ∀ x, ∃ y ∈ X.parse x, y.prog = Exact.program Z := by
  obtain ⟨ok, M, hX⟩ := Exact.exact_ok Z
  have large (c : (Exact.G Z).Rg) : Common.q ^ 11 ≤ residues ((Exact.G Z).ring c).Λ := by
    cases c with
    | two => exact le_of_le_of_eq (by norm_num [Common.q]) (residues_galoisField 2 256).symm
    | odd => exact odd.ge
    | more r => exact le_of_le_of_eq (by norm_num [Common.q]) Witness.large.residues_eq.symm
  refine ⟨(Exact.linked Z).1, extra _ id () large, _, M, ⟨inferInstanceAs (Subsingleton Unit), inferInstanceAs (Subsingleton Unit), ok,
    ok_read hX fun _ _ e => Wide.decode _ e.unpair.1, fun x y e => ?_, ⟨0, _, rfl⟩, Nat.one_le_pow _ _ (by norm_num [Common.q]), large, fun P r m h => ?_⟩,
    fun x => ⟨_, rfl, rfl⟩⟩
  · cases e
    exact ⟨Exact.not_sealed Z, rfl, fun p ⟨_, _, _, k⟩ => (by cases p <;> cases k), fun _ l => l.elim⟩
  · exact ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ h), by simp [Wide.decode_encode], by simp [extra, Wide.decode_encode]⟩

/-- **A program whose places are all packed** meets all premises among 25 holders with eight corrupt ones at most, on nine slots. The sizes
are those of the bound at size, and its caps admit 2²⁰ calls of each kind. -/
theorem packedMet (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) :
    let G := (Wide.nine C plus h).setting
    ∃ E X M, Met G E X M ∧ (∀ x, ∃ y ∈ X.parse x, ∀ p, (y.prog.bundle p).isSome) ∧ G.Sized 256 ∧ G.Rings 256 univ ∧
      Fintype.card E.Salt = 2 ^ 256 ∧ Fintype.card E.Seed = 2 ^ 256 ∧ E.least = Common.q ^ 11 ∧
      let N : Extra.Counts := ⟨2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20⟩
      let n : Committing.Counts := ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩
      (N.engine G).Capped X ∧ N.roots ≤ 2 ^ 80 ∧ E.commits.tries n ≤ 2 ^ 128 ∧ E.commits.all n ≤ 2 ^ 161 ∧
        N.latches + Fintype.card G.H * N.readies ≤ 2 ^ 128 := by
  obtain ⟨spare, ok, sized, -, M, hX, -⟩ := Wide.nine_slots C plus h
  have large (c : (Wide.nine C plus h).setting.Rg) : Common.q ^ 11 ≤ residues ((Wide.nine C plus h).setting.ring c).Λ := by
    cases c with
    | two => exact le_of_le_of_eq (by norm_num [Common.q]) (residues_galoisField 2 256).symm
    | odd => exact odd.ge
    | more r => exact le_of_le_of_eq (by norm_num [Common.q]) Witness.large.residues_eq.symm
  have card : Fintype.card (Fin 256 → ZMod 2) = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have holders : Fintype.card (Wide.nine C plus h).setting.H = 25 := Fintype.card_fin 25
  refine ⟨extra _ id () large, _, M, ⟨inferInstanceAs (Subsingleton Unit), inferInstanceAs (Subsingleton Unit), ok,
    ok_read hX fun _ _ e => Wide.decode _ e.unpair.1, fun x y e => ?_, ⟨0, _, rfl⟩, Nat.one_le_pow _ _ (by norm_num [Common.q]), large,
    fun P r m h => ?_⟩, fun x => ⟨_, rfl, fun _ => rfl⟩, sized, Wide.rings _ _, by convert card, by convert card, rfl, ?_⟩
  · cases e
    exact ⟨fun k => k (⟨.res, 0, 0⟩, true), rfl, fun ⟨_, b⟩ ⟨_, _, _, k⟩ => (by cases b <;> cases k), fun _ l => l.elim⟩
  · exact ⟨Nat.pair (Finite.equivFin _ m) (Finite.equivFin _ h), by simp [Wide.decode_encode], by simp [extra, Wide.decode_encode]⟩
  · simp only [Setting.Counts.Capped, Extra.Counts.engine, Setting.Counts.calls, Committing.tries, Committing.all, holders, Wide.profile, parts]
    norm_num

end RobustTools.Witness.Batch
