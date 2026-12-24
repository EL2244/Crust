import RobustTables.Witness.Chain.Ledger
import RobustTables.Witness.Joined.Met
import RobustTables.Proof.Joined.Whole.Wider

/-! # The premises on batches, the run and joined accounts together are met among 4 and among 25 holders, under five levels -/
noncomputable section
namespace RobustTables.Whole.Knit.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine Firm Batch
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra Checks)
open RobustTables.Witness.Knitted (five_levels)
open Adaptive.Records (Scheme)
open Chain.Witness
variable {p : Profile} {F : Frame p} {Y : Yard F} [Fintype F.R.Slot] [Fintype F.R.R₁] {C : Finset p.Party}

/-- The same data with a cap of five levels. -/
def shallow (J : Y.firm.Joint) : Y.firm.Joint := ⟨{ J.Y with deep := 5 }, J.R, J.ι⟩
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem shallow_ok {J : Y.firm.Joint} (ok : J.Ok C) (blocks : ∀ k, J.Y.blocks k = List.replicate (Nat.log 8 k + 1) 8) : (shallow J).Ok C :=
  ⟨⟨ok.ledger.fine, ok.ledger.words, ok.ledger.residues, ⟨ok.ledger.room.1, ok.ledger.room.2.1, ok.ledger.room.2.2.1, fun n hn pos => by
    have := five_levels pos (by omega : n < 8 ^ 5)
    rwa [← blocks] at this⟩, ok.ledger.code, ok.ledger.away⟩, ok.course, ok.least, ok.rings⟩

/-- **The premises of the top game with joined accounts are met, and its caps on rows, inputs and levels allow the joined account of a run,** among 4 holders beside 1 and among 25 beside 8, with batches of 128,
for each number `κ` of slots for nonces from 1 to `f + 1`, each pair of sets, each scheme for claims, each length of digests and each list of at most `128 · 256` bundles a batch. The caps
are `2^18` rows, 9 inputs, 5 levels and one dispute, and the check ring of the run is the ring of words, with `2^256` residues. The account on each record with no more messages than a
run can have is allowed on the larger hand, and its rows and folded products number at most `2^18` together. One by one its products may pass `2^29`. The records of this game are so
short by `records_short` in `WholeRecords`. The cap `many` on batches is no part of the claim, and at `many = 0` the account is not given (`none_at_zero`). -/
theorem joined_whole_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ (Γ : Scheme) (n : ℕ),
        ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ J.R = R ∧ J.Y.Γ = Γ ∧
          (Fintype.card J.Y.Dg = 2 ^ (8 * n) ∧ Fintype.card J.Y.Sm = 2 ^ (8 * n)) ∧ (J.Y.cap = 2 ^ 18 ∧ J.Y.wide = 9 ∧ J.Y.deep = 5 ∧ J.Y.most = 1) ∧
          (residues J.Y.Λ = 2 ^ 256 ∧ Bijective J.ι) ∧ Chain.Tied E J.R X (bits 256) ∧
          ∀ θ : Name → List J.Bundle, (∀ b, (θ b).length ≤ 128 * 256) → let K : Y.firm.Knit := ⟨J, Joint.joinedRun θ⟩
            K.Ok C ∧ ∀ b j r, r.said.length ≤ J.R.deep + 2 → let S := wider (K.account b j r)
              Allowed C S ∧ (flat C S .word).all.length + (S .word).count ≤ 2 ^ 18 := fun x hx κ low top => by
  obtain ⟨p, d, F, Y, R, i, k, e, m, all⟩ := whole_met x hx κ low top
  have hN : p.N ≤ 25 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, i, k, e, m, fun C C' sub Γ n => ?_⟩
  obtain ⟨E, X, J, t, fits, tied, ok⟩ := all C C' sub Γ n
  have ok' := shallow_ok ok fits.caps.2.2.2
  refine ⟨E, X, shallow J, t, fits.run, fits.scheme, fits.digests, ⟨fits.caps.1, fits.caps.2.1, rfl, fits.most⟩, ⟨fits.large.1, fits.one⟩, tied, fun θ few => ⟨(joinedRule p _ _ C _ m.ok ok').1 θ, fun b j r len => ?_⟩⟩
  have deep : (shallow J).R.deep = 4 := by show J.R.deep = 4; rw [fits.run]; exact m.caps.2
  have cap : (shallow J).Y.cap = 2 ^ 18 := fits.caps.1
  have short : r.said.length ≤ 6 := by omega
  have := few b
  obtain ⟨a, same⟩ := Widening.allowed_wider (J := ⟨shallow J, Joint.joinedRun θ⟩) (Knots.allowed_of_room b j θ r m.ok ok' hN short (by omega) fits.caps.2.1.ge
    fun n hn pos => by
      have := five_levels pos (by omega : n < 8 ^ 5)
      rwa [← fits.caps.2.2.2] at this)
  obtain ⟨-, z, count, rows, -⟩ := (joinedAdmitted p _ (shallow J) C _ m.ok ok').1 θ b j r
  have f : p.f ≤ 8 := by have := m.ok.holders.1; omega
  have most := Nat.mul_le_mul short (show (θ b).length + 14 + #((shallow J).R.zone b) ≤ 32791 by omega)
  refine ⟨a, ?_⟩
  rw [(same .word).1, (same .word).2]
  have := count hN
  dsimp only at this rows ⊢
  omega
/-- **Limit: at `many = 0` no preparer that keeps the batch of an attempt gives the account of its run,** whatever the other caps. -/
theorem none_at_zero {C' : Sets p.Party p.f} {J : Y.firm.Knit} (X : Rules F C C') {Q : Type} {A : Q → Type} (P : Ports J C Q A) (L : Log (C := C) (C' := C') J.toJoint) (O : Oath J C)
    (j b r a d) (fresh : O.proved j (.inr (b, r)) = none) (ha : a ∈ Y.firm.attempts b) (kept : L.kept j (Y.batch (.attempt a)) = some d) :
    proving X 0 P L O j (.inr (b, r)) = pure (none, O) := by
  have no : ¬ L.Stands 0 (L.sources j (.inr (b, r))) := fun s => by
    have h := List.length_eq_zero_iff.1 (Nat.le_zero.1 s.2.2.2.2.1)
    have : d ∈ (L.sources j (.inr (b, r))).batches :=
      List.mem_filterMap.2 ⟨_, List.mem_dedup.2 (List.mem_map.2 ⟨.attempt a, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩), kept⟩
    rw [h] at this; cases this
  unfold proving
  cases O.fixed with
  | none => rfl
  | some k => simp only [Option.elim_some, fresh, Option.elim_none, if_pos (Or.inr no)]

end RobustTables.Whole.Knit.Witness
