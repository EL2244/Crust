import Refine.SeedEngine.Main
/-! # A target joins batches on the further rings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Joining
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
theorem target {P : Plan} (R : RunOk P) : ∃ j, j ∈ allTargets P := by
  have h := R.plain.parties.2.2.1
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (members (preparers P)).card by omega)
  refine ⟨j, ?_⟩
  have := Proof.mem_members.1 hj
  simp [allTargets, listed, this.1, this.2, Nat.testBit_or]
/-- A target passes Join on its own kept bytes, with a state of the code, on a plan with a star modulo 2^17. -/
theorem wide_reached (w : Words64) (aes : Cipher) : ∃ x r, Reached aes x ∧ Runs r x ∧ x.stage = .Ready ∧ ¬ OnFields x.plan ∧
    (∃ L ∈ x.plan.lines.val, L.ring = zRing 17 ∧ L.form.star.isSome) := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 Build.Wide.passes
  obtain ⟨R, F, -, K, -⟩ := (Build.closes_holds w _ _ Build.Wide.built).2 P hP
  obtain ⟨X, a, b⟩ := Witness.aligned aes
  obtain ⟨j, hj⟩ := target R
  obtain ⟨x, h, e, -, s, -⟩ := Witness.ready aes R F (by simpa [Build.Wide.c7, Build.Wide.made, Build.new] using K.seals) hj
  obtain ⟨-, ⟨r, hr⟩, -⟩ := Batch.targetsHold.2.2.2.2.2.2.2 w X aes a b x h
  have L : ∃ L ∈ P.lines.val, L.ring = zRing 17 ∧ L.form.star.isSome := by
    refine ⟨Build.Wide.row Build.Wide.z17 256 Build.Wide.star 2, K.lists.2.2.2.1.subset ?_, rfl, rfl⟩
    simp (disch := first | decide | norm_num) [Build.Wide.c7, Build.Wide.l7, Build.Wide.l4, Build.Wide.l2, Build.Wide.made, Build.vec_val]
  refine ⟨x, r, h, hr, s, ?_, e ▸ L⟩
  rw [e]; intro o
  obtain ⟨L, hL, z, -⟩ := L
  have := o.fields.2.2.2.1 L hL
  simp [PlainRing, z, zRing] at this
/-- A target passes Join on its own kept bytes, with a state of the code, on a plan with two slots, a link, a dot, parts and a pick. -/
theorem short_reached (w : Words64) (aes : Cipher) : ∃ x r, Reached aes x ∧ Runs r x ∧ x.stage = .Ready ∧ x.plan.terms.slots.val = 2 ∧
    x.plan.link.isSome ∧ (∃ s ∈ x.plan.steps.val, s.dot.isSome) ∧ (∃ s ∈ x.plan.steps.val, s.parts.val ≠ []) ∧
    ∃ n ∈ x.plan.nodes.val, ∃ l p, n.op = .Pick l p := by
  obtain ⟨c, n, u, B, hP, s2, ⟨i, t⟩, ⟨s, hs, d⟩, ⟨s', hs', d'⟩, m, hm, k⟩ := Full.Witness.plain_passes
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hP
  obtain ⟨R, F, -, K⟩ := Later.builds.2.2.2.2.2.1 c n B P hP
  obtain ⟨j, hj⟩ := target R
  obtain ⟨x, h, e, -, st, -⟩ := Witness.ready aes R F (by simpa [u] using K.seals) hj
  obtain ⟨X, a, b⟩ := Witness.aligned aes
  obtain ⟨-, ⟨r, hr⟩, -⟩ := Batch.targetsHold.2.2.2.2.2.2.2 w X aes a b x h
  have l : P.link.isSome := by
    have := K.link
    have ne : c.plan.ties.val ≠ [] := by
      intro z
      have := t.1
      simp [z] at this
    rw [if_neg ne] at this
    cases hl : P.link with
    | none => simp [hl] at this
    | some _ => rfl
  exact ⟨x, r, h, hr, st, by rw [e, K.fixed.1]; exact s2, e ▸ l,
    ⟨s, e ▸ K.lists.2.1.subset hs, d⟩, ⟨s', e ▸ K.lists.2.1.subset hs', d'⟩, m, e ▸ K.lists.1.subset hm, k⟩
end Refine.SeedEngine.Batch.Joining
