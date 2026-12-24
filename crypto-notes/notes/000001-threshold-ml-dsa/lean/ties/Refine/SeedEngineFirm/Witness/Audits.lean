import Refine.SeedEngineFirm.Witness.Sheets.Closed
/-! # An audit is played -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std seed_engine Refine.SeedEngine Refine.SeedEngine.Batch
open Build (vec_val word_val)
open Met Met.Plans Met.Audits Met.Sheets

theorem auditsMet : AuditsMet := by
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits four valid 0#usize (by simp [four])
  have m : k.me.val = 0 := by rw [m]; rfl
  obtain ⟨x, _, _, _, r, r', P, -, nw, -, pu, -, -, -, sn, -⟩ := plays default f e m
  obtain ⟨z, h0, hp, me, on, st, -, dn, -⟩ := opens default (P := Q) f m onQ1.2.2.2.2.2.2.2.2.2.1
    (by rw [e]; rfl) onQ1.2.2.2.2.1 rfl onQ3.1 (by simp [Q, Q5, vec_val, Local])
  obtain ⟨y, _, _, _, ry, yp, ym, yn, pt, yu, -, -, -, su⟩ := closes default f e m
  have all : AllThere q2.2 y.mem := by simp [AllThere, taken, word_val, pt, yu, ones, Vec.There]
  refine ⟨default, k, x, Batch.Witness.aligned _, f.either, P ▸ grewQ, P ▸ audits.1, P ▸ audits.2.1, P ▸ audits.2.2, r, r', ?_, nw, by simp [sn],
    z, q2.2, y, .open _ _ _ _ _ grewQ.1 h0, hp.trans P.symm, ry, yp ▸ grewS, by simp [taken], ?_, ?_⟩
  · simp [Member.Supplied, P, Q, Q5, vec_val, word_val, pu, ones, Vec.There]
  · rw [yp, hp]
    exact ⟨rfl, by simp [taken, word_val, S, S5, Q, Q5, IsWire, heldBits, node, vec_val], by
      simp +contextual [taken, word_val, S, S5, Q, Q5, IsPublic, IsPicks, shown, vec_val, deg]⟩
  · rw [Member.pourFrom, if_pos ⟨yp ▸ s1.2.2.2.2.2.1, by simp [yp, S, S5, IsAudit], su.symm.trans on.2.1, yn⟩, Member.pour,
      if_pos ⟨⟨.inl st, dn.le⟩, hp ▸ onQ1.2.2.2.2.2.2.2.2.2.2.2.1, me.trans ym.symm⟩, if_pos all]
    rfl

end Refine.SeedEngineFirm.Proof
