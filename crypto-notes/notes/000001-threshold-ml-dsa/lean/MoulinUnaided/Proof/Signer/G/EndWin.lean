import MoulinUnaided.Proof.Box.BasePlus
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G}

theorem bind_true_le {α : Type} (p : PMF α) {f g : α → PMF Bool} (h : ∀ a, f a true ≤ g a true) :
    p.bind f true ≤ p.bind g true := by
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
theorem pure_true_le {a b : Bool} (h : a = true → b = true) : PMF.pure a true ≤ PMF.pure b true := by
  cases a
  · simp [PMF.pure_apply]
  · rw [h rfl]
theorem verdict_guess {o : Output} {l : List KeyState}
    (h : ∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2) : fixed O (Moulin.Proof.Box.verdict o l) true = 1 := by
  have e : fixed O (Moulin.Proof.Box.verdict o l) = PMF.pure true := by
    unfold Moulin.Proof.Box.verdict
    simp only [decide_eq_true h, Bool.or_true]
    split
    · split
      · simp only [fixed_bind, fixed_pure, PMF.bind_const]
      · simp only [fixed_bind, fixed_pure, PMF.bind_const]
    · simp only [fixed_bind, fixed_pure, PMF.bind_const]
  rw [e, PMF.pure_apply_self]
theorem Duo.Facts.unmet (F : D.Facts O) (n : Noises G) {key : StoredShare} (x : D.Has O key) {m mu : Bytes}
    (h : Unmet (D.plus O n) key m mu) : mu ∉ (D.holder key.of).tries.mus := fun hm => by
  obtain ⟨a, ha, ⟨u, hu, y⟩, e⟩ := F.signed key.of _ (Duo.holder_at x.lt) mu hm
  refine h (D.onWave O n a) (List.mem_map_of_mem ha) ⟨u, ?_, ?_⟩ (by rw [Duo.onWave_mu, e])
  · rw [Duo.onWave_run]; exact hu
  · rw [Duo.onWave_run, Duo.onWave_start]; exact y

theorem ends : Ends := by
  refine ⟨fun G O D _ F o n => ?_, fun G O D o ⟨g, hg, k, hk, _, y⟩ => verdict_guess ⟨g, ?_, k, hk, y⟩⟩
  · cases o with
    | forged no m σ =>
      cases e : D.1.s.stored[no]? with
      | none => simp [verdict, e, PMF.pure_apply]
      | some x =>
        have h := F.recs x (List.mem_of_getElem? e)
        have hl := h.live
        have hk := Duo.holder_at h.lt
        have hu (mu) := F.unmet n h (m := m) (mu := mu)
        generalize D.holder x.2.of = k at hl hk hu
        obtain ⟨_, _, _, _, live, t⟩ := k
        cases hl
        simp only [verdict, Duo.plus_recs, e, Option.elim, Moulin.Proof.Box.verdict, Sim.last, Option.map, hk, forges, hash_eq,
          fixed_bind, fixed_call, PMF.pure_bind, fixed_digest, fixed_pure, PMF.bind_bind]
        refine bind_true_le _ fun ok => pure_true_le fun z => ?_
        rw [decide_eq_true_eq] at z
        rw [decide_eq_true (⟨z.1, hu _ z.2⟩ : ok ∧ _), Bool.true_or]
    | found no k =>
      cases e : D.1.s.stored[no]? with
      | none => simp [verdict, e, PMF.pure_apply]
      | some x =>
        have h := F.recs x (List.mem_of_getElem? e)
        simp only [verdict, Duo.plus_recs, e, Option.elim, fixed_map, fixed_call, PMF.pure_map]
        by_cases z : Finds (O (.a x.2.rho)) x.2.T k
        · rw [verdict_guess ⟨(x.2.of, k), by simp [Sim.last, e], _, Duo.holder_at h.lt, _, h.live, z⟩]
          exact PMF.coe_le_one ..
        · simp [z, PMF.pure_apply]
  · cases o
    · exact hg
    · exact List.mem_append_right _ hg
end MoulinUnaided.Box
