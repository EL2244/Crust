import Aggregate.Statement.Tabled
import Aggregate.Proof.Quantum
/-! Extraction at each table bounds the proof system's terms. -/
noncomputable section
namespace Aggregate
open Classical Common Function Form
open scoped ENNReal
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

theorem run_ne_top {α : Type} (p : Closed α) (E : α → Prop) : (wp p fun r => ind (E r)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((wp_mono _ fun _ => by unfold ind; split_ifs <;> simp).trans (wp_const p 1).le)
theorem run_mono {α : Type} (p : Closed α) {E E' : α → Prop} (h : ∀ r, E r → E' r) :
    (wp p fun r => ind (E r)).toReal ≤ (wp p fun r => ind (E' r)).toReal :=
  ENNReal.toReal_mono (run_ne_top p _) (wp_mono _ fun r => ind_mono (h r))

/-- A bound for each draw of keys, table and salt is a bound on the mean. -/
theorem failure_le_each {M : F.Machine U} {table bad} {ε : ℝ} (h : ∀ keys T s,
    (wp (play M keys T s : Closed _) fun r => ind (r.accepted ∧ bad (F.stmt T s r.sub) r.wit)).toReal ≤ ε)
    (h0 : 0 ≤ ε) : Form.failure M table bad ≤ ε := by
  rw [failure_eq, onTables]
  refine ENNReal.toReal_le_of_le_ofReal h0 ((wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right
      ((ENNReal.le_ofReal_iff_toReal_le (run_ne_top _ _) h0).2 (h keys T s)) _) _).trans ?_)
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, wp_const, le_refl]

theorem nonempty_of_closed {α : Type} : Closed α → Nonempty α
  | .ret a => ⟨a⟩
  | .draw μ k => nonempty_of_closed (k μ.support_nonempty.some)
  | .ask x _ => x.elim

theorem tabled : Tabled F U := by
  intro A n ε h hn
  have one : ∀ keys T s, (wp (play A.machine keys T s : Closed _) fun r =>
      ind (r.accepted ∧ ¬ F.proof.rel (F.stmt T s r.sub) r.wit)).toReal ≤ ε n := fun keys T s => by
    refine le_trans ?_ (h T s n (proverAt A keys T s) (calls_bind (b := 0) (calls_serve (o := Sum.isRight)
      (fun x v => ?_) (hn _ T s) _) fun _ => trivial))
    · rw [ProofSystem.cheats, chance_eq]
      refine ENNReal.toReal_mono (wp_ind_ne_top _) (le_trans (wp_mono _ fun r => ind_mono fun a =>
        ⟨a.1, fun b => a.2 (b ⟨_, rfl⟩)⟩) ((run_le A keys T s fun x w =>
          ¬ ((∃ o, x = F.stmt T s o) → F.proof.rel x w)).trans (le_of_eq ?_)))
      simp only [bind_eq, pure_eq, wp_bind, wp_ret]
      rfl
    · cases x with
      | inl c =>
        refine host_calls (o := fun _ => false) (fun _ _ => calls_inside _ _) (fun _ => ?_) c v
        exact fun _ => trivial
      | inr c => exact ⟨le_rfl, fun _ => trivial⟩
  have h0 : 0 ≤ ε n := by
    obtain ⟨s⟩ := F.inhabited
    obtain ⟨keys⟩ : Nonempty (Fin U → Γ.PK × Γ.SK) := nonempty_of_closed (each U fun _ => Γ.keygen)
    exact ENNReal.toReal_nonneg.trans (one keys (fun _ => Classical.choice D.inhabited) s)
  exact ⟨failure_le_each one h0, fun aim => failure_le_each (fun keys T s => le_trans
    (run_mono _ fun r a => ⟨a.1, a.2 _⟩) (one keys T s)) h0⟩

theorem Quantum.tabled [Fintype F.proof.In] [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} :
    Quantum.Tabled F U W K := by
  intro B ext ε q d n hE hB
  have one : ∀ keys T s, (wp (play (B.machine ext) keys T s : Closed _) fun r =>
      ind (r.accepted ∧ ¬ F.proof.rel (F.stmt T s r.sub) r.wit)).toReal ≤ ε q d n := fun keys T s => by
    refine le_trans ?_ (hE T s W K (Quantum.served (Form.host (fun u => (keys u).2)
      (fun u m => inside (Γ.sign (keys u).2 m)) fun _ => sample (unif F.Salt)) (fun y => (F.stmt T s y.1, y.2))
      (B.tree (Form.pub keys) T s) ⟨[], [], []⟩) B.start q d n
      ⟨Quantum.plain_served _ _ _ _, (Quantum.counts_served _ _ (hB.2 _ T s).2 _).2⟩ hB.1)
    rw [chance_eq]
    refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
    simp only [Quantum.record, Quantum.recorded_served, Form.play, Quantum.Adversary.machine, bind_eq, pure_eq,
      serve_bind, wp_bind, serve_ret, wp_ret]
    exact wp_mono _ fun x => ind_mono fun h => ⟨h.1.1, fun b => h.2 (b ⟨_, rfl⟩)⟩
  have h0 : 0 ≤ ε q d n := by
    obtain ⟨s⟩ := F.inhabited
    obtain ⟨keys⟩ : Nonempty (Fin U → Γ.PK × Γ.SK) := nonempty_of_closed (each U fun _ => Γ.keygen)
    exact ENNReal.toReal_nonneg.trans (one keys (fun _ => Classical.choice D.inhabited) s)
  refine ⟨failure_le_each one h0, fun aim => failure_le_each (fun keys T s => ?_) h0⟩
  rw [Quantum.play_eq hB ext keys T s fun o ok _ => ok ∧ ∀ w, ¬ F.proof.rel (F.stmt T s o) w]
  exact le_trans (run_mono _ fun r a => ⟨a.1, a.2 _⟩) (one keys T s)
end Aggregate
