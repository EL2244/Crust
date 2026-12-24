import Refine.Graupel.Witness.Deploy
import Refine.Graupel.Witness.Challenge
/-! # Parties that run through a batch, and two controls -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

/-- Party 0 of the deployment, on a key of zeros. -/
def secrets (O : Table') : Secrets :=
  let T : Table := ⟨⟨0, 0, 0, 0, 0⟩, O (.expandA 0), 0, 0⟩
  ⟨0, 2, 3, T, hash (.sharing T.toPublished 2 3), 0, 0⟩
def setting (O : Table') : Setting :=
  ⟨ext reading O, reading, O, deployment.F, deployment.oracles O, deployment.hashes O, deployment.prfs O, secrets O,
    (by decide : 2 ≤ 2 ∧ 2 ≤ 3 ∧ 3 ≤ 128 ∧ 0 < 3), rfl,
    J, load (secrets O).table, deployment.law _, deployment.R, deployment.reports O, deployment.file (secrets O).table,
    deployment.ring _, deployment.signing _⟩
/-- One block for the parties 0 and 1. -/
def task : Task := ⟨{0, 1}, 0⟩
theorem fit (O : Table') : (setting O).Fit (store (secrets O)) task :=
  have h := deployment.stored O (secrets O) rfl rfl (by decide : 0 < 3) rfl rfl
  ⟨h.1, h.2, (by decide : 0 ∈ task.signers), (by decide : 2 ≤ #task.signers), (by decide : ∀ j ∈ task.signers, j.val < 3),
    passes _⟩
/-- A table on which each answer of H gives a good challenge. -/
def lucky : Table' := fun z => match z with
  | .H _ => goodAnswer
  | z => (Oracle.dist z).support_nonempty.some

theorem reaches (hP : Parties) : Reaches := by
  refine ⟨reaches_of hP, ?_, setting lucky, _, _, fit _, fun _ => good⟩
  obtain ⟨O, hs, ho⟩ := Hash.computes.1 reading
  exact ⟨setting O, _, _, fit O, if_pos ho, hs⟩

theorem controls (hP : Parties) : Controls := by
  let C := setting lucky
  have hf : C.Fit _ task := fit lucky
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, st, m, hx, e, -⟩ := reaches_of hP C _ task (arr 48#usize 0) hf
    let s : State C.E := ⟨{ C.p with id := 2 }, fun _ => .idle, fun _ => none⟩
    have := (h C s 0 _ x (arr 48#usize 0) hf.1 rfl).1 task hx
    have hy (seed) : C.step s 0 (.start task) seed = (.refused, s) := by
      simp only [Setting.step, _root_.Graupel.step, s]
      rw [if_neg (fun h => absurd h.1 (by decide))]; rfl
    simp only [e, spec_ok, hy, reply] at this
    exact absurd this.1 (by simp)
  · obtain ⟨hk, ht, h1, h2, h3, -⟩ := hf
    obtain ⟨st, m, -, -, c₁⟩ := start_ok C (first C) 0 hP _ task (arr 48#usize 0) rfl rfl hk ht h1 h2 h3
    rw [step_start C (first C) 0 rfl rfl, if_pos ⟨h1, h2, h3⟩] at c₁
    dsimp only at c₁
    generalize hs : (first C).put 0 (.coinCommitted _ _ _ _ _) = s at c₁
    obtain ⟨string, tid, o, c, hr⟩ : ∃ string tid o c, s.run 0 = .coinCommitted task string tid o c := ⟨_, _, _, _, hs ▸ put_run ..⟩
    have hp : s.secrets = C.p := hs ▸ rfl
    let L : ByParty Digest := fun j => if j ∈ task.signers then some (c + 1) else none
    have hL : On (· ∈ task.signers) L := fun j => by simp only [L]; split <;> simp_all
    have := h C s 0 hp st (slice (row (entries L)) (fits ((row_length_le task L hL).trans (by norm_num)))) _ _ _ _ _ hr c₁
      L hL (bytes_slice _ _)
    have hne : L C.p.id ≠ some c := by
      simp only [L, if_pos h1, ne_eq, Option.some.injEq]
      exact fun e => absurd (congrFun e 0) (by simp)
    rw [step_coinCommitments C s 0 hp hr, if_neg (fun h => hne h.2)] at this
    simp [openCoinUntested, to_vec_eq, reply] at this

theorem duty (hP : Parties) : Duty := by
  let C := setting lucky
  obtain ⟨hk, ht, h1, h2, h3, pass⟩ : C.Fit _ task := fit lucky
  obtain ⟨st₁, m₁, -, -, c₁⟩ := start_ok C (first C) 0 hP _ task (arr 48#usize 0) rfl rfl hk ht h1 h2 h3
  rw [step_start C (first C) 0 rfl rfl, if_pos ⟨h1, h2, h3⟩] at c₁
  generalize fixed 48 (arr 48#usize 0).val = string at c₁
  set tid := C.F.hash (.task C.p.handle task)
  set o := C.F.prf (C.p.keys C.p.id) (.coins C.p.id string .coinOpener ⟨tid, 0, 0⟩)
  set s₁ := (first C).put 0 (.coinCommitted task string tid o (C.O (.coinCommit tid C.p.id o)).1)
  obtain ⟨x₂, st₂, m₂, -, -, -, c₂⟩ := open_coin_ok C s₁ 0 hP rfl (t := task) (string := string) (tid := tid) (o := o)
    (by simp [s₁]) h1 st₁ (by simpa [s₁] using c₁)
  rw [step_coinCommitments C s₁ 0 rfl (t := task) (string := string) (tid := tid) (o := o)
    (c := (C.O (.coinCommit tid C.p.id o)).1) (by simp [s₁]) (commitments C task tid o),
    if_pos ⟨on_commitments C task tid o, by simp [commitments, openers, h1]⟩] at c₂
  set s₂ := s₁.put 0 (.coinOpened task string tid o (commitments C task tid o))
  have r₂ : s₂.run 0 = .coinOpened task string tid o (commitments C task tid o) := by simp [s₂]
  obtain ⟨x, st₃, m₃, -, e, -⟩ := commit_nonces_ok C s₂ 0 hP rfl h1 r₂ pass (fun _ => rfl) st₂ (by simpa [s₂] using c₂)
  let s := s₂.store (dig st₃.batch) .dropped
  have hst : C.Opened st₂ (s.run 0) := by
    show C.Opened st₂ (s₂.run 0)
    simpa [s₂] using c₂
  obtain ⟨claim, wrong⟩ := (hP C s 0 rfl).2.2.1 st₂ x _ _ _ _ _ r₂ hst
  have hl : x.length = 48 * #task.signers := by
    by_contra h
    simpa [e] using wrong h
  obtain ⟨l, hl', hx⟩ := exists_row (m := 48) (bytes x.val) _ (by rw [bytes_length]; exact hl)
  obtain ⟨o', ho, rfl⟩ := exists_entries task.signers l hl'
  have := claim o' ho hx.symm
  simp only [e, spec_ok] at this
  rw [if_neg (by simp [s, State.store])] at this
  have fresh := ((hP C s₂ 0 rfl).2.2.1 st₂ x _ _ _ _ _ r₂ hst).1 o' ho hx.symm
  simp only [e, spec_ok] at fresh
  rw [if_pos (show s₂.batch _ = none from rfl)] at fresh
  exact ⟨C, s₂, task, st₂, x, o', rfl, ⟨_, _, _, _, r₂⟩, hst, ho, hx.symm, _, e, fresh.1, this⟩
end Refine.Graupel.Witness
