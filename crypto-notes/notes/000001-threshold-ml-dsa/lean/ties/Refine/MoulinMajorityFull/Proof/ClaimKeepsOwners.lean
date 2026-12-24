import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.RelayState
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function
variable {G : MoulinMajority.Setup}

def ProcOwners (p : Proc G) : Prop :=
  (∀ e ∈ p.runs, e.2.kind ≠ 5 → e.2.owner = e.1) ∧
  (∀ e ∈ p.runs, ∀ e' ∈ p.runs, e'.2.kind = 5 → e'.2.owner ≠ e.1) ∧
  (∀ b rd, p.ready.lookup b = some rd → b ≤ p.started ∧ ∀ e ∈ p.runs, e.1 ≠ b)

def OwnersApart (s : St G) : Prop := ∀ h p, s.procs h = some p → ProcOwners p

theorem ProcOwners.empty {p : Proc G} (hr : p.runs = []) (hrd : p.ready = []) : ProcOwners p := by
  refine ⟨fun e he => by simp [hr] at he, fun e he => by simp [hr] at he, fun b rd hb => by simp [hrd] at hb⟩

theorem ProcOwners.sub {p p' : Proc G} (hp : ProcOwners p) (hr : ∀ e ∈ p'.runs, e ∈ p.runs)
    (hrd : ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd) (hst : p.started ≤ p'.started) :
    ProcOwners p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun e he hk => h1 e (hr e he) hk, fun e he e' he' hk => h2 e (hr e he) e' (hr e' he') hk,
    fun b rd hb => ?_⟩
  obtain ⟨a, c⟩ := h3 b rd (hrd b rd hb)
  exact ⟨le_trans a hst, fun e he => c e (hr e he)⟩

theorem ProcOwners.start {p p' : Proc G} (hp : ProcOwners p)
    (howners : ∀ e ∈ p.runs, e.2.owner ≤ p.started) {r : RunOf G} (hk : r.kind ≠ 5) (ho : r.owner = p.started + 1)
    (hruns : p'.runs = (p.started + 1, r) :: p.runs) (hrd : p'.ready = p.ready) (hst : p'.started = p.started + 1) :
    ProcOwners p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun e he hke => ?_, fun e he e' he' hke' => ?_, fun b rd hb => ?_⟩
  · rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ho
    · exact h1 e he hke
  · rw [hruns] at he he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact absurd hke' hk
    rcases List.mem_cons.1 he with rfl | he
    · have := howners e' he'; simp only; omega
    · exact h2 e he e' he' hke'
  · rw [hrd] at hb
    obtain ⟨a, c⟩ := h3 b rd hb
    refine ⟨by rw [hst]; omega, fun e he => ?_⟩
    rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · simp only; omega
    · exact c e he

theorem ProcOwners.online {p p' : Proc G} (hp : ProcOwners p) (howners : ∀ e ∈ p.runs, e.2.owner ≤ p.started)
    {r : RunOf G} (hk5 : r.kind = 5) {rd0 : ReadyOf G} (hb0 : p.ready.lookup r.owner = some rd0)
    (hruns : p'.runs = (p.started + 1, r) :: p.runs) (hrd : p'.ready = p.ready) (hst : p'.started = p.started + 1) :
    ProcOwners p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨hb0le, hb0r⟩ := h3 r.owner rd0 hb0
  refine ⟨fun e he hke => ?_, fun e he e' he' hke' => ?_, fun b rd hb => ?_⟩
  · rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd hk5 hke
    · exact h1 e he hke
  · rw [hruns] at he he'
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases List.mem_cons.1 he with rfl | he
      · simp only; omega
      · exact fun hh => hb0r e he hh.symm
    rcases List.mem_cons.1 he with rfl | he
    · have := howners e' he'; simp only; omega
    · exact h2 e he e' he' hke'
  · rw [hrd] at hb
    obtain ⟨a, c⟩ := h3 b rd hb
    refine ⟨by rw [hst]; omega, fun e he => ?_⟩
    rw [hruns] at he
    rcases List.mem_cons.1 he with rfl | he
    · simp only; omega
    · exact c e he
theorem ProcOwners.reply {p p' : Proc G} (hp : ProcOwners p) {n0 : ℕ} {r0 r' : RunOf G} (hmem : (n0, r0) ∈ p.runs)
    (hk : r'.kind = r0.kind) (ho : r'.owner = r0.owner) (hruns : p'.runs = assoc p.runs n0 r')
    (hrd : p'.ready = p.ready) (hst : p'.started = p.started) : ProcOwners p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hm : ∀ e ∈ p'.runs, e = (n0, r') ∨ (e ∈ p.runs ∧ e.1 ≠ n0) := by
    intro e he; rw [hruns] at he
    unfold assoc at he
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at he
    exact he
  refine ⟨fun e he hke => ?_, fun e he e' he' hke' => ?_, fun b rd hb => ?_⟩
  · rcases hm e he with rfl | ⟨he, -⟩
    · simp only at hke ⊢; rw [ho]; exact h1 _ hmem (by rw [← hk]; exact hke)
    · exact h1 e he hke
  · have he0 : ∃ e0 ∈ p.runs, e0.1 = e.1 := by
      rcases hm e he with rfl | ⟨he, -⟩
      · exact ⟨_, hmem, rfl⟩
      · exact ⟨e, he, rfl⟩
    obtain ⟨e0, he0, hee⟩ := he0
    rw [← hee]
    rcases hm e' he' with rfl | ⟨he', -⟩
    · simp only at hke' ⊢; rw [ho]; exact h2 e0 he0 _ hmem (by rw [← hk]; exact hke')
    · exact h2 e0 he0 e' he' hke'
  · rw [hrd] at hb
    obtain ⟨a, c⟩ := h3 b rd hb
    refine ⟨by rw [hst]; exact a, fun e he => ?_⟩
    rcases hm e he with rfl | ⟨he, -⟩
    · exact c (n0, r0) hmem
    · exact c e he

theorem ProcOwners.ready {p p' : Proc G} (hp : ProcOwners p) (hfresh : ∀ e ∈ p.runs, e.1 ≤ p.started) {n0 : ℕ}
    {r0 : RunOf G} (hmem : (n0, r0) ∈ p.runs) (rd : ReadyOf G) (hruns : p'.runs = drop' p.runs n0)
    (hrd : p'.ready = (n0, rd) :: p.ready) (hst : p'.started = p.started) : ProcOwners p' := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hm : ∀ e ∈ p'.runs, e ∈ p.runs ∧ e.1 ≠ n0 := by
    intro e he; rw [hruns] at he
    simp only [drop', List.mem_filter, decide_eq_true_eq] at he
    exact he
  refine ⟨fun e he hke => h1 e (hm e he).1 hke, fun e he e' he' hke' => h2 e (hm e he).1 e' (hm e' he').1 hke',
    fun b rd' hb => ?_⟩
  rw [hrd] at hb
  by_cases e : b = n0
  · subst e
    refine ⟨by rw [hst]; exact hfresh _ hmem, fun e he => (hm e he).2⟩
  · have hb' : p.ready.lookup b = some rd' := by
      simpa [List.lookup, show (b == n0) = false from by simp [e]] using hb
    obtain ⟨a, c⟩ := h3 b rd' hb'
    exact ⟨by rw [hst]; exact a, fun e he => c e (hm e he).1⟩
end Refine.MoulinMajorityFull
