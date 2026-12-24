import MoulinMajority.WithoutKeyFile.Algorithms.Proof.KemRowLast
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.KemRowTool
open Common.Hop MoulinMajority.ManyKeys
open MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.OnBytes MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open Common (Layer Nothing onBelow)
open Common.Hop (tools)
variable {G : Setup} (k : Kit G) (level : ℕ)

theorem below_grows (hk : k.Ok) : ∃ Inv, Grows (kemBelow k level) isOra (Sum.elim (fun _ => false) fun _ => true) Inv
    (8 + (0 * max 1 1 + 0 * 8)) (2 ^ 39 * max 1 1 + 2 ^ 30 * 8) fun j => 2 * j ^ 2 + 2 ^ 19 * j + 2057 :=
  ⟨_, Grows.comp_of (L := probed k level) (Inv := Grown) (safeMany_profile k)
    ⟨probed_start k level _, probed_marks k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    ⟨probed_start k level _, probed_sent k level hk, fun a s j h => calls_true (probed_last k level a s j h), grown_up⟩
    (.of_steps (safeMany_steps k)) fun a s j h _ => below_last k level a s j h⟩
theorem below_reads : (kemBelow k level).Reads isOra (fun _ => false) (fun _ => ())
    (ManyKeys.ansK k (α := Told' G) fun _ _ => pure false) fun _ => 2 :=
  have r := ManyKeys.reads_kem k (α := Told' G) fun _ _ => pure false
  ⟨fun s x hx => (congrFun (congrFun (below_host k level) x) s).trans (r.host s x hx), r.weigh⟩

theorem kem_solver : KemSolver := by
  intro G k level n hk
  obtain ⟨a1, I1, r1, s1, m1, -, -⟩ := leads_meeting k hk n 2 (α := Aim)
  obtain ⟨a2, I2, r2, s2, m2, -, -⟩ := leads_gate k 2
  obtain ⟨I3, g3⟩ := below_grows k level hk
  have r3 := below_reads k level
  have r23 := Made.reads_comp r2 r3
  have r := Made.reads_comp r1 r23
  have g23 := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1 (.of_steps s2) (.of_steps m2) g3
  have g := Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r23).1 (.of_steps s1) (.of_steps m1) g23
  refine g.solver (data := fun _ => ()) (fun _ _ _ => trivial) (ans := fun _ x => _) (c := fun _ => 2)
    ⟨r.host, fun _ => r.weigh ((), (), ())⟩ (kem_routine G k level n hk).1 rfl fun N => ?_
  have e : (1 + 1 * (128 + 128 * N + 128) + 1) ^ 2 = 16384 * N ^ 2 + 66048 * N + 66564 := by ring
  have e' : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
  simp only [own, id, e, e', max_self, show max 1 2 = 2 from rfl]
  omega
theorem claims : Claims := ⟨copied, kem_solver, small⟩
end MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
