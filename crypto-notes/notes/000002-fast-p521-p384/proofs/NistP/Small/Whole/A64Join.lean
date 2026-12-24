import NistP.Small.Text.AnyJoin
import NistP.Small.Served.JoinedAt
import NistP.Small.Served.A64Base
import NistP.Small.RoutineA64.Sound
/-! # The AArch64 assembly under the C text, with the routines that a word CHOICE names -/
namespace NistP.Small.Text
open Isa Isa.Core Isa.X86 A64

/-- The words CPU and MODE as fastp_init writes them -/
def onCpu (D : Dump) (cpu : ℕ) : Dump := { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu }

theorem key_spare (D : Dump) {k : ℕ} (h : k % 10 = 9) (v : ℕ) : Dump.key { D with constants := D.constants.set k v } = D.key := by
  have c (i : ℕ) : Dump.constant { D with constants := D.constants.set k v } i = D.constant i := by
    simp only [Dump.constant]
    congr 1
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · exact List.getElem?_set_ne (by simp only [slot]; omega)
    · rfl
  simp only [Dump.key, c]; rfl

theorem key_onCpu (D : Dump) (cpu w : ℕ) : ((onCpu D cpu).chosen w).key = (D.chosen w).key := by
  have : (onCpu D cpu).chosen w = onCpu (D.chosen w) cpu := by
    simp only [onCpu, Dump.chosen, List.set_comm (i := 169) _ _ (show 169 ≠ 129 by decide), List.set_comm (i := 169) _ _ (show 169 ≠ 109 by decide)]
  rw [this]
  exact (key_spare { D.chosen w with constants := (D.chosen w).constants.set 129 (cpu &&& 280) } (k := 109) rfl cpu).trans (key_spare _ rfl _)

theorem wholes_onCpu [Routines] {C : Curve} {D : Dump} {w : ℕ} (h : Wholes C (D.chosen w).consts) (u : ℕ) : Wholes C ((onCpu D u).chosen w).consts := by
  rwa [Dump.consts_key, key_onCpu, ← Dump.consts_key]

theorem joined_chosen [Routines] {env p A F C R X} {D : Dump} {w : ℕ} (cpu u : ℕ) (s : ∀ pace, ∀ i ∈ D.numbers, Serves env p A (call p F) C (forCpu (D.chosen w) cpu pace) R X i)
    (c : ∀ pace, Cleans env p A (call p F (wipeRun (forCpu (D.chosen w) cpu pace)))) (f : fit (D.chosen w)) :
    JoinedAt env p A (call p F) C ((onCpu D cpu).chosen w) R X false pacesOf ∧ JoinedAny env p A (call p F) C ((onCpu D cpu).chosen w) ((onCpu D u).chosen w) R X false pacesOf := by
  have e (v) : ((onCpu D cpu).chosen w).paced v = forCpu (D.chosen w) cpu v := by
    rw [forCpu, Routed.mode_chosen]
    simp only [onCpu, inMode, Dump.chosen, Dump.paced, List.set_comm (i := 169) _ _ (show 169 ≠ 119 by decide)]
  have g : fit ((onCpu D cpu).chosen w) := fit_with (D := D.chosen w) f _
  exact ⟨.of pacesOf_ne (fun v _ => e v ▸ c v) (fun i hi v _ => e v ▸ s v i hi) g fun _ => rfl,
    .of ⟨_, rfl, (key_onCpu ..).trans (key_onCpu ..).symm⟩ pacesOf_ne (fun v _ => e v ▸ c v) (fun i hi v _ => e v ▸ s v i hi) g fun _ => rfl⟩

end NistP.Small.Text
