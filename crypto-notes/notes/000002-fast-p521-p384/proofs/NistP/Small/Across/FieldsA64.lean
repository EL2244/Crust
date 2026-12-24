import NistP.Small.Across.Cuts
import NistP.Small.Across.Places
import NistP.Small.A64.Settled
/-! # The fields of AArch64 -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

theorem assembly64 {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} {F cpu} (s : sound D) (k : kinds X86.secrets A64.publics D) (u : unchosen D)
    (serves : ∀ dit ∈ [(0 : W), 1], ∀ v, ∀ i ∈ D.numbers, Serves env A64.machine (A64.aapcs dit) (A64.call A64.machine F) C (A64.forCpu D cpu v) R X i)
    (runs : ∀ m ∈ A64.modes, ∀ v, Tells env A64.machine F (A64.inMode D m.1 cpu v) m.2)
    (left : ∀ m ∈ A64.modes, ∀ v, ∀ r ∈ A64.publicRuns (A64.inMode D m.1 cpu v), ∃ f, Settled env A64.machine (A64.aapcs m.2) (A64.call A64.machine F r) f)
    (cleans : ∀ dit ∈ [(0 : W), 1], ∀ v, Cleans env A64.machine (A64.aapcs dit) (A64.call A64.machine F (wipeRun (A64.forCpu D cpu v)))) :
    Assembly env A64.machine abis (entry64 F) stack64 (A64.call A64.machine F) C { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } R X [109, 119] where
  some := by simp [abis]
  form r := ⟨A64.unasked r, [], A64.unasked r, rfl, by simp [A64.unasked], fun _ h => .inr h, by
    have := machine64.1
    simp only [A64.call, A64.deep, stack64] at this ⊢; split_ifs <;> omega⟩
  deep r v e _ := by
    have z : ((r.consts.filter (!(A64.unasked r).contains ·.1)).lookup 169).getD 0 = 0 := e ▸ unchosen_elim u (by simp [Dump.paced])
    simp only [A64.call, stack64, A64.deep, z, Nat.zero_div, Nat.zero_mod, Nat.max_self, ite_self, if_true]
  sound := sound_with s (by simp)
  serves := both fun dit hd v i hi _ => serves dit hd v i hi
  told := both fun dit hd v i hi _ => by
    have m := A64.mode_mem cpu hd
    by_cases lt : i < 100
    · have k := (kinds_elim (kinds_with k ((D.constants.set 129 (cpu &&& 280)).set 109 cpu)) v hi lt).1
      rw [Dump.runOf, if_pos lt]
      rcases k with ⟨-, h⟩ | ⟨q, h⟩
      · exact (runs _ m v).secret i hi lt h
      · obtain ⟨y, a⟩ := left _ m v _ (List.mem_append_left _ (List.mem_map_of_mem q))
        exact .of_settled a h ((runs _ m v).open' i hi lt h)
    · obtain ⟨n, hn, rfl⟩ := digest_of hi lt
      simp only [Dump.runOf, show ¬ 100 + n < 100 by omega, if_false, Nat.add_sub_cancel_left]
      exact (runs _ m v).digest n hn
  cleans := both fun dit hd v _ => ⟨⟨_, cleans dit hd v⟩, (runs _ (A64.mode_mem cpu hd) v).wipe⟩

end NistP.Small.Across
