import NistP.Small.Extra.Arm
import NistP.Small.A64.Cleared
import NistP.Small.A64.LeftOnMachine
import NistP.Small.Served.A64Base
/-! # From the text without SVE to the whole machine -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86

theorem extra_base {env C R X F E m i} (h : Extra (onlyEnv plain env) base C R X F E m i) : Extra env machine C R X F E m i := by
  obtain ⟨a, b, ⟨f, c, d⟩, e⟩ := h
  unfold Extra Serves
  rw [← base_call]
  exact ⟨keeps_base a, fun x y => under_base (b x y), ⟨f, base_performs c, d⟩, offered_base e⟩

theorem reads_base {env C R X F E m} (h : Reads (onlyEnv plain env) base C R X F E m) : Reads env machine C R X F E m := by
  obtain ⟨⟨c, f, v, a⟩, b, ⟨g, s, t⟩, e⟩ := h
  rw [base_call] at a b s e
  refine ⟨?_, fun y => under_base (b y), ⟨g, base_performs s, t⟩, offered_base e⟩
  rw [← base_eq] at v a
  exact ⟨c, f, only_valid v, a⟩

end NistP.Small.A64
