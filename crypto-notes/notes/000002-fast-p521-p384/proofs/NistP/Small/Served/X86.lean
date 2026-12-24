import NistP.Small.Served.Obeys
import NistP.Small.X86.Main
import NistP.Small.Prep.Builds
/-! # From the checks of the x86-64 runs -/
namespace NistP.Small.X86
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {F : Field} {d : Done} {D : Dump} {vs : List ℕ} {v i : ℕ}

theorem caseOk_serves (hl : Loaded env p) (P : Planned env p C R X F d) (h : caseOk p F X.le d D (vs, i)) (hv : v ∈ vs) (lt : i < 100) : Serves env p sysV (call p F) C (D.paced v) R X i := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  obtain ⟨f, j, h⟩ := caseOk_elim h hv
  unfold runOk at h
  dsimp only at h
  simp only [Serves, Dump.runOf, if_pos lt]
  split at h
  · obtain ⟨n, h⟩ := foundOk_elim h
    simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨c, f⟩, w, rfl, -⟩ := h
    obtain ⟨v, o, r, M⟩ := Done.over_sound hl hp g w
    exact ⟨_, ⟨c, .inl v, o, r, by omega⟩, judged_computes lt j M⟩
  · obtain ⟨n, c, f, w, e⟩ := wholly_elim h
    cases of_decide_eq_true e
    obtain ⟨v, o, r, M⟩ := Done.whole_sound hl hp g w
    exact ⟨_, ⟨c, .inr ⟨v, fun q => ‹¬ _› q.1⟩, o, r, by omega⟩, judged_computes lt j M⟩

theorem digestOk_serves (hl : Loaded env p) (P : Planned env p C R X F d) (h : digestOk p F X.le d D (vs, i)) (hv : v ∈ vs) : Serves env p sysV (call p F) C (D.paced v) R X (100 + i) := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  obtain ⟨n, c, f, w, net, -, k⟩ := digestOk_elim h hv
  obtain ⟨v, o, r, M⟩ := Done.whole_sound hl hp g w
  simp only [Serves, Dump.runOf, show ¬ 100 + i < 100 by omega, if_false, Nat.add_sub_cancel_left]
  exact ⟨_, ⟨c, .inr ⟨v, by omega⟩, o, r, fun _ => k⟩, digest_computes (tree_digest _ _ ▸ net) M⟩

end NistP.Small.X86
