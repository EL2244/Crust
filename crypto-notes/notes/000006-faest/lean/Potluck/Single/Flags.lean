import Potluck.Single.FlagsDefs
import Potluck.Single.Defer
import Potluck.Single.Count
import Faest.Proof.MultSim
/-! The flags of the simulated game are rarely raised. -/
namespace Faest.Single
open Prog
variable {C : Ctx} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat}

namespace Flags
open SimBad

theorem lazy_crowded (hP : Ctx.ParamsOK C.P) (fuel pk) {α : Type} {X : Prog (SignerSig C (LTok C)) α} {n : Nat}
    (hX : X.AtMost SignerQ.isPre n) :
    wp (X.simulate (lazySigner fuel pk) ({}, [])) [] (fun r => ind (Crowded C r.1.2)) ≤ C.epsMult n := by
  have key := lazy_masks fuel pk hX (fun ms H => Mult.pot H (ms.map (·.iv)) (n - ms.length))
    (fun ms iv H => Mult.pot H (iv :: ms.map (·.iv)) (n - (ms.length + 1))) (Rat.le_refl (a := 0))
    (fun ms H iv l _ => by simp only [List.map_cons, List.length_cons, avg_const, Rat.le_refl])
    (fun ms lbl H hl => by
      rw [Rat.add_zero, show n - ms.length = n - (ms.length + 1) + 1 by omega]
      exact Mult.pot_step H lbl _ _)
  rw [Rat.mul_zero, Rat.add_zero] at key
  have h0 := Mult.Psi_init hP n
  simp only [Mult.Psi, List.map_nil, List.length_nil] at h0 key
  refine Rat.le_trans (wp_mono _ _ fun r => ?_) (Rat.le_trans key h0)
  have := Mult.Psi_final (N := n) (st := { recs := r.1.2.2.map fun m => ⟨0, 0, none, m, 0, 0⟩ }) r.2
  simpa only [Mult.Psi, Mult.Many, Mult.ivs, Crowded, List.map_map, Function.comp_def, List.length_map] using this

theorem simPlay_lazy (strong) (A : C.PreForger) (pk c f) :
    wp (simPlay C strong A pk) c f =
      wp ((play C (LTok C) strong A pk).simulate (lazySigner (2 ^ 32) pk) ({}, [])) c f := by
  unfold simPlay
  refine (defer_wp (fun t : LTok C => (gen C 6).bind fun g => .pure (t.1.fill g, t.2))
    (fun _ _ _ _ => ?_) (fun s c f => ?_) (fun t mu s c f => ?_) strong A pk _ c f).symm
  · simp only [lazySigner, lazyAsk, simSigner, bind_eq, pure_eq]
  · simp only [lazySigner, expect_bind, expect_gen, expect_pure]
    exact lazy_pre_eq pk s c f
  · simp only [lazySigner, lazyFin, simSigner, pure_eq, wp_bind, wp_gen, wp_pure, expect_bind, expect_gen,
      expect_pure]

end Flags

theorem bad_bound (_hC : C.OK) (hA : C.PreBounded A q qs qp) (strong pk) :
    wp (simPlay C strong A pk) [] (fun r => ind (r.1.2.1.bad = true)) ≤
      epsProg C (counts C q (qs + qp)) (qs + qp) := by
  rw [Flags.simPlay_lazy]
  exact Flags.lazy_bad _ pk (play_fin hA strong pk) (play_h23 hA strong pk)

theorem collide_bound (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong pk) :
    wp (simPlay C strong A pk) [] (fun r => ind (collide C r.1.2.2 = true)) ≤ epsClash C (qs + qp) := by
  rw [Flags.simPlay_lazy]
  exact Flags.lazy_collide hC.params _ pk (play_pre hA strong pk)

theorem crowded_bound (hC : C.OK) (hA : C.PreBounded A q qs qp) (strong pk) :
    wp (simPlay C strong A pk) [] (fun r => ind (Crowded C r.1.2)) ≤ C.epsMult (qs + qp) := by
  rw [Flags.simPlay_lazy]
  exact Flags.lazy_crowded hC.params _ pk (play_pre hA strong pk)

end Faest.Single
