import Rime.Mldsa87.Proof.ToolProductSpec
import Rime.Mldsa87.Proof.ToolTable
open Common.Hop.Moment
noncomputable section
namespace Rime.Kit
open Classical Function Common
open scoped ENNReal
variable {Z F β : Type} [Fintype F]

theorem product_redraw {U : F → Type} {ν : (f : F) → PMF (U f)} {π : PMF ((f : F) → U f)} (h : ∀ g, π g = ∏ f, ν f (g f))
    (f : F) (K : ((f : F) → U f) → PMF β) : (π.bind fun g => (ν f).bind fun v => K (update g f v)) = π.bind K := by
  let e : ((f : F) → U f) × U f ≃ ((f : F) → U f) × U f :=
    Function.Involutive.toPerm (fun u => (update u.1 f u.2, u.1 f)) fun u => by simp
  have keep (u : ((f : F) → U f) × U f) : π (e u).1 * ν f (e u).2 = π u.1 * ν f u.2 := by
    show π (update u.1 f u.2) * ν f (u.1 f) = _
    rw [h, h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f), ← Finset.mul_prod_erase _ (fun i => ν i (u.1 i)) (Finset.mem_univ f),
      update_self, Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
    ring
  ext b
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [← ENNReal.tsum_prod (f := fun g v => π g * ν f v * K (update g f v) b)]
  calc _ = ∑' u, π (e u).1 * ν f (e u).2 * K (e u).1 b := tsum_congr fun u => by rw [keep]; rfl
    _ = ∑' u : ((f : F) → U f) × U f, π u.1 * ν f u.2 * K u.1 b := e.tsum_eq fun u => π u.1 * ν f u.2 * K u.1 b
    _ = _ := by
      rw [ENNReal.tsum_prod (f := fun g v => π g * ν f v * K g b)]
      exact tsum_congr fun g => by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem fill_product {V : Z → Type} {ν : (z : Z) → PMF (V z)} {e : F → Z} {T : Tab V} {π : PMF ((f : F) → V (e f))}
    (he : Injective e) (h : ∀ g, π g = ∏ f, ν (e f) (g f)) (h0 : ∀ f, T (e f) = none) (p : Prog Z V β) :
    (π.bind fun g => lazy ν p (put e T g Finset.univ.toList)) = lazy ν p T := by
  have all (l : List F) (hl : l.Nodup) : (π.bind fun g => lazy ν p (put e T g l)) = lazy ν p T := by
    induction l with
    | nil => exact PMF.bind_const _ (lazy ν p T)
    | cons f l ih =>
      obtain ⟨hf, hl⟩ := List.nodup_cons.1 hl
      rw [← product_redraw h f, ← ih hl]
      refine congrArg _ (funext fun g => ?_)
      simp only [put, put_update hf, update_self]
      exact fill p ((put_off fun f' hf' c => hf (by rw [← he c]; exact hf')).trans (h0 f))
  exact all _ (Finset.nodup_toList _)
theorem products : Products := by
  refine ⟨fun O F β VO νO U _ ν π p h => ?_, fun _ _ _ _ _ => rfl⟩
  simp only [← lazy_given ν]
  rw [← fill_product (V := Two VO U) (ν := laws νO ν) (e := Sum.inr) (π := π) Sum.inr_injective h (fun _ => rfl) p]
  refine congrArg _ (funext fun g => congrArg _ (funext fun z => ?_))
  rcases z with z | f
  · exact put_off (V := Two VO U) (e := Sum.inr) fun _ _ => nofun
  · exact put_on (V := Two VO U) (e := Sum.inr) Sum.inr_injective (by simp)
end Rime.Kit
