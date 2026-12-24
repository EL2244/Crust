import Sylvanite.Spec.Sponge.Defined
import Sylvanite.Proof.Math.Sponge.Lazy
import Sylvanite.Proof.Math.Final.DefinedSuites
/-! Liveness in the server games over a random permutation. -/
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure

theorem Defined.perm {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)] {Γ : Play Rpm Leak} {Γ'}
    {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {Y C red k ok f t l ps pw c}
    (H : Defined (Z := Z) Γ' S Y C red k ok f t)
    (h : Carries Γ Γ' (Shake.sponge.emul l) (Shake.sponge.limited l) ps pw c slack)
    (hp : ∀ q, ps q ≤ q.limited l) : DefinedP l Γ S k ok f t := by
  refine ⟨fun A n N T a b => ?_, fun A n N T a b => ?_⟩
  · have near := h.servers _ N ((cost_wrap (M := Rpm) (k := S.watch ok) (p' := ps)
      (fun q u => (cost_call _ (by simpa using hp q)).map _) a.weight {}).map (·.2.failed))
    refine near.1.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_) (H.real _ n T a.viaSim b)) le_rfl)
    exact Emul.adv_wrap (fun q _ => (Emul.Pass.call q).map _) (fun _ => .pure _) A ({} : Alive)
  · have near := fun b => h.servers _ N ((cost_wrap (M := Rpm) (k := transEach b) (p' := ps)
      (fun q u => by
        rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [transEach]
        · exact (cost_call _ (by simpa [Pop1.calls] using hp q)).map _
        · split
          · exact .pure ..
          · exact ((cost_call _ (hp _)).bind fun _ => (cost_call _ (hp _)).bind (m := 0)
              fun _ => .pure ..).mono (by simp [Pop1.calls, Srv.limited, Srv.keccaks, Srv.long]))
      a.weight ()).map Prod.fst)
    have p : ∀ b q u, (Shake.sponge.emul l).Pass (transEach (Leak := Leak) b q u) (transEach b q u) := by
      intro b q u
      cases q
      exacts [(Emul.Pass.call _).map _,
        .ite (.pure _) ((Emul.Pass.call _).bind fun _ => (Emul.Pass.call _).bind fun _ => .pure _)]
    simp only [Emul.adv_wrap_fst (p _)] at near
    exact ((near false).gap_both (near true)).trans (by gcongr; exact H.popriv1 _ n T a.viaSim b)

theorem exactPrice_le' (l q) : exactPrice l q ≤ q.limited l :=
  (Nat.le_add_right ..).trans (exactPrice_le (n := 0) (Nat.zero_le _) q)

end Sylvanite.Final
