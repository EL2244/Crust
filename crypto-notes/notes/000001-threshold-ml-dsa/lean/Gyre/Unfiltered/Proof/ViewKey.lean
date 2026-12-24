import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Proof.ViewArith
import Gyre.Unfiltered.Proof.ViewServe
open Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Gyre.Unfiltered.Views
attribute [local irreducible] unif box setup play draw

theorem Views.key_first {α ρ L κ β γ : Type} (first : P ρ) {gen : P (L × Option κ)} {p : P β} {p' : P γ}
    {mk : β → γ → κ} (hK : Eqv gen (gen >>= fun r => r.2.elim (pure (r.1, none)) fun _ =>
      p >>= fun a => p' >>= fun b => pure (r.1, some (mk a b))))
    (void : α) (F : ρ → L → κ → P α) (G : β → γ → ρ → L → P α)
    (h : ∀ x seen a b, Leaf p a → Leaf p' b → Eqv (F x seen (mk a b)) (G a b x seen)) :
    Eqv (first >>= fun x => gen >>= fun r => r.2.elim (pure void) fun key => F x r.1 key)
      (p >>= fun a => p' >>= fun b => first >>= fun x => gen >>= fun r =>
        r.2.elim (pure void) fun _ => G a b x r.1) := by
  refine Eqv.symm (Eqv.trans (Eqv.bind_right fun a _ => Eqv.comm _ _ _) ((Eqv.comm _ _ _).trans
    (Eqv.bind_right fun x _ => ?_)))
  refine Eqv.trans (Eqv.bind_right fun a _ => Eqv.comm _ _ _) ((Eqv.comm _ _ _).trans (Eqv.symm ?_))
  refine (hK.bind_left _).trans ?_
  rw [bind_assoc]
  refine Eqv.bind_right fun r _ => ?_
  obtain ⟨seen, _ | key⟩ := r
  · exact ((Eqv.drop _ _).trans (Eqv.drop _ _)).symm
  · simp only [Option.elim_some, bind_assoc, pure_bind]
    exact Eqv.bind_right fun a ha => Eqv.bind_right fun b hb => h x seen a b ha hb

theorem hopKey : KeyLaw → Coupling → HopKey := by
  intro hK hC 𝒜
  refine Eqv.Pr (Eqv.bind_right fun A _ => ?_)
  simp only [toKey, game_eq, keyless]
  refine key_first _ (hK A) false
    (fun rho seen key => play (𝒜 rho A key.2 seen) A rho key.2
      (draw A key.1 (key.2 - A.app key.1) 0 (fun _ => none) fun _ => True) (wins A rho key.2))
    (fun s1 s2 rho seen => play (𝒜 rho A (A.app s1 + s2) seen) A rho (A.app s1 + s2)
      (draw A 0 0 (A.app s1 + s2) (fun _ => none) fun _ => True) (wins A rho (A.app s1 + s2)))
    fun rho seen s1 s2 h1 h2 => ?_
  simp only [add_sub_cancel_left]
  exact play_congr (fun s r mu => hC A s1 s2 s r mu (infNorm_box h1) (infNorm_box h2)) _ _ _ _ _

end Gyre.Unfiltered
