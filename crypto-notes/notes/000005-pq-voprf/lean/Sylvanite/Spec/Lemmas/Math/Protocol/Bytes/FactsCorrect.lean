import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsVal
import Sylvanite.Spec.Concrete
import Sylvanite.Spec.Lemmas.Math.Protocol.Correct
import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
/-!
Every output of the concrete `enc` lies in the support of the suite's `encCoins`, and an outcome of a branch after a
uniform coin lies in the computation's output support.
-/
namespace Sylvanite
open Params _root_.Sylvanite.Comp Suite

theorem Suite.mem_encCoins_of {S : Suite} {h xs} {c : S.Enc} (hw : c.w ∈ S.Dw.support)
    (h0 : ¬ ∃ j, S.P.slots c.w j = 0)
    (hβ : c.β ∈ (S.Dβ fun b j => S.P.mult h b * S.muOf xs (S.P.slots c.w) j).support)
    (hr : c.r ∈ S.Dr.support) (he : c.e₀ ∈ S.De.support) (hm : c.mask ∈ S.Dmask.support) :
    some c ∈ (S.encCoins h xs).support := by
  simp only [encCoins, Bind.bind, PMF.mem_support_bind_iff]
  refine ⟨_, hw, ?_⟩
  rw [if_neg h0]
  simp only [PMF.mem_support_bind_iff, Pure.pure, PMF.mem_support_pure_iff]
  exact ⟨_, hβ, _, hr, _, he, _, hm, rfl⟩

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

theorem enc_mem {h xs t c} (hc : C.enc N h xs t = some c) :
    some c ∈ ((C.suite N).encCoins h xs).support := by
  unfold enc at hc
  dsimp only at hc
  split_ifs at hc with h0
  obtain rfl := Option.some.inj hc
  have pi : ∀ {ι α : Type} [Fintype ι] (f : Strm C.B → α) (s : ι → Strm C.B),
      (fun i => f (s i)) ∈ (Privacy.piPMF fun _ : ι => Strm.law C.B f).support := fun f s => by
    rw [PMF.mem_support_iff, Privacy.piPMF_apply, Finset.prod_ne_zero_iff]
    exact fun i _ => (PMF.mem_support_iff _ _).1
      ((PMF.mem_support_map_iff _ _ _).2 ⟨_, by simp, rfl⟩)
  have mp : ∀ {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (s : α),
      f s ∈ ((PMF.uniformOfFintype α).map f).support := fun f s =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨s, by simp, rfl⟩
  refine mem_encCoins_of (S := C.suite N) ?_ h0 ?_ ?_ ?_ ?_
  · exact pi (C.gaussV C.ladW P.m) fun γ => t (.inr (.inl γ))
  · exact mp (C.beta _) fun γb => t (.inr (.inr (.inl γb)))
  · exact pi (C.gaussV C.ladR P.n) fun γ => t (.inr (.inr (.inr (.inl γ))))
  · exact pi (C.gaussV C.ladR P.n) fun γ => t (.inr (.inr (.inr (.inr (.inl γ)))))
  · exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, mp (C.gaussL C.ladY0 C.J0) _,
      mp (fun s => N.clMask _ (C.gaussL C.ladY1 C.J1 s)) _⟩

theorem mem_eval_coin {Q α β : Type} {R : Q → Type} [Fintype β] [Nonempty β] {H : ∀ q, R q}
    {c : Comp Q R α} {f : β → Comp Q R α} (e : c = Comp.coin (PMF.uniformOfFintype β) >>= f)
    {r a} (h : (f r).val H = some a) : a ∈ (c.eval H).support := by
  rw [e, eval_bind, eval_coin, PMF.mem_support_bind_iff]
  exact ⟨r, by simp, by rw [eval_of_val h]; simp⟩

end Consts
end Sylvanite
