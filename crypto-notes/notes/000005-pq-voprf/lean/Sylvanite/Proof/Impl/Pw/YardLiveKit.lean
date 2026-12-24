import Sylvanite.Spec.Code.Pw.YardLiveKit
import Sylvanite.Proof.Impl.Pw.LiveKit
import Sylvanite.Spec.Passwords.YardLive
/-! Lemmas for the code games behind `Yard.keeper`: runs whose results satisfy `Gives`, and `Follows.kept`. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Yard Final
variable [Raid.Channel] {η K St SK α β γ : Type} (r : Rate) (u t₀ t₁ : ℕ)

/-- Every result has `P`. -/
def Gives (P : β → Prop) (x : Run η β) : Prop := ∀ h o, x h = some o → P o.1

namespace Gives
omit [Raid.Channel]
variable {P : β → Prop} {Q : γ → Prop} {x : Run η β}
theorem pure {a} (h : P a) : Gives P (Pure.pure a : Run η β) := by rintro _ _ ⟨⟩; exact h
theorem any (x : Run η β) : Gives (fun _ => True) x := fun _ _ _ => trivial
theorem bind {f : β → Run η γ} (h : Gives P x) (hf : ∀ a, P a → Gives Q (f a)) : Gives Q (x >>= f) := fun s o e => by
  obtain ⟨a, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
  exact hf _ (h _ _ e₁) _ _ e₂
theorem map {f : β → γ} (h : Gives P x) (hf : ∀ a, P a → Q (f a)) : Gives Q (f <$> x) :=
  h.bind (f := fun a => Pure.pure (f a)) fun a e => pure (hf a e)
end Gives

omit [Raid.Channel] in
theorem Step.and {β' : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η} {R : β → β' → Prop} {P : β → Prop} {x p}
    (h : Step ans R x p) (g : ∀ y ∈ x.support, Gives P y) : Step ans (fun a b => R a b ∧ P a) x p := by
  have one {y : Run η β} {p} (h : Agrees ans R y p) (g : Gives P y) : Agrees ans (fun a b => R a b ∧ P a) y p := fun s =>
    let ⟨a, b, s', e, e', z⟩ := h s; ⟨a, b, s', e, e', z, g _ _ e⟩
  cases h with
  | det h => exact .det (one h (g _ (by simp)))
  | coin D h => exact .coin D fun i hi => one (h i hi) (g _ ((PMF.mem_support_map_iff ..).2 ⟨i, hi, rfl⟩))

theorem written_cast (f) (q : Op) (a : (q.desk f).Ans) : q.written (cast (q.desk_ans f) a) = (q.desk f).written a := by
  cases q <;> rfl

variable {r u t₀ t₁} in
theorem Follows.kept {ans : ∀ q : Call K St SK, η → q.Ans × η} {c : CodeGame η Op Op.Ans α} {g : Game Op Op.Ans α} {R}
    (h : Follows ans c g R)
    (hs : ∀ (q : Op) now x, x < 2 ^ 64 → c.small (q.desk (holding r now 0)) → c.small (q.desk (holding r now x)))
    (hw : ∀ q s, ∀ y ∈ (c.step q s).support, Gives (fun o => ∀ x ∈ q.written o.1, x < 2 ^ 64) y) :
    Follows ans (c.kept r u t₀ t₁) (g.through (keeper r u t₀ t₁))
      fun s t => s.1 = t.1 ∧ (∀ l, s.1 l < 2 ^ 64) ∧ R s.2 t.2 where
  init := h.init.map fun _ _ x => ⟨rfl, fun _ => by norm_num, x⟩
  tick n _ _ x := ⟨x.1, x.2.1, h.tick n _ _ x.2.2⟩
  judge a _ _ x := h.judge a _ _ x.2.2
  step := by
    rintro ⟨q, l, now⟩ ⟨L, s⟩ ⟨_, t⟩ hq ⟨rfl, b, y⟩
    simp only [Game.through, keeper, Comp.sim_map, Comp.sim_ask, Functor.map_map]
    refine Step.map ((h.step _ s t (hs q now _ (b l) hq) y).and (hw _ s)) ?_
    rintro ⟨a, s'⟩ ⟨_, t'⟩ ⟨⟨rfl, z⟩, w⟩
    refine ⟨rfl, rfl, fun k => ?_, z⟩
    dsimp only
    rw [Function.update_apply]
    split_ifs
    · rw [written_cast]
      rcases List.eq_nil_or_concat ((q.desk (holding r now (L l))).written a) with e | ⟨_, _, e⟩
      · rw [e]; exact b l
      · rw [e] at w ⊢; simpa using w _ (by simp)
    · exact b k

end Sylvanite.Impl.Pw
