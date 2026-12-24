import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Signing.Run
open Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] {n : ℕ}

section Stage
variable {α σ Qu : Type} {Re : Qu → Type} (h : (x : Qu) → σ → Re x × σ)
theorem stage_succ (p : Coin.Prog Qu Re α) (s : σ) (n : ℕ) : stage h p s (n + 1) = (stage h p s n).next h := by
  unfold stage
  rw [Function.iterate_succ_apply']
theorem stage_step (p : Coin.Prog Qu Re α) (s : σ) (n : ℕ) :
    (stage h p s (n + 1)).st = (stage h p s n).st ∨
      ∃ x k, (stage h p s n).prog = .ask x k ∧ (stage h p s (n + 1)).st = (h x (stage h p s n).st).2 := by
  rw [stage_succ]
  unfold Cfg.next
  split
  · rename_i x k e
    exact Or.inr ⟨x, k, e, rfl⟩
  · exact Or.inl rfl
end Stage

theorem Below.refl (σ : State ℕ (V L)) : Below σ σ := fun _ x h => ⟨x, h, rfl, fun _ k => k⟩
theorem Below.trans {σ σ' σ'' : State ℕ (V L)} (h1 : Below σ σ') (h2 : Below σ' σ'') : Below σ σ'' := fun n x hx => by
  obtain ⟨x', h, e, hm⟩ := h1 n x hx
  obtain ⟨x'', h', e', hm'⟩ := h2 n x' h
  exact ⟨x'', h', e'.trans e, fun y hy => hm' y (hm y hy)⟩
theorem below_step {c : Ctx Fq (V L) ℕ} {act : Act ℕ (V L)} {σ σ' : State ℕ (V L)} (h : c.step .none act σ = some σ') :
    Below σ σ' := fun n x hx => by
  obtain ⟨x', h', hl⟩ := Basic.step_later h hx
  exact ⟨x', h', hl.party, hl.mem⟩
theorem Below.had {σ σ' : State ℕ (V L)} (h : Below σ σ') {y : Fact ℕ (V L)} (hy : σ.Had y) : σ'.Had y := by
  obtain ⟨x, hx, hm⟩ := hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨x', h', -, hm'⟩ := h n x hn
  exact ⟨x', List.mem_of_getElem? h', hm' y hm⟩
theorem Below.noLuck' {σ σf : State ℕ (V L)} (h : Below σ σf) {c : Ctx Fq (V L) ℕ} (hn : c.NoLuck σf) : c.NoLuck σ :=
  ⟨fun s b sts he => hn.1 s b sts (h.had he), fun dg hd => hn.2.1 dg (h.had hd),
    fun s st j pf hd => hn.2.2.1 s st j pf (h.had hd), fun s st j k Ds pf xs hd => hn.2.2.2 s st j k Ds pf xs (h.had hd)⟩

section Kinds
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem zero_not_kind (b : Local P A) : 0 ∉ Basic.actKinds b := by
  cases b with
  | deal a => cases a <;> simp [Basic.actKinds, Basic.dealKinds]
  | out a => cases a <;> simp [Basic.actKinds, Basic.outKinds]
  | _ => simp [Basic.actKinds, Basic.calcKinds]
theorem six_kind {b : Local P A} (h : 6 ∈ Basic.actKinds b) : ∃ s b0 ks N, b = .deal (.deal s b0 ks N) := by
  cases b with
  | deal a => cases a <;> simp_all [Basic.actKinds, Basic.dealKinds]
  | out a => cases a <;> simp_all [Basic.actKinds, Basic.outKinds]
  | _ => simp_all [Basic.actKinds, Basic.calcKinds]
end Kinds

end Gyre.Async.Base
