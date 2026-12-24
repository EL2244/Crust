import Sponge.Mid
/-! Histories. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

variable {Q A Q' A' α σ τ : Type}
theorem treeE_le [DecidableEq A] (uA : List A) {p p' : Hist Q A → Rat} {P : Hist Q A → Prop} (h : ∀ x, P x → p x ≤ p' x) {f : α → Rat}
    (hf : ∀ a, 0 ≤ f a) (T : Prog Q A α) (x : Hist Q A) (hT : Leaves P T x) : treeE uA p T x f ≤ treeE uA p' T x f := by
  induction T generalizing x with
  | ret a => exact Rat.mul_le_mul_of_nonneg_right (h x hT) (hf a)
  | ask q k ih => exact lsum_le fun a _ => ih a _ (hT a)
  | coin d k ih => exact E_mono _ fun b => ih b _ (hT b)
/-- The wrapper, led along a history. -/
def along [DecidableEq A] (impl : τ → Q → Prog Q' A' (A × τ)) (t : τ) : Hist Q A → Prog Q' A' τ
  | [] => .ret t
  | (q, a) :: h => (along impl t h).bind fun t => (impl t q).bind fun r => if r.1 = a then .ret r.2 else Prog.fail
theorem run_fail (st : Step σ Q A) (s : σ) (g : α × σ → Rat) : ((Prog.fail : Prog Q A α).run st s).E g = 0 := by
  simp [Prog.fail, run, Dist.E, Dist.bind, Dist.zero]
theorem post_wrap [DecidableEq A] (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (t : τ) (s : σ) (h : Hist Q A)
    (g : τ × σ → Rat) : (post ⟨τ × σ, .pure (t, s), wrap impl st⟩ h).E g = ((along impl t h).run st s).E g := by
  induction h generalizing g with
  | nil => simp [post, along, run]
  | cons e h ih =>
    obtain ⟨q, a⟩ := e
    rw [E_post_cons, ih, along, E_run_bind]
    refine E_congr _ fun r => ?_
    rw [E_run_bind]
    show (wrap impl st r q).E _ = _
    rw [wrap, E_map]
    refine E_congr _ fun u => ?_
    dsimp only
    split
    · simp [run]
    · exact (run_fail ..).symm
theorem beh_wrap [DecidableEq A] (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (t : τ) (s : σ) (h : Hist Q A) :
    beh ⟨τ × σ, .pure (t, s), wrap impl st⟩ h = ((along impl t h).run st s).E fun _ => 1 :=
  post_wrap impl st t s h fun _ => 1
theorem mass_bind {β : Type} {d : Dist α} {k : α → Dist β} (hd : d.mass = 1) (hk : ∀ a, (k a).mass = 1) : (d.bind k).mass = 1 := by
  unfold Dist.mass at *
  rw [E_bind, E_congr _ hk, hd]
theorem total_mass {st : Step σ Q A} (h : ∀ s q, (st s q).mass = 1) {T : Prog Q A α} (hT : Total T) (s : σ) : (T.run st s).mass = 1 := by
  induction T generalizing s with
  | ret a => simp [run, Dist.mass]
  | ask q k ih => exact mass_bind (h s q) fun r => ih r.1 (hT r.1) r.2
  | coin d k ih => exact mass_bind hT.1 fun b => ih b (hT.2 b) s
theorem post_real (T : List (St × St)) (h : His) (g : (St → St) → Rat) :
    (post (sysR T) h).E g = (perms T).E fun π => if ∀ e ∈ h, world π e.1 = e.2 then g π else 0 := by
  induction h generalizing g with
  | nil => exact E_congr _ fun π => (if_pos nofun).symm
  | cons e h ih =>
    obtain ⟨q, a⟩ := e
    refine (E_post_cons (sysR T) q a h g).trans ((ih _).trans (E_congr _ fun π => ?_))
    have e : ∀ f : (Y ⊕ St) × (St → St) → Rat, ((sysR T).step π q).E f = f (world π q, π) := fun f => E_pure ..
    refine (congrArg (fun z => if ∀ e ∈ h, world π e.1 = e.2 then z else 0) (e _)).trans ?_
    by_cases a1 : ∀ e ∈ h, world π e.1 = e.2 <;> by_cases a2 : world π q = a <;> simp only [List.forall_mem_cons, a1, a2] <;> simp
theorem beh_real (T : List (St × St)) (h : His) :
    beh (sysR T) h = (perms T).Pr fun π => decide (∀ e ∈ h, world π e.1 = e.2) := by
  refine (post_real T h fun _ => 1).trans (E_congr _ fun π => ?_)
  dsimp only
  split
  · rename_i a; rw [decide_eq_true a]; rfl
  · rename_i a; rw [decide_eq_false a]; rfl
theorem real_under (T : List (St × St)) (D : Dis) : real T D = (perms T).E fun π => (under (world π) D).Pr id :=
  E_congr _ fun π => (Orc.E_under ..).symm
theorem run_real (T : List (St × St)) (π : St → St) (D : Prog (XQ ⊕ PQ) (Y ⊕ St) α) (g : α → Rat) :
    (D.run (sysR T).step π).E (fun r => g r.1) = (under (world π) D).E g := by
  induction D with
  | ret a => simp [run, Orc.under_ret]
  | ask q k ih => rw [Orc.under_ask, ← ih]; exact (E_bind ..).trans (E_pure ..)
  | coin d k ih => rw [Orc.under_coin]; exact (E_bind ..).trans (E_congr _ ih)
theorem real_eq (T : List (St × St)) (D : Dis) : real T D = (D.out (sysR T)).Pr id := by
  rw [real_under, Dist.Pr, out, E_map, E_bind]
  exact E_congr _ fun π => (run_real T π D _).symm
theorem ideal_eq (next : Rule) (T : List (St × St)) (D : Dis) : ideal next T D = (D.out (sysI next T)).Pr id := by
  rw [Dist.Pr, out, E_map, E_bind]
  exact (E_run_via (both next) (lazy (MM.univ Y)) D (.start T) [] fun r => ind r.1).trans (E_pure ..).symm
theorem Total.bind {β : Type} {T : Prog Q A α} {f : α → Prog Q A β} (h : Total T) (hf : ∀ a, Total (f a)) : Total (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem total_asks {β : Type} (e : β → Q) (l : List β) : Total (l.mapM fun j => (Prog.ask (e j) .ret : Prog Q A A)) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [Orc.mapM_cons']; exact fun _ => ih.bind fun _ => trivial
theorem univ_ne {β : Type} [MM.FinT β] (b : β) : MM.univ β ≠ [] := List.ne_nil_of_mem (MM.mem_univ b)
theorem step_total (next : Rule) (s : Sim) (p : PQ) : Total (s.step next p) := by
  have u : (unifT St).mass = 1 := mass_unif (univ_ne zero)
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step] <;> split
  · trivial
  · exact ⟨u, fun _ => trivial⟩
  · trivial
  · refine ⟨u, fun _ => ?_⟩
    split
    · trivial
    · refine Total.bind ?_ fun _ => trivial
      cases parse _ with
      | none => trivial
      | some q => exact (total_asks _ _).bind fun _ => trivial
theorem lazy_mass (t : Table XQ Y) (p : XQ) : (lazy (MM.univ Y) t p).mass = 1 := by
  unfold lazy; split
  · simp [Dist.mass]
  · exact mass_bind (mass_unif (univ_ne fun _ => 0)) fun _ => by simp [Dist.mass]
theorem sysI_mass (next : Rule) (T : List (St × St)) (s q) : ((sysI next T).step s q).mass = 1 := by
  have : Total (both next s.1 q) := by
    cases q with
    | inl p => exact fun _ => trivial
    | inr p => exact (step_total next _ p).bind fun _ => trivial
  exact mass_bind (total_mass lazy_mass this s.2) fun _ => by simp [Dist.mass]
end Threshold.Sponge
