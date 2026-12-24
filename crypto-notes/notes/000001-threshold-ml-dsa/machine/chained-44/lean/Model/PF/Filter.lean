import Model.PF.FilterB
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
set_option exponentiation.threshold 600

theorem y_once (p : Y → Prop) [inst : DecidablePred p] (h : ∀ a b, p a → p b → a = b) :
    (unifT Y).Pr (fun y => decide (p y)) ≤ 1 / 2 ^ 512 := by
  have e : inst = fun a => propDecidable (p a) := funext fun _ => Subsingleton.elim _ _
  subst e
  have c : card Y = 2 ^ 512 := by rw [card_fun, card_fin, card_fin]
  have a : cnt p ≤ 1 := by
    have := cnt_le_of_inj (p := p) (q := fun _ : Unit => True) (fun _ => ()) (fun _ _ => trivial) fun a b ha hb _ => h a b ha hb
    rwa [cnt_true] at this
  rw [Pr_unifT, c, Rat.natCast_pow, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg))
theorem y_point (y : Y) : (unif (univ Y)).Pr (fun y' => decide (y' = y)) ≤ 1 / 2 ^ 512 :=
  y_once (· = y) fun _ _ a b => a.trans b.symm
def Cov (α : Type) : Prop := ∃ u : List α, ∀ a, a ∈ u
theorem Cov.fin (α : Type) [FinT α] : Cov α := ⟨univ α, mem_univ⟩
theorem Cov.surj {α β : Type} (h : Cov α) (f : α → β) (hf : ∀ b, ∃ a, f a = b) : Cov β :=
  let ⟨u, hu⟩ := h
  ⟨u.map f, fun b => let ⟨a, e⟩ := hf b; List.mem_map.2 ⟨a, hu a, e⟩⟩
theorem Cov.prod {α β : Type} (h : Cov α) (h' : Cov β) : Cov (α × β) :=
  let ⟨u, hu⟩ := h; let ⟨v, hv⟩ := h'
  ⟨pairs u v, fun x => mem_pairs.2 ⟨hu x.1, hv x.2⟩⟩
theorem Cov.sum {α β : Type} (h : Cov α) (h' : Cov β) : Cov (α ⊕ β) :=
  let ⟨u, hu⟩ := h; let ⟨v, hv⟩ := h'
  ⟨u.map .inl ++ v.map .inr, fun x => match x with
    | .inl a => List.mem_append_left _ (List.mem_map.2 ⟨a, hu a, rfl⟩)
    | .inr b => List.mem_append_right _ (List.mem_map.2 ⟨b, hv b, rfl⟩)⟩
end E2E.PF
