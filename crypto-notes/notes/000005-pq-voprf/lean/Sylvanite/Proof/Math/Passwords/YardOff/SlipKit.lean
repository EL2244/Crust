import Sylvanite.Proof.Math.Passwords.HardenRogueBind
/-! A list of hashed strings rarely holds a collision or a preimage of zero. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp
variable {Q β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

def Unlucky (l : List (Bytes × Block)) : Prop :=
  (∃ p : Bytes × Bytes, ∃ a b, (p.1, a) ∈ l ∧ (p.2, b) ∈ l ∧ p.1 ≠ p.2 ∧ first num(digestBytes) a = first num(digestBytes) b) ∨
    ∃ s a, (s, a) ∈ l ∧ first num(digestBytes) a = List.replicate num(digestBytes) 0

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
def fixedBy {E} {RE : E → Type} (F : ∀ q, R q) : ∀ q : E ⊕ Q, SumR RE R q → Prop | .inl _, _ => True | .inr s, r => r = F s

theorem unlucky_le {ι : Bytes → Q} (hι : Function.Injective ι) (v : ∀ s, R (ι s) → Block)
    (hv : ∀ s k, Pr (unif R (ι s)) (fun r => first num(digestBytes) (v s r) = k) ≤ 1 / 2 ^ num(digestBits)) {c : (rom Q R).Prog β} {T}
    (hc : SCost (Sum.elim (rom Q R).cost fun _ => 1) c T) (l : β → List (Bytes × Block)) {E : β → Prop}
    (h : ∀ F, SP (fun _ => 0) (fixedBy F) (fun o => (∀ e ∈ l o, e.2 = v e.1 (F (ι e.1))) ∧ (E o → Unlucky (l o))) c 0) :
    Pr ((rom Q R).run c) E ≤ (T + 2) ^ 2 * (1 / 2 ^ num(digestBits)) + (T + 1) * (1 / 2 ^ num(digestBits)) := by
  have c₁ := coll_rom hι (fun s r => first num(digestBytes) (v s r)) hv _ _ (hc.prune.map fun o => Harden.pair (l o))
  have c₂ : Pr ((rom Q R).run (((fun o => Harden.zero (l o)) <$> c.prune) >>= fun s =>
      hon (.query (ι s) fun b => .pure (first num(digestBytes) (v s b))))) (· = List.replicate num(digestBytes) 0) ≤ (T + 1) * (1 / 2 ^ num(digestBits)) := by
    have := out_search hι (fun s r => first num(digestBytes) (v s r) = List.replicate num(digestBytes) 0) (fun s => hv s _)
      (c := plain ((fun o => Harden.zero (l o)) <$> c.prune)) (T := T) (Cost.subst (by
        rintro (e | q); exacts [e.elim, Cost.ask (w := fun _ => 1) q]) (hc.prune.map _))
    rw [rom_run]
    refine le_of_eq_of_le ?_ this
    unfold plain
    erw [subst_bind, out_bind, out_bind, pr_bind_ex, pr_bind_ex]
    refine ex_congr _ fun o _ => ?_
    erw [out_query, out_query, pr_bind_ex, pr_bind_ex]
    refine ex_congr _ fun o _ => ?_
    erw [out_pure, out_pure, Privacy.Pr_pure, Privacy.Pr_pure]
  refine le_trans ?_ (add_le_add c₁ c₂)
  refine (Pointwise.rom.pr_le_add (ε := 0) fun f _ τ e t => ?_).trans_eq (add_zero _)
  have I := SP.run (h := ((rom Q R).at f e t).step) (h f) (by
    rintro (x | s) u o ho
    · trivial
    · simp at ho; rw [ho]; rfl) t
  simp only [Model.run, PMF.pure_bind, map_def, bind_assoc', run_bind, Comp.run_prune, PMF.map_bind, pr_bind_ex, add_zero]
  rw [← ex_add, Privacy.Pr_map, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  obtain ⟨con, inv⟩ := I o ho
  split_ifs with b
  swap
  · exact zero_le
  rcases inv b with h | h
  · obtain ⟨x, y, m, m', d, c⟩ := h.choose_spec
    refine le_add_right (ge_of_eq ?_)
    rw [show x = v _ (f (ι h.choose.1)) from con _ m, show y = v _ (f (ι h.choose.2)) from con _ m'] at c
    erw [run_pure, ex_pure]
    rw [← show Harden.pair (l o.1) = h.choose from dif_pos h] at d c
    simp [hon, ex_pure, d, c, PMF.pure_map, Comp.ask, Comp.subst]
  · obtain ⟨x, m, c⟩ := h.choose_spec
    refine le_add_left (ge_of_eq ?_)
    rw [show x = v _ (f (ι h.choose)) from con _ m] at c
    erw [run_pure, ex_pure]
    rw [← show Harden.zero (l o.1) = h.choose from dif_pos h] at c
    simp [-List.reduceReplicate, hon, c, Comp.bind, PMF.pure_map, Comp.ask, Comp.subst]

end Sylvanite.Pw
