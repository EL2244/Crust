import Spec.Shrincs
import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
/-! For unpruned SHRINCS keys, `σ = 0` and no search is abandoned. -/
open Sylvanite Classical ENNReal
namespace Upgrade.ManyKeys
variable {V U : Type} {K : U → Key V}

theorem sigma_zero (h : ∀ u d, (K u).Usable d) : sigma K = 0 := by simp [sigma, h]

theorem never_abandons [Fintype V] [Inhabited V] [Finite U] (h : ∀ u d, (K u).Usable d) (t : ∀ u, 0 < (K u).tries)
    (A : Attacker K) : Pr (game A) Abandons = 0 := by
  refine pr_eq_zero fun o ho => ?_
  obtain ⟨w, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  refine Comp.run_inv _ (fun s : ∀ u, (K u).Past => ¬ ∃ u, Key.Abandoned (s u)) ?_ _ _ (by simp [Key.Abandoned]) o ho
  rintro ⟨u, c⟩ s hs o ho ⟨u', m, σ, k⟩
  obtain rfl : o = reply w ⟨u, c⟩ s := (PMF.mem_support_pure_iff _ _).1 ho
  by_cases e : u' = u
  · subst e
    simp only [reply, Function.update_self, List.mem_cons] at k
    rcases k with k | k
    · obtain ⟨rfl, k⟩ := Sigma.mk.inj k
      have k := congrArg Prod.snd (eq_of_heq k)
      simp only [Key.answer] at k
      split_ifs at k
      · split at k
        · cases k
        · rename_i e
          have := List.find?_eq_none.1 e _ (List.mem_ofFn.2 ⟨⟨0, t u'⟩, rfl⟩)
          simp [h] at this
    · exact hs ⟨_, m, σ, k⟩
  · exact hs ⟨u', m, σ, by simpa [reply, e] using k⟩

theorem le_eps [Fintype V] [Finite U] [∀ u, Nonempty (K u).Draw] : 2 / Fintype.card V ≤ eps K :=
  (ex_const _ _).ge.trans (ex_mono _ fun _ _ => le_max_left _ _)

end Upgrade.ManyKeys

theorem Upgrade.Shrincs.address_injective : Function.Injective Tw.address := by
  rintro (⟨⟨_, _, _⟩⟩ | ⟨⟨_, _, _⟩⟩ | _ | _ | _ | _ | ⟨⟨⟨_, _⟩⟩⟩ | ⟨⟨⟨_, _⟩⟩⟩ | _)
    (⟨⟨_, _, _⟩⟩ | ⟨⟨_, _, _⟩⟩ | _ | _ | _ | _ | ⟨⟨⟨_, _⟩⟩⟩ | ⟨⟨⟨_, _⟩⟩⟩ | _) h <;>
    simp only [Tw.address, Prod.mk.injEq, Nat.add_right_cancel_iff, Fin.val_inj] at h <;>
    first | omega | simp_all
