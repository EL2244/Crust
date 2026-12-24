import Model.AR.LinkB
/-! From the coupled table of hidden answers to the simulator's own, with adaptive corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog E2E.AR.Fr
attribute [local irreducible] unifT
variable {K : Kem1}

theorem Fr.stage2 (U : Setup) (cap : Caps) (E : Env) {α : Type} (T : Prog (SQ K) (SA K) α) (F : α → RS K → GT K → Rat)
    (g : α → GT K × List (GK K) → IW → Rat) (hg : ∀ a t w, 0 ≤ g a t w)
    (hF : ∀ a used known w Γ Γ', Alike used known Γ Γ' → F a (used, known, w) Γ ≤ g a (Γ', used) w)
    (used known : List (GK K)) (w : IW) (Γ Γ' : GT K) (h : Alike used known Γ Γ') :
    ((T.via (implG U cap E) (used, known, w)).run lzG Γ).E (fun r => F r.1.1 r.1.2 r.2) ≤
      ((T.via implS (Γ', used)).run (ist U cap E (unifT Om)) w).E fun r => g r.1.1 r.1.2 r.2 := by
  induction T generalizing used known w Γ Γ' with
  | ret a => simp only [via, run, E_pure]; exact hF a used known w Γ Γ' h
  | coin d k ih => simp only [via, run, E_bind]; exact E_mono _ fun b => ih b used known w Γ Γ' h
  | ask q k ih =>
    have nn : ∀ (T : Prog Cmd Ans (α × (GT K × List (GK K)))), 0 ≤ (T.run (ist U cap E (unifT Om)) w).E fun r => g r.1.1 r.1.2 r.2 :=
      fun _ => E_nonneg _ fun _ => hg _ _ _
    simp only [via]
    cases q with
    | gam x =>
      simp only [implG, implS]
      by_cases c : readable x = true ∨ x ∈ known
      · simp only [if_pos c, Prog.bind, run, E_bind]
        cases hx : look Γ x with
        | some y => rw [E_lazy_some hx, E_lazy_some (h.1 x c ▸ hx)]; exact ih _ _ _ _ _ _ h
        | none =>
          rw [E_lazy_none hx, E_lazy_none (h.1 x c ▸ hx)]
          refine E_mono _ fun y => ih _ _ _ _ _ _ ⟨fun k hk => by simp only [look, h.1 k hk], fun k hk hu => ?_⟩
          have : x ≠ k := fun e => by
            rw [e] at c; exact c.elim (fun c => by rw [hk] at c; cases c) hu
          simp only [look, if_neg this]; exact h.2 k hk hu
      · rw [if_neg c, E_run_bind, E_run_fail]; exact nn _
    | free x =>
      simp only [implG, implS]
      split
      · rw [E_run_bind, E_run_fail]; exact nn _
      · rename_i c
        refine ih _ _ _ _ _ _ ⟨fun k hk => ?_, fun k hk hu => h.2 k hk fun m => hu (List.mem_cons_of_mem _ m)⟩
        by_cases a : readable k = true ∨ k ∈ known
        · exact h.1 k a
        · have e : k = x := (List.mem_cons.1 (hk.resolve_left fun b => a (.inl b))).resolve_right fun b => a (.inr b)
          subst e
          have := h.2 k (Bool.eq_false_iff.2 fun b => a (.inl b)) fun b => a (.inr b)
          rw [this.1, this.2 fun b => c ⟨b, fun b => a (.inr b)⟩]
    | learn x v =>
      simp only [implG, implS]
      split
      · simp only [Prog.bind, run, E_bind]
        refine E_le_const _ (E_nonneg _ fun _ => hg _ _ _) fun r hr => ?_
        have hr' : look r.2 x = some r.1 ∧ ∀ k, k ≠ x → look r.2 k = look Γ k := by
          unfold lzG lazy at hr; split at hr
          · rename_i y hy; rw [supp_pure hr]; exact ⟨hy, fun _ _ => rfl⟩
          · obtain ⟨y, _, e⟩ := supp_map hr; rw [e]
            exact ⟨by simp [look], fun k hk => by simp only [look, if_neg (Ne.symm hk)]⟩
        split
        · rename_i e
          refine ih _ _ _ _ _ _ ⟨fun k hk => ?_, fun k hk hu => ?_⟩
          · by_cases a : k = x
            · subst a; rw [hr'.1, e]; simp [look]
            · rw [hr'.2 k a]; simp only [look, if_neg (Ne.symm a)]
              exact h.1 k (hk.imp_right fun b => (List.mem_cons.1 b).resolve_left a)
          · have a : k ≠ x := fun e => hu (e ▸ List.mem_cons_self)
            rw [hr'.2 k a]; simp only [look, if_neg (Ne.symm a)]
            exact h.2 k hk fun m => hu (List.mem_cons_of_mem _ m)
        · rw [E_run_bind, E_run_fail]; exact E_nonneg _ fun _ => hg _ _ _
      · rw [E_run_bind, E_run_fail]; exact nn _
    | idl plan q =>
      simp only [implG, implS]
      split
      · rw [E_run_bind, E_run_fail]; exact nn _
      · rename_i c
        have c := Classical.not_not.1 c
        have mem : ∀ x ∈ (fresh used plan).map (·.1), readable x = false ∧ x ∉ known ∧ x ∉ used := fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          exact ⟨(c.2.2 e he).1, (c.2.2 e he).2, by simpa using (List.mem_filter.1 he).2⟩
        simp only [Prog.bind, run, E_bind]
        rw [E_congr _ fun zs => ist_one E cap U w q _, ← put_all (fresh used plan) fun ω rest => (ist U cap E (.pure ω) w q).E fun r =>
          (((k (.ans r.1 rest)).via implS (Γ', (fresh used plan).map (·.1) ++ used)).run (ist U cap E (unifT Om)) r.2).E
            fun r => g r.1.1 r.1.2 r.2, E_run_bind, ← List.length_map (f := (·.1))]
        refine asks_new _ c.1 Γ (fun x hx => (h.2 x (mem x hx).1 (mem x hx).2.1).2 (mem x hx).2.2) _ _ _ fun zs Γ₁ h1 => ?_
        simp only [run, E_bind, E_pure]
        refine E_mono _ fun c₀ => E_mono _ fun r => ih _ _ _ _ _ _ ⟨fun x hx => ?_, fun x hx hu => ⟨(h.2 x hx hu).1, fun hv => ?_⟩⟩
        · rw [h1 x fun m => hx.elim (fun a => by rw [(mem x m).1] at a; cases a) (mem x m).2.1]; exact h.1 x hx
        · rw [List.mem_append, _root_.not_or] at hv
          rw [h1 x hv.1]; exact (h.2 x hx hu).2 hv.2

theorem stageA2 (cap : Caps) (E : Env) {α : Type} (T : PX K α) (F : α → Setup × RS K → GT K → Rat)
    (g : α → GT K × List (GK K) → Setup × IW → Rat) (hg : ∀ a t w, 0 ≤ g a t w)
    (hF : ∀ a U used known w Γ Γ', Fr.Alike used known Γ Γ' → F a (U, used, known, w) Γ ≤ g a (Γ', used) (wide U cap, w))
    (U : Setup) (used known : List (GK K)) (w : IW) (Γ Γ' : GT K) (h : Fr.Alike used known Γ Γ') :
    ((T.via (implGA cap E) (U, used, known, w)).run lzG Γ).E (fun r => F r.1.1 r.1.2 r.2) ≤
      ((T.via (implSA cap) (Γ', used)).run (istA cap E) (wide U cap, w)).E fun r => g r.1.1 r.1.2 r.2 := by
  induction T generalizing U used known w Γ Γ' with
  | ret a => simp only [via, run, E_pure]; exact hF a U used known w Γ Γ' h
  | coin d k ih => simp only [via, run, E_bind]; exact E_mono _ fun b => ih b U used known w Γ Γ' h
  | ask q k ih =>
    cases q with
    | q x =>
      have := stage2 U cap E (.ask x .ret)
        (fun a s Γ => (((k (.a a)).via (implGA cap E) (U, s)).run lzG Γ).E fun r => F r.1.1 r.1.2 r.2)
        (fun a t w => (((k (.a a)).via (implSA cap) t).run (istA cap E) (wide U cap, w)).E fun r => g r.1.1 r.1.2 r.2)
        (fun _ _ _ => E_nonneg _ fun _ => hg ..) (fun a _ _ _ _ _ => ih _ U _ _ _ _ _) used known w Γ Γ' h
      simp only [via, E_run_bind, run, E_pure] at this
      simp only [via, implGA, implSA, E_run_bind, E_run_map, liftC_run]
      exact this
    | cor p =>
      simp only [via, implGA, implSA, Prog.bind, run, E_bind, istA_cor]
      exact E_mono _ fun r => ih _ _ _ _ r.2 _ _ h
theorem stStage (K : Kem1) : StStage K := fun U cap E _ T g hg =>
  stageA2 cap E T (fun a s _ => g a (wide s.1 cap) s.2.2.2) (fun a _ w => g a w.1 w.2) (fun a _ w => hg a w.1 w.2)
    (fun _ _ _ _ _ _ _ _ => Rat.le_refl) U [] [] (iw0 cap) [] [] ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

end E2E.AR
