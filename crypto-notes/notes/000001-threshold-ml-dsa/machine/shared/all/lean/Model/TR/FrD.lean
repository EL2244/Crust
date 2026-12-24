import Model.TR.FrC
namespace E2E.TR.Fr
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog
variable {K : Kem1} [Tb K]

attribute [local irreducible] unifT
def back : Sl → Om → Big → Big
  | .p k l a b, ω, z => (z.1, fun n => ω.1 (k, l, a, b, n), z.2.2)
  | .q k l a b, ω, z => (z.1, z.2.1, fun n => ω.2.1 (k, l, a, b, n), z.2.2.2)
  | .b i c, ω, z => (z.1, z.2.1, z.2.2.1, fun n => ω.2.2 (i, c, n))
theorem put_back (s : Sl) (z : Big) (ω : Om) : put s (back s ω z) (put s z ω) = ω ∧ back s (put s z ω) (back s ω z) = z := by
  obtain ⟨w1, w2, w3⟩ := ω; obtain ⟨z1, z2, z3, z4⟩ := z
  cases s with
  | p k l a b =>
    refine ⟨Prod.ext (funext fun x => ?_) rfl, Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl)⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
  | q k l a b =>
    refine ⟨Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl), Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl))⟩
    · obtain ⟨x1, x2, x3, x4, x5⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
  | b i c =>
    refine ⟨Prod.ext rfl (Prod.ext rfl (funext fun x => ?_)), Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun n => ?_)))⟩
    · obtain ⟨x1, x2, x3⟩ := x
      simp only [put, back]; split
      · rename_i e; cases e; rfl
      · rfl
    · simp [put, back]
theorem blank_back (s : Sl) (ω : Om) (z : Big) : blank s (back s ω z) = blank s z := by cases s <;> rfl
theorem put_one (s : Sl) (H : Om → Big → Rat) : (unifT Big).E (fun z => (unifT Om).E fun c => H (put s z c) (blank s z)) =
    (unifT Big).E fun z => (unifT Om).E fun c => H c (blank s z) := by
  rw [E_comm, E_comm (unifT Big), swap2 (β := Big) (fun x => (put s x.2 x.1, back s x.1 x.2))
    (fun x => Prod.ext (put_back s x.2 x.1).1 (put_back s x.2 x.1).2) fun c z => H c (blank s z)]
  simp only [blank_back]
theorem put_all (l : List (GK K × Sl)) (H : Om → List (GK K × Big) → Rat) : (iid (unifT Big) l.length).E (fun zs => (unifT Om).E fun c =>
    H (((l.map (·.2)).zip zs).foldr (fun e ω => put e.1 e.2 ω) c) ((l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2))) =
      (iid (unifT Big) l.length).E fun zs => (unifT Om).E fun c => H c ((l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)) := by
  induction l generalizing H with
  | nil => simp only [List.map_nil, List.zip_nil_left, List.foldr_nil]
  | cons s l ih =>
    simp only [List.length_cons, iid, E_bind, E_map, List.map_cons, List.zip_cons_cons, List.foldr_cons]
    rw [E_congr _ fun z => ih fun ω r => H (put s.2 z ω) ((s.1, blank s.2 z) :: r), E_comm, E_comm (unifT Big)]
    exact E_congr _ fun zs => put_one s.2 fun ω b => H ω ((s.1, b) :: (l.zip zs).map fun e => (e.1.1, blank e.1.2 e.2))
theorem lawG_unif {k : GK K} (h : readable k = false) : lawG k = unifT Big := by
  obtain ⟨n, u⟩ := k
  cases n <;> first | rfl | cases h
theorem lawG_mass (k : GK K) : (lawG k).mass = 1 := by
  obtain ⟨n, u⟩ := k
  cases n <;> first | exact mass_big | exact E_pure _ _
theorem asks_new {α : Type} (ks : List (GK K)) (nd : ks.Nodup) (hu : ∀ k ∈ ks, readable k = false) (Γ : GT K) (h : ∀ k ∈ ks, look Γ k = none) (f : List Big → GP K α)
    (g : α × GT K → Rat) (B : List Big → Rat)
    (hB : ∀ zs Γ', (∀ k, k ∉ ks → look Γ' k = look Γ k) → ((f zs).run lzG Γ').E g ≤ B zs) :
    (((asks ks).bind f).run lzG Γ).E g ≤ (iid (unifT Big) ks.length).E B := by
  induction ks generalizing Γ f B with
  | nil => simpa [iid, asks, Prog.bind] using hB [] Γ fun _ _ => rfl
  | cons k l ih =>
    rw [List.nodup_cons] at nd
    simp only [asks, Prog.bind, run, E_bind, List.length_cons, iid, E_map]
    rw [lz_none (h k (List.mem_cons_self ..)), lawG_unif (hu k (List.mem_cons_self ..))]
    refine E_mono _ fun z => ?_
    have e : ∀ Γ', ((((asks l).map (z :: ·)).bind f).run lzG Γ').E g = (((asks l).bind fun zs => f (z :: zs)).run lzG Γ').E g := fun Γ' => by
      rw [E_run_bind, E_run_map, E_run_bind]
    rw [e]
    refine ih nd.2 (fun a ha => hu a (List.mem_cons_of_mem _ ha)) _ (fun k' hk => ?_) _ _ fun zs Γ' hΓ => hB _ Γ' fun k' hk => ?_
    · have : k ≠ k' := fun x => nd.1 (x ▸ hk)
      simp only [look, if_neg this]; exact h k' (List.mem_cons_of_mem _ hk)
    · rw [hΓ k' fun x => hk (List.mem_cons_of_mem _ x)]
      have : k ≠ k' := fun x => hk (x ▸ List.mem_cons_self ..)
      simp only [look, if_neg this]

def Alike (used known : List (GK K)) (Γ Γ' : GT K) : Prop :=
  (∀ k, readable k = true ∨ k ∈ known → look Γ k = look Γ' k) ∧
    ∀ k, readable k = false → k ∉ known → look Γ' k = none ∧ (k ∉ used → look Γ k = none)
theorem stage (U : Setup) (cap : Caps) (E : Env) {α : Type} (T : Prog (SQ K) (SA K) α) (g : α → IW → Rat) (hg : ∀ a w, 0 ≤ g a w)
    (used known : List (GK K)) (w : IW) (Γ Γ' : GT K) (h : Alike used known Γ Γ') :
    ((T.via (implG U cap E) (used, known, w)).run lzG Γ).E (fun r => g r.1.1 r.1.2.2.2) ≤
      ((T.via implS (Γ', used)).run (ist U cap E (unifT Om)) w).E fun r => g r.1.1 r.2 := by
  induction T generalizing used known w Γ Γ' with
  | ret a => simp [via, run]
  | coin d k ih => simp only [via, run, E_bind]; exact E_mono _ fun b => ih b used known w Γ Γ' h
  | ask q k ih =>
    have nn : ∀ (T : Prog Cmd Ans (α × (GT K × List (GK K)))), 0 ≤ (T.run (ist U cap E (unifT Om)) w).E fun r => g r.1.1 r.2 :=
      fun _ => E_nonneg _ fun _ => hg _ _
    simp only [via]
    cases q with
    | gam x =>
      simp only [implG, implS]
      by_cases c : readable x = true ∨ x ∈ known
      · simp only [if_pos c, Prog.bind, run, E_bind]
        cases hx : look Γ x with
        | some y => rw [lz_some hx, lz_some (h.1 x c ▸ hx)]; exact ih _ _ _ _ _ _ h
        | none =>
          rw [lz_none hx, lz_none (h.1 x c ▸ hx)]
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
        refine E_le_const _ (E_nonneg _ fun _ => hg _ _) fun r hr => ?_
        have hr' : look r.2 x = some r.1 ∧ ∀ k, k ≠ x → look r.2 k = look Γ k := by
          unfold lzG lz at hr; split at hr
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
        · rw [E_run_bind, E_run_fail]; exact E_nonneg _ fun _ => hg _ _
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
            fun r => g r.1.1 r.2, E_run_bind, ← List.length_map (f := (·.1))]
        refine asks_new _ c.1 (fun x hx => (mem x hx).1) Γ (fun x hx => (h.2 x (mem x hx).1 (mem x hx).2.1).2 (mem x hx).2.2) _ _ _ fun zs Γ₁ h1 => ?_
        simp only [run, E_bind, E_pure]
        refine E_mono _ fun c₀ => E_mono _ fun r => ih _ _ _ _ _ _ ⟨fun x hx => ?_, fun x hx hu => ⟨(h.2 x hx hu).1, fun hv => ?_⟩⟩
        · rw [h1 x fun m => hx.elim (fun a => by rw [(mem x m).1] at a; cases a) (mem x m).2.1]; exact h.1 x hx
        · rw [List.mem_append, _root_.not_or] at hv
          rw [h1 x hv.1]; exact (h.2 x hx hu).2 hv.2

end E2E.TR.Fr
