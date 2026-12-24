import Model.AR.Cpl
import Model.PF.Prod
namespace E2E.AR.Fr
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog
variable {K : Kem1}

section Gen
variable {X A α : Type} [DecidableEq X] {u : List A}
def Ext (g : Table X A → Rat) : Prop := ∀ τ τ', (∀ k, look τ k = look τ' k) → g τ = g τ'
theorem ext_run (T : Prog X A α) (G : α × Table X A → Rat) (hG : ∀ a, Ext fun τ => G (a, τ)) :
    Ext fun τ => (T.run (lazy u) τ).E G := by
  intro τ τ' h
  induction T generalizing τ τ' with
  | ret x => simp only [run, E_pure]; exact hG x τ τ' h
  | ask x k ih =>
    simp only [run, E_bind]
    cases hx : look τ x with
    | some y => rw [E_lazy_some hx, E_lazy_some (h x ▸ hx)]; exact ih y τ τ' h
    | none =>
      rw [E_lazy_none hx, E_lazy_none (h x ▸ hx)]
      exact E_congr _ (fun y => ih y _ _ (fun z => by simp only [look, h z]))
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ (fun b => ih b τ τ' h)
theorem pre_run (T : Prog X A α) (G : α × Table X A → Rat) (hG : ∀ a, Ext fun τ => G (a, τ))
    (hS : ∀ a τ x, G (a, τ) = (lazy u τ x).E fun r => G (a, r.2)) (τ : Table X A) (x₀ : X) :
    (T.run (lazy u) τ).E G = (lazy u τ x₀).E fun r₀ => (T.run (lazy u) r₀.2).E G := by
  cases h₀ : look τ x₀ with
  | some y => rw [E_lazy_some h₀]
  | none =>
    rw [E_lazy_none h₀]
    induction T generalizing τ with
    | ret x => simp only [run, E_pure]; rw [hS x τ x₀, E_lazy_none h₀]
    | ask x k ih =>
      simp only [run, E_bind]
      by_cases e : x₀ = x
      · subst e
        rw [E_lazy_none h₀]
        exact E_congr _ (fun y => by rw [E_lazy_some (y := y) (by simp [look])])
      · have hl : ∀ y, look ((x₀, y) :: τ) x = look τ x := fun y => by simp [look, e]
        cases hx : look τ x with
        | some y =>
          rw [E_lazy_some hx, ih y τ h₀]
          exact E_congr _ (fun y₀ => by rw [E_lazy_some ((hl y₀).trans hx)])
        | none =>
          rw [E_lazy_none hx]
          have h1 : ∀ y, look ((x, y) :: τ) x₀ = none := fun y => by
            have : ¬ x = x₀ := fun z => e z.symm
            simp [look, this, h₀]
          rw [E_congr _ fun y => ih y _ (h1 y), E_comm]
          refine E_congr _ fun y₀ => ?_
          rw [E_lazy_none ((hl y₀).trans hx)]
          refine E_congr _ fun y => ext_run (k y) G hG _ _ fun z => ?_
          by_cases a : x₀ = z <;> by_cases b : x = z <;> simp [look, a, b]
          exact absurd (a.trans b.symm) e
    | coin d k ih =>
      simp only [run, E_bind]; rw [E_comm]; exact E_congr _ (fun b => ih b τ h₀)
end Gen

theorem stab_run {α : Type} (T : GP K α) (G : α × GT K → Rat) (hG : ∀ a, Stable fun Γ => G (a, Γ)) :
    Stable fun Γ => (T.run lzG Γ).E G :=
  ⟨ext_run T G fun a => (hG a).1, fun Γ k => pre_run T G (fun a => (hG a).1) (fun a => (hG a).2) Γ k⟩

theorem via_bind {Q A Q' A' τ α β : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ)
    {σ : Type} (st : Step σ Q' A') (s : σ) (g : (β × τ) × σ → Rat) :
    (((T.bind k).via impl t).run st s).E g = ((T.via impl t).run st s).E fun r => (((k r.1.1).via impl r.1.2).run st r.2).E g := by
  induction T generalizing t s with
  | ret x => simp [Prog.bind, via, run]
  | ask q f ih => simp only [Prog.bind, via, E_run_bind]; exact E_congr _ fun r => ih _ _ _
  | coin d f ih => simp only [Prog.bind, via, run, E_bind]; exact E_congr _ fun b => ih _ _ _

variable {c : Cx} {β δ : Type}
theorem E_runR (T' : M K β) (z : RW K) (g : β × RW K → Rat) : (runR c T' z).E g =
    (((T' z.x).via (implG c.U c.cap c.E) (z.used, z.known, z.w)).run lzG z.Γ).E fun r =>
      g (r.1.1.1, ⟨r.1.1.2, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2⟩) := by
  unfold runR; rw [E_map]
theorem runR_ret (b : β) (z : RW K) (g : β × RW K → Rat) : (runR c (.ret b) z).E g = g (b, z) := by
  rw [E_runR]; simp [M.ret, via, run]
theorem runR_bind (T' : M K β) (k : β → M K δ) (z : RW K) (g : δ × RW K → Rat) :
    (runR c (T'.bind k) z).E g = (runR c T' z).E fun r => (runR c (k r.1) r.2).E g := by
  rw [E_runR, E_runR]
  show ((((T' z.x).bind fun r => k r.1 r.2).via _ _).run _ _).E _ = _
  rw [via_bind]
  exact E_congr _ fun r => by rw [E_runR]
theorem stable_run (T' : M K β) (g : β × RW K → Rat) (hg : ∀ b (z : RW K), Stable fun Γ => g (b, { z with Γ := Γ }))
    (z : RW K) : Stable fun Γ => (runR c T' { z with Γ := Γ }).E g := by
  simp only [E_runR]
  exact stab_run _ (fun r : ((β × SB K) × RS K) × GT K => g (r.1.1.1, ⟨r.1.1.2, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2⟩)) fun a =>
    hg a.1.1 ⟨a.1.2, a.2.1, a.2.2.1, a.2.2.2, []⟩

theorem run_asks {α : Type} (ks : List (GK K)) (Γ : GT K) (h : ∀ k ∈ ks, (look Γ k).isSome) (f : List Big → GP K α)
    (g : α × GT K → Rat) : ∃ zs : List Big, zs.length = ks.length ∧ (∀ e ∈ ks.zip zs, look Γ e.1 = some e.2) ∧
      (((asks ks).bind f).run lzG Γ).E g = ((f zs).run lzG Γ).E g := by
  induction ks generalizing f with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons k l ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h k (List.mem_cons_self ..))
    obtain ⟨zs, a, b, e⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) fun zs => f (v :: zs)
    refine ⟨v :: zs, by simp [a], fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hv
      · exact b x hx
    · rw [← e]
      simp only [asks, Prog.bind, run, E_bind]
      rw [E_lazy_some hv, E_run_bind, E_run_bind, E_run_map]
theorem has_put (s : Sl) (z : Big) (ω : Om) : Has s (put s z ω) z := by cases s <;> intro n <;> simp [put]
theorem has_put_ne {s s' : Sl} (h : s' ≠ s) {z z' : Big} {ω : Om} (H : Has s' ω z') : Has s' (put s z ω) z' := by
  cases s <;> cases s' <;> intro n <;> first | exact H n | skip
  all_goals (simp only [put]; rw [if_neg (fun e => h (by cases e; rfl))]; exact H n)
theorem has_foldr (l : List (Sl × Big)) (nd : (l.map (·.1)).Nodup) (c₀ : Om) :
    ∀ e ∈ l, Has e.1 (l.foldr (fun e ω => put e.1 e.2 ω) c₀) e.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact has_put _ _ _
    · exact has_put_ne (fun x : e.1 = a.1 => nd.1 (List.mem_map.2 ⟨e, he, x⟩)) (ih nd.2 e he)
theorem has_plan {pl : List (GK K × Sl)} (nd : (pl.map (·.2)).Nodup) {zs : List Big} {Γ : GT K} (hl : zs.length = (pl.map (·.1)).length)
    (hz : ∀ e ∈ (pl.map (·.1)).zip zs, look Γ e.1 = some e.2) (c₀ : Om) :
    ∀ e ∈ pl, ∀ v, look Γ e.1 = some v → Has e.2 (((pl.map (·.2)).zip zs).foldr (fun e ω => put e.1 e.2 ω) c₀) v := by
  intro e he v hv
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  rw [List.length_map] at hl
  have h2 : n < zs.length := by omega
  have a := hz (pl[n].1, zs[n]) (List.mem_of_getElem? (i := n) (by simp [List.getElem?_zip_eq_some, hn, h2]))
  rw [hv] at a; cases a
  refine has_foldr _ (by rw [List.map_fst_zip (by simp [hl])]; exact nd) c₀ (pl[n].2, zs[n])
    (List.mem_of_getElem? (i := n) (by simp [List.getElem?_zip_eq_some, hn, h2]))

end E2E.AR.Fr
