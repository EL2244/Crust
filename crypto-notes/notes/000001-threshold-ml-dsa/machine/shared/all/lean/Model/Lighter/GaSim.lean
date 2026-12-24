import Model.Lighter.GaDef
import Model.PF.FilterB
import Model.PF.Ko
import Model.Skel.FSMain
/-! The last game is run by the solver. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
namespace SimA
theorem plant_some {x : Bytes} {y : Y} : ∀ (l : List Bytes) (ys : List Y) (τ : Table Bytes Y), look τ x = some y → look (plant l ys τ) x = some y
  | [], _, _, h => by simpa [plant] using h
  | _ :: _, [], _, h => by simpa [plant] using h
  | z :: l, y' :: ys, τ, h => by
    rw [plant]
    refine plant_some l ys _ ?_
    split
    · rename_i hz
      have : ¬ z = x := fun e => by rw [e, h] at hz; cases hz
      simp only [look, this, if_false]; exact h
    · exact h
theorem plant_new {x : Bytes} : ∀ (l : List Bytes) (ys : List Y) (τ : Table Bytes Y), look (plant l ys τ) x ≠ none → look τ x ≠ none ∨ x ∈ l
  | [], _, _, h => Or.inl (by simpa [plant] using h)
  | _ :: _, [], _, h => Or.inl (by simpa [plant] using h)
  | z :: l, y' :: ys, τ, h => by
    rw [plant] at h
    rcases plant_new l ys _ h with g | g
    · by_cases e : z = x
      · exact Or.inr (by simp [e])
      · left
        split at g
        · simpa only [look, e, if_false] using g
        · exact g
    · exact Or.inr (List.mem_cons_of_mem _ g)
def Keep (σ σ' : Flat Rec) : Prop := (∀ x y, look σ.tbl x = some y → look σ'.tbl x = some y) ∧ (∀ μ ∈ σ.used, μ ∈ σ'.used) ∧
  ∀ x, look σ'.tbl x ≠ none → look σ.tbl x ≠ none ∨ ∃ μ ∈ σ'.used, ∃ z, x = bytesOf μ ++ z
theorem keep_same {σ σ' : Flat Rec} (h1 : σ'.tbl = σ.tbl) (h2 : σ'.used = σ.used) : Keep σ σ' :=
  ⟨fun _ _ h => h1 ▸ h, fun _ h => h2 ▸ h, fun _ h => Or.inl (h1 ▸ h)⟩
theorem keep {sd tt : Nat → Nat} {D : Laws} {σ : Flat Rec} {q : Call} (hq : ∀ x, q ≠ .hash x) {r : Ans × Flat Rec}
    (h : (K.stepR sb A sd tt D σ q).Supp r) : Keep σ r.2 := by
  cases q with
  | hash x => exact absurd rfl (hq x)
  | key =>
    simp only [stepR] at h; split at h
    · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
  | convert V =>
    simp only [stepR] at h; split at h
    · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
  | sample row f xa void =>
    simp only [stepR] at h; split at h
    · split at h
      · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact keep_same rfl rfl
      · rw [supp_pure h]; exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
  | opn i a μ wa =>
    simp only [stepR] at h; split at h
    · split at h
      · obtain ⟨w, hw, _⟩ := h; cases hw
      · rw [supp_pure h]
        refine ⟨fun x y g => plant_some _ _ _ g, fun μ' g => List.mem_cons_of_mem _ g, fun x g => ?_⟩
        rcases plant_new _ _ _ g with g | g
        · exact Or.inl g
        · obtain ⟨ν, _, e⟩ := List.mem_map.1 g
          exact Or.inr ⟨μ, List.mem_cons_self, _, e.symm⟩
    · rw [supp_pure h]; exact keep_same rfl rfl
  | test i a c =>
    simp only [stepR] at h; split at h
    · rw [supp_pure h]; split <;> exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
  | release i a =>
    simp only [stepR] at h; split at h
    · rw [supp_pure h]; split <;> exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
def Rel (σ : Flat Rec) (t : Flat Rec × Table Bytes Y) : Prop := t.1 = σ ∧ (∀ x y, look t.2 x = some y → look σ.tbl x = some y) ∧
  ∀ x, look t.2 x = none → look σ.tbl x ≠ none → ∃ μ ∈ σ.used, ∃ z, x = bytesOf μ ++ z
theorem serve_other {sd tt : Nat → Nat} {D : Laws} {σ : Flat Rec} {q : Call} (hq : ∀ x, q ≠ .hash x) :
    K.serve sb A sd tt D σ q = .coin (K.stepR sb A sd tt D σ q) .ret := by
  cases q with
  | hash x => exact absurd rfl (hq x)
  | _ => rfl
theorem step_le (sd tt : Nat → Nat) (D : Laws) (σ : Flat Rec) (t : Flat Rec × Table Bytes Y) (q : Call) (h : Rel σ t)
    (f : Ans × Flat Rec → Rat) (f' : Ans × (Flat Rec × Table Bytes Y) → Rat) (hf : ∀ a u u', Rel u u' → f (a, u) ≤ f' (a, u')) :
    (K.stepR sb A sd tt D σ q).E f ≤ (wrap (K.serve sb A sd tt D) (lazy (MM.univ Y)) t q).E f' := by
  obtain ⟨σ', τ⟩ := t
  obtain ⟨e, h1, h2⟩ := h
  simp only at e h1 h2
  subst e
  by_cases hq : ∃ x, q = .hash x
  · obtain ⟨x, rfl⟩ := hq
    simp only [stepR, wrap, serve, E_map]
    cases hx : look σ'.tbl x with
    | some y =>
      rw [E_lazy_some hx]
      simp only [run, E_pure]
      exact hf _ _ _ ⟨rfl, h1, h2⟩
    | none =>
      have hx' : look τ x = none := by
        cases g : look τ x with
        | none => rfl
        | some y => rw [h1 x y g] at hx; cases hx
      rw [E_lazy_none hx]
      simp only [run, E_bind, E_pure]
      rw [E_lazy_none hx']
      refine E_mono _ fun y => hf _ _ _ ⟨rfl, fun z y' g => ?_, fun z g g' => ?_⟩
      · simp only [look] at g ⊢
        split
        · rename_i e; simpa [e] using g
        · rename_i e; simp only [e, if_false] at g; exact h1 z y' g
      · simp only [look] at g g'
        by_cases e : x = z
        · simp [e] at g
        · simp only [e, if_false] at g g'; exact h2 z g g'
  · have hq' : ∀ x, q ≠ .hash x := fun x e => hq ⟨x, e⟩
    simp only [wrap, serve_other hq', run, E_map, E_bind, E_pure]
    refine E_mono_supp fun r hr => ?_
    obtain ⟨k1, k2, k3⟩ := keep hq' hr
    refine hf r.1 r.2 (r.2, τ) ⟨rfl, fun x y g => k1 x y (h1 x y g), fun x g g' => ?_⟩
    rcases k3 x g' with g'' | g''
    · obtain ⟨μ, m, z⟩ := h2 x g g''
      exact ⟨μ, k2 μ m, z⟩
    · exact g''
theorem fin_le (ζ : Int) (t : Vq) (x : Sol) (u : Flat Rec) (u' : Flat Rec × Table Bytes Y) (h : Rel u u') :
    K.fin sb A ζ t x u.tbl u.used ≤ ((K.check ζ sb A (fun i => t i + x.sh i) x).run (lazy (MM.univ Y)) u'.2).E fun r => ind r.1 := by
  unfold fin
  split
  · exact E_nonneg _ fun _ => ind_nonneg _
  · rename_i hμ
    have e : look u.tbl (bytesOf x.μ ++ K.enc x.w1) = look u'.2 (bytesOf x.μ ++ K.enc x.w1) := by
      cases g : look u'.2 (bytesOf x.μ ++ K.enc x.w1) with
      | some y => exact h.2.1 _ _ g
      | none =>
        refine Classical.byContradiction fun g' => ?_
        obtain ⟨μ, m, z, e⟩ := h.2.2 _ g g'
        have := (List.append_inj e (by rw [PF.bytesOf_length, PF.bytesOf_length])).1
        exact hμ (PF.bytesOf_inj this ▸ m)
    unfold Pr Level.check
    simp only [E_run_map, PF.E_askH]
    exact le_of_eq' (E_lazy_fst_congr _ e fun y => ind (decide (K.Solves ζ A (fun i => t i + x.sh i) (K.chal sb y) x)))
theorem budget_map {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {n : Nat} (f : α → β) (h : Budget c T n) : Budget c (T.map f) n :=
  h.bind (m := 0) fun _ => trivial
end SimA
theorem hop_sim (sd tt : Nat → Nat) (D : Laws) (ζ : Int) (T : Prog Call Ans Sol) :
    K.winR sb A s sd tt D ζ T ≤ ((((T.via (K.serve sb A sd tt D) (.init .done)).map Prod.fst).bind fun x => K.check ζ sb A (fun i => K.abar A s i + x.sh i) x).out sysH).Pr id := by
  unfold winR winOf Pr Prog.out sysH
  simp only [E_map, E_bind, E_pure, id, E_run_bind, E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (K.serve sb A sd tt D) (lazy (MM.univ Y)) T (.init .done) []
    fun r => ((K.check ζ sb A (fun i => K.abar A s i + r.1.sh i) r.1).run (lazy (MM.univ Y)) r.2.2).E fun r => ind r.1).symm)
  exact run_sim SimA.Rel (fun σ t q h f f' hf _ => SimA.step_le sd tt D σ t q h f f' hf) T (.init .done) (.init .done, [])
    ⟨rfl, fun _ _ g => (by cases g), fun _ _ g => absurd rfl g⟩ _ _ (fun x u u' h => SimA.fin_le ζ _ x u u' h)
    fun _ => E_nonneg _ fun _ => ind_nonneg _
end Lighter.Layer
