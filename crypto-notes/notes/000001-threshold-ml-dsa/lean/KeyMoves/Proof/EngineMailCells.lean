import KeyMoves.Proof.EngineOne
import MoulinCores.Proof.Cells
import SeedEngine.Keyed.Proof.Eager

/-! # Families of cells in a table that is drawn at the first read -/
noncomputable section
namespace KeyMoves.OnEngine.Cells
open Common Finset Function Classical
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {Z ι α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : ι → Z)

theorem tab_ne (T : Common.Tab V) {y z : Z} (d : y ≠ z) (v) : update T z v y = T y := update_of_ne d _ _
theorem mean_le {β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} {k ε} (c : Coupled Rel k ε p p') (hk : k = 1) (he : ε = 0) {F F'}
    (h1 : ∀ a, F a ≤ 1) (h : ∀ a b, Rel a b → F a ≤ F' b) : mean p F ≤ mean p' F' := by simpa [hk, he] using c F F' h1 h
/-- A program that calls one family of cells runs as on a table of its own. -/
theorem embed (inj : Injective f) (x : Prog ι (fun i => V (f i)) α) {T : Common.Tab V} {T' : Common.Tab fun i => V (f i)} (e : ∀ i, T (f i) = T' i) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ i, r.2 (f i) = r'.2 i) ∧ ∀ y, (∀ i, y ≠ f i) → r.2 y = T y) 1 0
      (lawWith (ro ν) (x.via fun i => call (f i)) T) (lawWith (ro fun i => ν (f i)) x T') := by
  induction x generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b e
  | ask z k ih =>
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ i, r.2 (f i) = r'.2 i) ∧ ∀ y, (∀ i, y ≠ f i) → r.2 y = T y) 1 0
        (ro ν (f z) T) (ro (fun i => ν (f i)) z T') := by
      rcases c : T' z with _ | v
      · rw [ro_none ν ((e z).trans c), ro_none _ c]
        refine coupled_maps _ fun v _ => ⟨rfl, fun i => ?_, fun y hy => update_of_ne (hy z) _ _⟩
        by_cases d : i = z
        · subst d; simp only [update_self]
        · simp only [update_of_ne d, update_of_ne (inj.ne d), e]
      · rw [ro_some ν ((e z).trans c), ro_some _ c]
        exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
    refine coupled_seq one ?_
    rintro ⟨v, U⟩ ⟨_, U'⟩ ⟨rfl, a, b⟩
    exact (ih v a).mono (fun _ _ d => ⟨d.1, d.2.1, fun y hy => (d.2.2 y hy).trans (b y hy)⟩) le_rfl le_rfl

/-- The same, read from the other side. -/
theorem embed' (inj : Injective f) (x : Prog ι (fun i => V (f i)) α) {T : Common.Tab V} {T' : Common.Tab fun i => V (f i)} (e : ∀ i, T (f i) = T' i) :
    Coupled (fun r' r => r.1 = r'.1 ∧ (∀ i, r.2 (f i) = r'.2 i) ∧ ∀ y, (∀ i, y ≠ f i) → r.2 y = T y) 1 0
      (lawWith (ro fun i => ν (f i)) x T') (lawWith (ro ν) (x.via fun i => call (f i)) T) := by
  induction x generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b e
  | ask z k ih =>
    have one : Coupled (fun r' r => r.1 = r'.1 ∧ (∀ i, r.2 (f i) = r'.2 i) ∧ ∀ y, (∀ i, y ≠ f i) → r.2 y = T y) 1 0
        (ro (fun i => ν (f i)) z T') (ro ν (f z) T) := by
      rcases c : T' z with _ | v
      · rw [ro_none ν ((e z).trans c), ro_none _ c]
        refine coupled_maps _ fun v _ => ⟨rfl, fun i => ?_, fun y hy => update_of_ne (hy z) _ _⟩
        by_cases d : i = z
        · subst d; simp only [update_self]
        · simp only [update_of_ne d, update_of_ne (inj.ne d), e]
      · rw [ro_some ν ((e z).trans c), ro_some _ c]
        exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
    refine coupled_seq one ?_
    rintro ⟨_, U'⟩ ⟨v, U⟩ ⟨rfl, a, b⟩
    exact (ih v a).mono (fun _ _ d => ⟨d.1, d.2.1, fun y hy => (d.2.2 y hy).trans (b y hy)⟩) le_rfl le_rfl

variable (d : (i : ι) → V (f i))
theorem gather_drawn {T : Common.Tab V} {v : (i : ι) → V (f i)} (h : ∀ i, T (f i) = some (v i)) (l : List ι) :
    lawWith (ro ν) (gather d (fun i => call (f i)) l) T = .pure (fun i => if i ∈ l then v i else d i, T) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gather, lawWith_call_seq, ro_some ν (h i), PMF.pure_bind, lawWith_map, ih, PMF.pure_map]
    refine congrArg (fun a => PMF.pure (a, T)) (funext fun j => ?_)
    by_cases e : j = i
    · subst e; simp
    · simp [e]
theorem gather_all [Fintype ι] {T : Common.Tab V} {v : (i : ι) → V (f i)} (h : ∀ i, T (f i) = some (v i)) :
    lawWith (ro ν) (gather d (fun i => call (f i)) univ.toList) T = .pure (v, T) := by
  rw [gather_drawn ν f d h]; simp
variable [∀ i, Fintype (V (f i))] [∀ i, Nonempty (V (f i))] [Fintype ((i : ι) → V (f i))]
theorem gather_fresh (inj : Injective f) (law : ∀ i, ν (f i) = unif (V (f i))) {l : List ι} (nd : l.Nodup) {T : Common.Tab V} (h : ∀ i ∈ l, T (f i) = none) :
    Coupled (fun r v => (∀ i ∈ l, r.1 i = v i ∧ r.2 (f i) = some (v i)) ∧ ∀ y, (∀ i ∈ l, y ≠ f i) → r.2 y = T y) 1 0
      (lawWith (ro ν) (gather d (fun i => call (f i)) l) T) (unif ((i : ι) → V (f i))) := by
  induction l generalizing T with
  | nil => exact fun F F' _ hF => by simpa [gather] using (mean_const (unif ((i : ι) → V (f i))) _).ge.trans (mean_mono _ fun v _ => hF _ v ⟨nofun, fun _ _ => rfl⟩)
  | cons i l ih =>
    have e : unif ((i : ι) → V (f i)) = (unif (V (f i))).bind fun a => (unif ((i : ι) → V (f i))).map (update · i a) :=
      ext_mean fun φ => by simp only [mean_bind, mean_map]; exact SeedEngine.Keyed.Proof.mean_unif_update i φ
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    rw [gather, lawWith_call_seq, ro_none ν (h i List.mem_cons_self), law, PMF.bind_map, e]
    refine coupled_binds _ fun a _ => ?_
    simp only [comp_apply, lawWith_map]
    refine Coupled.map ((ih nd fun j hj => ?_).mono (fun r v c => ⟨fun j hj => ?_, fun y hy => ?_⟩) le_rfl le_rfl)
    · rw [update_of_ne (inj.ne fun c : j = i => ni (c ▸ hj))]; exact h j (List.mem_cons_of_mem _ hj)
    · by_cases b : j = i
      · subst b
        simp only [update_self, true_and]
        rw [c.2 _ fun k hk => inj.ne fun e : j = k => ni (e ▸ hk), update_self]
      · simpa only [update_of_ne b] using c.1 j ((List.mem_cons.1 hj).resolve_left b)
    · rw [c.2 y fun k hk => hy k (List.mem_cons_of_mem _ hk), update_of_ne (hy i List.mem_cons_self)]
theorem gather_new [Fintype ι] (inj : Injective f) (law : ∀ i, ν (f i) = unif (V (f i))) {T : Common.Tab V} (h : ∀ i, T (f i) = none) :
    Coupled (fun r v => r.1 = v ∧ (∀ i, r.2 (f i) = some (v i)) ∧ ∀ y, (∀ i, y ≠ f i) → r.2 y = T y) 1 0
      (lawWith (ro ν) (gather d (fun i => call (f i)) univ.toList) T) (unif ((i : ι) → V (f i))) :=
  (gather_fresh ν f d inj law (nodup_toList _) fun i _ => h i).mono (fun _ _ c =>
    ⟨funext fun i => (c.1 i (by simp)).1, fun i => (c.1 i (by simp)).2, fun y hy => c.2 y fun i _ => hy i⟩) le_rfl le_rfl

end KeyMoves.OnEngine.Cells
