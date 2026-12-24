import OutsideTables.Proof.Wire.Ties.Fresh

/-! # Reads in another order, fresh cells, and the cells under `up` -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Finset Function Classical
open MoulinCores.Wire
open MoulinTables.Wire.Locks (keeps_drawn reads_off)
open scoped ENNReal

section General
variable {Z α β γ ι G : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem bind_support {μ : PMF α} {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  ext_mean fun φ => by rw [mean_bind, mean_bind]; exact mean_congr _ fun a ha => by rw [h a ha]
theorem coupled_supports {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') :
    Coupled (fun a b => Rel a b ∧ a ∈ μ.support ∧ b ∈ μ'.support) 1 0 μ μ' := fun F F' h1 h => by
  have := c (fun a => if a ∈ μ.support then F a else 0) (fun b => if b ∈ μ'.support then F' b else 1) (fun a => by split_ifs <;> simp [h1])
    fun a b r => by split_ifs with x y <;> first | exact h a b ⟨r, x, y⟩ | exact h1 a | exact zero_le
  rwa [mean_congr μ (g' := F) fun a ha => if_pos ha, mean_congr μ' (g' := F') fun a ha => if_pos ha] at this
theorem coupled_of_laws {μ : PMF α} {μ' : PMF β} {f : α → γ} {g : β → γ} (h : μ.map f = μ'.map g) :
    Coupled (fun a b => f a = g b ∧ a ∈ μ.support ∧ b ∈ μ'.support) 1 0 μ μ' := coupled_supports (Coupled.of_map (Coupled.of_eq h))
theorem one_first (z : Z) {q : Prog Z V α} (hq : Locks.Reads (· ≠ z) q) (T : Tab V) (f : α → V z → Tab V → PMF γ) :
    ((lawWith (ro ν) q T).bind fun a => (ro ν z a.2).bind fun y => f a.1 y.1 y.2) =
      (ro ν z T).bind fun y => (lawWith (ro ν) q y.2).bind fun a => f a.1 y.1 a.2 := by
  induction q generalizing T with
  | ret a => simp only [lawWith, PMF.pure_bind]
  | draw l k ih => simp only [lawWith, PMF.bind_bind, ih _ (hq _)]; exact PMF.bind_comm ..
  | ask x k ih =>
    simp only [lawWith, PMF.bind_bind, ih _ (hq.2 _)]
    have ne : x ≠ z := hq.1
    rcases a : T x with _ | v <;> rcases b : T z with _ | w
    · simp only [ro_none ν a, ro_none ν b, PMF.bind_map, comp_def]
      have c (v) : update T x (some v) z = none := (update_of_ne ne.symm ..).trans b
      have d (w) : update T z (some w) x = none := (update_of_ne ne ..).trans a
      simp only [ro_none ν (c _), ro_none ν (d _), PMF.bind_map, comp_def, update_comm ne]
      exact PMF.bind_comm ..
    · have c (v) : update T x (some v) z = some w := (update_of_ne ne.symm ..).trans b
      simp only [ro_none ν a, ro_some ν b, PMF.bind_map, comp_def, PMF.pure_bind, ro_some ν (c _)]
    · have d (w) : update T z (some w) x = some v := (update_of_ne ne ..).trans a
      simp only [ro_none ν b, ro_some ν a, PMF.bind_map, comp_def, PMF.pure_bind, ro_some ν (d _)]
    · simp only [ro_some ν a, ro_some ν b, PMF.pure_bind]
theorem reads_first {A : Z → Prop} {q : Prog Z V α} (hq : Locks.Reads (¬ A ·) q) {g : Prog Z V β} (hg : Locks.Reads A g) (n : NoDraw g) (T : Tab V)
    (f : α → β → Tab V → PMF γ) : ((lawWith (ro ν) q T).bind fun a => (lawWith (ro ν) g a.2).bind fun y => f a.1 y.1 y.2) =
      (lawWith (ro ν) g T).bind fun y => (lawWith (ro ν) q y.2).bind fun a => f a.1 y.1 a.2 := by
  induction g generalizing T with
  | ret a => simp only [lawWith, PMF.pure_bind]
  | draw => exact n.elim
  | ask z k ih =>
    simp only [lawWith, PMF.bind_bind]
    rw [one_first z (MoulinTables.Wire.Locks.reads_mono (fun x (h : ¬ A x) (e : x = z) => h (e ▸ hg.1)) hq) T
      fun a v T => (lawWith (ro ν) (k v) T).bind fun y => f a y.1 y.2]
    exact congrArg _ (funext fun y => ih _ (hg.2 _) (n _) _)
/-- Code that is read later in any case may be read first. -/
theorem early_read {A : Z → Prop} {q : Prog Z V α} (hq : Locks.Reads (¬ A ·) q) {g : Prog Z V β} (hg : Locks.Reads A g) (n : NoDraw g) (T : Tab V)
    (f : α → β → Prog Z V γ) : lawWith (ro ν) (q >>= fun a => g >>= f a) T = lawWith (ro ν) (g >>= fun _ => q >>= fun a => g >>= f a) T := by
  simp only [lawWith_seq]
  rw [reads_first hq hg n T fun a b T => lawWith (ro ν) (f a b) T]
  exact bind_support fun y hy => bind_support fun a ha => by rw [pure_of_run n hy (grows_of_run ha), PMF.pure_bind]

/-! ## Fresh cells -/
variable [Fintype G] [AddCommGroup G] (c : ι → Z) (φ : (t : ι) → V (c t) → G)
/-- The value of a cell. -/
def valueAt (T : Tab V) (t : ι) : G := ((T (c t)).map (φ t)).getD 0
theorem mapM_leaves (L : List ι) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) (L.mapM fun t => φ t <$> call (c t)) T).support) :
    r.1 = L.map (valueAt c φ r.2) ∧ (∀ t ∈ L, r.2 (c t) ≠ none) ∧ ∀ z, (∀ t ∈ L, z ≠ c t) → r.2 z = T z := by
  induction L generalizing T r with
  | nil => cases mem_lawWith_pure.1 hr; simp
  | cons a L ih =>
    rw [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
    rw [lawWith_call] at hw
    have e : y.2 (c a) = some w.1 := keeps_drawn hy (by rw [(mem_ro ν hw).1, update_self])
    obtain ⟨i₁, i₂, i₃⟩ := ih hy
    refine ⟨by simp [valueAt, e, i₁], by simpa [e] using i₂, fun z hz => (i₃ z fun t ht => hz t (by simp [ht])).trans ?_⟩
    rw [(mem_ro ν hw).1, update_of_ne (hz a (by simp))]
theorem unif_update [Fintype ι] [DecidableEq ι] (t : ι) : unif (ι → G) = (unif (ι → G)).bind fun v => (unif G).map (update v t) := by
  let e : (ι → G) × G ≃ (ι → G) × G := ⟨fun x => (update x.1 t x.2, x.1 t), fun x => (update x.1 t x.2, x.1 t), fun x => by simp, fun x => by simp⟩
  refine ext_mean fun g => ?_
  have := mean_unif_equiv e fun x => g x.1
  simp only [mean_unif_prod, mean_const] at this
  simp only [mean_bind, mean_map]; exact this.symm
theorem mapM_fresh [Fintype ι] [DecidableEq ι] (law : ∀ t, (ν (c t)).map (φ t) = unif G) (L : List ι) (inj : L.Pairwise fun s t => c s ≠ c t) {T : Tab V}
    (new : ∀ t ∈ L, T (c t) = none) :
    (lawWith (ro ν) (L.mapM fun t => φ t <$> call (c t)) T).map Prod.fst = (unif (ι → G)).map L.map := by
  induction L generalizing T with
  | nil => exact (PMF.pure_map ..).trans (ext_mean fun g => by simp)
  | cons a L ih =>
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 inj
    have i (v) := ih p₂ (T := update T (c a) (some v)) fun t ht => (update_of_ne (p₁ t ht).symm ..).trans (new t (by simp [ht]))
    have na : a ∉ L := fun h => p₁ a h rfl
    rw [List.mapM_cons, lawWith_seq, lawWith_map, lawWith_call, ro_none ν (new a (by simp)), PMF.map_comp, PMF.bind_map, PMF.map_bind]
    conv_rhs => rw [unif_update a, PMF.map_bind, ← law a]
    simp only [comp_def, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, List.map_cons, update_self]
    have u (v : ι → G) (x) : L.map (update v a x) = L.map v := List.map_congr_left fun t ht => update_of_ne (fun e : t = a => na (e ▸ ht)) ..
    simp only [u, PMF.map]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun v => ?_)
    have := congrArg (PMF.map (φ a v :: ·)) (i v)
    simpa only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind] using this
end General

/-! ## The cells under `up` -/
variable {p : Profile} {R : Rings p} {α : Type}
def merge (F : Cells R) (T : Coarse R) : Cells R | .inl c => F (.inl c) | .inr c => T c
theorem right_up (q : Work R α) (F : Cells R) : right (up q) F = (left q fun c => F (.inr c)).map fun r => (r.1, merge F r.2) := by
  induction q generalizing F with
  | ret a =>
    have : merge F (fun c => F (.inr c)) = F := funext fun c => by cases c <;> rfl
    exact (congrArg (fun T => PMF.pure (a, T)) this.symm).trans (PMF.pure_map (fun r : α × Coarse R => (r.1, merge F r.2)) (a, fun c => F (.inr c))).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b F)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show (ro (Fine.law R) (.inr z) F).bind (fun r => right (up (k r.1)) r.2) = _
    simp only [ih, left, lawWith, PMF.map_bind]
    rcases h : F (.inr z) with _ | v
    · rw [ro_none _ h, ro_none (T := fun c => F (.inr c)) _ h, PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun v => ?_)
      have a (i : DecidableEq (Fine R)) (i' : DecidableEq (Cell R)) :
          (fun c => @update _ _ i F (.inr z) (some v) (.inr c)) = @update _ _ i' (fun c => F (.inr c)) z (some v) := funext fun c => by
        by_cases e : c = z
        · subst e; simp
        · rw [update_of_ne e, update_of_ne (by simpa using e)]
      have b (i : DecidableEq (Fine R)) : merge (@update _ _ i F (.inr z) (some v)) = merge F := funext fun T => funext fun c => by
        rcases c with c | c
        exacts [update_of_ne (a := (Sum.inl c : Fine R)) (a' := Sum.inr z) nofun (some v) F, rfl]
      simp only [comp_def]
      rw [a _ fun x y => propDecidable (x = y), b]
    · rw [ro_some _ h, ro_some (T := fun c => F (.inr c)) _ h, PMF.pure_bind, PMF.pure_bind]

end OutsideTables.Wire.Ties
