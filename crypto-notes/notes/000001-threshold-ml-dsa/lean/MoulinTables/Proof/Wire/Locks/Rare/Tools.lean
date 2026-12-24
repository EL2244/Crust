import MoulinTables.Proof.Wire.Locks.Facts

/-! # Code that reads some cells only, and tables that hold the secrets of a view -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur coupled_binds coupled_seq coupled_maps coupled_left)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal

section General
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- Code that reads the cells `A` alone runs alike on tables that agree there. -/
theorem reads_couple {A : Z → Prop} {q : Prog Z V α} (h : Reads A q) {K K' : Tab V} (e : ∀ z, A z → K z = K' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, A z → r.2 z = r'.2 z) ∧ ∀ z, ¬ A z → r.2 z = K z ∧ r'.2 z = K' z) 1 0
      (lawWith (ro ν) q K) (lawWith (ro ν) q K') := by
  induction q generalizing K K' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (h b) e
  | ask z k ih =>
    simp only [lawWith]
    rcases t : K z with _ | y
    · rw [ro_none _ t, ro_none _ ((e z h.1).symm.trans t), PMF.bind_map, PMF.bind_map]
      refine coupled_binds _ fun y _ => (ih y (h.2 y) (K := update K z (some y)) (K' := update K' z (some y)) fun x hx => ?_).mono
        (fun r r' c => ⟨c.1, c.2.1, fun x hx => ?_⟩) le_rfl le_rfl
      · by_cases c : x = z
        · subst c; simp
        · simp [update_of_ne c, e x hx]
      · have n : x ≠ z := fun c => hx (c ▸ h.1)
        simpa only [update_of_ne n] using c.2.2 x hx
    · rw [ro_some _ t, ro_some _ ((e z h.1).symm.trans t), PMF.pure_bind, PMF.pure_bind]; exact ih y (h.2 y) e
theorem reads_off {A : Z → Prop} {q : Prog Z V α} (h : Reads A q) {K : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q K).support) {z} (hz : ¬ A z) :
    r.2 z = K z := by
  induction q generalizing K with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | draw l k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) hr
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih y.1 (h.2 _) hr, (mem_ro ν hy).1, update_of_ne fun c : z = x => hz (c ▸ h.1)]
/-- A drawn cell keeps its value. -/
theorem keeps_drawn {q : Prog Z V α} {K : Tab V} {r} (hr : r ∈ (lawWith (ro ν) q K).support) {z y} (hz : K z = some y) : r.2 z = some y := by
  induction q generalizing K with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; exact hz
  | draw l k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hr hz
  | ask x k ih =>
    obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih w.1 hr ?_
    rw [(mem_ro ν hw).1]
    by_cases c : z = x
    · subst c; rw [update_self, (mem_ro ν hw).2 y hz]
    · rw [update_of_ne c, hz]
theorem reads_mono {A A' : Z → Prop} (m : ∀ z, A z → A' z) {q : Prog Z V α} (h : Reads A q) : Reads A' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨m x h.1, fun y => ih y (h.2 y)⟩
theorem reads_each {A : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Reads A (f i)) : Reads A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_sample {A : Z → Prop} (μ : PMF α) : Reads A (sample μ : Prog Z V α) := fun _ => trivial
theorem each_held {n : ℕ} {f : Fin n → Prog Z V α} {K : Tab V} {a : Fin n → α} (h : ∀ i, lawWith (ro ν) (f i) K = .pure (a i, K)) :
    lawWith (ro ν) (each n f) K = .pure (a, K) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    rw [each, lawWith_seq, h 0, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail a) rfl)
/-- What each part leaves in the table stands at the end. -/
theorem each_leaves {n : ℕ} {f : Fin n → Prog Z V α} {P : Fin n → α → Tab V → Prop}
    (h : ∀ i K, ∀ r ∈ (lawWith (ro ν) (f i) K).support, P i r.1 r.2)
    (keep : ∀ i a (K K' : Tab V), (∀ z y, K z = some y → K' z = some y) → P i a K → P i a K') {K : Tab V} {r}
    (hr : r ∈ (lawWith (ro ν) (each n f) K).support) (i : Fin n) : P i (r.1 i) r.2 := by
  induction n generalizing K with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    cases i using Fin.cases with
    | zero => exact keep _ _ _ _ (fun _ _ => keeps_drawn hy) (h 0 K x hx)
    | succ i => exact ih (P := fun i => P i.succ) (fun i => h i.succ) (fun i => keep i.succ) hy i
/-- Parts that are coupled one by one, each on cells that are new for it. -/
theorem couple_each {n : ℕ} {f f' : Fin n → Prog Z V α} {Rel : Tab V → Tab V → Prop} {New : Fin n → Tab V → Prop}
    (h : ∀ i K K', Rel K K' → New i K → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2 ∧ ∀ j, j ≠ i → New j K → New j r.2) 1 0
      (lawWith (ro ν) (f i) K) (lawWith (ro ν) (f' i) K')) {K K' : Tab V} (e : Rel K K') (hn : ∀ i, New i K) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith (ro ν) (each n f) K) (lawWith (ro ν) (each n f') K') := by
  induction n generalizing K K' with
  | zero => exact Coupled.pure ⟨rfl, e⟩
  | succ n ih =>
    rw [each, each, lawWith_seq, lawWith_seq]
    refine coupled_seq (h 0 K K' e (hn 0)) ?_
    rintro ⟨a, T⟩ ⟨_, T'⟩ ⟨rfl, e₁, n₁⟩
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (ih (New := fun i => New i.succ) (fun i K K' e hn => (h i.succ K K' e hn).mono
      (fun r r' c => ⟨c.1, c.2.1, fun j hj => c.2.2 j.succ fun x => hj (Fin.succ_injective _ x)⟩) le_rfl le_rfl) e₁
      fun i => n₁ i.succ (Fin.succ_ne_zero i) (hn _)) ?_
    rintro ⟨b, T₂⟩ ⟨_, T₂'⟩ ⟨rfl, e₂⟩
    exact Coupled.pure ⟨rfl, e₂⟩
/-- Two programs that run alike once the cells of `g` are drawn. -/
theorem blur_of_drawn {γ : Type} (g : Prog Z V γ) {q q' : Prog Z V α}
    (h : ∀ K, ∀ r ∈ (lawWith (ro ν) g K).support, lawWith (ro ν) q r.2 = lawWith (ro ν) q' r.2) : Blur ν q q' := fun β k T => by
  rw [← MoulinCores.Blur.ignored g (q >>= k), ← MoulinCores.Blur.ignored g (q' >>= k), MoulinCores.Blur.lazy_seq, MoulinCores.Blur.lazy_seq]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun r hr => ?_
  rw [MoulinCores.Blur.lazy_seq, MoulinCores.Blur.lazy_seq, h T r hr]
/-- The chance of a test at the end does not move under reads. -/
theorem test_stays (q : Prog Z V α) (t : Prog Z V Prop) (K : Tab V) : mean (lawWith (ro ν) q K) (fun r => lazy ν t r.2 True) = lazy ν t K True := by
  rw [← MoulinCores.Blur.ignored q t K, MoulinCores.Blur.lazy_seq, PMF.bind_apply, mean]
end General

variable {p : Profile} {R : Rings p} {K : Cells R} {v : View p} {s : Secrets R}
theorem cell_run (c : Cell p) (K : Cells R) : lawWith (ro (Cell.law R)) (cell c) K = ro (Cell.law R) c K := lawWith_call _ _ _
theorem cell_drawn {c : Cell p} {y} (h : K c = some y) : lawWith (ro (Cell.law R)) (cell c) K = .pure (y, K) := (cell_run c K).trans (ro_some _ h)
theorem cell_leaves {c : Cell p} {r} (hr : r ∈ (lawWith (ro (Cell.law R)) (cell c) K).support) : r.2 c = some r.1 := by
  rw [cell_run] at hr; rw [(mem_ro _ hr).1, update_self]
/-- The table holds the hidden values of a coin or a kit. -/
def HasCoin (K : Cells R) (n : Name) (l : p.Party) (x : R.K × R.K × R.K) : Prop := K (.key (.gate n l)) = some x.1 ∧ K (.blind n l) = some x.2
def HasKit (K : Cells R) (κ : Name) (l : p.Party) (x : (R.K × R.K) × R.L × R.L) : Prop := K (.key (.rej κ l)) = some x.1.1 ∧
  K (.key (.acc κ l)) = some (x.1.1 + x.1.2) ∧ K (.key (.guard κ l)) = some x.2.1 ∧ K (.shade κ l) = some x.2.2
def Gives (K : Cells R) (v : View p) (s : Secrets R) : Prop :=
  (∀ l, HasCoin K v.list.coin l (s.1 l)) ∧ ∀ (i : Fin 16) l, HasKit K (position v i).kit l (s.2 i l)
theorem Gives.keep (h : Gives K v s) {K' : Cells R} (m : ∀ z y, K z = some y → K' z = some y) : Gives K' v s :=
  ⟨fun l => ⟨m _ _ (h.1 l).1, m _ _ (h.1 l).2⟩, fun i l => ⟨m _ _ (h.2 i l).1, m _ _ (h.2 i l).2.1, m _ _ (h.2 i l).2.2.1, m _ _ (h.2 i l).2.2.2⟩⟩
theorem Gives.run (h : Gives K v s) : lawWith (ro (Cell.law R)) (secretCells v) K = .pure (s, K) := by
  have a : lawWith (ro (Cell.law R)) (coinCells v.list.coin) K = .pure (s.1, K) := each_held fun l => by
    rw [lawWith_seq, cell_drawn (h.1 l).1, PMF.pure_bind, lawWith_seq, cell_drawn (h.1 l).2, PMF.pure_bind]; rfl
  have b (i : Fin 16) : lawWith (ro (Cell.law R)) (kitCells (position v i).kit) K = .pure (s.2 i, K) := each_held fun l => by
    obtain ⟨x₁, x₂, x₃, x₄⟩ := h.2 i l
    rw [lawWith_seq, cell_drawn x₁, PMF.pure_bind, lawWith_seq, cell_drawn x₂, PMF.pure_bind, lawWith_seq, cell_drawn x₃, PMF.pure_bind,
      lawWith_seq, cell_drawn x₄, PMF.pure_bind, lawWith_pure, add_sub_cancel_left]
  rw [secretCells, lawWith_seq, a, PMF.pure_bind, lawWith_seq, each_held b, PMF.pure_bind]; rfl
theorem gives_of_run {r} (hr : r ∈ (lawWith (ro (Cell.law R)) (secretCells v) K).support) : Gives r.2 v r.1 := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  cases mem_lawWith_pure.1 hr
  have kit (κ : Name) (K : Cells R) (r) (hr : r ∈ (lawWith (ro (Cell.law R)) (kitCells κ) K).support) (l) : HasKit r.2 κ l (r.1 l) := by
    refine each_leaves (P := fun l a K => HasKit K κ l a) (fun l K r hr => ?_)
      (fun l a K K' m e => ⟨m _ _ e.1, m _ _ e.2.1, m _ _ e.2.2.1, m _ _ e.2.2.2⟩) hr l
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    exact ⟨keeps_drawn hd (keeps_drawn hc (keeps_drawn hb (cell_leaves ha))),
      by rw [add_sub_cancel]; exact keeps_drawn hd (keeps_drawn hc (cell_leaves hb)), keeps_drawn hd (cell_leaves hc), cell_leaves hd⟩
  refine ⟨fun l => ?_, fun i => each_leaves (P := fun (i : Fin 16) a K => ∀ l, HasKit K (position v i).kit l (a l)) (fun i => kit _)
    (fun i a K K' m e l => ⟨m _ _ (e l).1, m _ _ (e l).2.1, m _ _ (e l).2.2.1, m _ _ (e l).2.2.2⟩) hy i⟩
  have := each_leaves (P := fun l a K => HasCoin K v.list.coin l a) (fun l K r hr => by
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    exact ⟨keeps_drawn hb (cell_leaves ha), cell_leaves hb⟩) (fun l a K K' m e => ⟨m _ _ e.1, m _ _ e.2⟩) hx l
  exact ⟨keeps_drawn hy this.1, keeps_drawn hy this.2⟩

end MoulinTables.Wire.Locks
