import GyreHelped.Links.Proof.Hide.Seldom
/-! # A loop in which fresh MACs are read, and the loop in which they are skipped -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type}

def val (c : Tables N κ α) (φ : α → ℝ≥0∞) (T : Tab₃ N κ) : ℝ≥0∞ := mean (lawWith (ro Cell.law) c T) fun r => φ r.1
theorem val_seq (c : Tables N κ α) (f : α → Tables N κ β) (φ : β → ℝ≥0∞) (T) :
    val (c >>= f) φ T = mean (lawWith (ro Cell.law) c T) fun r => val (f r.1) φ r.2 := mean_lawWith_seq ..
theorem val_le_one (c : Tables N κ α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) (T) : val c φ T ≤ 1 := mean_le_one _ fun _ => h _
abbrev upd (T : Tab₃ N κ) (w : Cell N κ) (o : Option w.Out) : Tab₃ N κ := @update _ _ (fun _ _ => propDecidable _) T w o
theorem upd_ne {T : Tab₃ N κ} {w y : Cell N κ} (e : y ≠ w) (o) : upd T w o y = T y := @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e _ _
/-- The program never reads the cell `w`. -/
def OffT (w : Cell N κ) : Tables N κ α → Prop
  | .ret _ => True | .draw _ k => ∀ b, OffT w (k b) | .ask y k => y ≠ w ∧ ∀ r, OffT w (k r)
def Off (w : Cell N κ) : SCode N κ α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Off w (k b) | .ask x k => cellOf x ≠ some w ∧ ∀ r, Off w (k r)
variable {w : Cell N κ}
theorem OffT.bind {c : Tables N κ α} {f : α → Tables N κ β} (h : OffT w c) (hf : ∀ a, OffT w (f a)) : OffT w (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Off.bind {c : SCode N κ α} {f : α → SCode N κ β} (h : Off w c) (hf : ∀ a, Off w (f a)) : Off w (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Off.map {c : SCode N κ α} (f : α → β) (h : Off w c) : Off w (f <$> c) := h.bind fun _ => trivial
theorem Off.each {n : ℕ} {f : Fin n → SCode N κ α} (h : ∀ i, Off w (f i)) : Off w (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Off.serve {c : SCode N κ α} (h : Off w c) (s : Notes N κ) : OffT w (c.serve noted s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih =>
    refine OffT.bind (OffT.bind ?_ fun _ => trivial) fun r => ih r.1 (h.2 _) r.2
    have := h.1
    rcases x with a | a
    · cases a
      case gk => trivial
      all_goals exact ⟨fun e => this (by rw [← e]; rfl), fun _ => trivial⟩
    · trivial
theorem OffT.stays {c : Tables N κ α} (h : OffT w c) (T : Tab₃ N κ) : ∀ r ∈ (lawWith (ro Cell.law) c T).support, r.2 w = T w := by
  induction c generalizing T with
  | ret a => intro r hr; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; rw [hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih y.1 (h.2 _) _ r hb, (mem_ro _ hy).1]; exact upd_ne h.1.symm _
theorem OffT.same {c : Tables N κ α} (h : OffT w c) (φ : α → ℝ≥0∞) (T : Tab₃ N κ) (o) : val c φ (upd T w o) = val c φ T := by
  induction c generalizing T with
  | ret a => simp only [val, lawWith, mean_pure]
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b (h b) T).trans (mean_bind ..).symm)
  | ask x k ih =>
    refine (mean_bind ..).trans (Eq.trans ?_ (mean_bind ..).symm)
    cases e : T x with
    | some v =>
      rw [ro_some _ e, ro_some _ ((upd_ne h.1 o).trans e), mean_pure, mean_pure]; exact ih v (h.2 v) T
    | none =>
      rw [ro_none _ e, ro_none _ ((upd_ne h.1 o).trans e), mean_map, mean_map]
      refine mean_congr _ fun v _ => Eq.trans ?_ (ih v (h.2 v) _)
      refine congrArg (val (k v) φ) (funext fun y => ?_)
      show upd (upd T w o) x (some v) y = upd (upd T x (some v)) w o y
      by_cases a : y = x
      · subst a; rw [upd_ne h.1]; simp only [upd, update_self]
      · by_cases b : y = w
        · subst b; rw [upd_ne a]; simp only [upd, update_self]
        · rw [upd_ne a, upd_ne b, upd_ne b, upd_ne a]

/-- `g` reads the cell `w` of 32 uniform bytes and gives `j` of its value, and `g'` skips it and gives `d`. -/
def Fresh (g g' : SCode N κ α) (w : Cell N κ) (j : Key → α) (d : α) : Prop :=
  ∃ (c : Key → w.Out) (add : Notes N κ → Notes N κ), Cell.law w = (unif Key).map c ∧
    (∀ s T ψ, T w = none → mean (lawWith (ro Cell.law) (g.serve noted s) T) ψ =
      mean (unif Key) fun k => ψ ((j k, add s), upd T w (some (c k)))) ∧ ∀ s, g'.serve noted s = pure (d, add s)
theorem guess_each {n : ℕ} (f : Fin n → SCode N κ α) (i : Fin n) {g' j d} (hf : Fresh (f i) g' w j d)
    (off : ∀ i' ≠ i, Off w (f i')) (E : (Fin n → α) → Prop) (hE : ∀ v, {k | E (update v i (j k))}.Subsingleton)
    (s : Notes N κ) (T : Tab₃ N κ) (hT : T w = none) : val ((each n f).serve noted s) (fun r => ind (E r.1)) T ≤ ε := by
  induction n generalizing s T with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each_succ, serve_seq, serve_pure, val_seq]
    cases i using Fin.cases with
    | zero =>
      obtain ⟨c, add, -, h, -⟩ := hf
      rw [h _ _ _ hT]
      have o := (Off.each fun i => off i.succ (Fin.succ_ne_zero i)).serve (add s)
      have e (k : Key) : (mean (lawWith (ro Cell.law) ((each n fun i => f i.succ).serve noted (add s)) (upd T w (some (c k))))
          fun r => val (pure (Fin.cons (j k) r.1.1, r.1.2)) (fun r => ind (E r.1)) r.2) =
          val ((each n fun i => f i.succ).serve noted (add s)) (fun r => ind (E (Fin.cons (j k) r.1))) T := by
        rw [← o.same _ T (some (c k))]; exact mean_congr _ fun r _ => mean_pure ..
      refine ((mean_congr _ fun k _ => e k).trans (mean_comm ..)).trans_le ?_
      refine mean_le _ fun r _ => (mean_ind_mem_le _ (fun s => (key_apply s).le) {k | E (Fin.cons (j k) r.1.1)} 1 ?_).trans (by simp)
      have := hE (Fin.cons d r.1.1)
      simp only [Fin.update_cons_zero] at this
      exact Set.encard_le_one_iff_subsingleton.2 this
    | succ i =>
      refine mean_le _ fun r hr => ?_
      have := ih (fun i => f i.succ) i hf (fun i' h => off i'.succ (by simpa using h)) (fun v => E (Fin.cons r.1.1 v))
        (fun v => by simpa only [Fin.cons_update] using hE (Fin.cons r.1.1 v)) r.1.2 r.2
        ((((off 0 (Fin.succ_ne_zero i).symm).serve s).stays T r hr).trans hT)
      exact le_of_eq_of_le (mean_congr _ fun r _ => mean_pure ..) this
/-- The values with those of skipped reads in their places. -/
def mask {ι : Type} (pt : ι → Option (Cell N κ)) (d v : ι → α) (i : ι) : α := if (pt i).isSome then d i else v i
theorem unused_each {n : ℕ} (f f' : Fin n → SCode N κ α) (pt : Fin n → Option (Cell N κ)) (j : Fin n → Key → α) (d : Fin n → α)
    (hf : ∀ i w, pt i = some w → Fresh (f i) (f' i) w (j i) (d i)) (same : ∀ i, pt i = none → f i = f' i)
    (off : ∀ i i' w, i' ≠ i → pt i = some w → Off w (f i')) (K : (Fin n → α) × Notes N κ → Tables N κ β) (φ : β → ℝ≥0∞)
    (s : Notes N κ) (T : Tab₃ N κ) (hT : ∀ i w, pt i = some w → T w = none) :
    val ((each n f).serve noted s >>= fun r => K (mask pt d r.1, r.2)) φ T = val ((each n f').serve noted s >>= K) φ T := by
  induction n generalizing s T with
  | zero => exact congrArg (fun v => val (K (v, s)) φ T) (Subsingleton.elim _ _)
  | succ n ih =>
    have rest (a : α) (s T) (hT : ∀ i w, pt (Fin.succ i) = some w → T w = none) := ih (fun i => f i.succ) (fun i => f' i.succ)
      (fun i => pt i.succ) (fun i => j i.succ) (fun i => d i.succ) (fun i => hf i.succ) (fun i => same i.succ)
      (fun i i' w h => off i.succ i'.succ w (by simpa using h)) (fun r => K (Fin.cons a r.1, r.2)) s T hT
    have cons (a : α) (v : Fin n → α) : mask pt d (Fin.cons a v) =
        Fin.cons (if (pt 0).isSome then d 0 else a) (mask (fun i => pt i.succ) (fun i => d i.succ) v) := by
      funext i; cases i using Fin.cases <;> rfl
    simp only [each_succ, serve_seq, serve_pure, bind_assoc, pure_bind, cons]
    cases e : pt 0 with
    | none =>
      rw [← same 0 e, val_seq, val_seq]
      refine mean_congr _ fun r hr => rest _ _ _ fun i w h => ?_
      exact (((off _ 0 w (Fin.succ_ne_zero i).symm h).serve s).stays T r hr).trans (hT _ w h)
    | some w =>
      obtain ⟨c, add, law, h, h'⟩ := hf 0 w e
      rw [h', pure_bind, val_seq, h _ _ _ (hT 0 w e), ← rest _ _ _ fun i w h => hT _ w h]
      simp only [Option.isSome_some, if_true]
      rw [val, ro_early Cell.law w _ T (hT 0 w e) (φ := fun r => φ r.1) fun _ _ _ => rfl, law, mean_map]
      rfl
theorem near_eachOf {ι : Type} [Fintype ι] [DecidableEq ι] (f f' : ι → SCode N κ α) (pt : ι → Option (Cell N κ)) (j : ι → Key → α) (d : ι → α)
    (hf : ∀ i w, pt i = some w → Fresh (f i) (f' i) w (j i) (d i)) (same : ∀ i, pt i = none → f i = f' i)
    (off : ∀ i i' w, i' ≠ i → pt i = some w → Off w (f i')) {i : ι} (hi : (pt i).isSome) (E : (ι → α) → Prop)
    (hE : ∀ v, {k | E (update v i (j i k))}.Subsingleton) (K K' : (ι → α) × Notes N κ → Tables N κ β)
    (hK : ∀ v s, ¬ E v → K (v, s) = K' (mask pt d v, s)) {φ : β → ℝ≥0∞} (h1 : ∀ b, φ b ≤ 1) (s : Notes N κ) (T : Tab₃ N κ)
    (hT : ∀ i w, pt i = some w → T w = none) :
    val ((eachOf f).serve noted s >>= K) φ T ≤ val ((eachOf f').serve noted s >>= K') φ T + ε := by
  let e := Fintype.equivFin ι
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hi
  simp only [eachOf, serve_map, bind_map_left]
  rw [← unused_each _ _ (fun k => pt (e.symm k)) (fun k => j (e.symm k)) (fun k => d (e.symm k)) (fun k => hf _) (fun k => same _)
    (fun k k' w h => off _ _ w (by simpa using h)) (fun r => K' (fun i => r.1 (e i), r.2)) φ s T fun k => hT _]
  have g := guess_each (fun k => f (e.symm k)) (e i) (g' := f' i) (j := j i) (d := d i) (w := w) (by simpa using hf i w hw)
    (fun k h => off i _ w (fun c => h (by rw [← c]; simp)) hw) (fun v => E fun i => v (e i)) (fun v => by
      convert hE (fun i => v (e i)) using 4
      funext i'
      by_cases c : i' = i
      · subst c; simp
      · rw [update_of_ne c, update_of_ne (by simpa using c)]) s T (hT i w hw)
  refine le_trans ?_ (add_le_add le_rfl g)
  rw [val_seq, val_seq, val, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases c : E fun i => r.1.1 (e i)
  · rw [ind_pos c]; exact (val_le_one _ h1 _).trans le_add_self
  · rw [hK _ _ c]
    refine le_of_eq_of_le (congrArg (fun v => val (K' (v, r.1.2)) φ r.2) (funext fun i => ?_)) le_self_add
    simp [mask]
end GyreHelped.Links.Hide
