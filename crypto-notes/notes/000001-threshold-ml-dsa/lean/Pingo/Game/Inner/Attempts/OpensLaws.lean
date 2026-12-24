import Pingo.Game.Inner.Ledger.Host
import Common.Tools.Same

/-! # Pingo: loops over the attempts of a block

General facts: code with no draw gives the same result when it runs again on the table, draws move into a loop, and a loop over a
host with a state is a loop beside a fold. -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Function
open Common
variable {α β γ σ τ Q Q' ι X : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

/-- The table `t'` holds all values of `t`. -/
def Holds (t t' : Fips) : Prop := ∀ z v, t z = some v → t' z = some v
theorem holds_call {z t r} (h : r ∈ (fipsRo z t).support) : Holds t r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro _ h
  refine ⟨fun y v hv => ?_, by simp [e]⟩
  by_cases q : y = z
  · subst q; simp [e, k v hv]
  · simp [e, q, hv]
theorem holds_run (p : P α) (t : Fips) : ∀ r ∈ (lawWith fipsRo p t).support, Holds t r.2 :=
  lawWith_inv (Inv := Holds t) (fun _ _ h _ hr z v e => (holds_call hr).1 z v (h z v e)) p fun _ _ e => e
/-- A second run gives the result of the first. -/
def Again (p : P α) : Prop := ∀ t, ∀ r ∈ (lawWith fipsRo p t).support, ∀ t', Holds r.2 t' → lawWith fipsRo p t' = .pure (r.1, t')
theorem Again.pure (a : α) : Again (pure a) := fun _ _ hr _ _ => by rw [mem_lawWith_pure.1 hr]; rfl
theorem Again.call (z : Bytes) : Again (call z) := fun t r hr t' h => by
  rw [lawWith_call] at hr ⊢; exact ro_some _ (h _ _ (holds_call hr).2)
theorem Again.bind {p : P α} {f : α → P β} (h : Again p) (h' : ∀ a, Again (f a)) : Again (p >>= f) := fun t r hr t' e => by
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_seq, h t v hv t' fun z y q => e z y (holds_run _ _ r hr z y q), PMF.pure_bind, h' _ _ r hr t' e]
theorem Again.each {f : Fin n → P α} (h : ∀ i, Again (f i)) : Again (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem again_steer (ρ k pk msg x) : Again (do steer ρ k (← digest call pk msg) x) :=
  ((Again.call _).bind fun _ => (Again.call _).bind fun _ => .pure _).bind fun _ => (Again.each fun _ => .call _).bind fun _ =>
    (Again.each fun _ => (Again.call _).bind fun _ => .pure _).bind fun _ => .pure _

theorem each_sample (q : Fin n → PMF α) : (each n fun i => sample (q i) : Common.Prog Q R _).Same (sample (each n q)) := by
  induction n with
  | zero => exact fun _ h s => by simp only [each_zero, lawWith_pure, lawWith_sample]; exact (PMF.pure_map (·, s) _).symm
  | succ n ih =>
    intro _ h s
    simp only [each_succ, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, ih _ _ h, lawWith_pure]
    simp only [Bind.bind, PMF.map_bind, PMF.bind_bind, Pure.pure, PMF.pure_map]
/-- Draws move into a loop. -/
theorem each_zip (p : Fin n → PMF α) (F : Fin n → α → Common.Prog Q R β) :
    (do let v ← each n fun i => sample (p i); let r ← each n fun i => F i (v i); pure fun i => (v i, r i) : Common.Prog Q R _).Same
      (each n fun i => do let a ← sample (p i); let b ← F i a; pure (a, b)) := by
  induction n with
  | zero => simp only [each_zero, pure_bind]; exact .of_eq (congrArg pure (Subsingleton.elim _ _))
  | succ n ih =>
    simp only [each_succ, bind_assoc, pure_bind, Fin.cons_zero, Fin.cons_succ]
    refine .right _ fun a => ?_
    have e := each_sample (Q := Q) (R := R) fun i : Fin n => p i.succ
    refine (e.left _).trans ((Prog.Same.sample_comm _ (F 0 a) fun v b => each n (fun i => F i.succ (v i)) >>= fun r =>
      pure fun i => (Fin.cons (α := fun _ => α) a v i, Fin.cons (α := fun _ => β) b r i)).trans (.right _ fun b => ?_))
    refine (e.symm.left _).trans (.trans (.of_eq ?_) ((ih (fun i => p i.succ) fun i => F i.succ).left _))
    simp only [bind_assoc, pure_bind]
    refine congrArg _ (funext fun v => congrArg _ (funext fun r => congrArg pure (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
/-- A fold of draws is a loop of draws beside a fold. -/
theorem foldlM_draws (p : Fin n → PMF α) (g : Fin n → σ → α → σ) (s : σ) :
    ((List.finRange n).foldlM (fun s i => g i s <$> sample (p i)) s : Common.Prog Q R σ) =
      (fun v => (List.finRange n).foldl (fun s i => g i s (v i)) s) <$> each n fun i => sample (p i) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.finRange_succ, List.foldlM_cons, List.foldlM_map, List.foldl_cons, List.foldl_map, each_succ, map_bind,
      bind_map_left, map_pure, Fin.cons_zero, Fin.cons_succ, ih]
    rfl
theorem foldlM_laws (p : Fin n → PMF α) (g : Fin n → σ → α → σ) (s : σ) :
    ((List.finRange n).foldlM (fun s i => sample ((p i).map (g i s))) s : Common.Prog Q R σ).Same
      ((fun v => (List.finRange n).foldl (fun s i => g i s (v i)) s) <$> each n fun i => sample (p i)) := by
  rw [← foldlM_draws]
  generalize List.finRange n = ks
  induction ks generalizing s with
  | nil => exact .refl _
  | cons i ks ih =>
    rw [List.foldlM_cons, List.foldlM_cons, bind_map_left]
    exact (Prog.Same.sample_map _ _ _).trans (.right _ fun a => ih _)
/-- A loop over a host with a state. -/
theorem each_state {H : (x : Q) → σ × τ → PMF (R x × σ × τ)} {h : (x : Q') → τ → PMF (R' x × τ)} {f : Fin n → Common.Prog Q R α}
    {g : Fin n → Common.Prog Q' R' β} {out : Fin n → β → α} {put : Fin n → σ → β → σ} {I : Fin n → σ → Prop}
    (step : ∀ i c t, I i c → lawWith H (f i) (c, t) = (lawWith h (g i) t).map fun r => (out i r.1, put i c r.1, r.2))
    (keep : ∀ i i' c b, i ≠ i' → I i' c → I i' (put i c b)) {c : σ} (hc : ∀ i, I i c) (t : τ) :
    lawWith H (each n f) (c, t) = (lawWith h (each n g) t).map fun r =>
      (fun i => out i (r.1 i), (List.finRange n).foldl (fun c i => put i c (r.1 i)) c, r.2) := by
  induction n generalizing c t with
  | zero => simp only [each_zero, lawWith_pure, PMF.pure_map]; exact congrArg (fun v => PMF.pure (v, c, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, lawWith_seq, step 0 c t (hc 0), PMF.bind_map, PMF.map_bind, comp_def, lawWith_pure, PMF.pure_map]
    refine congrArg _ (funext fun r => ?_)
    rw [ih (fun i => step i.succ) (fun i i' c b e => keep _ _ c b (mt (Fin.succ_injective _ ·) e))
      fun i => keep 0 _ c _ (Fin.succ_ne_zero i).symm (hc _), PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    simp only [comp, List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.cons_zero, Fin.cons_succ]
    refine congrArg (fun w => PMF.pure (w, _)) (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
section Fold
variable {put : σ → α → σ} {get : σ → X}
theorem fold_miss (ks : List α) (h : ∀ i ∈ ks, ∀ c, get (put c i) = get c) (c : σ) : get (ks.foldl put c) = get c := by
  induction ks generalizing c with
  | nil => rfl
  | cons i ks ih => rw [List.foldl_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj), h i List.mem_cons_self]
theorem fold_hit {i : α} {x : X} (hit : ∀ c, get (put c i) = x) (miss : ∀ j, j ≠ i → ∀ c, get (put c j) = get c) (ks : List α)
    (m : i ∈ ks) (c : σ) : get (ks.foldl put c) = x := by
  induction ks generalizing c with
  | nil => cases m
  | cons j ks ih =>
    rw [List.foldl_cons]
    by_cases q : i ∈ ks
    · exact ih q _
    · obtain rfl := (List.mem_cons.1 m).resolve_right q
      rw [fold_miss ks fun j hj => miss j fun e => q (e ▸ hj), hit]
end Fold
theorem filter_below (m : Serial) : (List.finRange _).filter (fun k : Serial => k < m) = (List.finRange m.val).map (Fin.castLE m.2.le) := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a b.asymm) ((List.pairwise_lt_finRange _).filter _)
    (List.pairwise_map.2 (List.pairwise_lt_finRange _)) ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).map (Fin.castLE_injective _))).2 fun k => ?_)
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  exact ⟨fun h => ⟨⟨k, h⟩, rfl⟩, fun ⟨i, e⟩ => e ▸ i.2⟩
end Pingo.Game.Attempts
