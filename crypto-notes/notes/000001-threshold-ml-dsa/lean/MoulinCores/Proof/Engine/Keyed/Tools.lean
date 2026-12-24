import MoulinCores.Proof.Cells
import SeedEngine.Keyed.Proof.Eager
import Common.Tools.Same

/-! # Couplings up to an event, reads that are ignored beside a host with a state, and tables by rows -/
noncomputable section
namespace MoulinCores.Tabled
open Common Common.Prog Classical Function
open scoped ENNReal
variable {Q Z α β γ σ τ : Type} {A : Q → Type} {V : Z → Type}

/-! ## Up to an event on the left -/
theorem coupled_all {Rel : α → β → Prop} {μ : PMF α} (μ' : PMF β) (h : ∀ a ∈ μ.support, ∀ b, Rel a b) : Coupled Rel 1 0 μ μ' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean μ F = mean μ' (fun _ => mean μ F) := (mean_const _ _).symm
    _ ≤ _ := mean_mono _ fun b _ => (mean_mono μ fun a ha => hF a b (h a ha b)).trans (mean_const _ _).le
theorem _root_.Common.Coupled.of_eqs {Rel : α → β → Prop} {μ μ₁ : PMF α} {μ' μ₁' : PMF β} (c : Coupled Rel 1 0 μ μ') (e : μ = μ₁) (e' : μ' = μ₁') :
    Coupled Rel 1 0 μ₁ μ₁' := e ▸ e' ▸ c
theorem mean_coupled {μ : PMF α} {μ' : PMF β} (E : α → Prop) (E' : β → Prop) (c : Coupled (fun a b => E a → E' b) 1 0 μ μ') :
    mean μ (fun a => ind (E a)) ≤ mean μ' fun b => ind (E' b) := by
  simpa using c _ _ (fun _ => ind_le_one _) fun _ _ => ind_mono
/-- **Two hosts agree until the left one meets an event that stays.** -/
theorem run_until {Rel : σ → τ → Prop} {Bad : σ → Prop} {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)}
    (step : ∀ x s t, Rel s t → Coupled (fun a b => Bad a.2 ∨ a.1 = b.1 ∧ Rel a.2 b.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (D : Prog Q A α) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun a b => Bad a.2 ∨ a.1 = b.1 ∧ Rel a.2 b.2) 1 0 (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact coupled_binds l fun b _ => ih b hs
  | ask x k ih =>
    refine coupled_seq (step x s t hs) fun a b e => ?_
    rcases e with e | ⟨e, r⟩
    · exact coupled_all _ fun c hc _ => .inl (lawWith_inv stays _ e c hc)
    · have := ih a.1 r; rwa [e] at this ⊢

/-! ## Early draws -/
variable (ν : (z : Z) → PMF (V z))
theorem keeps_some {z : Z} {T : Tab V} {v} (h : T z = some v) : keeps (V := A) ν (.inr z) T = pure (v, T) := by simp only [keeps, h]
theorem keeps_none {z : Z} {T : Tab V} (h : T z = none) : keeps (V := A) ν (.inr z) T = (fun v => (v, update T z (some v))) <$> sample (ν z) := by
  simp only [keeps, h]
theorem ro_set {z : Z} {T : Tab V} {r : V z × Tab V} (h : r ∈ (ro ν z T).support) : r.2 z = some r.1 := by rw [(mem_ro ν h).1, update_self]
theorem ro_other {z y : Z} {T : Tab V} {r : V z × Tab V} (h : r ∈ (ro ν z T).support) (e : y ≠ z) : r.2 y = T y := by rw [(mem_ro ν h).1, update_of_ne e]
/-- The table holds `v` at `z`, and has kept all else. -/
structure Grown (T : Tab V) (z : Z) (v : V z) (T' : Tab V) : Prop where
  here : T' z = some v
  other : ∀ y, y ≠ z → T' y = T y
  old : ∀ u, T z = some u → u = v
theorem Grown.keeps {T T' : Tab V} {z y : Z} {v : V z} {u : V y} (g : Grown T z v T') (h : T y = some u) : T' y = some u := by
  by_cases e : y = z
  · subst e; rw [g.here, g.old u h]
  · rw [g.other y e, h]
theorem ro_grown {z : Z} {T : Tab V} {r : V z × Tab V} (h : r ∈ (ro ν z T).support) : Grown T z r.1 r.2 :=
  ⟨ro_set ν h, fun _ => ro_other ν h, fun u e => ((mem_ro ν h).2 u e).symm⟩
/-- Two cells that are both empty, or that hold related values. -/
theorem coupled_cell {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) {z : Z} {z' : Z'} {e : V z → V' z'} {T : Tab V} {T' : Tab V'}
    (c : Coupled (fun a b => e a = b) 1 0 (ν z) (ν' z')) (h : T' z' = (T z).map e) :
    Coupled (fun a b => e a.1 = b.1 ∧ Grown T z a.1 a.2 ∧ Grown T' z' b.1 b.2) 1 0 (ro ν z T) (ro ν' z' T') := by
  rcases g : T z with _ | v <;> rw [g] at h
  · rw [ro_none ν g, ro_none ν' h]
    refine Coupled.map (c.mono (fun a b q => ⟨q, ⟨?_, fun _ n => ?_, fun _ u => nomatch g.symm.trans u⟩, ⟨?_, fun _ n => ?_, fun _ u => nomatch h.symm.trans u⟩⟩) le_rfl le_rfl)
    all_goals simp [*]
  · rw [ro_some ν g, ro_some ν' h]
    exact .pure ⟨rfl, ⟨g, fun _ _ => rfl, fun _ u => Option.some.inj (u.symm.trans g)⟩, ⟨h, fun _ _ => rfl, fun _ u => Option.some.inj (u.symm.trans h)⟩⟩
/-- The program with the table `T`. -/
def from' (x : Prog (Q ⊕ Z) (Two A V) α) (T : Tab V) : Prog Q A α := Prod.fst <$> x.serve (keeps ν) T
theorem from_some {z : Z} {T : Tab V} {v} (h : T z = some v) (k : V z → Prog (Q ⊕ Z) (Two A V) α) : from' ν (.ask (.inr z) k) T = from' ν (k v) T := by
  rw [from', ask_eq, serve_seq, serve_call, keeps_some ν h]; rfl
theorem from_none {z : Z} {T : Tab V} (h : T z = none) (k : V z → Prog (Q ⊕ Z) (Two A V) α) :
    from' ν (.ask (.inr z) k) T = sample (ν z) >>= fun v => from' ν (k v) (update T z (some v)) := by
  rw [from', ask_eq, serve_seq, serve_call, keeps_none ν h]; rfl
/-- **A cell may be drawn ahead.** -/
theorem early (z : Z) (x : Prog (Q ⊕ Z) (Two A V) α) (T : Tab V) (h : T z = none) :
    (from' ν x T).Same (sample (ν z) >>= fun v => from' ν x (update T z (some v))) := by
  induction x generalizing T with
  | ret a => exact (Same.sample_const _ _).symm
  | draw l k ih => exact (Same.right (sample l) fun b => ih b T h).trans (Same.sample_swap l (ν z) _)
  | ask c k ih =>
    rcases c with c | y
    · exact (Same.right (call c) fun b => ih b T h).trans (Same.sample_comm (ν z) (call c) _).symm
    by_cases e : y = z
    · subst e
      rw [from_none ν h]
      exact .of_eq (congrArg _ (funext fun v => (from_some ν (update_self ..) k).symm))
    rcases g : T y with _ | u
    · rw [from_none ν g]
      refine (Same.right _ fun u => ih u _ ((update_of_ne (Ne.symm e) ..).trans h)).trans ((Same.sample_swap _ _ _).trans (.of_eq ?_))
      refine congrArg _ (funext fun v => ?_)
      rw [from_none ν ((update_of_ne e ..).trans g)]
      exact congrArg _ (funext fun u => by rw [update_comm e])
    · rw [from_some ν g]
      exact (ih u T h).trans (.of_eq (congrArg _ (funext fun v => (from_some ν ((update_of_ne e ..).trans g) k).symm)))

/-! ## Reads that are ignored -/
section Blurs
variable (H : (c : Q) → σ → PMF (A c × σ))
/-- No code that follows tells the two programs apart by its result. -/
def Blurs (x x' : Prog Q A α) : Prop := ∀ (β : Type) (k : α → Prog Q A β) (s : σ),
  (lawWith H (x >>= k) s).map Prod.fst = (lawWith H (x' >>= k) s).map Prod.fst
/-- The call changes no later result. -/
def Idle (c : Q) : Prop := ∀ (β : Type) (k : Prog Q A β) (s : σ), (lawWith H (call c >>= fun _ => k) s).map Prod.fst = (lawWith H k s).map Prod.fst
variable {H}
namespace Blurs
theorem refl (x : Prog Q A α) : Blurs H x x := fun _ _ _ => rfl
theorem of_eq {x x' : Prog Q A α} (e : x = x') : Blurs H x x' := e ▸ refl x
theorem symm {x x' : Prog Q A α} (e : Blurs H x x') : Blurs H x' x := fun β k s => (e β k s).symm
theorem trans {x x' x'' : Prog Q A α} (e : Blurs H x x') (e' : Blurs H x' x'') : Blurs H x x'' := fun β k s => (e β k s).trans (e' β k s)
theorem right (x : Prog Q A α) {f f' : α → Prog Q A β} (e : ∀ a, Blurs H (f a) (f' a)) : Blurs H (x >>= f) (x >>= f') := fun γ k s => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, lawWith_seq, lawWith_seq, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun r => e r.1 γ k r.2)
theorem left {x x' : Prog Q A α} (e : Blurs H x x') (f : α → Prog Q A β) : Blurs H (x >>= f) (x' >>= f) := fun γ k s => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact e γ _ s
theorem bind {x x' : Prog Q A α} {f f' : α → Prog Q A β} (e : Blurs H x x') (e' : ∀ a, Blurs H (f a) (f' a)) : Blurs H (x >>= f) (x' >>= f') :=
  (e.left f).trans (right x' e')
theorem serve {Q' τ : Type} {A' : Q' → Type} {k k' : (x : Q') → τ → Prog Q A (A' x × τ)} (e : ∀ x t, Blurs H (k x t) (k' x t)) (D : Prog Q' A' α) (t : τ) :
    Blurs H (D.serve k t) (D.serve k' t) := by
  induction D generalizing t with
  | ret a => exact refl _
  | draw l f ih => exact right (sample l) fun b => ih b t
  | ask x f ih => exact bind (e x t) fun r => ih r.1 r.2
theorem law {x x' : Prog Q A α} (e : Blurs H x x') (s : σ) : (lawWith H x s).map Prod.fst = (lawWith H x' s).map Prod.fst := by
  simpa only [bind_pure] using e α pure s
/-- A program that, once the call has been made, runs as a pure function of its answer. -/
theorem of_idle {c : Q} (i : Idle H c) {x : Prog Q A α} {f : A c → α}
    (e : ∀ s, ∀ r ∈ (H c s).support, lawWith H x r.2 = .pure (f r.1, r.2)) : Blurs H x (f <$> call c) := fun β k s => by
  rw [← i β (x >>= k) s, bind_map_left, lawWith_call_seq, lawWith_call_seq]
  refine congrArg _ (bind_congr_support _ fun r hr => ?_)
  rw [lawWith_seq, e s r hr, PMF.pure_bind]
end Blurs
theorem law_under (h : (c : Q) → σ → PMF (A c × σ)) (x : Prog (Q ⊕ Z) (Two A V) α) (T : Tab V) (s : σ) :
    (lawWith (under h (keeps ν)) x (T, s)).map Prod.fst = (lawWith h (from' ν x T) s).map Prod.fst :=
  ext_mean fun φ => by simp only [from', mean_map, mean_lawWith_map, mean_lawWith_serve]
/-- A read of a cell is idle. -/
theorem idle_cell (h : (c : Q) → σ → PMF (A c × σ)) (z : Z) : Idle (under h (keeps ν)) (.inr z) := fun β k u => by
  obtain ⟨T, s⟩ := u
  rw [law_under, law_under]
  rcases e : T z with _ | v
  · rw [early ν z k T e]; exact congrArg (fun x => (lawWith h x s).map Prod.fst) (from_none ν e _)
  · exact congrArg (fun x => (lawWith h x s).map Prod.fst) (from_some ν e _)
/-- An idle call stays idle below a further table. -/
theorem Idle.below {h : (c : Q) → σ → PMF (A c × σ)} {c : Q} (i : Idle h c) : Idle (under h (keeps ν)) (.inl c) := fun β k u => by
  obtain ⟨T, s⟩ := u
  rw [law_under, law_under]
  exact i β (from' ν k T) s
theorem under_inl (h : (c : Q) → σ → PMF (A c × σ)) (c : Q) (T : Tab V) (s : σ) :
    under h (keeps ν) (.inl c) (T, s) = (h c s).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_inr (h : (c : Q) → σ → PMF (A c × σ)) (z : Z) (T : Tab V) (s : σ) :
    under h (keeps ν) (.inr z) (T, s) = (ro ν z T).map fun r => (r.1, r.2, s) := by
  rcases e : T z with _ | v
  · rw [under, keeps_none ν e, ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [under, keeps_some ν e, ro_some ν e, lawWith_pure, PMF.pure_map, PMF.pure_map]
/-- A way to answer calls, beside a further family. -/
def raise {Q' : Type} {A' : Q' → Type} (g : (c : Q) → Prog Q' A' (A c)) : (c : Q ⊕ Z) → Prog (Q' ⊕ Z) (Two A' V) (Two A V c)
  | .inl c => (g c).via fun q => call (R := Two A' V) (.inl q)
  | .inr z => call (R := Two A' V) (.inr z)
theorem law_inl (h : (c : Q) → σ → PMF (A c × σ)) (x : Prog Q A α) (T : Tab V) (s : σ) :
    lawWith (under h (keeps ν)) (x.via fun q => call (R := Two A V) (.inl q)) (T, s) = (lawWith h x s).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (T, ·) (fun c s => by rw [lawWith_call, under_inl]) x s).symm
theorem under_raise {Q' : Type} {A' : Q' → Type} (h : (c : Q') → σ → PMF (A' c × σ)) (g : (c : Q) → Prog Q' A' (A c)) :
    under (fun c s => lawWith h (g c) s) (keeps ν) = fun c u => lawWith (under h (keeps ν)) (raise g c) u := by
  funext c ⟨T, s⟩
  rcases c with c | z
  · rw [under_inl, raise, law_inl]
  · rw [under_inr, raise, lawWith_call, under_inr]
theorem law_map (h : (c : Q) → σ → PMF (A c × σ)) (f : α → β) (x : Prog Q A α) (s : σ) :
    (lawWith h (f <$> x) s).map Prod.fst = ((lawWith h x s).map Prod.fst).map f := by rw [lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem law_aside (h : (c : Q) → σ → PMF (A c × σ)) (x : Prog (Q ⊕ Z) (Two A V) α) (s : σ) :
    (lawWith h (aside ν x) s).map Prod.fst = (lawWith (under h (keeps ν)) x (fun _ => none, s)).map Prod.fst := (law_under ν h x _ s).symm
end Blurs

/-- Code whose parts are fixed at a state. -/
theorem each_fixed {H : (c : Q) → σ → PMF (A c × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q A α} {v : Fin n → α}
    (h : ∀ i, lawWith H (f i) s = .pure (v i, s)) : lawWith H (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)

/-! ## Tables by rows -/
section Rows
variable {I Rw : Type} [Fintype I] {Y : I × Rw → Type} [∀ z, Fintype (Y z)] [∀ z, Nonempty (Y z)]
/-- A row: one value for each index. -/
abbrev Row (Y : I × Rw → Type) (r : Rw) := (i : I) → Y (i, r)
variable (Y) in
/-- A uniform row. -/
def rowLaw (r : Rw) : PMF (Row Y r) := unif _
theorem coupled_row [Fintype β] [Nonempty β] {r : Rw} (e : Row Y r ≃ β) : Coupled (fun a b => e a = b) 1 0 (rowLaw Y r) (unif β) := coupled_unif e
/-- A cell is read from its row. -/
def byRow : (c : Q ⊕ I × Rw) → Prog (Q ⊕ Rw) (Two A (Row Y)) (Two A Y c)
  | .inl c => call (R := Two A (Row Y)) (.inl c)
  | .inr z => (fun ρ : Row Y z.2 => ρ z.1) <$> call (R := Two A (Row Y)) (.inr z.2)
/-- The table with some cells of a row set. -/
def fill (r : Rw) (ρ : Row Y r) (T : Tab Y) : List I → Tab Y | [] => T | i :: l => update (fill r ρ T l) (i, r) (some (ρ i))
omit [Fintype I] [∀ z, Fintype (Y z)] [∀ z, Nonempty (Y z)] in
theorem fill_other {r : Rw} (ρ : Row Y r) (T : Tab Y) (l : List I) {z : I × Rw} (h : z.2 = r → z.1 ∉ l) : fill r ρ T l z = T z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [fill, update_of_ne, ih fun e m => h e (List.mem_cons_of_mem _ m)]
    rintro rfl; exact h rfl List.mem_cons_self
omit [Fintype I] [∀ z, Fintype (Y z)] [∀ z, Nonempty (Y z)] in
theorem fill_mem {r : Rw} (ρ : Row Y r) (T : Tab Y) (l : List I) {i : I} (h : i ∈ l) : fill r ρ T l (i, r) = some (ρ i) := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases e : i = j
    · subst e; exact update_self ..
    · rw [fill, update_of_ne (by simpa using e), ih ((List.mem_cons.1 h).resolve_left e)]
omit [Fintype I] [∀ z, Fintype (Y z)] [∀ z, Nonempty (Y z)] in
theorem fill_update {r : Rw} (ρ : Row Y r) (T : Tab Y) (l : List I) {i : I} (h : i ∉ l) (v) : fill r (update ρ i v) T l = fill r ρ T l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [fill, fill, ih fun m => h (List.mem_cons_of_mem _ m), update_of_ne (by rintro rfl; exact h List.mem_cons_self)]
theorem early_row (r : Rw) (x : Prog (Q ⊕ I × Rw) (Two A Y) α) (T : Tab Y) (h : ∀ i, T (i, r) = none) (l : List I) (n : l.Nodup) :
    (from' (fun z => unif (Y z)) x T).Same (sample (unif (Row Y r)) >>= fun ρ => from' (fun z => unif (Y z)) x (fill r ρ T l)) := by
  induction l with
  | nil => exact (Same.sample_const _ _).symm
  | cons i l ih =>
    have m := (List.nodup_cons.1 n).1
    refine (ih (List.nodup_cons.1 n).2).trans ((Same.right _ fun ρ => early _ (i, r) x _ ((fill_other ρ T l fun _ => m).trans (h i))).trans fun σ g s => ?_)
    refine ext_mean fun φ => ?_
    simp only [mean_lawWith_sample_seq]
    rw [mean_comm, SeedEngine.Keyed.Proof.mean_unif_update (Y := fun i => Y (i, r)) i]
    simp only [fill, fill_update _ T l m, update_self]
    congr!
/-- **A table of cells is a table of rows.** -/
theorem by_rows (x : Prog (Q ⊕ I × Rw) (Two A Y) α) :
    (aside (fun z => unif (Y z)) x).Same (aside (rowLaw Y) (x.via byRow)) := by
  have main (T' : Tab Y) (T : Tab (Row Y)) (h : ∀ i r, T' (i, r) = (T r).map (· i)) :
      (from' (fun z => unif (Y z)) x T').Same (from' (rowLaw Y) (x.via byRow) T) := by
    induction x generalizing T' T with
    | ret a => exact .refl _
    | draw l k ih => exact Same.right (sample l) fun b => ih b T' T h
    | ask c k ih =>
      rcases c with c | ⟨i, r⟩
      · exact Same.right (call c) fun b => ih b T' T h
      have e : (Prog.ask (.inr (i, r)) k).via byRow = .ask (.inr r) fun ρ : Row Y r => (k (ρ i)).via byRow := rfl
      rw [e]
      rcases g : T r with _ | ρ
      · rw [from_none _ g]
        refine (early_row r _ T' (fun i => by rw [h, g]; rfl) _ (Finset.nodup_toList Finset.univ)).trans (Same.right _ fun ρ => ?_)
        rw [from_some _ (fill_mem ρ T' _ (by simp))]
        refine ih _ _ _ fun j r' => ?_
        by_cases q : r' = r
        · subst q; rw [fill_mem ρ T' _ (by simp), update_self]; rfl
        · rw [fill_other ρ T' _ (z := (j, r')) fun e => absurd e q, update_of_ne q, h]
      · rw [from_some _ g, from_some _ (v := ρ i) (by rw [h, g]; rfl)]
        exact ih _ T' T h
  exact main _ _ fun _ _ => rfl
end Rows

end MoulinCores.Tabled
