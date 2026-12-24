import Twins.RunsLogs
/-! Densities, means over lazy runs, and the generic budget lemma. -/
open Classical Finset
namespace LazyTwins
variable {C V α β : Type} [Fintype V]
theorem dens_eq (E : V → Prop) : dens E = (∑ v, if E v then (1 : ℝ) else 0) / Fintype.card V := by
  unfold dens; simp
theorem dens_nonneg (E : V → Prop) : 0 ≤ dens E := by unfold dens; positivity
theorem dens_mono {E F : V → Prop} (h : ∀ v, E v → F v) : dens E ≤ dens F := by
  rw [dens_eq, dens_eq]; gcongr with v
  by_cases a : E v
  · simp [a, h v a]
  · by_cases b : F v <;> simp [a, b]
theorem dens_false {E : V → Prop} (h : ∀ v, ¬ E v) : dens E = 0 := by rw [dens_eq]; simp [h]
theorem dens_or (E F : V → Prop) : dens (fun v => E v ∨ F v) ≤ dens E + dens F := by
  rw [dens_eq, dens_eq, dens_eq, ← add_div, ← sum_add_distrib]; gcongr with v
  by_cases a : E v <;> by_cases b : F v <;> simp [a, b]
theorem dens_or_le {E F G : V → Prop} {x y : ℝ} (h : ∀ v, G v → E v ∨ F v) (a : dens E ≤ x) (b : dens F ≤ y) :
    dens G ≤ x + y := (dens_mono h).trans ((dens_or E F).trans (add_le_add a b))
theorem dens_list (l : List α) (E : α → V → Prop) (f : α → ℝ) (h : ∀ a ∈ l, dens (E a) ≤ f a) :
    dens (fun v => ∃ a ∈ l, E a v) ≤ (l.map f).sum := by
  induction l with
  | nil => rw [dens_false (by simp)]; simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact dens_or_le (fun v => by simp) (h a List.mem_cons_self) (ih fun b m => h b (List.mem_cons_of_mem _ m))

variable {P : Prog C V α} {D L : Log C V} {φ ψ : Option α → Log C V → ℝ}
omit [Fintype V] in
theorem Ends.suffix {r} (h : Ends P D r L) : D <:+ L := by
  induction h with
  | ret => exact List.suffix_rfl
  | fail => exact List.suffix_rfl
  | old _ _ ih => exact ih
  | new _ _ ih => exact (List.suffix_cons _ _).trans ih
omit [Fintype V] in
/-- logs of runs have distinct cells -/
theorem Ends.nodup {r} (h : Ends P D r L) (d : Free (fun _ _ _ => False) D) : Free (fun _ _ _ => False) L := by
  induction h with
  | ret => exact d
  | fail => exact d
  | old _ _ ih => exact ih d
  | new g _ ih => exact ih ⟨g, not_false, d⟩
theorem ex_old {c v} {k : V → Prog C V α} (h : get D c = some v) : ex φ (.call c k) D = ex φ (k v) D := by
  simp only [ex, h]
theorem ex_new {c} {k : V → Prog C V α} (h : get D c = none) :
    ex φ (.call c k) D = (∑ v, ex φ (k v) ((c, v) :: D)) / Fintype.card V := by simp only [ex, h]
theorem ex_mono (h : ∀ r L, Ends P D r L → φ r L ≤ ψ r L) : ex φ P D ≤ ex ψ P D := by
  induction P generalizing D with
  | ret a => exact h _ _ .ret
  | fail => exact h _ _ .fail
  | call c k ih =>
    cases g : get D c with
    | some v => rw [ex_old g, ex_old g]; exact ih v fun r L e => h r L (.old g e)
    | none =>
      rw [ex_new g, ex_new g]; gcongr with v
      exact ih v fun r L e => h r L (.new g e)
theorem ex_congr (h : ∀ r L, Ends P D r L → φ r L = ψ r L) : ex φ P D = ex ψ P D :=
  le_antisymm (ex_mono fun r L e => (h r L e).le) (ex_mono fun r L e => (h r L e).ge)
theorem ex_add : ex (fun r L => φ r L + ψ r L) P D = ex φ P D + ex ψ P D := by
  induction P generalizing D with
  | ret a => rfl
  | fail => rfl
  | call c k ih =>
    cases g : get D c with
    | some v => simp only [ex_old g, ih]
    | none => simp only [ex_new g, ih, sum_add_distrib, add_div]
theorem ex_mul (x : ℝ) : ex (fun r L => x * φ r L) P D = x * ex φ P D := by
  induction P generalizing D with
  | ret a => rfl
  | fail => rfl
  | call c k ih =>
    cases g : get D c with
    | some v => simp only [ex_old g, ih]
    | none => simp only [ex_new g, ih, ← mul_sum, mul_div_assoc]
theorem ex_zero : ex (fun _ _ => 0) P D = 0 := by simpa using ex_mul (P := P) (D := D) (φ := fun _ _ => 0) 0
theorem ex_nonneg (h : ∀ r L, 0 ≤ φ r L) : 0 ≤ ex φ P D := ex_zero.ge.trans (ex_mono fun r L _ => h r L)
theorem ex_const [Nonempty V] (x : ℝ) : ex (fun _ _ => x) P D = x := by
  induction P generalizing D with
  | ret a => rfl
  | fail => rfl
  | call c k ih =>
    have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    cases g : get D c with
    | some v => simp only [ex_old g, ih]
    | none => simp only [ex_new g, ih, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]
theorem ex_le [Nonempty V] {x : ℝ} (h : ∀ r L, Ends P D r L → φ r L ≤ x) : ex φ P D ≤ x :=
  (ex_mono h).trans_eq (ex_const x)
theorem ex_bind (f : α → Prog C V β) (χ : Option β → Log C V → ℝ) : ex χ (P.bind f) D =
    ex (fun r L => match r with | some a => ex χ (f a) L | none => χ none L) P D := by
  induction P generalizing D with
  | ret a => rfl
  | fail => rfl
  | call c k ih =>
    cases g : get D c with
    | some v => simp only [Prog.bind, ex_old g, ih]
    | none => simp only [Prog.bind, ex_new g, ih]
variable {E F : Log C V → Prop}
theorem pr_nonneg : 0 ≤ pr P D E := ex_nonneg fun _ _ => by split_ifs <;> norm_num
theorem pr_le_one [Nonempty V] : pr P D E ≤ 1 := ex_le fun _ _ _ => by split_ifs <;> norm_num
theorem pr_mono (h : ∀ r L, Ends P D r L → E L → F L) : pr P D E ≤ pr P D F :=
  ex_mono fun r L e => by
    by_cases a : E L
    · simp [a, h r L e a]
    · by_cases b : F L <;> simp [a, b]
theorem pr_zero (h : ∀ r L, Ends P D r L → ¬ E L) : pr P D E = 0 :=
  (ex_congr fun r L e => by simp [h r L e]).trans ex_zero
theorem pr_one [Nonempty V] (h : ∀ r L, Ends P D r L → E L) : pr P D E = 1 :=
  (ex_congr fun r L e => by simp [h r L e]).trans (ex_const 1)
theorem pr_or : pr P D (fun L => E L ∨ F L) ≤ pr P D E + pr P D F := by
  unfold pr; rw [← ex_add]
  exact ex_mono fun r L _ => by by_cases a : E L <;> by_cases b : F L <;> simp [a, b]
theorem pr_not [Nonempty V] : pr P D (fun L => ¬ E L) = 1 - pr P D E := by
  unfold pr; rw [eq_sub_iff_add_eq, ← ex_add]
  exact (ex_congr fun r L _ => by by_cases a : E L <;> simp [a]).trans (ex_const 1)

/-- **Budget.** Φ grows at each first call by the density of the event, and is at most κ on logs of
size at most Q. Then any caller meets an event within size Q with chance at most κ - Φ(start). -/
theorem budget [Nonempty V] {ev : Log C V → C → V → Prop} (s : C → Bool) (Φ : Log C V → ℝ) (Q : ℕ) (κ : ℝ)
    (up : ∀ D c v, Free ev D → get D c = none → Φ D + dens (ev D c) ≤ Φ ((c, v) :: D))
    (top : ∀ D, D.countP (fun p => s p.1) ≤ Q → Φ D ≤ κ) (f : Free ev D) (k0 : Φ D ≤ κ) :
    pr P D (fun L => ∃ D', D' <:+ L ∧ D'.countP (fun p => s p.1) ≤ Q ∧ ¬ Free ev D') ≤ κ - Φ D := by
  induction P generalizing D with
  | ret a => rw [pr_zero fun r L e ⟨_, a, _, b⟩ => by cases e; exact b (f.suffix a)]; linarith
  | fail => rw [pr_zero fun r L e ⟨_, a, _, b⟩ => by cases e; exact b (f.suffix a)]; linarith
  | call c k ih =>
    cases g : get D c with
    | some v => unfold pr; rw [ex_old g]; exact ih v f k0
    | none =>
      by_cases q : ∀ v, ((c, v) :: D).countP (fun p => s p.1) ≤ Q
      · have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
        unfold pr; rw [ex_new g, div_le_iff₀ n]
        refine (sum_le_sum (g := fun v => (if ev D c v then (1 : ℝ) else 0) + (κ - Φ D - dens (ev D c)))
          fun v _ => ?_).trans (le_of_eq ?_)
        · have a := up D c v f g
          have b := top _ (q v)
          split_ifs with e
          · exact (pr_le_one (P := k v)).trans (by linarith)
          · exact (ih v (D := (c, v) :: D) ⟨g, e, f⟩ b).trans (by linarith)
        · rw [sum_add_distrib, dens_eq, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
      · rw [pr_zero]; · linarith
        rintro r L e ⟨D', a, b, n⟩
        cases e with
        | old g' _ => rw [g] at g'; cases g'
        | new _ e =>
          rcases List.suffix_or_suffix_of_suffix a e.suffix with x | x
          · rcases List.suffix_cons_iff.1 x with rfl | x
            · exact q fun v => by simpa [List.countP_cons] using b
            · exact n (f.suffix x)
          · exact q fun v => by simpa [List.countP_cons] using x.sublist.countP_le.trans b
end LazyTwins
