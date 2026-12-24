import LowerBounds.Aggregate.Proof.World
/-! # A program with few calls seldom meets two points with one answer -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

variable {X D O : Type}
/-- A point of `l` outside `S` has the answer of another point of `S` or `l`. -/
def Clash (t : X → D) (S : Finset X) (l : List X) : Prop := ∃ u ∈ l, u ∉ S ∧ ∃ y, (y ∈ S ∨ y ∈ l) ∧ y ≠ u ∧ t u = t y

variable [Fintype X] [Fintype D] [Nonempty D]
theorem Pr_apply (x : X) (E : D → (X → D) → Prop) (hE : ∀ b t, E b (update t x b) ↔ E b t) {c : ℝ} (h : ∀ b, Pr (E b) ≤ c) :
    (Pr fun t => E (t x) t) ≤ c := by
  have e : (fun t : X → D => Pr fun b => E ((Lens.at x).set t b x) ((Lens.at x).set t b)) =
      fun t => Ex fun b => if E b t then 1 else 0 := funext fun t =>
    (Pr_congr fun b => by simp only [Lens.at, update_self, hE]).trans (Pr_eq_Ex fun b => E b t)
  rw [(Lens.at x).Pr_set, e, Ex_comm]
  exact Ex_le_of_le fun b => (Pr_eq_Ex (E b)).symm.trans_le (h b)

theorem Pr_clash_from (p : Alg X D O) : ∀ (n : ℕ) (S : Finset X) (g : X → D),
    (Pr fun t : X → D => (asked (S.piecewise g t) p).length ≤ n ∧ Clash (S.piecewise g t) S (asked (S.piecewise g t) p)) ≤
      n * (S.card + n) / Fintype.card D := by
  induction p with
  | ret o =>
    exact fun n S g => (Pr_mono (F := fun _ => False) fun t ⟨_, u, hu, _⟩ => absurd hu List.not_mem_nil).trans
      (Pr_false.trans_le (by positivity))
  | ask a x k ih =>
    intro n S g
    have as : ∀ t : X → D, asked t (.ask a x k) = x :: asked t (k (t x)) := fun _ => rfl
    simp only [as, List.length_cons]
    rcases n with - | n
    · exact (Pr_mono (F := fun _ => False) fun t h => by omega).trans (Pr_false.trans_le (by positivity))
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have s0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    by_cases hx : x ∈ S
    · refine (Pr_mono fun t h => ?_).trans ((ih (g x) n S g).trans
        (div_le_div_of_nonneg_right (by push_cast; nlinarith) (by positivity)))
      rw [S.piecewise_eq_of_mem _ _ hx] at h
      obtain ⟨h1, u, hu, hS, y, hy, h2⟩ := h
      exact ⟨by omega, u, (List.mem_cons.1 hu).resolve_left fun e => hS (e ▸ hx), hS, y,
        hy.elim .inl fun c => (List.mem_cons.1 c).imp_left fun e : y = x => e ▸ hx, h2⟩
    · let E : D → (X → D) → Prop := fun b t =>
        (asked ((insert x S).piecewise (update g x b) t) (k b)).length ≤ n ∧
          Clash ((insert x S).piecewise (update g x b) t) (insert x S) (asked ((insert x S).piecewise (update g x b) t) (k b))
      have same : ∀ t : X → D, (insert x S).piecewise (update g x (t x)) t = S.piecewise g t := fun t => by
        funext u
        by_cases e : u = x
        · subst e; simp [hx]
        · by_cases c : u ∈ S <;> simp [e, c]
      have blind : ∀ (t : X → D) b, (insert x S).piecewise (update g x b) (update t x b) =
          (insert x S).piecewise (update g x b) t := fun t b => by
        funext u
        by_cases e : u = x
        · subst e; simp
        · by_cases c : u ∈ S <;> simp [e, c]
      have h1 : (Pr fun t : X → D => t x ∈ S.image g) ≤ S.card / Fintype.card D :=
        (Lens.at x).Pr_hit (fun _ => S.image g) (fun _ _ => rfl) fun _ => by exact_mod_cast card_image_le
      have h2 : (Pr fun t : X → D => E (t x) t) ≤ n * ((insert x S).card + n) / Fintype.card D :=
        Pr_apply x E (fun b t => by simp only [E, blind]) fun b => ih b n _ _
      rw [card_insert_of_notMem hx] at h2
      refine (Pr_mono fun t h => ?_).trans ((Pr_or _ _).trans ((add_le_add h1 h2).trans ?_))
      · have v : S.piecewise g t x = t x := S.piecewise_eq_of_notMem _ _ hx
        rw [v] at h
        obtain ⟨h0, u, hu, hS, y, hy, hne, he⟩ := h
        simp only [E, same]
        by_cases e : u = x
        · subst e
          by_cases c : y ∈ S
          · exact .inl (mem_image.2 ⟨y, c, by rw [← v, he, S.piecewise_eq_of_mem _ _ c]⟩)
          · exact .inr ⟨by omega, y, (List.mem_cons.1 (hy.resolve_left c)).resolve_left hne,
              fun m => (mem_insert.1 m).elim hne c, u, .inl (mem_insert_self _ _), hne.symm, he.symm⟩
        · exact .inr ⟨by omega, u, (List.mem_cons.1 hu).resolve_left e, fun m => (mem_insert.1 m).elim e hS, y,
            hy.elim (fun c => .inl (mem_insert_of_mem c)) fun c =>
              (List.mem_cons.1 c).imp_left fun e' : y = x => e' ▸ mem_insert_self _ _, hne, he⟩
      · rw [← add_div]
        exact div_le_div_of_nonneg_right (by push_cast; nlinarith) (by positivity)

/-- With at most `n` calls, two points share an answer with probability at most `n² / |D|`. -/
theorem Pr_clash (p : Alg X D O) (n : ℕ) :
    (Pr fun t : X → D => (asked t p).length ≤ n ∧ Clash t ∅ (asked t p)) ≤ n * n / Fintype.card D := by
  simpa using Pr_clash_from p n ∅ fun _ => Classical.arbitrary D
end LowerBounds.Aggregate
