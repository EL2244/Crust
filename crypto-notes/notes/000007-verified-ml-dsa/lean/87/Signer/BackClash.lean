import Orc.GenBase
/-! Two points of a lazily drawn table rarely have the same value. -/
namespace MlDsa.Clash
open Skel Skel.Prog Skel.Dist Classical MlDsa.Cover
variable {Z Y α I : Type} {uY : List Y} {p : Rat}

/-- Two points of the table have the same value. -/
def Coll (τ : Table Z Y) : Prop := ∃ x x' y, x ≠ x' ∧ look τ x = some y ∧ look τ x' = some y
theorem look_cons (z z' : Z) (y : Y) (τ : Table Z Y) : look ((z, y) :: τ) z' = if z = z' then some y else look τ z' := rfl
theorem look_mem {τ : Table Z Y} {x : Z} {y : Y} (h : look τ x = some y) : y ∈ τ.map (·.2) := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    rw [look_cons] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)
theorem coll_cons {τ : Table Z Y} {x : Z} {y : Y} (h : Coll ((x, y) :: τ)) : Coll τ ∨ y ∈ τ.map (·.2) := by
  obtain ⟨a, b, v, ne, ha, hb⟩ := h
  rw [look_cons] at ha hb
  by_cases c : x = a
  · rw [if_pos c] at ha; cases ha
    rw [if_neg fun e => ne (c.symm.trans e)] at hb
    exact .inr (look_mem hb)
  · rw [if_neg c] at ha
    by_cases d : x = b
    · rw [if_pos d] at hb; cases hb; exact .inr (look_mem ha)
    · rw [if_neg d] at hb; exact .inl ⟨a, b, v, ne, ha, hb⟩
theorem ind_or {a b c : Prop} (h : a → b ∨ c) : ind (decide a) ≤ ind (decide b) + ind (decide c) := by
  have x := ind_nonneg (decide b)
  have y := ind_nonneg (decide c)
  by_cases e : a
  · rcases h e with f | f
    · rw [decide_eq_true e, decide_eq_true f]; grind
    · rw [decide_eq_true e, decide_eq_true f]; grind
  · rw [decide_eq_false e, show ind false = 0 from rfl]; grind
theorem pr_mem (hp : ∀ y, (unif uY).Pr (fun y' => decide (y' = y)) ≤ p) (l : List Y) :
    (unif uY).E (fun y => ind (@decide (y ∈ l) (propDecidable _))) ≤ (l.length : Nat) * p := by
  induction l with
  | nil =>
    refine (unif uY).E_le_const (by simp) fun y _ => ?_
    rw [@decide_eq_false _ (propDecidable _) List.not_mem_nil]; simp [ind]
  | cons a l ih =>
    have e := E_mono (unif uY) fun y => ind_or (a := y ∈ a :: l) (b := y = a) (c := y ∈ l) List.mem_cons.1
    rw [E_add] at e
    have := hp a
    unfold Dist.Pr at this
    rw [List.length_cons, Rat.natCast_add, Rat.add_mul]
    have o : ((1 : Nat) : Rat) * p = p := by simp
    grind
theorem cast_le {a b : Nat} (hp : 0 ≤ p) (h : a ≤ b) : (a : Rat) * p ≤ (b : Rat) * p :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hp

theorem sum3 {a b d a' b' d' e : Rat} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : d ≤ d') (h : b' + d' ≤ e) : a + b + d ≤ a' + e := by grind
theorem coll_le (hp : ∀ y, (unif uY).Pr (fun y' => decide (y' = y)) ≤ p) (p0 : 0 ≤ p) (T : Prog Z Y α) {m : Nat}
    (h : Budget (fun _ => 1) T m) (τ : Table Z Y) :
    (T.run (lazy uY) τ).E (fun r => ind (decide (Coll r.2))) ≤ ind (decide (Coll τ)) + ((m * (τ.length + m) : Nat) : Rat) * p := by
  have nn : ∀ k : Nat, (0 : Rat) ≤ (k : Rat) * p := fun k => Rat.mul_nonneg Rat.natCast_nonneg p0
  induction T generalizing m τ with
  | ret a =>
    simp only [run, E_pure]
    have := nn (m * (τ.length + m))
    grind
  | coin d k ih =>
    simp only [run, E_bind]
    exact d.E_le_const (Rat.add_nonneg (ind_nonneg _) (nn _)) fun b hb => ih b (h b hb) τ
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have := h.1; dsimp only at this; omega⟩
    have hk : ∀ y, Budget (fun _ => 1) (k y) m := h.2
    simp only [run, E_bind]
    cases e : look τ x with
    | some y =>
      rw [E_lazy_some e]
      exact Rat.le_trans (ih y (hk y) τ) (Rat.add_le_add_left.2 (cast_le p0 (Nat.mul_le_mul (by omega) (by omega))))
    | none =>
      rw [E_lazy_none e]
      have a := E_mono (unif uY) fun y => Rat.le_trans (ih y (hk y) ((x, y) :: τ))
        (Rat.add_le_add_right.2 (ind_or (coll_cons (τ := τ) (x := x) (y := y))))
      refine Rat.le_trans a ?_
      rw [E_add, E_add]
      have b := pr_mem hp (τ.map (·.2))
      have c := (unif uY).E_le_const (f := fun _ => ind (decide (Coll τ))) (ind_nonneg _) fun _ _ => Rat.le_refl
      have d := (unif uY).E_le_const (f := fun _ => ((m * (τ.length + 1 + m) : Nat) : Rat) * p) (nn _) fun _ _ => Rat.le_refl
      have f := cast_le p0 (a := τ.length + m * (τ.length + 1 + m)) (b := (m + 1) * (τ.length + (m + 1))) (by
        rw [Nat.add_mul, Nat.one_mul, show τ.length + (m + 1) = τ.length + 1 + m by omega]; omega)
      rw [Rat.natCast_add, Rat.add_mul] at f
      rw [List.length_map] at b
      exact sum3 c b d f
end MlDsa.Clash
