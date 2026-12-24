import Orc.Under
/-! Runs on the lazily drawn oracle: what the final table fixes, and tests that start at a point. -/
namespace MlDsa.Complete
open Skel Skel.Prog Skel.Dist Orc Classical
variable {X A α β : Type} [DecidableEq X] {uY : List A}

def Over (O : X → A) (τ : Table X A) : Prop := ∀ p y, look τ p = some y → O p = y
/-- Under O the program asks for x. -/
def Asks (O : X → A) (x : X) : Prog X A α → Prop
  | .ret _ => False
  | .ask p k => p = x ∨ Asks O x (k (O p))
  | .coin .. => False
omit [DecidableEq X] in
theorem Asks.right {O : X → A} {x : X} {T : Prog X A α} {a : α} {f : α → Prog X A β} (h : Gives O T a) (k : Asks O x (f a)) :
    Asks O x (T.bind f) := by
  induction T with
  | ret b => cases (show a = b from h); exact k
  | ask p g ih => exact .inr (ih _ h)
  | coin => cases h
/-- τ' holds all of τ. -/
def Grown (τ τ' : Table X A) : Prop := (∀ e ∈ τ, e ∈ τ') ∧ ∀ p y, look τ p = some y → look τ' p = some y
theorem Grown.refl (τ : Table X A) : Grown τ τ := ⟨fun _ h => h, fun _ _ h => h⟩
theorem Grown.trans {a b c : Table X A} (h : Grown a b) (k : Grown b c) : Grown a c :=
  ⟨fun e m => k.1 e (h.1 e m), fun p y m => k.2 p y (h.2 p y m)⟩
theorem Grown.over {τ τ' : Table X A} (h : Grown τ τ') {O : X → A} (k : Over O τ') : Over O τ := fun p y m => k p y (h.2 p y m)
theorem exists_over (a : A) (τ : Table X A) : ∃ O, Over O τ := ⟨fun p => (look τ p).getD a, fun p y h => by simp only [h]; rfl⟩
theorem lazy_supp {τ : Table X A} {x : X} {r : A × Table X A} (h : (lazy uY τ x).Supp r) :
    Grown τ r.2 ∧ look r.2 x = some r.1 ∧ r.2.length ≤ τ.length + 1 := by
  unfold lazy at h
  split at h
  · next y e => rw [supp_pure h]; exact ⟨.refl _, e, Nat.le_succ _⟩
  · next e =>
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨⟨fun _ => List.mem_cons_of_mem _, fun z w hz => ?_⟩, if_pos rfl, Nat.le_refl _⟩
    simp only [look]; split
    · next c => rw [← c, e] at hz; cases hz
    · exact hz
theorem run_supp {T : Prog X A α} {τ : Table X A} {r : α × Table X A} (h : (T.run (lazy uY) τ).Supp r) :
    Grown τ r.2 ∧ (∀ m, Budget (fun _ => 1) T m → r.2.length ≤ τ.length + m) ∧
      ∀ O, Over O r.2 → (∀ b, Gives O T b → b = r.1) ∧ ∀ x, Asks O x T → look r.2 x ≠ none := by
  induction T generalizing τ with
  | ret a => rw [supp_pure h]; exact ⟨.refl _, fun _ _ => Nat.le_add_right .., fun _ _ => ⟨fun _ g => g, nofun⟩⟩
  | ask p k ih =>
    obtain ⟨s, hs, h⟩ := supp_bind h
    obtain ⟨a, b, c⟩ := lazy_supp hs
    obtain ⟨d, e, f⟩ := ih s.1 h
    refine ⟨a.trans d, fun m hm => ?_, fun O hO => ?_⟩
    · have := e (m - 1) (hm.2 s.1); have : 1 ≤ m := hm.1; omega
    · have z : O p = s.1 := hO _ _ (d.2 _ _ b)
      refine ⟨fun v g => (f O hO).1 v (z ▸ g), fun x g => g.elim (fun c => ?_) fun g => (f O hO).2 x (z ▸ g)⟩
      rw [← c, d.2 _ _ b]; nofun
  | coin d k ih =>
    obtain ⟨s, hs, h⟩ := supp_bind h
    obtain ⟨a, b, -⟩ := ih s h
    exact ⟨a, fun m hm => b m (hm s hs), fun _ _ => ⟨nofun, nofun⟩⟩
omit [DecidableEq X] in
theorem supp_run_bind {σ : Type} {st : Step σ X A} {T : Prog X A α} {f : α → Prog X A β} {s : σ} {r : β × σ}
    (h : ((T.bind f).run st s).Supp r) : ∃ r', (T.run st s).Supp r' ∧ ((f r'.1).run st r'.2).Supp r := by
  have join : ∀ {γ δ : Type} {d : Dist γ} {k : γ → Dist δ} {x y}, d.Supp x → (k x).Supp y → (d.bind k).Supp y :=
    fun ⟨v, a, b⟩ ⟨w, c, d⟩ => ⟨v * w, List.mem_flatMap.2 ⟨_, a, List.mem_map.2 ⟨_, c, rfl⟩⟩, Rat.mul_pos b d⟩
  induction T generalizing s with
  | ret a => exact ⟨(a, s), ⟨1, List.mem_singleton.2 rfl, by decide⟩, h⟩
  | ask p k ih => obtain ⟨u, hu, h⟩ := supp_bind h; obtain ⟨r', a, b⟩ := ih _ h; exact ⟨r', join hu a, b⟩
  | coin d k ih => obtain ⟨u, hu, h⟩ := supp_bind h; obtain ⟨r', a, b⟩ := ih _ h; exact ⟨r', join hu a, b⟩
/-- An invariant of the steps of a game holds at its end. -/
theorem via_supp {C R W : Type} {st : W → C → Prog X A (R × W)} (I : W → Table X A → Prop)
    (hI : ∀ w τ c r, I w τ → ((st w c).run (lazy uY) τ).Supp r → I r.1.2 r.2) (T : Prog C R α) {w τ r} (h0 : I w τ)
    (h : ((T.via st w).run (lazy uY) τ).Supp r) : I r.1.2 r.2 := by
  induction T generalizing w τ with
  | ret a => rw [supp_pure h]; exact h0
  | ask c k ih => obtain ⟨r', a, b⟩ := supp_run_bind h; exact ih _ (hI _ _ _ _ h0 a) b
  | coin d k ih => obtain ⟨u, -, h⟩ := supp_bind h; exact ih _ h0 h

section
variable (uY) (F : X → Prog X A Bool) (rel : X → Prop)
noncomputable def yes (T : Prog X A Bool) (τ : Table X A) : Rat := (T.run (lazy uY) τ).E fun r => ind r.1
/-- The sum of the chances of the tests that start at points of the table. -/
noncomputable def load (τ : Table X A) : Rat := lsum τ fun e => if rel e.1 then yes uY (F e.1) τ else 0
variable {uY F rel}
theorem yes_nonneg (T : Prog X A Bool) (τ : Table X A) : 0 ≤ yes uY T τ := E_nonneg _ fun _ => ind_nonneg _
theorem term_nonneg (τ : Table X A) (e : X × A) : 0 ≤ if rel e.1 then yes uY (F e.1) τ else 0 := by
  split
  · exact yes_nonneg ..
  · exact Rat.le_refl
theorem load_nonneg (τ : Table X A) : 0 ≤ load uY F rel τ := lsum_nonneg fun e _ => term_nonneg τ e
theorem le_load {τ : Table X A} {x : X} (hx : rel x) (h : look τ x ≠ none) : yes uY (F x) τ ≤ load uY F rel τ := by
  obtain ⟨e, m, rfl⟩ := look_ne_none h
  have := le_lsum_of_mem (fun e _ => term_nonneg (uY := uY) (F := F) (rel := rel) τ e) m
  rwa [if_pos hx] at this
theorem load_zero {τ : Table X A} (h : ∀ e ∈ τ, ¬ rel e.1) : load uY F rel τ = 0 :=
  (lsum_congr fun e m => if_neg (h e m)).trans (lsum_zero _)
theorem yes_sure (hY : uY ≠ []) {T : Prog X A Bool} {τ : Table X A} (h : ∀ O, Over O τ → Gives O T true) : 1 ≤ yes uY T τ := by
  have := lazy_le_of_under hY (.ret true) T τ ind ind fun O hO => by rw [gives_under (h O hO), under_ret]; exact Rat.le_refl
  simpa [run, yes] using this
/-- Each query adds at most ε to the mean of the load. -/
theorem load_le (hY : uY ≠ []) {ε : Rat} {L : Nat} (h0 : 0 ≤ ε) (h : ∀ x τ, rel x → look τ x = none → τ.length ≤ L → yes uY (F x) τ ≤ ε)
    (T : Prog X A α) {m : Nat} (hm : Budget (fun _ => 1) T m) (τ : Table X A) (hL : τ.length + m ≤ L) :
    (T.run (lazy uY) τ).E (fun r => load uY F rel r.2) ≤ load uY F rel τ + m * ε := by
  have up : ∀ {a b : Nat}, a ≤ b → (a : Rat) * ε ≤ b * ε := fun h => Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) h0
  induction T generalizing τ m with
  | ret a =>
    have := up (Nat.zero_le m)
    simp only [run, E_pure]; simp at this; grind
  | coin d k ih =>
    simp only [run, E_bind]
    refine d.E_le_const (Rat.add_nonneg (load_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg h0)) fun b hb => ih b (hm b hb) τ hL
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have : 1 ≤ m := hm.1; omega⟩
    have hk : ∀ y, Budget (fun _ => 1) (k y) m := hm.2
    simp only [run, E_bind]
    cases e : look τ x with
    | some y =>
      rw [E_lazy_some e]
      exact Rat.le_trans (ih y (hk y) τ (by omega)) (Rat.add_le_add_left.2 (up (by omega)))
    | none =>
      have pre : ∀ z, (unif uY).E (fun y => yes uY (F z) ((x, y) :: τ)) = yes uY (F z) τ := fun z => by
        rw [yes, run_lazy_presample hY (F z) τ x ind, E_lazy_none e]; rfl
      have one : ∀ z : X, (unif uY).E (fun y => if rel z then yes uY (F z) ((x, y) :: τ) else 0) = if rel z then yes uY (F z) τ else 0 :=
        fun z => by
          by_cases c : rel z
          · simp only [if_pos c, pre]
          · simp only [if_neg c, E_zero]
      rw [E_lazy_none e]
      refine Rat.le_trans (E_mono _ fun y => ih y (hk y) ((x, y) :: τ) (by rw [List.length_cons]; omega)) ?_
      have a : (if rel x then yes uY (F x) τ else 0) ≤ ε := by
        split
        · next c => exact h x τ c e (by omega)
        · exact h0
      rw [E_add, E_const, mass_unif hY]
      simp only [load, lsum_cons]
      rw [E_add, E_lsum, one, lsum_congr fun z _ => one z.1, Rat.natCast_add]
      grind
end
end MlDsa.Complete
