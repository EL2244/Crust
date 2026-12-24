import Common.OracleGames.Statement.SmallRange
import Common.OracleGames.Proof.SearchBase
import Common.Prog
import Common.Oracle
/-! # The bound on SmallRange for programs with n calls -/
noncomputable section
namespace Common.SmallRange
open Classical Function Finset
open scoped ENNReal
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (p : X → P)

/-- Each of a and b is at most the other plus c. -/
def Close (a b c : ℝ≥0∞) : Prop := a ≤ b + c ∧ b ≤ a + c
theorem Close.mono {a b c c' : ℝ≥0∞} (h : Close a b c) (hc : c ≤ c') : Close a b c' :=
  ⟨h.1.trans (add_le_add_right hc _), h.2.trans (add_le_add_right hc _)⟩
theorem close_mean {β : Type} (q : PMF β) (F G A : β → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ b ∈ q.support, Close (F b) (G b) (A b + c)) :
    Close (∑' b, q b * F b) (∑' b, q b * G b) (∑' b, q b * A b + c) := by
  have one (F G : β → ℝ≥0∞) (h : ∀ b ∈ q.support, F b ≤ G b + (A b + c)) :
      ∑' b, q b * F b ≤ ∑' b, q b * G b + (∑' b, q b * A b + c) := by
    refine (mean_le_add q F (fun b => G b + A b) c fun b hb => by rw [add_assoc]; exact h b hb).trans_eq ?_
    simp only [mul_add, ENNReal.tsum_add, add_assoc]
  exact ⟨one F G fun b hb => (h b hb).1, one G F fun b hb => (h b hb).2⟩
theorem close_mean' {β : Type} (q : PMF β) (F G : β → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ b ∈ q.support, Close (F b) (G b) c) :
    Close (∑' b, q b * F b) (∑' b, q b * G b) c := by
  simpa using close_mean q F G (fun _ => 0) c (by simpa using h)
theorem mean_pair {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    ∑' c, unif (A × B) c * F c = ∑' a, unif A a * ∑' b, unif B b * F (a, b) := by
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]

/-- The chance of true from the table U in world false. -/
def left (D : Player p Y Z) (U : (x : X) → Option (Y × Z (p x))) : ℝ≥0∞ :=
  lazy (V := fun x => Y × Z (p x)) (fun _ => unif _) (Prod.fst <$> D.serve (fun c _ => (·, ()) <$> call c.point) ()) U true
/-- The chance of true from the table U in world true. -/
def right (D : Player p Y Z) (U : (c : X ⊕ P × Y) → Option (Cell X Y Z c)) : ℝ≥0∞ :=
  lazy (V := Cell X Y Z) (fun | .inl _ => unif Y | .inr c => unif (Z c.1))
    (Prod.fst <$> D.serve (fun c _ => (·, ()) <$> factored p c.point) ()) U true
/-- The tables give the same answers, and each drawn value of G stands at the first part of a point of s. -/
structure Match (s : Finset X) (U : (x : X) → Option (Y × Z (p x))) (U' : (c : X ⊕ P × Y) → Option (Cell X Y Z c)) :
    Prop where
  free : ∀ x, U x = none → U' (.inl x) = none
  same : ∀ x y z, U x = some (y, z) → U' (.inl x) = some y ∧ U' (.inr (p x, y)) = some z
  used : ∀ c, U' (.inr c) ≠ none → ∃ x ∈ s, U' (.inl x) = some c.2
omit [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] in
variable {p} in
theorem Match.step {s : Finset X} {U U'} (h : Match (Y := Y) (Z := Z) p s U U') {x : X} (hx : U x = none) {y : Y}
    (hy : U' (.inr (p x, y)) = none) (z : Z (p x)) : Match p (insert x s) (put U x (y, z))
      (put (put U' (.inl x) y) (.inr (p x, y)) z) := by
  refine ⟨fun a ha => ?_, fun a b c ha => ?_, fun c hc => ?_⟩
  · have : a ≠ x := fun e => by subst e; simp at ha
    rw [put_ne this] at ha
    rw [put_ne (by simp), put_ne (by simpa using this)]; exact h.free a ha
  · by_cases e : a = x
    · subst e
      rw [put_self] at ha; cases ha
      exact ⟨by rw [put_ne (by simp), put_self], by rw [put_self]⟩
    · rw [put_ne e] at ha
      obtain ⟨h1, h2⟩ := h.same a b c ha
      have ne : (Sum.inr (p a, b) : X ⊕ P × Y) ≠ .inr (p x, y) := fun e' => by
        have : U' (.inr (p a, b)) = none := e'.symm ▸ hy
        rw [this] at h2; cases h2
      exact ⟨by rw [put_ne (by simp), put_ne (by simpa using e)]; exact h1,
        by rw [put_ne ne, put_ne (by simp)]; exact h2⟩
  · by_cases e : c = (p x, y)
    · subst e; exact ⟨x, mem_insert_self .., by rw [put_ne (by simp), put_self]⟩
    · rw [put_ne (by simpa using e), put_ne (by simp)] at hc
      obtain ⟨a, ha, h1⟩ := h.used c hc
      have : a ≠ x := fun e => by subst e; rw [h.free a hx] at h1; cases h1
      exact ⟨a, mem_insert_of_mem ha, by rw [put_ne (by simp), put_ne (by simpa using this)]; exact h1⟩
theorem core (D : Player p Y Z) : ∀ m, Law.Calls (fun _ => true) D m → ∀ (s : Finset X) (t : ℕ) U U', s.card ≤ t →
    Match p s U U' → Close (left p D U) (right p D U')
      (∑ i ∈ range m, ((t + i : ℕ) : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹) := by
  induction D with
  | ret a => intro m _ s t U U' _ _; exact ⟨le_self_add, le_self_add⟩
  | draw q k ih =>
    intro m hm s t U U' ht h
    change Close ((q.bind _) true) ((q.bind _) true) _
    rw [PMF.bind_apply, PMF.bind_apply]
    exact close_mean' q _ _ _ fun b hb => ih b m (hm b hb) s t U U' ht h
  | ask c k ih =>
    intro m hm s t U U' ht h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
    have hk : ∀ y, Law.Calls (fun _ => true) (k y) m := hm.2
    change Close (lazy (V := fun x => Y × Z (p x)) _ (.ask c.point _) U true) (lazy (V := Cell X Y Z) _
      (.ask (.inl c.point) fun y => .ask (.inr (p c.point, y)) _) U' true) _
    cases hx : U c.point with
    | some v =>
      obtain ⟨y, z⟩ := v
      rw [lazy_some _ hx, lazy_some _ (h.same _ y z hx).1, lazy_some _ (h.same _ y z hx).2]
      exact (ih (y, z) m (hk _) s t U U' ht h).mono (steps_le ..)
    | none =>
      rw [lazy_none _ hx, lazy_none _ (h.free _ hx), PMF.bind_apply, PMF.bind_apply, mean_pair, steps_succ]
      refine (close_mean (unif Y) _ _ (fun y => if ∃ a ∈ s, U' (.inl a) = some y then 1 else 0) _ fun y _ => ?_).mono
        (add_le_add_left ((mean_union (unif Y) s (fun a y => U' (.inl a) = some y) (Fintype.card Y : ℝ≥0∞)⁻¹
          fun a _ => ?_).trans (mul_le_mul_left (Nat.cast_le.2 ht) _)) _)
      · split_ifs with hb
        · refine ⟨le_add_left (le_add_right (mean_le_of_support _ _ _ fun _ _ => PMF.coe_le_one ..)),
            le_add_left (le_add_right (PMF.coe_le_one ..))⟩
        · have hy : U' (.inr (p c.point, y)) = none := by_contra fun e => hb (h.used _ e)
          have hy' : put U' (.inl c.point) y (.inr (p c.point, y)) = none := by
            rw [put_ne (by simp)]; exact hy
          rw [lazy_none _ hy', PMF.bind_apply, zero_add]
          exact close_mean' (unif (Z (p c.point))) _ _ _ fun z _ =>
            ih (y, z) m (hk _) _ (t + 1) _ _ ((card_insert_le ..).trans (by omega)) (h.step hx hy z)
      · cases e : U' (.inl a) with
        | none => simp
        | some y =>
          have : {b : Y | (some y : Option (Cell X Y Z (.inl a))) = some b} = {y} := by ext b; simp [eq_comm]
          rw [this, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
theorem counted : Counted := by
  intro X P Y Z _ _ _ _ p D n hD
  have h := core p D n hD ∅ 0 (fun _ => none) (fun _ => none) (by simp) ⟨by simp, by simp, by simp⟩
  have hc := steps_ne_top n (c := (Fintype.card Y : ℝ≥0∞)⁻¹) (by simp)
  have e := steps_toReal n (Fintype.card Y : ℝ≥0∞)⁻¹
  have l1 : left p D (fun _ => none) ≠ ⊤ := PMF.apply_ne_top _ _
  have l2 : right p D (fun _ => none) ≠ ⊤ := PMF.apply_ne_top _ _
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨l2, hc⟩) h.1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨l1, hc⟩) h.2
  rw [ENNReal.toReal_add l2 hc, e, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv] at h1
  rw [ENNReal.toReal_add l1 hc, e, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← div_eq_mul_inv] at h2
  change |(right p D fun _ => none).toReal - (left p D fun _ => none).toReal| ≤ _
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Common.SmallRange
