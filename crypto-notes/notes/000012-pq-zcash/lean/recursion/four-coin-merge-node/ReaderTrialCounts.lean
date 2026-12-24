import Mathlib
open Classical Finset
namespace ReaderTrials
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {Ω : Type*} [Fintype Ω]

/-- expectation of f over n iid draws with weights w -/
noncomputable def Ex (w : Ω → ℝ) : ℕ → (List Ω → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ ω, w ω * Ex w n (fun l => f (ω :: l))

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
/-- mass of an event -/
noncomputable def mass (w : Ω → ℝ) (S : Ω → Prop) : ℝ := ∑ ω, if S ω then w ω else 0

lemma Ex_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (n : ℕ) : ∀ (f g : List Ω → ℝ),
    (∀ l, l.length = n → f l ≤ g l) → Ex w n f ≤ Ex w n g := by
  induction n with
  | zero => intro f g h; exact h [] rfl
  | succ n ih =>
    intro f g h
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (ih _ _ fun l hl => h _ (by simp [hl])) (hw ω)

lemma Ex_affine {w : Ω → ℝ} (h1 : ∑ ω, w ω = 1) (a b : ℝ) (n : ℕ) : ∀ (f : List Ω → ℝ),
    Ex w n (fun l => a + b * f l) = a + b * Ex w n f := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    simp only [Ex, ih, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul, mul_sum]
    congr 1; exact sum_congr rfl fun _ _ => by ring

lemma Ex_const {w : Ω → ℝ} (h1 : ∑ ω, w ω = 1) (a : ℝ) (n : ℕ) : Ex w n (fun _ => a) = a := by
  simpa using Ex_affine h1 a 0 n (fun _ => 0)

lemma split {w : Ω → ℝ} (h1 : ∑ ω, w ω = 1) (S : Ω → Prop) (a b : ℝ) :
    ∑ ω, w ω * (if S ω then a else b) = mass w S * a + (1 - mass w S) * b := by
  have : ∀ ω, w ω * (if S ω then a else b) = (if S ω then w ω else 0) * (a - b) + w ω * b := by
    intro ω; split_ifs <;> ring
  simp only [this, sum_add_distrib, ← sum_mul, h1, mass]; ring

lemma mass_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (S : Ω → Prop) : 0 ≤ mass w S :=
  sum_nonneg fun ω _ => by split_ifs; exacts [hw ω, le_rfl]

lemma mass_le_one {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (S : Ω → Prop) :
    mass w S ≤ 1 := h1 ▸ sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, hw ω]

/-- number of draws read from the stream until m of them satisfy U -/
noncomputable def draws (U : Ω → Prop) : ℕ → List Ω → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | m+1, ω :: l => 1 + if U ω then draws U m l else draws U (m+1) l

/-- Wald: P * E[draws until m useful, capped at n] ≤ m, for every cap n. -/
theorem wald {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (U : Ω → Prop) (n : ℕ) :
    ∀ m, mass w U * Ex w n (fun l => (draws U m l : ℝ)) ≤ m := by
  induction n with
  | zero => intro m; cases m <;> simp [Ex, draws]; positivity
  | succ n ih =>
    intro m
    cases m with
    | zero => simp [draws, Ex_const h1]
    | succ m =>
      have : ∀ ω, Ex w n (fun l => (draws U (m+1) (ω :: l) : ℝ)) =
          if U ω then 1 + 1 * Ex w n (fun l => (draws U m l : ℝ))
          else 1 + 1 * Ex w n (fun l => (draws U (m+1) l : ℝ)) := by
        intro ω; rw [← Ex_affine h1, ← Ex_affine h1]; split_ifs with h <;> simp [draws, h]
      simp only [Ex, this, split h1]
      have a := ih m; have b := ih (m+1)
      have c := mass_nonneg hw U; have d := mass_le_one hw h1 U
      push_cast at *
      nlinarith [mul_le_mul_of_nonneg_left a c, mul_le_mul_of_nonneg_left b (sub_nonneg.2 d)]

/-! ### the first m useful draws are iid from the conditional law -/
noncomputable def kept (U : Ω → Prop) (m : ℕ) (f : List Ω → ℝ) (l : List Ω) : ℝ :=
  if m ≤ (l.filter (fun ω => U ω)).length then f ((l.filter (fun ω => U ω)).take m) else 0
noncomputable def condOn (w : Ω → ℝ) (U : Ω → Prop) (ω : Ω) : ℝ :=
  if U ω then w ω / mass w U else 0

theorem useful_iid {w : Ω → ℝ} (h1 : ∑ ω, w ω = 1) (U : Ω → Prop) (hP : mass w U ≠ 0) (n : ℕ) :
    ∀ m f, Ex w n (kept U m f) = Ex w n (kept U m fun _ => 1) * Ex (condOn w U) m f := by
  induction n with
  | zero => intro m f; cases m <;> simp [Ex, kept]
  | succ n ih =>
    intro m f
    cases m with
    | zero =>
      have : ∀ f : List Ω → ℝ, kept U 0 f = fun _ => f [] := by intro f; funext l; simp [kept]
      rw [this, this, Ex_const h1, Ex_const h1]; simp [Ex]
    | succ m =>
      have k : ∀ (f : List Ω → ℝ) ω, (fun l => kept U (m+1) f (ω :: l)) =
          if U ω then kept U m (fun l => f (ω :: l)) else kept U (m+1) f := by
        intro f ω; funext l; split_ifs with h <;> simp [kept, h]
      have e : ∀ (f : List Ω → ℝ), Ex w (n+1) (kept U (m+1) f) =
          (mass w U * Ex w n (kept U m fun _ => 1) +
            (1 - mass w U) * Ex w n (kept U (m+1) fun _ => 1)) * Ex (condOn w U) (m+1) f := by
        intro f
        have : ∀ ω, w ω * Ex w n (fun l => kept U (m+1) f (ω :: l)) =
            mass w U * Ex w n (kept U m fun _ => 1) *
              (condOn w U ω * Ex (condOn w U) m (fun l => f (ω :: l))) +
            w ω * (if U ω then 0 else
              Ex w n (kept U (m+1) fun _ => 1) * Ex (condOn w U) (m+1) f) := by
          intro ω; rw [k]; split_ifs with h
          · rw [ih]; simp only [condOn, h, ite_true]; field_simp; ring
          · rw [ih]; simp [condOn, h]
        rw [Ex]; simp only [this, sum_add_distrib, ← mul_sum, split h1]
        rw [show ∑ ω, condOn w U ω * Ex (condOn w U) m (fun l => f (ω :: l)) =
          Ex (condOn w U) (m+1) f from rfl]; ring
      have hq : ∑ ω, condOn w U ω = 1 := by
        have : ∀ ω, condOn w U ω = (if U ω then w ω else 0) / mass w U := by
          intro ω; simp only [condOn]; split_ifs <;> simp
        simp only [this, ← sum_div]; exact div_self hP
      rw [e f, e (fun _ => 1), Ex_const hq, mul_one]

lemma draws_full (U : Ω → Prop) : ∀ (l : List Ω) m, (l.filter (fun ω => U ω)).length < m →
    draws U m l = l.length := by
  intro l; induction l with
  | nil => intro m _; cases m <;> simp [draws]
  | cons ω l ih =>
    intro m h
    cases m with
    | zero => omega
    | succ m =>
      by_cases hU : U ω
      · simp [hU] at h; simp [draws, hU, ih m (by simpa using h)]; omega
      · simp [hU] at h; simp [draws, hU, ih (m+1) (by simpa using h)]; omega

/-- the cap n is hit before m useful draws with probability ≤ m/(P n) -/
theorem cap_small {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (U : Ω → Prop) (n m : ℕ) :
    mass w U * (n * (1 - Ex w n (kept U m fun _ => 1))) ≤ m := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw U)) (wald hw h1 U n m)
  have := Ex_affine h1 n (-n) n (kept U m fun _ => 1)
  rw [show (n:ℝ) * (1 - Ex w n (kept U m fun _ => 1)) = n + -n * Ex w n (kept U m fun _ => 1) by ring,
    ← this]
  refine Ex_mono hw n _ _ fun l hl => ?_
  unfold kept; split_ifs with h
  · simp
  · rw [draws_full U l m (by omega), hl]; simp

/-! ### entry over a partition -/
variable {C : Type*}
/-- law of a continuation drawn in the class (coset) of c -/
noncomputable def line (ν : Ω → ℝ) (cls : Ω → C) (c : C) : Ω → ℝ := condOn ν (fun ω => cls ω = c)

lemma line_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (cls : Ω → C) (c : C) (ω) : 0 ≤ line ν cls c ω := by
  unfold line condOn; split_ifs; exacts [div_nonneg (hν ω) (mass_nonneg hν _), le_rfl]

lemma mass_line (ν : Ω → ℝ) (cls : Ω → C) (c : C) (S : Ω → Prop) :
    mass (line ν cls c) S = mass ν (fun ω => cls ω = c ∧ S ω) / mass ν (fun ω => cls ω = c) := by
  unfold line condOn; rw [mass, mass.eq_1 ν (fun ω => cls ω = c ∧ S ω), sum_div]
  refine sum_congr rfl fun ω _ => ?_
  by_cases a : cls ω = c <;> by_cases b : S ω <;> simp [a, b]

lemma le_mass {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (S : Ω → Prop) (ω) (h : S ω) : ν ω ≤ mass ν S := by
  have := single_le_sum (f := fun ω => if S ω then ν ω else 0)
    (fun ω _ => by split_ifs; exacts [hν ω, le_rfl]) (mem_univ ω)
  simpa [h, mass] using this

lemma line_sum {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (cls : Ω → C) (ω0) (h : 0 < ν ω0) :
    ∑ ω, line ν cls (cls ω0) ω = 1 := by
  have := mass_line ν cls (cls ω0) (fun _ => True)
  simp only [and_true] at this
  rw [div_self (lt_of_lt_of_le h (le_mass hν (fun ω => cls ω = cls ω0) ω0 rfl)).ne'] at this
  simpa [mass] using this

lemma entry {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) (cls : Ω → C) (S : Ω → Prop)
    (g : Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ ω0, 0 < ν ω0 → S ω0 → mass (line ν cls (cls ω0)) S * g ω0 ≤ B) :
    ∑ ω0, ν ω0 * ind (S ω0) * g ω0 ≤ B := by
  have s1 : ∑ ω0, ν ω0 * ind (S ω0) * g ω0 ≤
      ∑ ω0, B * ((if S ω0 then ν ω0 else 0) / mass (line ν cls (cls ω0)) S) := by
    refine sum_le_sum fun ω0 _ => ?_
    by_cases hS : S ω0
    · rcases (hν ω0).eq_or_lt with h | h
      · simp [← h]
      · have hp : 0 < mass (line ν cls (cls ω0)) S := by
          rw [mass_line]
          exact div_pos (lt_of_lt_of_le h (le_mass hν _ ω0 ⟨rfl, hS⟩))
            (lt_of_lt_of_le h (le_mass hν _ ω0 rfl))
        simp only [ind, hS, ite_true, mul_one]
        rw [← mul_div_assoc, le_div_iff₀ hp]
        nlinarith [mul_le_mul_of_nonneg_left (hg ω0 h hS) h.le]
    · simp [ind, hS]
  refine s1.trans ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right hB ?_
  rw [← h1, ← sum_fiberwise_of_maps_to (g := cls) (t := univ.image cls) (by simp),
    ← sum_fiberwise_of_maps_to (g := cls) (t := univ.image cls) (s := univ) (f := ν) (by simp)]
  refine sum_le_sum fun c _ => ?_
  have a : ∑ ω ∈ univ.filter (fun ω => cls ω = c),
      (if S ω then ν ω else 0) / mass (line ν cls (cls ω)) S =
      mass ν (fun ω => cls ω = c ∧ S ω) / mass (line ν cls c) S := by
    rw [mass.eq_1 ν (fun ω => cls ω = c ∧ S ω), sum_div, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases a : cls ω = c <;> by_cases b : S ω <;> simp [a, b]
  have b : ∑ ω ∈ univ.filter (fun ω => cls ω = c), ν ω = mass ν (fun ω => cls ω = c) := by
    rw [sum_filter]; rfl
  rw [a, b, mass_line]
  by_cases hz : mass ν (fun ω => cls ω = c ∧ S ω) = 0
  · simp [hz, mass_nonneg hν]
  · rw [div_div_cancel₀ hz]

/-! ### Expected trials on the lines a + A u -/
section concrete
variable {F J : Type*} [Field F] [Fintype J] {k : ℕ}
/-- the coset a + A u -/
def coset (A : AddSubgroup F) (u a : Fin k → F) : Set (Fin k → F) := {b | ∃ t ∈ A, b = a + t • u}
/-- expected trials of the reader, entered on U, are ≤ 2km, even without early stop; any cap n. -/
theorem get_trials_bound {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) (hJ : Fintype.card J = 2 * k)
    (A : AddSubgroup F) (u : J → Fin k → F) (a : Ω → Fin k → F) (U : Ω → Prop) (m n : ℕ) :
    ∑ ω0, ν ω0 * ind (U ω0) * ∑ j, Ex (line ν (fun ω => coset A (u j) (a ω)) (coset A (u j) (a ω0))) n
      (fun l => (draws U m l : ℝ)) ≤ 2 * k * m := by
  simp only [mul_sum]; rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (m:ℝ)) fun j _ => ?_).trans (by simp [hJ])
  exact entry hν h1 (fun ω => coset A (u j) (a ω)) U _ _ (by positivity) fun ω0 h _ =>
    wald (line_nonneg hν _ _) (line_sum hν (fun ω => coset A (u j) (a ω)) ω0 h) U n m

/-- the classes are the cosets: same class iff the coin lies on the anchor's line -/
theorem coset_eq_iff (A : AddSubgroup F) (u a b : Fin k → F) :
    coset A u b = coset A u a ↔ ∃ t ∈ A, b = a + t • u := by
  constructor
  · intro h; have : b ∈ coset A u a := h ▸ ⟨0, A.zero_mem, by simp⟩
    exact this
  · rintro ⟨t, ht, rfl⟩; ext c; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨t + s, A.add_mem ht hs, by rw [add_smul, add_assoc]⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s - t, A.sub_mem hs ht, by rw [sub_smul]; abel⟩
end concrete
end ReaderTrials
#print axioms ReaderTrials.wald
#print axioms ReaderTrials.useful_iid
#print axioms ReaderTrials.draws_full
#print axioms ReaderTrials.cap_small
#print axioms ReaderTrials.get_trials_bound
#print axioms ReaderTrials.coset_eq_iff
