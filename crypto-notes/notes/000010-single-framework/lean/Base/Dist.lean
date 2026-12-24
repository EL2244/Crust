namespace Skel
universe u v

attribute [simp] Rat.add_zero Rat.zero_add Rat.sub_self

@[simp] theorem zero_le_one' : (0 : Rat) ≤ 1 := by decide
theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem inv_nonneg' {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne h (Ne.symm h0)))

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (inv_nonneg' hb)

/-- Sum of `f` over the entries of a list. -/
def lsum {ι : Type u} : List ι → (ι → Rat) → Rat
  | [], _ => 0
  | x :: u, f => f x + lsum u f

section lsum
variable {ι : Type u} {κ : Type v}

@[simp] theorem lsum_nil (f : ι → Rat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (x : ι) (u : List ι) (f : ι → Rat) :
    lsum (x :: u) f = f x + lsum u f := rfl

theorem lsum_append (u v : List ι) (f : ι → Rat) : lsum (u ++ v) f = lsum u f + lsum v f := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]; grind

theorem lsum_map (u : List ι) (g : ι → κ) (f : κ → Rat) :
    lsum (u.map g) f = lsum u (fun x => f (g x)) := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]

theorem lsum_flatMap (u : List ι) (g : ι → List κ) (f : κ → Rat) :
    lsum (u.flatMap g) f = lsum u (fun x => lsum (g x) f) := by
  induction u with
  | nil => simp
  | cons x u ih => simp [List.flatMap_cons, lsum_append, ih]

theorem lsum_congr {u : List ι} {f g : ι → Rat} (h : ∀ x ∈ u, f x = g x) :
    lsum u f = lsum u g := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [lsum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem lsum_le {u : List ι} {f g : ι → Rat} (h : ∀ x ∈ u, f x ≤ g x) :
    lsum u f ≤ lsum u g := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [lsum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    grind

theorem lsum_zero (u : List ι) : lsum u (fun _ => 0) = 0 := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]

theorem lsum_nonneg {u : List ι} {f : ι → Rat} (h : ∀ x ∈ u, 0 ≤ f x) : 0 ≤ lsum u f := by
  have := lsum_le (f := fun _ => 0) h
  rwa [lsum_zero] at this

theorem lsum_add (u : List ι) (f g : ι → Rat) :
    lsum u (fun x => f x + g x) = lsum u f + lsum u g := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]; grind

theorem lsum_mul_left (u : List ι) (c : Rat) (f : ι → Rat) :
    lsum u (fun x => c * f x) = c * lsum u f := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]; grind

theorem lsum_mul_right (u : List ι) (c : Rat) (f : ι → Rat) :
    lsum u (fun x => f x * c) = lsum u f * c := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]; grind

theorem lsum_sub (u : List ι) (f g : ι → Rat) :
    lsum u (fun x => f x - g x) = lsum u f - lsum u g := by
  induction u with
  | nil => simp
  | cons x u ih => simp [ih]; grind

theorem lsum_comm (u : List ι) (v : List κ) (f : ι → κ → Rat) :
    lsum u (fun x => lsum v (fun y => f x y)) = lsum v (fun y => lsum u (fun x => f x y)) := by
  induction u with
  | nil => simp [lsum_zero]
  | cons x u ih => simp only [lsum_cons]; rw [ih, lsum_add]

theorem lsum_const (u : List ι) (c : Rat) : lsum u (fun _ => c) = (u.length : Rat) * c := by
  induction u with
  | nil => simp
  | cons x u ih => simp only [lsum_cons, List.length_cons, ih, Rat.natCast_add]; grind

theorem lsum_eq_zero {u : List ι} {f : ι → Rat} (h : ∀ x ∈ u, 0 ≤ f x) (h0 : lsum u f ≤ 0) :
    ∀ x ∈ u, f x = 0 := by
  induction u with
  | nil => simp
  | cons y u ih =>
    have h1 := h y (by simp)
    have h2 : 0 ≤ lsum u f := lsum_nonneg (fun z hz => h z (by simp [hz]))
    simp only [lsum_cons] at h0
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · grind
    · exact ih (fun z hz => h z (by simp [hz])) (by grind) x hx

theorem le_lsum_of_mem {u : List ι} {f : ι → Rat} (h : ∀ x ∈ u, 0 ≤ f x) {y : ι} (hy : y ∈ u) :
    f y ≤ lsum u f := by
  induction u with
  | nil => simp at hy
  | cons z u ih =>
    have h1 := h z (by simp)
    have h2 : 0 ≤ lsum u f := lsum_nonneg (fun z hz => h z (by simp [hz]))
    simp only [lsum_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · grind
    · have := ih (fun z hz => h z (by simp [hz])) hy
      grind

theorem lsum_ite_eq [DecidableEq ι] {u : List ι} (hn : u.Nodup) {y : ι} (hy : y ∈ u)
    (f : ι → Rat) : lsum u (fun x => if y = x then f x else 0) = f y := by
  induction u with
  | nil => simp at hy
  | cons z u ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [lsum_cons]
    by_cases h : y = z
    · subst h
      have : lsum u (fun x => if y = x then f x else 0) = lsum u (fun _ => 0) :=
        lsum_congr (fun x hx => by
          have : y ≠ x := fun e => hn'.1 (e ▸ hx)
          simp [this])
      rw [this, lsum_zero]; simp
    · have hy' : y ∈ u := by
        rcases List.mem_cons.mp hy with e | e
        · exact absurd e h
        · exact e
      rw [ih hn'.2 hy']; simp [h]

end lsum

/-- A finite sub-probability distribution: weighted atoms, weights nonnegative, mass at most 1. -/
structure Dist (α : Type) where
  atoms : List (α × Rat)
  nn : ∀ p ∈ atoms, 0 ≤ p.2
  le1 : lsum atoms (fun p => p.2) ≤ 1

/-- Test functions: values in [0, 1].  Events are the 0/1-valued ones. -/
def Test {α : Type} (g : α → Rat) : Prop := ∀ x, 0 ≤ g x ∧ g x ≤ 1

/-- Indicator of a Boolean. -/
def ind (b : Bool) : Rat := if b then 1 else 0

@[simp] theorem ind_true : ind true = 1 := rfl
@[simp] theorem ind_false : ind false = 0 := rfl
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> decide
theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide
theorem test_ind {α : Type} (p : α → Bool) : Test (fun x => ind (p x)) :=
  fun _ => ⟨ind_nonneg _, ind_le_one _⟩

namespace Dist
variable {α β : Type}

/-- Expectation of `f`. -/
def E (d : Dist α) (f : α → Rat) : Rat := lsum d.atoms (fun p => p.2 * f p.1)

/-- Total mass. -/
def mass (d : Dist α) : Rat := d.E (fun _ => 1)

/-- Probability of an event. -/
def Pr (d : Dist α) (p : α → Bool) : Rat := d.E (fun x => ind (p x))

/-- `x` carries positive weight in some atom. -/
def Supp (d : Dist α) (x : α) : Prop := ∃ w, (x, w) ∈ d.atoms ∧ 0 < w

/-- Two distributions are the same distribution when all expectations agree. -/
def Eqv (d d' : Dist α) : Prop := ∀ f, d.E f = d'.E f

theorem Eqv.refl (d : Dist α) : Eqv d d := fun _ => rfl
theorem Eqv.symm {d d' : Dist α} (h : Eqv d d') : Eqv d' d := fun f => (h f).symm

theorem E_congr_supp {d : Dist α} {f g : α → Rat} (h : ∀ x, d.Supp x → f x = g x) :
    d.E f = d.E g := by
  apply lsum_congr
  intro p hp
  by_cases h0 : p.2 = 0
  · simp [h0]
  · have : 0 < p.2 := Rat.lt_of_le_of_ne (d.nn p hp) (Ne.symm h0)
    rw [h p.1 ⟨p.2, hp, this⟩]

theorem E_mono_supp {d : Dist α} {f g : α → Rat} (h : ∀ x, d.Supp x → f x ≤ g x) :
    d.E f ≤ d.E g := by
  apply lsum_le
  intro p hp
  by_cases h0 : p.2 = 0
  · simp [h0]
  · have : 0 < p.2 := Rat.lt_of_le_of_ne (d.nn p hp) (Ne.symm h0)
    exact Rat.mul_le_mul_of_nonneg_left (h p.1 ⟨p.2, hp, this⟩) (d.nn p hp)

theorem E_congr (d : Dist α) {f g : α → Rat} (h : ∀ x, f x = g x) : d.E f = d.E g :=
  E_congr_supp (fun x _ => h x)

theorem E_mono (d : Dist α) {f g : α → Rat} (h : ∀ x, f x ≤ g x) : d.E f ≤ d.E g :=
  E_mono_supp (fun x _ => h x)

theorem E_zero (d : Dist α) : d.E (fun _ => 0) = 0 := by
  unfold E; simp [lsum_zero]

theorem E_nonneg (d : Dist α) {f : α → Rat} (h : ∀ x, 0 ≤ f x) : 0 ≤ d.E f := by
  have := d.E_mono (f := fun _ => 0) h
  rwa [E_zero] at this

theorem E_add (d : Dist α) (f g : α → Rat) :
    d.E (fun x => f x + g x) = d.E f + d.E g := by
  unfold E; rw [← lsum_add]; exact lsum_congr (fun p _ => by grind)

theorem E_sub (d : Dist α) (f g : α → Rat) :
    d.E (fun x => f x - g x) = d.E f - d.E g := by
  unfold E; rw [← lsum_sub]; exact lsum_congr (fun p _ => by grind)

theorem E_mul_left (d : Dist α) (c : Rat) (f : α → Rat) :
    d.E (fun x => c * f x) = c * d.E f := by
  unfold E; rw [← lsum_mul_left]; exact lsum_congr (fun p _ => by grind)

theorem E_mul_right (d : Dist α) (c : Rat) (f : α → Rat) :
    d.E (fun x => f x * c) = d.E f * c := by
  unfold E; rw [← lsum_mul_right]; exact lsum_congr (fun p _ => by grind)

theorem E_const (d : Dist α) (c : Rat) : d.E (fun _ => c) = d.mass * c := by
  unfold mass; rw [← E_mul_right]; exact d.E_congr (fun _ => by simp)

theorem mass_le_one (d : Dist α) : d.mass ≤ 1 := by
  have := d.le1
  unfold mass E
  simpa using this

theorem E_le_const (d : Dist α) {f : α → Rat} {c : Rat} (hc : 0 ≤ c)
    (h : ∀ x, d.Supp x → f x ≤ c) : d.E f ≤ c := by
  have h1 : d.E f ≤ d.E (fun _ => c) := E_mono_supp h
  rw [E_const] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right d.mass_le_one hc
  grind

theorem E_test_le_one (d : Dist α) {g : α → Rat} (hg : Test g) : d.E g ≤ 1 :=
  d.E_le_const (by decide) (fun x _ => (hg x).2)

theorem E_lsum {ι : Type} (d : Dist α) (u : List ι) (f : ι → α → Rat) :
    d.E (fun x => lsum u (fun i => f i x)) = lsum u (fun i => d.E (f i)) := by
  unfold E
  rw [← lsum_comm]
  exact lsum_congr (fun p _ => by rw [lsum_mul_left])

theorem E_comm (d : Dist α) (e : Dist β) (f : α → β → Rat) :
    d.E (fun x => e.E (fun y => f x y)) = e.E (fun y => d.E (fun x => f x y)) := by
  unfold E
  have h1 : lsum d.atoms (fun p => p.2 * lsum e.atoms (fun r => r.2 * f p.1 r.1))
      = lsum d.atoms (fun p => lsum e.atoms (fun r => p.2 * (r.2 * f p.1 r.1))) :=
    lsum_congr (fun p _ => by rw [lsum_mul_left])
  have h2 : lsum e.atoms (fun r => r.2 * lsum d.atoms (fun p => p.2 * f p.1 r.1))
      = lsum e.atoms (fun r => lsum d.atoms (fun p => p.2 * (r.2 * f p.1 r.1))) :=
    lsum_congr (fun r _ => by
      rw [← lsum_mul_left]; exact lsum_congr (fun p _ => by grind))
  rw [h1, h2, lsum_comm]

theorem eq_zero_of_E_le_zero (d : Dist α) {f : α → Rat} (hf : ∀ x, 0 ≤ f x) (h : d.E f ≤ 0) :
    ∀ x, d.Supp x → f x = 0 := by
  intro x ⟨w, hw, hpos⟩
  have := lsum_eq_zero (u := d.atoms) (f := fun p => p.2 * f p.1)
    (fun p hp => Rat.mul_nonneg (d.nn p hp) (hf p.1)) h (x, w) hw
  rcases Rat.mul_eq_zero.mp this with h1 | h1
  · simp at h1; grind
  · exact h1

/-- The point mass. -/
def pure (x : α) : Dist α := ⟨[(x, 1)], by simp, by simp⟩

/-- The empty sub-distribution (abort). -/
def zero : Dist α := ⟨[], by simp, by simp⟩

/-- Monadic bind: draw from `d`, then from `k`. -/
def bind (d : Dist α) (k : α → Dist β) : Dist β where
  atoms := d.atoms.flatMap (fun p => (k p.1).atoms.map (fun r => (r.1, p.2 * r.2)))
  nn := by
    intro r hr
    obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact Rat.mul_nonneg (d.nn p hp) ((k p.1).nn s hs)
  le1 := by
    rw [lsum_flatMap]
    refine Rat.le_trans (lsum_le (g := fun p => p.2) ?_) d.le1
    intro p hp
    rw [lsum_map]
    show lsum (k p.1).atoms (fun r => p.2 * r.2) ≤ p.2
    rw [lsum_mul_left]
    have := Rat.mul_le_mul_of_nonneg_left (k p.1).le1 (d.nn p hp)
    simpa using this

/-- Push-forward along a deterministic map. -/
def map (f : α → β) (d : Dist α) : Dist β := d.bind (fun x => pure (f x))

@[simp] theorem E_pure (x : α) (f : α → Rat) : (pure x).E f = f x := by simp [E, pure]
@[simp] theorem E_zero_dist (f : α → Rat) : (zero : Dist α).E f = 0 := by simp [E, zero]

@[simp] theorem E_bind (d : Dist α) (k : α → Dist β) (f : β → Rat) :
    (d.bind k).E f = d.E (fun x => (k x).E f) := by
  unfold E bind
  rw [lsum_flatMap]
  apply lsum_congr
  intro p _
  rw [lsum_map, ← lsum_mul_left]
  exact lsum_congr (fun r _ => by grind)

@[simp] theorem E_map (g : α → β) (d : Dist α) (f : β → Rat) :
    (d.map g).E f = d.E (fun x => f (g x)) := by simp [map]

theorem supp_bind {d : Dist α} {k : α → Dist β} {y : β} (h : (d.bind k).Supp y) :
    ∃ x, d.Supp x ∧ (k x).Supp y := by
  obtain ⟨w, hw, hpos⟩ := h
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hw
  obtain ⟨s, hs, he⟩ := List.mem_map.mp hr
  have e1 : s.1 = y := congrArg Prod.fst he
  have e2 : p.2 * s.2 = w := congrArg Prod.snd he
  have hp0 := d.nn p hp
  have hs0 := (k p.1).nn s hs
  have hp1 : 0 < p.2 := by
    apply Rat.lt_of_le_of_ne hp0; intro e; rw [← e] at e2; simp at e2; grind
  have hs1 : 0 < s.2 := by
    apply Rat.lt_of_le_of_ne hs0; intro e; rw [← e] at e2; simp at e2; grind
  exact ⟨p.1, ⟨p.2, hp, hp1⟩, ⟨s.2, e1 ▸ hs, hs1⟩⟩

theorem supp_pure {x y : α} (h : (pure x).Supp y) : y = x := by
  obtain ⟨w, hw, _⟩ := h
  simp [pure] at hw
  exact hw.1

theorem supp_map {f : α → β} {d : Dist α} {y : β} (h : (d.map f).Supp y) :
    ∃ x, d.Supp x ∧ y = f x := by
  obtain ⟨x, hx, hy⟩ := supp_bind h
  exact ⟨x, hx, supp_pure hy⟩

theorem bind_congr {d d' : Dist α} {k k' : α → Dist β} (h : Eqv d d') (hk : ∀ x, Eqv (k x) (k' x)) :
    Eqv (d.bind k) (d'.bind k') := fun f => by
  simp only [E_bind]; rw [h]; exact d'.E_congr (fun x => hk x f)

/-- Uniform distribution on the entries of a list (the zero distribution on the empty list). -/
def unif (u : List α) : Dist α where
  atoms := u.map (fun x => (x, (u.length : Rat)⁻¹))
  nn := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact inv_nonneg' Rat.natCast_nonneg
  le1 := by
    rw [lsum_map, lsum_const]
    by_cases h : (u.length : Rat) = 0
    · simp [h]
    · rw [Rat.mul_inv_cancel _ h]; exact Rat.le_refl

theorem E_unif (u : List α) (f : α → Rat) :
    (unif u).E f = (u.length : Rat)⁻¹ * lsum u f := by
  unfold E unif; rw [lsum_map, lsum_mul_left]

theorem lsum_eq_length_mul_unif (u : List α) (f : α → Rat) :
    lsum u f = (u.length : Rat) * (unif u).E f := by
  rw [E_unif]
  cases u with
  | nil => simp
  | cons x u =>
    have h : ((x :: u).length : Rat) ≠ 0 := by
      intro h; have := Rat.natCast_eq_zero_iff.mp h; simp at this
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ h]; simp

theorem mass_unif {u : List α} (h : u ≠ []) : (unif u).mass = 1 := by
  unfold mass; rw [E_unif, lsum_const]
  have h' : (u.length : Rat) ≠ 0 := by
    intro e; have := Rat.natCast_eq_zero_iff.mp e; exact h (List.length_eq_zero_iff.mp this)
  rw [Rat.mul_one, Rat.inv_mul_cancel _ h']

/-- Point mass function `Pr[X = x]`. -/
def pmf [DecidableEq α] (d : Dist α) (x : α) : Rat := d.E (fun y => if y = x then 1 else 0)

theorem E_eq_sum_pmf [DecidableEq α] (d : Dist α) {u : List α} (hn : u.Nodup)
    (hs : ∀ x, d.Supp x → x ∈ u) (f : α → Rat) :
    d.E f = lsum u (fun x => d.pmf x * f x) := by
  have h1 : lsum u (fun x => d.pmf x * f x)
      = lsum u (fun x => d.E (fun y => if y = x then f x else 0)) :=
    lsum_congr (fun x _ => by
      unfold pmf; rw [← E_mul_right]; exact d.E_congr (fun y => by split <;> simp))
  rw [h1, ← E_lsum]
  exact E_congr_supp (fun y hy => (lsum_ite_eq hn (hs y hy) f).symm)

end Dist
end Skel

namespace Skel
open Dist

/-- One-sided statistical closeness: P(g) ≤ Q(g) + δ on every test. -/
def Close {α : Type} (δ : Rat) (P Q : Dist α) : Prop :=
  ∀ g : α → Rat, Test g → P.E g ≤ Q.E g + δ

theorem exists_cover {α : Type} (l : List α) : ∃ u : List α, u.Nodup ∧ ∀ x ∈ l, x ∈ u := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons y l ih =>
    obtain ⟨u, hn, hu⟩ := ih
    by_cases h : y ∈ u
    · exact ⟨u, hn, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hu x hx⟩
    · exact ⟨y :: u, List.nodup_cons.mpr ⟨h, hn⟩, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · simp [hu x hx]⟩

namespace Close
variable {α : Type} {δ δ' : Rat} {P P' Q Q' S : Dist α}

theorem refl (P : Dist α) : Close 0 P P := fun g _ => by simp
theorem of_eqv (h : Eqv P Q) : Close 0 P Q := fun g _ => by rw [h g]; simp
theorem mono (h : Close δ P Q) (hδ : δ ≤ δ') : Close δ' P Q := fun g hg => by
  have := h g hg; grind
theorem trans (h : Close δ P Q) (h' : Close δ' Q S) : Close (δ + δ') P S := fun g hg => by
  have := h g hg; have := h' g hg; grind
theorem congr (h : Close δ P Q) (hP : Eqv P P') (hQ : Eqv Q Q') : Close δ P' Q' :=
  fun g hg => by rw [← hP g, ← hQ g]; exact h g hg

end Close

end Skel
