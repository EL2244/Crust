import Model.Skel.Base
namespace Skel
open Dist

/-- One term p^(b+1) / q^b of the power sum. -/
def atom (b : Nat) (p q : Rat) : Rat := p ^ (b+1) / q ^ b

theorem atom_nonneg (b : Nat) {p q : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ atom b p q :=
  div_nonneg' (Rat.pow_nonneg hp) (Rat.pow_nonneg hq)

theorem atom_zero (b : Nat) (q : Rat) : atom b 0 q = 0 := by
  unfold atom; rw [zero_pow', Rat.div_def]; simp

theorem atom_mul (b : Nat) (p p' q q' : Rat) :
    atom b (p * p') (q * q') = atom b p q * atom b p' q' := by
  unfold atom
  rw [mul_pow', mul_pow', Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem atom_self (b : Nat) (p : Rat) : atom b p p = p := by
  by_cases h : p = 0
  · subst h; exact atom_zero b 0
  · unfold atom; rw [Rat.pow_succ, Rat.mul_comm]; exact Rat.mul_div_cancel (pow_ne_zero' h b)

theorem tangent (r t : Rat) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∀ b : Nat, ((b : Rat) + 1) * (r * t ^ b) - b * t ^ (b+1) ≤ r ^ (b+1)
  | 0 => by simp [Rat.pow_succ, Rat.pow_zero]; grind
  | b + 1 => by
    have ih := tangent r t hr ht b
    have h1 : 0 ≤ r * (r ^ (b+1) - (((b : Rat) + 1) * (r * t ^ b) - b * t ^ (b+1))) :=
      Rat.mul_nonneg hr (by grind)
    have hsq : 0 ≤ (r - t) * (r - t) := by
      rcases Rat.le_total (a := r) (b := t) with h | h
      · have := Rat.mul_nonneg (a := t - r) (b := t - r) (by grind) (by grind); grind
      · exact Rat.mul_nonneg (by grind) (by grind)
    have hb : (0 : Rat) ≤ (b : Rat) + 1 := by have := Rat.natCast_nonneg (a := b); grind
    have h2 : 0 ≤ ((b : Rat) + 1) * t ^ b * ((r - t) * (r - t)) :=
      Rat.mul_nonneg (Rat.mul_nonneg hb (Rat.pow_nonneg ht)) hsq
    have e : ((b + 1 : Nat) : Rat) = (b : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [e, Rat.pow_succ r (b+1), Rat.pow_succ t (b+1), Rat.pow_succ t b]
    rw [Rat.pow_succ t b] at h1
    grind

theorem atom_young (b : Nat) {p q t : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0)
    (ht : 0 ≤ t) : ((b : Rat) + 1) * (p * t ^ b) - b * (q * t ^ (b+1)) ≤ atom b p q := by
  by_cases h : q = 0
  · rw [hac h, h, atom_zero]; simp
  · have hq' : 0 < q := Rat.lt_of_le_of_ne hq (Ne.symm h)
    have hr : 0 ≤ p / q := div_nonneg' hp hq
    have hT := Rat.mul_le_mul_of_nonneg_left (tangent (p / q) t hr ht b) hq
    have e1 : p = q * (p / q) := by rw [Rat.mul_comm]; exact (Rat.div_mul_cancel h).symm
    have e2 : atom b p q = q * (p / q) ^ (b+1) := by
      conv => lhs; rw [e1]
      have : atom b (q * (p / q)) (q * 1) = atom b q q * atom b (p / q) 1 := atom_mul ..
      rw [Rat.mul_one, atom_self] at this
      rw [this]; unfold atom; rw [one_pow', Rat.div_def (_ ^ _) 1]
      rw [inv_one', Rat.mul_one]
    rw [e2]
    generalize p / q = r at *
    subst e1
    grind

theorem atom_young_eq (b : Nat) {p q : Rat} (hac : q = 0 → p = 0) :
    ((b : Rat) + 1) * (p * (p / q) ^ b) - b * (q * (p / q) ^ (b+1)) = atom b p q := by
  by_cases h : q = 0
  · rw [hac h, h, atom_zero]; simp
  · have e1 : p = q * (p / q) := by rw [Rat.mul_comm]; exact (Rat.div_mul_cancel h).symm
    have e2 : atom b p q = q * (p / q) ^ (b+1) := by
      conv => lhs; rw [e1]
      have : atom b (q * (p / q)) (q * 1) = atom b q q * atom b (p / q) 1 := atom_mul ..
      rw [Rat.mul_one, atom_self] at this
      rw [this]; unfold atom; rw [one_pow', Rat.div_def (_ ^ _) 1]
      rw [inv_one', Rat.mul_one]
    rw [e2]
    generalize p / q = r at *
    subst e1
    rw [Rat.pow_succ r b]
    grind

/-- A common refinement of two laws: atoms with a P-weight and a Q-weight, where a zero
Q-weight forces a zero P-weight (the support condition). -/
structure Pairing (α : Type) where
  l : List (α × Rat × Rat)
  ok : ∀ t ∈ l, 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ (t.2.2 = 0 → t.2.1 = 0)

namespace Pairing
variable {α β : Type}

def EP (L : Pairing α) (f : α → Rat) : Rat := lsum L.l (fun t => t.2.1 * f t.1)
def EQ (L : Pairing α) (f : α → Rat) : Rat := lsum L.l (fun t => t.2.2 * f t.1)
/-- Power sum weighted by a potential `V` on outcomes. -/
def SV (b : Nat) (L : Pairing α) (V : α → Rat) : Rat :=
  lsum L.l (fun t => atom b t.2.1 t.2.2 * V t.1)
/-- Power sum of the atoms. -/
def S (b : Nat) (L : Pairing α) : Rat := L.SV b (fun _ => 1)

theorem SV_mono (b : Nat) (L : Pairing α) {V W : α → Rat} (h : ∀ x, V x ≤ W x) :
    L.SV b V ≤ L.SV b W :=
  lsum_le (fun t ht => Rat.mul_le_mul_of_nonneg_left (h _)
    (atom_nonneg b (L.ok t ht).1 (L.ok t ht).2.1))

theorem SV_const (b : Nat) (L : Pairing α) (c : Rat) : L.SV b (fun _ => c) = L.S b * c := by
  unfold S SV; rw [← lsum_mul_right]; exact lsum_congr (fun t _ => by simp)

theorem S_nonneg (b : Nat) (L : Pairing α) : 0 ≤ L.S b :=
  lsum_nonneg (fun t ht => by
    have := atom_nonneg b (L.ok t ht).1 (L.ok t ht).2.1; simpa using this)

theorem young (b : Nat) (L : Pairing α) {g h : α → Rat} (hg : Test g) (hh : ∀ x, 0 ≤ h x) :
    ((b : Rat) + 1) * L.EP (fun x => g x * h x ^ b) - b * L.EQ (fun x => g x * h x ^ (b+1))
      ≤ L.S b := by
  unfold EP EQ S SV
  rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_sub]
  apply lsum_le
  intro t ht
  obtain ⟨hp, hq, hac⟩ := L.ok t ht
  have h1 := Rat.mul_le_mul_of_nonneg_left (atom_young b hp hq hac (hh t.1)) (hg t.1).1
  have h2 := Rat.mul_le_mul_of_nonneg_right (hg t.1).2 (atom_nonneg b hp hq)
  grind

theorem ac (L : Pairing α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (h : L.EQ g ≤ 0) : L.EP g = 0 := by
  have h0 := lsum_eq_zero (u := L.l) (f := fun t => t.2.2 * g t.1)
    (fun t ht => Rat.mul_nonneg (L.ok t ht).2.1 (hg _)) h
  unfold EP
  rw [← lsum_zero L.l]
  apply lsum_congr
  intro t ht
  rcases Rat.mul_eq_zero.mp (h0 t ht) with h1 | h1
  · rw [(L.ok t ht).2.2 h1]; simp
  · rw [h1]; simp

def bind (L : Pairing α) (K : α → Pairing β) : Pairing β where
  l := L.l.flatMap (fun t => (K t.1).l.map (fun s => (s.1, t.2.1 * s.2.1, t.2.2 * s.2.2)))
  ok := by
    intro r hr
    obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a1, a2, a3⟩ := L.ok t ht
    obtain ⟨b1, b2, b3⟩ := (K t.1).ok s hs
    refine ⟨Rat.mul_nonneg a1 b1, Rat.mul_nonneg a2 b2, fun h => ?_⟩
    rcases Rat.mul_eq_zero.mp h with h | h
    · show t.2.1 * s.2.1 = 0; rw [a3 h]; simp
    · show t.2.1 * s.2.1 = 0; rw [b3 h]; simp

theorem EP_bind (L : Pairing α) (K : α → Pairing β) (f : β → Rat) :
    (L.bind K).EP f = L.EP (fun x => (K x).EP f) := by
  unfold EP bind; rw [lsum_flatMap]
  apply lsum_congr; intro t _
  rw [lsum_map, ← lsum_mul_left]; exact lsum_congr (fun s _ => by grind)

theorem EQ_bind (L : Pairing α) (K : α → Pairing β) (f : β → Rat) :
    (L.bind K).EQ f = L.EQ (fun x => (K x).EQ f) := by
  unfold EQ bind; rw [lsum_flatMap]
  apply lsum_congr; intro t _
  rw [lsum_map, ← lsum_mul_left]; exact lsum_congr (fun s _ => by grind)

theorem SV_bind (b : Nat) (L : Pairing α) (K : α → Pairing β) (V : β → Rat) :
    (L.bind K).SV b V = L.SV b (fun x => (K x).SV b V) := by
  unfold SV bind; rw [lsum_flatMap]
  apply lsum_congr; intro t _
  rw [lsum_map, ← lsum_mul_left]
  exact lsum_congr (fun s _ => by
    show atom b (t.2.1 * s.2.1) (t.2.2 * s.2.2) * V s.1 = _
    rw [atom_mul]; grind)

def diag (d : Dist α) : Pairing α where
  l := d.atoms.map (fun p => (p.1, p.2, p.2))
  ok := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact ⟨d.nn p hp, d.nn p hp, id⟩

theorem EP_diag (d : Dist α) (f : α → Rat) : (diag d).EP f = d.E f := by
  unfold EP diag E; rw [lsum_map]
theorem EQ_diag (d : Dist α) (f : α → Rat) : (diag d).EQ f = d.E f := by
  unfold EQ diag E; rw [lsum_map]
theorem SV_diag (b : Nat) (d : Dist α) (V : α → Rat) : (diag d).SV b V = d.E V := by
  unfold SV diag E; rw [lsum_map]; exact lsum_congr (fun p _ => by rw [atom_self])

end Pairing

theorem atom_sum_le {ι : Type} (b : Nat) (u : List ι) (p q : ι → Rat)
    (h : ∀ i ∈ u, 0 ≤ p i ∧ 0 ≤ q i ∧ (q i = 0 → p i = 0)) :
    atom b (lsum u p) (lsum u q) ≤ lsum u (fun i => atom b (p i) (q i)) := by
  have hP : 0 ≤ lsum u p := lsum_nonneg (fun i hi => (h i hi).1)
  have hQ : 0 ≤ lsum u q := lsum_nonneg (fun i hi => (h i hi).2.1)
  have hac : lsum u q = 0 → lsum u p = 0 := fun h0 => by
    have := lsum_eq_zero (fun i hi => (h i hi).2.1) (by rw [h0]; exact Rat.le_refl)
    rw [← lsum_zero u]; exact lsum_congr (fun i hi => (h i hi).2.2 (this i hi))
  rw [← atom_young_eq b hac]
  generalize ht : lsum u p / lsum u q = t
  have ht0 : 0 ≤ t := ht ▸ div_nonneg' hP hQ
  rw [← lsum_mul_right, ← lsum_mul_right, ← lsum_mul_left, ← lsum_mul_left, ← lsum_sub]
  exact lsum_le (fun i hi => atom_young b (h i hi).1 (h i hi).2.1 (h i hi).2.2 ht0)

/-- S_(b+1)(P‖Q) ≤ R, through a common refinement. -/
def RenyiLe {α : Type} (b : Nat) (P Q : Dist α) (R : Rat) : Prop :=
  ∃ L : Pairing α, (∀ f, P.E f = L.EP f) ∧ (∀ f, Q.E f = L.EQ f) ∧ L.S b ≤ R

def powerSum {α : Type} [DecidableEq α] (u : List α) (b : Nat) (P Q : Dist α) : Rat :=
  lsum u (fun x => P.pmf x ^ (b+1) / Q.pmf x ^ b)

namespace RenyiLe
variable {α β : Type} {b : Nat} {P P' Q Q' : Dist α} {R R' : Rat}

theorem nonneg (h : RenyiLe b P Q R) : 0 ≤ R := by
  obtain ⟨L, _, _, h3⟩ := h; exact Rat.le_trans (L.S_nonneg b) h3

theorem mono (h : RenyiLe b P Q R) (hR : R ≤ R') : RenyiLe b P Q R' := by
  obtain ⟨L, h1, h2, h3⟩ := h; exact ⟨L, h1, h2, Rat.le_trans h3 hR⟩

theorem congr (h : RenyiLe b P Q R) (hP : Eqv P P') (hQ : Eqv Q Q') : RenyiLe b P' Q' R := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, fun f => (hP f).symm.trans (h1 f), fun f => (hQ f).symm.trans (h2 f), h3⟩

theorem refl (b : Nat) (P : Dist α) : RenyiLe b P P 1 :=
  ⟨Pairing.diag P, fun f => (Pairing.EP_diag P f).symm, fun f => (Pairing.EQ_diag P f).symm, by
    unfold Pairing.S; rw [Pairing.SV_diag]; exact P.mass_le_one⟩

theorem zero_left (b : Nat) (Q : Dist α) : RenyiLe b Dist.zero Q 0 :=
  ⟨⟨Q.atoms.map (fun p => (p.1, 0, p.2)), by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact ⟨Rat.le_refl, Q.nn p hp, fun _ => rfl⟩⟩,
    fun f => by unfold Pairing.EP; rw [lsum_map]; simp [lsum_zero],
    fun f => by unfold Pairing.EQ; rw [lsum_map]; rfl,
    by unfold Pairing.S Pairing.SV; rw [lsum_map]; simp [atom_zero, lsum_zero]⟩

theorem young (h : RenyiLe b P Q R) {g k : α → Rat} (hg : Test g) (hk : ∀ x, 0 ≤ k x) :
    ((b : Rat) + 1) * P.E (fun x => g x * k x ^ b) - b * Q.E (fun x => g x * k x ^ (b+1)) ≤ R := by
  obtain ⟨L, h1, h2, h3⟩ := h
  rw [h1, h2]; exact Rat.le_trans (L.young b hg hk) h3

theorem ac (h : RenyiLe b P Q R) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (h0 : Q.E g ≤ 0) :
    P.E g = 0 := by
  obtain ⟨L, h1, h2, _⟩ := h
  rw [h1]; rw [h2] at h0; exact L.ac hg h0

theorem preserve (h : RenyiLe b P Q R) {g : α → Rat} (hg : Test g) :
    P.E g ^ (b+1) ≤ R * Q.E g ^ b := by
  have hA := P.E_test_nonneg hg
  have hB := Q.E_test_nonneg hg
  by_cases h0 : Q.E g = 0
  · rw [h.ac (fun x => (hg x).1) (by rw [h0]; exact Rat.le_refl), zero_pow']
    exact Rat.mul_nonneg h.nonneg (Rat.pow_nonneg hB)
  · have hy := h.young (k := fun _ => P.E g / Q.E g) hg (fun _ => div_nonneg' hA hB)
    rw [E_mul_right, E_mul_right, atom_young_eq b (fun e => absurd e h0)] at hy
    have := Rat.mul_le_mul_of_nonneg_right hy (Rat.pow_nonneg (n := b) hB)
    unfold atom at this
    rwa [Rat.div_mul_cancel (pow_ne_zero' h0 b)] at this

theorem bind {k k' : α → Dist β} (h : RenyiLe b P Q R) (hR' : 0 ≤ R')
    (hk : ∀ x, RenyiLe b (k x) (k' x) R') : RenyiLe b (P.bind k) (Q.bind k') (R * R') := by
  obtain ⟨L, h1, h2, h3⟩ := h
  have hK : ∀ x, ∃ K : Pairing β, (∀ f, (k x).E f = K.EP f) ∧ (∀ f, (k' x).E f = K.EQ f) ∧
      K.S b ≤ R' := hk
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice hK
  refine ⟨L.bind K, fun f => ?_, fun f => ?_, ?_⟩
  · rw [E_bind, Pairing.EP_bind, h1]; congr 1; funext x; exact (hK x).1 f
  · rw [E_bind, Pairing.EQ_bind, h2]; congr 1; funext x; exact (hK x).2.1 f
  · unfold Pairing.S; rw [Pairing.SV_bind]
    refine Rat.le_trans (L.SV_mono b (W := fun _ => R') (fun x => (hK x).2.2)) ?_
    rw [Pairing.SV_const]; exact Rat.mul_le_mul_of_nonneg_right h3 hR'

theorem kernel (h : RenyiLe b P Q R) (k : α → Dist β) : RenyiLe b (P.bind k) (Q.bind k) R := by
  have := h.bind (R' := 1) (by decide) (fun x => refl b (k x))
  rwa [Rat.mul_one] at this

theorem map (h : RenyiLe b P Q R) (f : α → β) : RenyiLe b (P.map f) (Q.map f) R :=
  h.kernel _

theorem mix (d : Dist β) {k k' : β → Dist α} (hR : 0 ≤ R) (hk : ∀ x, RenyiLe b (k x) (k' x) R) :
    RenyiLe b (d.bind k) (d.bind k') R := by
  have := (refl b d).bind hR hk
  rwa [Rat.one_mul] at this

end RenyiLe

theorem renyiLe_iff {α : Type} [DecidableEq α] {b : Nat} {P Q : Dist α} {R : Rat} {u : List α}
    (hn : u.Nodup) (hP : ∀ x, P.Supp x → x ∈ u) (hQ : ∀ x, Q.Supp x → x ∈ u) :
    RenyiLe b P Q R ↔ (∀ x, Q.pmf x = 0 → P.pmf x = 0) ∧ powerSum u b P Q ≤ R := by
  constructor
  · intro h
    have hac : ∀ x, Q.pmf x = 0 → P.pmf x = 0 := fun x h0 =>
      h.ac (fun y => by split <;> decide) (by unfold pmf at h0; rw [h0]; exact Rat.le_refl)
    refine ⟨hac, ?_⟩
    have hy := h.young (g := fun _ => 1) (k := fun x => P.pmf x / Q.pmf x)
      test_one (fun x => div_nonneg' (P.pmf_nonneg x) (Q.pmf_nonneg x))
    rw [P.E_eq_sum_pmf hn hP, Q.E_eq_sum_pmf hn hQ, ← lsum_mul_left, ← lsum_mul_left,
      ← lsum_sub] at hy
    refine Rat.le_trans (le_of_eq' ?_) hy
    apply lsum_congr; intro x _
    have := atom_young_eq b (hac x)
    unfold atom at this
    rw [← this]; simp
  · intro ⟨hac, hS⟩
    refine ⟨⟨u.map (fun x => (x, P.pmf x, Q.pmf x)), ?_⟩, fun f => ?_, fun f => ?_, ?_⟩
    · intro t ht
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨P.pmf_nonneg x, Q.pmf_nonneg x, hac x⟩
    · unfold Pairing.EP; rw [lsum_map]; exact P.E_eq_sum_pmf hn hP f
    · unfold Pairing.EQ; rw [lsum_map]; exact Q.E_eq_sum_pmf hn hQ f
    · unfold Pairing.S Pairing.SV; rw [lsum_map]
      refine Rat.le_trans (le_of_eq' ?_) hS
      exact lsum_congr (fun x _ => by simp [atom])

end Skel
