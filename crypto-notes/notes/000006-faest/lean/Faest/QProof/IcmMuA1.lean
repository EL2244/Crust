import Faest.QProof.IcmPot
import Faest.QProof.BBBV2
/-! Comparing two ways to continue from a state that depends on the cipher. -/
namespace Faest.QI.MuA
open Prog hiding pure bind
open Ideal
variable {κ n d : Nat} {A B D : Rat} {R : Rec κ n}

abbrev Cont (κ n d : Nat) := Cipher κ n → QState d → Rat

def Good (A B D : Rat) (R : Rec κ n) (F G : Cont κ n d) : Prop := ∀ Φ : CState κ n d,
  Tri (icm fun E => F E (Φ E)) (icm (fun E => G E (Φ E)) + A * nn Φ) 1 (B * pot R Φ + D * nn Φ)

theorem nn_nonneg (Φ : CState κ n d) : 0 ≤ nn Φ := expect_nonneg _ fun _ => qnorm_nonneg _

theorem mul_nn {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := Rat.mul_nonneg hx hy
theorem mul_le_r {x y z : Rat} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := Rat.mul_le_mul_of_nonneg_right h hz
theorem mul_le_l {x y z : Rat} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := Rat.mul_le_mul_of_nonneg_left h hz

theorem tri_weak {a b b' m m' : Rat} (h : Tri a b 1 m) (hb : b ≤ b') (hm : m ≤ m') : Tri a b' 1 m' :=
  (h.right hb).scale (by grind)

theorem Good.mono {A' B' D' : Rat} {F G : Cont κ n d} (h : Good A B D R F G) (a : A ≤ A') (b : B ≤ B') (c : D ≤ D') :
    Good A' B' D' R F G := fun Φ => by
  have h1 := mul_le_r a (nn_nonneg Φ)
  have h2 := mul_le_r b (pot_nonneg (R := R) (Ψ := Φ))
  have h3 := mul_le_r c (nn_nonneg Φ)
  exact tri_weak (h Φ) (by grind) (by grind)

theorem Good.refl {F : Cont κ n d} (h : ∀ E ψ, 0 ≤ F E ψ) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ D) : Good A B D R F F := fun Φ => by
  have h0 : 0 ≤ icm fun E => F E (Φ E) := expect_nonneg _ fun _ => h _ _
  have h1 := mul_nn a (nn_nonneg Φ)
  have h2 := mul_nn b (pot_nonneg (R := R) (Ψ := Φ))
  have h3 := mul_nn c (nn_nonneg Φ)
  exact Tri.of_le' (by grind) (by grind) (by grind)

theorem Good.map {F G : Cont κ n d} (h : Good A B D R F G) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ D) {g : QState d → QState d}
    (h1 : ∀ ψ, qnorm (g ψ) ≤ qnorm ψ) (h2 : ∀ ψ χ, qnorm (qsub (g ψ) (g χ)) ≤ qnorm (qsub ψ χ)) :
    Good A B D R (fun E ψ => F E (g ψ)) fun E ψ => G E (g ψ) := fun Φ => by
  have e : nn (fun E => g (Φ E)) ≤ nn Φ := expect_mono _ fun _ => h1 _
  have e1 := mul_le_l e a
  have e2 := mul_le_l (pot_map (R := R) (Ψ := Φ) h2) b
  have e3 := mul_le_l e c
  exact tri_weak (h fun E => g (Φ E)) (by grind) (by grind)

theorem Good.cut {F G F' G' : Cont κ n d} (h : Good A B D R F G) (h' : Good A B D R F' G') (b : Fin d → Bool) :
    Good A B D R (fun E ψ => F E (cut b true ψ) + F' E (cut b false ψ))
      fun E ψ => G E (cut b true ψ) + G' E (cut b false ψ) := fun Φ => by
  have e : nn (fun E => Faest.cut b true (Φ E)) + nn (fun E => Faest.cut b false (Φ E)) = nn Φ := by
    unfold nn icm; rw [← expect_add]; simp only [qnorm_cut]
  have e2 := pot_cut (R := R) (Ψ := Φ) b
  have t := (h fun E => Faest.cut b true (Φ E)).add (h' fun E => Faest.cut b false (Φ E))
  unfold icm at t ⊢
  rw [expect_add, expect_add]
  refine tri_weak t ?_ ?_
  · rw [← e]; grind
  · rw [← e, ← e2]; grind

theorem Good.super {F G : Cont κ n d} (h : Good A B D R F G) (b : 0 ≤ B) (u : SuperQ κ n d) :
    Good A B (D + B * (8 / (2 ^ κ * 2 ^ n))) R (fun E ψ => F E (sup u E.answer ψ)) fun E ψ => G E (sup u E.answer ψ) :=
  fun Φ => by
  have e : nn (fun E => sup u E.answer (Φ E)) = nn Φ := by unfold nn; simp only [qn_sup]
  have e2 := mul_le_l (pot_super (R := R) (Ψ := Φ) u) b
  have t := h fun E => sup u E.answer (Φ E)
  rw [e] at t
  exact tri_weak t Rat.le_refl (by grind)

theorem Good.avg {ι : Type} [Enum ι] [Nonempty ι] {F G : ι → Cont κ n d} (h : ∀ i, Good A B D R (F i) (G i)) :
    Good A B D R (fun E ψ => avg fun i => F i E ψ) fun E ψ => avg fun i => G i E ψ := fun Φ => by
  have t := Tri.avg fun i => h i Φ
  rw [avg_add, avg_const, avg_const] at t
  unfold icm at t ⊢
  rw [expect_avg_comm, expect_avg_comm]
  exact t

theorem split (c : CipherQ κ n) {F : BitVec n → Cont κ n d} (z : ∀ r E, F r E (fun _ => 0) = 0) (Φ : CState κ n d) :
    icm (fun E => F (E.answer c) E (Φ E)) = lsum Enum.elems fun r => icm fun E => F r E (part c r Φ E) := by
  unfold icm
  rw [← expect_lsum]
  congr 1; funext E
  have : ∀ r, F r E (part c r Φ E) = ind (r = E.answer c) * F (E.answer c) E (Φ E) := fun r => by
    by_cases e : r = E.answer c
    · subst e; rw [ind_true rfl, Rat.one_mul]; congr 1; funext w; simp [part]
    · rw [ind_false e, Rat.zero_mul, ← z r E]; congr 1; funext w; simp [part, Ne.symm e]
  simp only [this]
  rw [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]

theorem Good.one (c : CipherQ κ n) {F G : BitVec n → Cont κ n d} (b : 0 ≤ B) (zF : ∀ r E, F r E (fun _ => 0) = 0)
    (zG : ∀ r E, G r E (fun _ => 0) = 0) (h : ∀ r, Good A B D (point c r :: R) (F r) (G r)) :
    Good A B D R (fun E => F (E.answer c) E) fun E => G (E.answer c) E := fun Φ => by
  have e : nn Φ = lsum Enum.elems fun r => nn (part c r Φ) := split c (F := fun _ _ ψ => qnorm ψ) (fun _ _ => qnorm_zero) Φ
  have t := Tri.lsum (l := Enum.elems) fun r _ => h r (part c r Φ)
  simp only [lsum_add, lsum_mul_left, ← e] at t
  have e2 := mul_le_l (pot_call (R := R) (Ψ := Φ) c) b
  rw [split c zF, split c zG]
  exact tri_weak t Rat.le_refl (by grind)

theorem Good.list (k : BitVec κ) (xs : List (BitVec n)) {F G : List (BitVec n) → Cont κ n d} (b : 0 ≤ B)
    (zF : ∀ r E, F r E (fun _ => 0) = 0) (zG : ∀ r E, G r E (fun _ => 0) = 0)
    (h : ∀ r R', R'.length = R.length + xs.length → Good A B D R' (F r) (G r)) :
    Good A B D R (fun E => F (xs.map (E.enc k)) E) fun E => G (xs.map (E.enc k)) E := by
  induction xs generalizing R F G with
  | nil => exact h [] R rfl
  | cons x xs ih =>
    exact Good.one ⟨true, k, x⟩ (F := fun r E => F (r :: xs.map (E.enc k)) E) (G := fun r E => G (r :: xs.map (E.enc k)) E) b
      (fun _ _ => zF _ _) (fun _ _ => zG _ _) fun r =>
        ih (F := fun l => F (r :: l)) (G := fun l => G (r :: l)) (fun _ _ => zF _ _) (fun _ _ => zG _ _)
          fun l R' e => h _ R' (by simp only [List.length_cons] at e ⊢; omega)

attribute [local irreducible] Good in
theorem Good.lists (ks : List (BitVec κ × List (BitVec n))) {F G : List (List (BitVec n)) → Cont κ n d} (b : 0 ≤ B)
    (zF : ∀ r E, F r E (fun _ => 0) = 0) (zG : ∀ r E, G r E (fun _ => 0) = 0)
    (h : ∀ r R', R'.length = R.length + (ks.flatMap fun a => a.2.map fun x => (a.1, x)).length → Good A B D R' (F r) (G r)) :
    Good A B D R (fun E => F (ks.map fun a => a.2.map (E.enc a.1)) E) fun E => G (ks.map fun a => a.2.map (E.enc a.1)) E := by
  induction ks generalizing R F G with
  | nil => exact h [] R rfl
  | cons a ks ih =>
    simp only [List.map_cons]
    refine Good.list a.1 a.2 (F := fun r E => F (r :: ks.map fun a => a.2.map (E.enc a.1)) E)
      (G := fun r E => G (r :: ks.map fun a => a.2.map (E.enc a.1)) E) b (fun r E => zF _ E) (fun r E => zG _ E) ?_
    intro r R1 e1
    have t := ih (R := R1) (F := fun l => F (r :: l)) (G := fun l => G (r :: l)) (fun l E => zF (r :: l) E)
      (fun l E => zG (r :: l) E) fun l R' e => h (r :: l) R' (by
        rw [List.flatMap_cons, List.length_append, List.length_map, e, e1, Nat.add_assoc])
    exact t

theorem icm_foldl (l : List (Triple κ n)) (f : Cipher κ n → Rat) : icm (fun E => f (l.foldl Cipher.swapIn E)) = icm f := by
  induction l with
  | nil => rfl
  | cons T l ih => rw [← ih]; exact icm_swapIn T fun E => f (l.foldl Cipher.swapIn E)

theorem foldl_reverse (l : List (Triple κ n)) (E : Cipher κ n) :
    l.reverse.foldl Cipher.swapIn (l.foldl Cipher.swapIn E) = E := by
  induction l generalizing E with
  | nil => rfl
  | cons T l ih => simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, swapIn_swapIn]

theorem pot_foldl {l : List (Triple κ n)} (h : ∀ T ∈ l, Miss R T) (Φ : CState κ n d) :
    pot R (fun E => Φ (l.foldl Cipher.swapIn E)) = pot R Φ := by
  induction l with
  | nil => rfl
  | cons T l ih =>
    rw [← ih fun T e => h T (List.mem_cons_of_mem _ e)]
    exact pot_swap (Ψ := fun E => Φ (l.foldl Cipher.swapIn E)) (h T List.mem_cons_self)

theorem lsum_index {α : Type} (l : List α) {b : Nat} (h : l.length ≤ b) (g : α → Rat) :
    lsum l g = lsum (List.range b) fun i => (l[i]?).elim 0 g := by
  induction l generalizing b with
  | nil => simp [lsum_zero]
  | cons a l ih =>
    cases b with
    | zero => simp at h
    | succ b => rw [H3.lsum_range_succ, lsum_cons, ih (b := b) (by simpa using h)]; simp

theorem moved_nonneg (T : Triple κ n) (Φ : CState κ n d) : 0 ≤ moved T Φ := expect_nonneg _ fun _ => qnorm_nonneg _

theorem qf_move {K : QState d → Rat} (hK : QF K) (ψ χ : QState d) : Tri (K ψ) (K χ) 1 (qnorm (qsub χ ψ)) := by
  have t := hK.tri χ fun w => -(qsub χ ψ w)
  rw [show qadd χ (fun w => -(qsub χ ψ w)) = ψ from funext fun w => by simp only [qadd, qsub]; grind, hK.neg] at t
  exact tri_weak t Rat.le_refl (hK.le _)

/-- One list of transpositions. -/
theorem good_step {F G : Cont κ n d} {j b : Nat} {X Y : Rat} (hF : ∀ E, QF (F E)) (hG : ∀ E ψ, 0 ≤ G E ψ)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : Good A (j * X) (j * Y) R F G) {l : List (Triple κ n)} (hl : l.length ≤ b)
    (Φ : CState κ n d) :
    Tri (icm fun E => F E (Φ E))
      (icm (fun E => G (l.foldl Cipher.swapIn E) (Φ E)) + A * nn Φ + lsum l (fun T => ind (¬Miss R T)) * nn Φ) 1
      ((j + 1 : Nat) * (b * lsum l (fun T => ind (Miss R T) * moved T Φ) + (X * pot R Φ + Y * nn Φ))) := by
  have n0 := nn_nonneg Φ
  have g0 : 0 ≤ icm fun E => G (l.foldl Cipher.swapIn E) (Φ E) := expect_nonneg _ fun _ => hG _ _
  have a0 := mul_nn hA n0
  have s0 : 0 ≤ lsum l (fun T => ind (Miss R T) * moved T Φ) :=
    lsum_nonneg fun T _ => mul_nn (ind_nonneg _) (moved_nonneg _ _)
  have m0 := mul_nn (Rat.natCast_nonneg (a := b)) s0
  have x0 := mul_nn hX (pot_nonneg (R := R) (Ψ := Φ))
  have y0 := mul_nn hY n0
  have i0 : 0 ≤ lsum l (fun T => ind (¬Miss R T)) := lsum_nonneg fun T _ => ind_nonneg _
  have i1 := mul_nn i0 n0
  by_cases e : ∀ T ∈ l, Miss R T
  · let Φ' : CState κ n d := fun E => Φ (l.reverse.foldl Cipher.swapIn E)
    have t1 : Tri (icm fun E => F E (Φ E)) (icm fun E => F E (Φ' E)) 1 (dist Φ' Φ) :=
      Tri.expect _ fun E => qf_move (hF E) _ _
    have d1 : dist Φ' Φ ≤ b * lsum l (fun T => ind (Miss R T) * moved T Φ) := by
      refine Rat.le_trans (dist_foldl l.reverse) ?_
      rw [lsum_perm (List.reverse_perm l), List.length_reverse,
        lsum_congr (g := fun T => ind (Miss R T) * moved T Φ) fun T m => by rw [ind_true (e T m), Rat.one_mul]]
      exact mul_le_r (Rat.natCast_le_natCast.2 hl) s0
    have t2 := h Φ'
    have e1 : nn Φ' = nn Φ := icm_foldl l.reverse fun E => qnorm (Φ E)
    have e2 : pot R Φ' = pot R Φ := pot_foldl (fun T m => e T (List.mem_reverse.1 m)) Φ
    have e3 : icm (fun E => G E (Φ' E)) = icm fun E => G (l.foldl Cipher.swapIn E) (Φ E) := by
      rw [← icm_foldl l]; simp only [Φ', foldl_reverse]
    rw [e1, e2, e3] at t2
    exact (H3.tri_cs1 (n := j) (M := X * pot R Φ + Y * nn Φ) (tri_weak t1 Rat.le_refl d1)
      (tri_weak t2 Rat.le_refl (by grind)) m0 (by grind) (by grind)).right (by grind)
  · have i2 : 1 ≤ lsum l (fun T => ind (¬Miss R T)) := by
      obtain ⟨T, m, k⟩ : ∃ T ∈ l, ¬Miss R T := by simpa using e
      have := le_lsum_of_mem (f := fun T => ind (¬Miss R T)) (fun T _ => ind_nonneg _) m
      rwa [ind_true k] at this
    have i3 := mul_le_r i2 n0
    have f1 : icm (fun E => F E (Φ E)) ≤ nn Φ := expect_mono _ fun E => (hF E).le _
    exact Tri.of_le' (by grind) (by grind) (mul_nn Rat.natCast_nonneg (by grind))

/-- One call in resampled mode. -/
theorem Good.call {Ω : Type} (μ : Prog Sig.empty Ω) (l : Ω → List (Triple κ n)) {F G : Ω → Cont κ n d} {j b ρ : Nat}
    {X Y K : Rat} (hF : ∀ ω E, QF (F ω E)) (hG : ∀ ω E ψ, 0 ≤ G ω E ψ) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (h : All (fun ω => (l ω).length ≤ b ∧ Good A (j * X) (j * Y) R (F ω) (G ω)) μ) (hR : R.length ≤ ρ)
    (hp : ∀ (i : Nat) T, μ.expect (fun ω => ind ((l ω)[i]? = some T)) ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n)) :
    Good (A + b * (2 * K * ρ / (2 ^ κ * 2 ^ n))) ((j + 1 : Nat) * (X + b * b * K)) ((j + 1 : Nat) * Y) R
      (fun E ψ => μ.expect fun ω => F ω E ψ) fun E ψ => μ.expect fun ω => G ω ((l ω).foldl Cipher.swapIn E) ψ := by
  intro Φ t ht
  have n0 := nn_nonneg Φ
  have key := expect_mono_on h fun ω k => good_step (hF ω) (hG ω) hA hX hY k.2 k.1 Φ t ht
  have b1 : μ.expect (fun ω => lsum (l ω) fun T => ind (Miss R T) * moved T Φ) ≤ b * (K * pot R Φ) := by
    rw [expect_congr_on h fun ω k => lsum_index (l ω) k.1 _, expect_lsum]
    simpa using lsum_le_length_mul (l := List.range b) fun i _ => (expect_moved (R := R) (Ψ := Φ) μ (fun ω => (l ω)[i]?) (hp i)).1
  have b2 : μ.expect (fun ω => lsum (l ω) fun T => ind (¬Miss R T)) ≤ b * (2 * K * ρ / (2 ^ κ * 2 ^ n)) := by
    rw [expect_congr_on h fun ω k => lsum_index (l ω) k.1 _, expect_lsum]
    have p : (0 : Rat) ≤ 2 ^ κ * 2 ^ n := mul_nn (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg (by decide))
    have q : 2 * K * R.length / (2 ^ κ * 2 ^ n) ≤ 2 * K * ρ / (2 ^ κ * 2 ^ n) :=
      div_le_div_right' p (mul_le_l (Rat.natCast_le_natCast.2 hR) (by grind))
    simpa using lsum_le_length_mul (l := List.range b) fun i _ =>
      Rat.le_trans (expect_moved (R := R) (Ψ := Φ) μ (fun ω => (l ω)[i]?) (hp i)).2 q
  simp only [expect_add, expect_mul_left, expect_const, Rat.mul_comm _ (nn Φ)] at key
  unfold icm at key ⊢
  rw [expect_comm, expect_comm (idealCipher κ n)]
  refine Rat.le_trans key ?_
  have c1 := mul_le_l (mul_le_l b2 n0) (show 0 ≤ 1 + t by grind)
  have c2 := mul_le_l (mul_le_l (mul_le_l b1 (Rat.natCast_nonneg (a := b))) (Rat.natCast_nonneg (a := j + 1)))
    (show 0 ≤ 1 + 1 / t by have := one_div_pos ht; grind)
  grind

end Faest.QI.MuA
