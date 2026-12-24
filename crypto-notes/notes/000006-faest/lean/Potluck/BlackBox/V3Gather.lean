import Potluck.BlackBox.V3Pure
/-! Signing one message until `N` values of `ρ` have occurred gives `N` uniform choices of coins. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
variable {C : Ctx} {α : Type}

def gather (pt : C.Key → Query) (st : Seeds C → Bits) : (fuel need : Nat) → List (Seeds C) → Prog C.O (Option (List (Seeds C)))
  | _, 0, L => .pure (some L)
  | 0, _ + 1, _ => .pure none
  | fuel + 1, need + 1, L => (bits C.P.lam).bind fun rho => (ask (S := C.O) (pt rho)).bind fun a =>
    if seedsOf a ∈ L then gather pt st fuel (need + 1) L
    else if st (seedsOf a) ∈ L.map st then .pure none else gather pt st fuel need (L ++ [seedsOf a])

theorem avg_cons [Enum α] (n) (F : List α → Rat) :
    (avg fun v : Vector α (n + 1) => F v.toList) = avg fun x => avg fun v : Vector α n => F (x :: v.toList) := by
  induction n generalizing F with
  | zero => simp [avg_vec_succ, avg_vec_zero]
  | succ n ih =>
    rw [avg_vec_succ]; simp only [Vector.toList_push]
    rw [ih fun l => avg fun a => F (l ++ [a])]
    refine avg_congr fun x => ?_
    rw [avg_vec_succ]; simp only [Vector.toList_push, List.cons_append]

theorem pow_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih h0) (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans h0 h)))

theorem pow_step {p : Rat} (hp : 0 ≤ p) (n s : Nat) : (n * p) ^ (s + 1) + p * ((n + 1 : Nat) * p) ^ s ≤ ((n + 1 : Nat) * p) ^ (s + 1) := by
  have h0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hp
  have e : (n + 1 : Nat) * p = n * p + p := by simp [Rat.add_mul]
  rw [e]; clear e
  generalize (n : Rat) * p = x at *
  have := Rat.mul_le_mul_of_nonneg_right (pow_mono h0 (b := x + p) (by grind) s) h0
  rw [Rat.pow_succ, Rat.pow_succ, Rat.mul_add, Rat.mul_comm p]
  exact Rat.add_le_add_right.2 this

theorem le_add_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a ≤ b + c := by grind
theorem le_add_l {a b c : Rat} (h : a ≤ c) (hb : 0 ≤ b) : a ≤ b + c := by grind

theorem share_nonneg (N k : Nat) : (0 : Rat) ≤ N / 2 ^ k := by
  simpa [Rat.div_def] using div_le_div_right' (Single.Detach.two_pow_nonneg k) (Rat.natCast_nonneg (a := N))

theorem gather_le (hP : Ctx.ParamsOK C.P) {pt : C.Key → Query} (inj : ∀ a b, pt a = pt b → a = b) {st : Seeds C → Bits}
    {G : List (Seeds C) → Rat} {F} (N : Nat) (G0 : ∀ L, 0 ≤ G L) (Gz : ∀ L, ¬ (L.map st).Nodup → G L = 0) (F0 : ∀ r, 0 ≤ F r)
    (h : ∀ L d, (∀ x ∈ d, ∃ rho, x.1 = pt rho) → G L ≤ F (some L, d)) (fuel : Nat) :
    ∀ n L (R : List C.Key) (d : Cache C.P.M), R.length + n ≤ N → (∀ x ∈ d, ∃ rho ∈ R, x.1 = pt rho ∧ seedsOf x.2 ∈ L) →
      (avg fun v : Vector _ n => G (L ++ v.toList)) ≤ wp (gather pt st fuel n L) d F
        + (n * ((N : Rat) / 2 ^ C.P.lam)) ^ (fuel + 1 - n) * avg fun v : Vector _ n => G (L ++ v.toList) := by
  have p0 := share_nonneg N C.P.lam
  have d0 (n s : Nat) := Rat.pow_nonneg (n := s) (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) p0)
  have a0 n L : 0 ≤ avg fun v : Vector _ n => G (L ++ v.toList) := avg_nonneg fun _ => G0 _
  induction fuel using Nat.strongRecOn with | ind fuel ih => ?_
  intro n L R d hR hd
  by_cases hf : fuel < n
  · rw [show fuel + 1 - n = 0 by omega, Rat.pow_zero, Rat.one_mul]; exact le_add_l Rat.le_refl (wp_nonneg _ _ F0)
  cases n with
  | zero =>
    refine le_add_r ?_ (Rat.mul_nonneg (d0 _ _) (a0 _ _))
    rw [avg_vec_zero, gather, wp_pure]
    simpa using h L d fun x hx => (hd x hx).imp fun _ h => h.2.1
  | succ n =>
  obtain ⟨s, rfl⟩ : ∃ s, fuel = n + s + 1 := ⟨fuel - n - 1, by omega⟩
  have old := ih (n + s) (by omega) (n + 1) L R d hR hd
  have new := ih (n + s) (by omega) n
  rw [show n + s + 1 - (n + 1) = s by omega] at old
  rw [show n + s + 1 - n = s + 1 by omega] at new
  rw [show n + s + 1 + 1 - (n + 1) = s + 1 by omega]
  have hit : avg (fun rho : C.Key => ind (rho ∈ R)) ≤ (N : Rat) / 2 ^ C.P.lam :=
    Rat.le_trans (by simpa using avg_ind_setWidth_mem (Nat.le_refl _) R)
      (div_le_div_right' (Single.Detach.two_pow_nonneg _) (Rat.natCast_le_natCast.2 (show R.length ≤ N by omega)))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right hit (d0 _ _))) (pow_step p0 n s)) (a0 _ _)))
  have x0 := d0 n (s + 1)
  have y0 := d0 (n + 1) s
  clear ih d0 hit
  generalize (n * ((N : Rat) / 2 ^ C.P.lam)) ^ (s + 1) = δ₀ at *
  generalize ((n + 1 : Nat) * ((N : Rat) / 2 ^ C.P.lam)) ^ s = δ₁ at *
  rw [gather, wp_bind, wp_bits, ← avg_mul_right, ← avg_const (α := C.Key) δ₀, ← avg_add, ← avg_mul_right, ← avg_add]
  refine le_avg fun rho => ?_
  dsimp only
  rw [wp_bind, Rat.add_mul]
  cases e : d.lookup (pt rho) with
  | some a =>
    obtain ⟨r, hr, e1, e2⟩ := hd _ (mem_of_lookup e)
    obtain rfl := inj _ _ e1
    rw [wp_ask_hit e, ite_eq_left e2, ind_true hr, Rat.one_mul]
    exact Rat.le_trans old (Rat.add_le_add_left.2 (le_add_l Rat.le_refl (Rat.mul_nonneg x0 (a0 _ _))))
  | none =>
    rw [wp_ask_miss e, ← Rat.add_assoc]
    refine le_add_r ?_ (Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) y0) (a0 _ _))
    have := hP.lam_ge
    have reg : Reg (seedsOf (C := C)) := (Reg.extract2 (m := C.P.lam + 128) 0 C.P.lam C.P.lam 128 (by omega) (by omega)).comp
      (Reg.setWidth (m := C.P.M) (by unfold Params.M; omega))
    rw [avg_cons n fun l => G (L ++ l), ← reg, ← avg_mul_left, ← avg_add]
    refine avg_mono fun a => ?_
    dsimp only
    by_cases m : st (seedsOf a) ∈ L.map st
    · rw [avg_congr fun v : Vector _ n => Gz (L ++ seedsOf a :: v.toList) fun nd => by
        rw [List.map_append] at nd; exact (List.nodup_append.1 nd).2.2 _ m _ List.mem_cons_self rfl, avg_zero, Rat.mul_zero, Rat.add_zero]
      exact wp_nonneg _ _ F0
    rw [ite_eq_right fun x => m (List.mem_map_of_mem x), ite_eq_right m]
    simpa only [List.append_assoc, List.singleton_append] using new (L ++ [seedsOf a]) (rho :: R) ((pt rho, a) :: d)
      (by rw [List.length_cons]; omega) (List.forall_mem_cons.2 ⟨⟨rho, List.mem_cons_self, rfl, by simp⟩,
        fun x hx => (hd x hx).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2.1, List.mem_append_left _ h.2.2⟩⟩)

/-- More than `N` of `2N` values of `ρ` repeat. -/
theorem repeats_le (hP : Ctx.ParamsOK C.P) {N : Nat} (h1 : N ≠ 0) (hN : N ≤ 2 ^ 63) :
    (N * ((N : Rat) / 2 ^ C.P.lam)) ^ (2 * N + 1 - N) ≤ (N * N : Nat) * unit C := by
  have x0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := N)) (share_nonneg N C.P.lam)
  have u0 := share_nonneg 1 C.P.lam
  have le : 4 * (N * N) ≤ 2 ^ C.P.lam := by
    have := Nat.mul_le_mul hN hN; have := Nat.pow_le_pow_right (n := 2) (by decide) hP.lam_ge; omega
  have inv : (2 : Rat) ^ C.P.lam * (2 ^ C.P.lam)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  have un : unit C = (2 ^ C.P.lam)⁻¹ * (2 ^ C.P.lam)⁻¹ := by
    rw [unit, Nat.two_mul, Lean.Grind.Semiring.pow_add, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
  have x4 : 4 * (N * ((N : Rat) / 2 ^ C.P.lam)) ≤ 1 := by
    simpa [Rat.div_def, inv, Rat.mul_assoc] using Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 le) u0
  have sq : (N * ((N : Rat) / 2 ^ C.P.lam)) * (N * ((N : Rat) / 2 ^ C.P.lam)) = (N * N : Nat) * ((N * N : Nat) * unit C) := by
    rw [un, Rat.div_def, Rat.natCast_mul]; generalize ((2 : Rat) ^ C.P.lam)⁻¹ = u; generalize (N : Rat) = y
    clear x4 un inv le u0 x0; grind
  generalize N * ((N : Rat) / 2 ^ C.P.lam) = x at x0 x4 sq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1
  have small (n : Nat) : x ^ n * (4 ^ n : Nat) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Rat.mul_le_mul_of_nonneg_right ih (Rat.mul_nonneg (a := 4) (by decide) x0)
      rw [Rat.pow_succ, Nat.pow_succ, Rat.natCast_mul]
      generalize x ^ n = a at this; generalize ((4 ^ n : Nat) : Rat) = b at this
      clear ih sq un inv le u0; grind
  have four : (n + 1) * (n + 1) ≤ 4 ^ n := by
    rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]; exact Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  rw [show 2 * (n + 1) + 1 - (n + 1) = n + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc, sq, ← Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 four) (Rat.pow_nonneg x0)) (small n))
    (Rat.mul_nonneg Rat.natCast_nonneg unit_nonneg)) (by rw [Rat.one_mul]; exact Rat.le_refl)

end Faest.BlackBox.V3
