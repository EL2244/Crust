import NistP.Models.P521Avx2.Mul2
/-!
# P-521 in AVX2 lanes, variable time: four multiples of half the length

27 windows for each of two points, with the digits of `G` and of `2 ^ 260 G` added; a 28th place is idle.  The number whose bits are
read has four fields of 270 bits: the signs of `k₀` and `k₁`, and `l`, `h` for the odd numbers `2 l + 1`, `2 h + 1`.
Nothing is said about when `Z ≠ 0`.
-/
set_option exponentiation.threshold 1100

namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Sched Finset

def laneHalf (τ : Bool) (r j : Nat) : Lane :=
  ⟨bitVars (270 * r + 10 * j) 10, fixedLook τ (2 ^ (260 * r)) 2 (540 + 270 * r) 27 j, 0⟩

/-- The idle place reads the stored point of the lowest window again. -/
def idle (τ : Bool) (r : Nat) : Lane := { laneHalf τ r 0 with signs := List.replicate 9 .zero ++ [.one] }

/-- Points 0 and 1 have the coordinates `p`, expressions in the `n` inputs; point 2 is `G`. -/
def halfSpec (n : Nat) (p : List Expr) (init : List Pat) (τ : Bool) : Link.Spec where
  nArg := n
  nOut := 3
  nPt := 3
  abs := true
  looks := (List.range 27).flatMap (fun j => laneLooks 0 (laneHalf τ 0 j)) ++
    ((List.range 27).flatMap (fun j => laneLooks 1 (laneHalf τ 1 j)) ++ (laneLooks 0 (idle τ 0) ++ laneLooks 1 (idle τ 1)))
  pre := { rep := Id.aff, pt := [(1, 0)], args := [at' p 0, at' p 1] } ::
    { rep := Id.aff, pt := [(1, 1)], args := [at' p 2, at' p 3] } :: { rep := 7, pt := [(1, 2)] } :: init
  forbid := [[(1, 0)], [(1, 1)]]
  post := [{ rep := Id.jac, pt := weights 3 27 ++ weights 84 27, args := vars n 3 }]

def halfLast (τ : Bool) : List Act := ActM.build 0 do
  let lanes := fun r => (List.range 27).reverse.map (laneHalf τ r) ++ [idle τ r]
  let (e₀, f₀, _) ← windows 0 (lanes 0)
  let (e₁, f₁, _) ← windows 1 (lanes 1)
  let g ← times (.smul 2 f₀) f₁
  let p ← e₀.mapM (lifted · f₀ (.smul 2 f₁) g)
  let q ← e₁.mapM (lifted · f₁ (.smul 2 f₀) g)
  let (e, _, F) ← level g (p.zip q)
  ladder true F (e.take 27) []
  spread
  ladder false F (e.take 27) []

def halfCheck (free n : Nat) (p : List Expr) (c : Code) (τ : Bool) : Bool :=
  check (halfSpec n p c.init τ) free c
    (ActM.build n do tablesOf 0 (at' p 0) (at' p 1); tablesOf 1 (at' p 2) (at' p 3)) (halfLast τ)

def halfX (k₀ k₁ l h : Nat) : Nat := k₀ / 2 + 2 ^ 269 + 2 ^ 270 * (k₁ / 2 + 2 ^ 269 + 2 ^ 270 * (l + 2 ^ 270 * h))

theorem lanes_sum {x : Nat} {P : List P521.Point} (τ : Bool) (r : Nat) :
    ∑ j ∈ range 27, (1024 : ℤ) ^ j • ((laneLooks r (laneHalf τ r j)).map (Look.val x P)).sum =
      (2 * (x / 2 ^ (270 * r) % 1024 ^ 27 : ℕ) + 1 - 1024 ^ 27 : ℤ) • P.getD r 0 +
        (2 ^ (260 * r) * sgn τ * (2 * (x / 2 ^ (540 + 270 * r) % 1024 ^ 27 : ℕ) + 1)) • P.getD 2 0 := by
  simp only [laneHalf, lane_val, zsmul_add, sum_add_distrib, fixed_sum τ _ 2 _ 26, smul_smul, ← sum_smul]
  rw [← sum_ten x (270 * r) 27]; rfl

/-- For any list of steps and any rules for its stages: under the hypotheses of `mul2_sound`, with this check, for odd
`k₀, k₁ < 2 ^ 270`, `l, h < 2 ^ 270` and finite points `P₀, P₁` the result has `Z = 0` or is
`k₀ P₀ + k₁ P₁ ± ((2 l + 1) G + (2 h + 1) 2 ^ 260 G)` in Jacobian coordinates, with the minus sign if `τ`. -/
theorem half_sound {free pick n : Nat} {p : List Expr} {c : Code} {extra : List Rule} {τ : Bool} {k₀ k₁ l h : Nat}
    (o₀ : k₀ % 2 = 1 ∧ k₀ < 2 ^ 270) (o₁ : k₁ % 2 = 1 ∧ k₁ < 2 ^ 270) (hl : l < 2 ^ 270) (hh : h < 2 ^ 270)
    (ok : halfCheck free n p c τ = true) (he : c.extra = own free pick ++ extra)
    (hf : pick ≠ free ∧ ∀ id sp, .real id sp ∈ extra → id ≠ free) {rest} {R : Rel}
    (hp : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b) (hs : ∀ a b, R pick a b → PickRel a b)
    (hx : ∀ r ∈ extra, r.Sound (interp (entries P521.G ++ more rest)) (halfX k₀ k₁ l h) R)
    {a : List P521.F} (ha : a.length = n) {P₀ P₁ : P521.Point} {X Y Z : P521.F}
    (h₀ : IsAff P₀ ((at' p 0).eval a) ((at' p 1).eval a)) (h₁ : IsAff P₁ ((at' p 2).eval a) ((at' p 3).eval a))
    (init : ∀ f ∈ c.init, ∀ E, f.Holds (interp (entries P521.G ++ more rest)) (halfX k₀ k₁ l h) E a)
    (hR : Arith.Net.Rel R c.steps c.res a [X, Y, Z]) (hz : Z ≠ 0) :
    Rep.jac (k₀ • P₀ + k₁ • P₁ + sgn τ • ((2 * l + 1) • P521.G + (2 * h + 1) • (2 : ℤ) ^ 260 • P521.G)) X Y Z := by
  have hX : halfX k₀ k₁ l h = k₀ / 2 + 2 ^ 269 + 2 ^ 270 * (k₁ / 2 + 2 ^ 269 + 2 ^ 270 * (l + 2 ^ 270 * h)) := rfl
  generalize halfX k₀ k₁ l h = x at *
  obtain ⟨g, hg, q⟩ := check_sound ok he rfl hf hp hs hx a [] _ [P₀, P₁, P521.G] x ha rfl rfl rfl (fun _ => rfl) ⟨hR, hz⟩
    (by
      rw [List.append_nil]
      exact List.forall_mem_cons.2 ⟨⟨_, _, by rw [eval_single, one_smul]; exact h₀, rfl, rfl⟩,
        List.forall_mem_cons.2 ⟨⟨_, _, by rw [eval_single, one_smul]; exact h₁, rfl, rfl⟩,
        List.forall_mem_cons.2 ⟨(eval_single ..).trans (one_smul ..), fun f hf => init f hf _⟩⟩⟩)
    (List.forall_iff_forall_mem.1 ⟨by show Lin.eval _ _ ≠ 0; rw [eval_single, one_smul]; exact h₀.ne_zero,
      by show Lin.eval _ _ ≠ 0; rw [eval_single, one_smul]; exact h₁.ne_zero⟩)
  obtain rfl := List.length_eq_zero_iff.1 hg
  have q := Has.elim (I := interp (entries P521.G ++ more rest)) (e := E.jac P521) rfl (q _ (List.mem_singleton_self _)) rfl
    (l' := [X, Y, Z]) (by
    subst ha; simp [vars, List.range', Expr.eval, List.getD_eq_getElem?_getD, Nat.add_assoc])
  change Rep.jac (Lin.eval _ (weights 3 27 ++ weights 84 27)) X Y Z at q
  let f := fun r j => (laneLooks r (laneHalf τ r j)).map (Look.val x [P₀, P₁, P521.G])
  have e₀ := fun r => eval_weights (f 0) (fun _ => rfl) [P₀, P₁, P521.G] r 27 le_rfl
  have e₁ := fun r => eval_weights (f 1) (fun _ => rfl) ([P₀, P₁, P521.G] ++ (List.range 27).flatMap (f 0)) r 27 le_rfl
  simp only [halfSpec, List.map_append, List.map_flatMap] at q
  rw [eval_append, show Lin.eval _ (weights 3 27) = _ from e₀ _, ← List.append_assoc,
    show Lin.eval _ (weights 84 27) = _ from e₁ _, lanes_sum, lanes_sum] at q
  have p0 : (1024 : ℕ) ^ 27 = 2 ^ 270 ∧ (2 : ℕ) ^ 270 = 2 * 2 ^ 269 ∧ (2 : ℕ) ^ (540 + 270 * 0) = 2 ^ 270 * 2 ^ 270 ∧
      (2 : ℕ) ^ (540 + 270 * 1) = 2 ^ 270 * 2 ^ 270 * 2 ^ 270 := by decide +kernel
  have p3 : (1024 : ℤ) ^ 27 = 2 * ((2 ^ 269 : ℕ) : ℤ) := by exact_mod_cast p0.1.trans p0.2.1
  have cut : ∀ u w : ℕ, u < 2 ^ 270 → (u + 2 ^ 270 * w) % 2 ^ 270 = u ∧ (u + 2 ^ 270 * w) / 2 ^ 270 = w := fun u w hu =>
    ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu],
      by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu, Nat.zero_add]⟩
  have b₀ : k₀ / 2 + 2 ^ 269 < 2 ^ 270 := by omega
  have b₁ : k₁ / 2 + 2 ^ 269 < 2 ^ 270 := by omega
  rw [p0.2.2.1, p0.2.2.2, p0.1, p3, hX, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one] at q
  simp only [← Nat.div_div_eq_div_mul, (cut _ _ b₀).1, (cut _ _ b₀).2, (cut _ _ b₁).1, (cut _ _ b₁).2, (cut _ _ hl).1,
    (cut _ _ hl).2, Nat.mod_eq_of_lt hh] at q
  convert q using 1
  have k : (k₀ : ℤ) = 2 * (k₀ / 2 : ℕ) + 1 ∧ (k₁ : ℤ) = 2 * (k₁ / 2 : ℕ) + 1 := by omega
  simp only [← natCast_zsmul, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_add, Nat.cast_mul]
  rw [k.1, k.2]
  generalize (2 : ℤ) ^ 260 = B
  generalize ((2 ^ 269 : ℕ) : ℤ) = t
  module

end NistP.Models.P521Avx2.Vt
