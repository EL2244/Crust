import Refine.Yedoma.Statement.Lines
/-! # The rows of a code: their range, their residues, and the model's matrix -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines (num factors circulant)

namespace Code
/-- One factor of the chain, on values and on bounds. -/
def times {R : Type} [CommRing R] (size n : ℕ) (u : ℕ → R) (e : ℕ × Bool) : ℕ → R :=
  if e.2 then u - turn size n e.1 u else u + turn size n e.1 u
def grown (x : ℕ × ℕ) (e : ℕ × Bool) : ℕ × ℕ := let full := 2 ^ x.1.size - 1; if e.2 then (x.1 + full, full) else (2 * x.1, 2 * x.2)
/-- The values u plus the offset lie between zero and the bound. -/
def Within (u : ℕ → ℤ) (x : ℕ × ℕ) : Prop := ∀ l, 0 ≤ u l + x.2 ∧ u l + x.2 ≤ x.1

theorem Within.times {u x} (h : Within u x) (size n e) : Within (times size n u e) (grown x e) := by
  intro l
  have a := h l
  have b := h ((l + n - n / size * (e.1 % size)) % n)
  have c : x.1 < 2 ^ x.1.size := Nat.lt_size_self _
  unfold Code.times grown
  generalize 2 ^ x.1.size = p at *
  cases e.2 <;> simp only [Bool.false_eq_true, if_false, if_true, Pi.add_apply, Pi.sub_apply, turn] <;> omega
theorem Within.fold {u x} (h : Within u x) (size n) (l : List (ℕ × Bool)) : Within (l.foldl (Code.times size n) u) (l.foldl grown x) := by
  induction l generalizing u x with
  | nil => exact h
  | cons e l ih => exact ih (h.times size n e)

/-- **A row plus the offset lies in [0, top]**, for numbers under 2^width. -/
theorem row_range (k : Code) (n width : ℕ) (x : ℕ → ℕ → ℤ) (hx : ∀ w i, 0 ≤ x w i ∧ x w i < 2 ^ width) (l : ℕ) :
    0 ≤ k.row n x l + k.offset width ∧ k.row n x l + k.offset width ≤ k.top width := by
  have p : 0 < 2 ^ width := Nat.two_pow_pos _
  have d : ((2 ^ width - 1 : ℕ) : ℤ) = 2 ^ width - 1 := by push_cast [Nat.cast_sub p]; rfl
  cases k with
  | leaders f =>
    simp only [row, offset, top, Finset.sum_apply, Nat.cast_zero, add_zero]
    refine ⟨Finset.sum_nonneg fun w _ => (hx w l).1, ?_⟩
    calc _ ≤ ∑ _w ∈ Finset.range (f + 1), ((2 : ℤ) ^ width - 1) := Finset.sum_le_sum fun w _ => by have := (hx w l).2; omega
      _ = _ := by simp [d, mul_sub]
  | circulant c =>
    have start : Within (x 1 + c.third.elim 0 (turn c.size n · (x 2))) ((2 ^ width - 1) * 2 ^ c.third.isSome.toNat, 0) := by
      intro i
      have a := hx 1 i
      cases c.third with
      | none => simp [d]; omega
      | some r =>
        have b := hx 2 ((i + n - n / c.size * (r % c.size)) % n)
        simp [d, turn]; omega
    have h := start.fold c.size n c.factors ((l + n - n / c.size * (c.shift % c.size)) % n)
    have a := hx 0 l
    change 0 ≤ x 0 l + _ + ((chain width c).2 : ℤ) ∧ x 0 l + _ + ((chain width c).2 : ℤ) ≤ ((2 ^ width - 1 + (chain width c).1 : ℕ) : ℤ)
    change 0 ≤ _ + ((chain width c).2 : ℤ) ∧ _ + ((chain width c).2 : ℤ) ≤ ((chain width c).1 : ℤ) at h
    push_cast [d]
    unfold times at h
    simp only [turn] at h ⊢
    omega

/-- A map of rings passes through the rows. -/
theorem row_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : Code) (n : ℕ) (x : ℕ → ℕ → R) (l : ℕ) :
    f (k.row n x l) = k.row n (fun w i => f (x w i)) l := by
  cases k with
  | leaders f => simp [row, Finset.sum_apply]
  | circulant c =>
    have fold (L : List (ℕ × Bool)) (u : ℕ → R) : (fun i => f (L.foldl (times c.size n) u i)) = L.foldl (times c.size n) fun i => f (u i) := by
      induction L generalizing u with
      | nil => rfl
      | cons e L ih =>
        rw [List.foldl_cons, ih, List.foldl_cons]
        congr 1; funext i; unfold times; cases e.2 <;> simp [turn]
    change f (x 0 l + c.factors.foldl (times c.size n) _ _) = f (x 0 l) + c.factors.foldl (times c.size n) _ _
    rw [map_add, congrFun (fold _ _)]
    refine congrArg _ (congrFun (congrArg (List.foldl _ · _) (funext fun i => ?_)) _)
    cases c.third <;> simp [turn]
end Code

theorem num_lt (n : ℕ) (x : ℕ → ZMod 2) : num n x < 2 ^ n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have : (x n).val < 2 := ZMod.val_lt _
    rw [num, Finset.sum_range_succ, pow_succ]; unfold num at ih; nlinarith [Nat.two_pow_pos n]

namespace Reading
variable {σ W S : Type} (V : Reading σ W S) (k : Code) (n width : ℕ) (words : List (List W)) (l : ℕ)
theorem line_eq : (V.line k n width words l : ℤ) = k.row n (fun w i => (num width (V.row (words.getD w []) i) : ℤ)) l + k.offset width :=
  Int.toNat_of_nonneg (k.row_range n width _ (fun _ _ => ⟨by positivity, by exact_mod_cast num_lt _ _⟩) l).1
theorem line_le : V.line k n width words l ≤ k.top width := by
  have := (k.row_range n width (fun w i => (num width (V.row (words.getD w []) i) : ℤ))
    (fun _ _ => ⟨by positivity, by exact_mod_cast num_lt _ _⟩) l).2
  rw [← line_eq] at this
  exact_mod_cast this
end Reading

theorem Proof.linesTie : LinesTie := by
  intro σ W S V k n width words l m _ _ _
  have := congrArg (Int.castRingHom (ZMod m)) (V.line_eq k n width words l)
  rw [map_add, Code.row_map] at this
  simpa using this

/-! ## The model's matrix -/
section Model
variable {M : ℕ} [NeZero M] {G g : ℕ}
/-- Line i of group g. -/
def lineOf (G g : ℕ) (v : ℕ → ℤ) (i : ZMod M) : ℤ := v (i.val * G + g)

theorem lineOf_turn (hg : g < G) (e : ℕ) (v : ℕ → ℤ) (i : ZMod M) : lineOf G g (Code.turn M (M * G) e v) i = lineOf G g v (i - (e : ZMod M)) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have he : e % M < M := Nat.mod_lt _ hM
  have val : (i - e : ZMod M).val = (i.val + (M - e % M)) % M := by
    have : (i - e : ZMod M) = ((i.val + (M - e % M) : ℕ) : ZMod M) := by
      push_cast [Nat.cast_sub he.le]; simp; ring
    rw [this, ZMod.val_natCast]
  unfold lineOf Code.turn
  congr 1
  rw [val, Nat.mul_div_cancel_left _ hM]
  have : i.val * G + g + M * G - G * (e % M) = (i.val + (M - e % M)) * G + g := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he.le
    rw [show M - e % M = d by omega]
    have : M * G = G * (e % M) + d * G := by
      calc M * G = (e % M + d) * G := by rw [← hd]
        _ = _ := by ring
    rw [this, add_mul]; omega
  rw [this]
  generalize i.val + (M - e % M) = a
  conv_lhs => rw [← Nat.div_add_mod a M]
  rw [show (M * (a / M) + a % M) * G + g = a % M * G + g + M * G * (a / M) by ring, Nat.add_mul_mod_self_left]
  refine Nat.mod_eq_of_lt ?_
  have := Nat.mod_lt a hM
  nlinarith

theorem lineOf_fold (hg : g < G) (s : ZMod M) (L : List (ℕ × Bool)) (u : ℕ → ℤ) (i : ZMod M) :
    lineOf G g (L.foldl (Code.times M (M * G)) u) (i - s) =
      ∑ j : ZMod M, factors s (L.map fun e => ((e.1 : ZMod M), if e.2 then (-1 : ℤ) else 1)) (i - j) * lineOf G g u j := by
  induction L generalizing u with
  | nil =>
    rw [Finset.sum_eq_single (i - s)]
    · simp [factors]
    · intro j _ h
      have : ¬ i - j = s := fun e => h (by rw [← e]; ring)
      simp [factors, this]
    · simp
  | cons e L ih =>
    have step (j : ZMod M) : lineOf G g (Code.times M (M * G) u e) j = lineOf G g u j + (if e.2 then -1 else 1) * lineOf G g u (j - (e.1 : ZMod M)) := by
      rw [← lineOf_turn hg]; unfold Code.times lineOf; cases e.2 <;> simp [sub_eq_add_neg]
    rw [List.foldl_cons, ih]
    simp only [step, List.map_cons, factors, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight (e.1 : ZMod M))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [show i - (j + (e.1 : ZMod M)) = i - j - (e.1 : ZMod M) by ring]; ring
end Model

theorem Proof.rowsOfModel : RowsOfModel := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro c _ G x i g hg
  obtain ⟨M, s, third, L⟩ := c
  have left : (Code.circulant ⟨M, s, third, L⟩).row (M * G) x (i.val * G + g) = lineOf G g (x 0) i +
      lineOf G g (Code.turn M (M * G) s (L.foldl (Code.times M (M * G)) (x 1 + third.elim 0 (Code.turn M (M * G) · (x 2))))) i := rfl
  have first : ∑ j : ZMod M, (if i = j then (1 : ℤ) else 0) * x 0 (j.val * G + g) = lineOf G g (x 0) i := by simp [lineOf]
  intro turns
  rw [left, lineOf_turn hg, lineOf_fold hg, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [circulant, Option.elim_none, Option.elim_some, first]
  congr 1
  cases third with
  | none =>
    change _ = ∑ u : Fin 1, _
    rw [Fin.sum_univ_one]
    simp [turns, lineOf]
  | some r =>
    have add (j : ZMod M) : lineOf G g (x 1 + Code.turn M (M * G) r (x 2)) j = lineOf G g (x 1) j + lineOf G g (x 2) (j - (r : ZMod M)) := by
      rw [← lineOf_turn hg]; rfl
    simp only [Option.elim_some, add, mul_add, Finset.sum_add_distrib]
    change _ = ∑ u : Fin 2, _
    rw [Fin.sum_univ_two]
    congr 1
    · simp [turns, lineOf]
    · rw [← Equiv.sum_comp (Equiv.addRight (r : ZMod M))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [show i - (j + (r : ZMod M)) = i - j - (r : ZMod M) by ring]; rfl

end Refine.Yedoma
