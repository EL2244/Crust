import NistP.Cores.A64P384.Select
import NistP.Models.Portable.Digits
/-!
# The recoding of the scalar
-/
set_option exponentiation.threshold 800
namespace NistP.Cores.A64P384
open Isa NistP.Word NistP.Arith NistP.Shell NistP.Cores.P384Adx

/-- The mask of an even `k`, `n - k`, and the odd one of `k` and `n - k`. -/
def oddBody : List Stmt := [
   .op (.sext 1) (.n 0) (.c 0) (.c 0), .op .xor (.n 6) (.c 0xffffffffffffffff) (.c 0),
   .op .sub (.c 0xecec196accc52973) (.n 0) (.c 0), .op (.borrow 64) (.c 0xecec196accc52973) (.n 0) (.c 0),
   .op .sbb (.c 0x581a0db248b0a77a) (.n 1) (.n 9), .op (.borrow 64) (.c 0x581a0db248b0a77a) (.n 1) (.n 9),
   .op .sbb (.c 0xc7634d81f4372ddf) (.n 2) (.n 11), .op (.borrow 64) (.c 0xc7634d81f4372ddf) (.n 2) (.n 11),
   .op .sbb (.c 0xffffffffffffffff) (.n 3) (.n 13), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 3) (.n 13),
   .op .sbb (.c 0xffffffffffffffff) (.n 4) (.n 15), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 4) (.n 15),
   .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 17), .op .eqz (.n 7) (.c 0) (.c 0),
   .op .ltu (.n 19) (.c 1) (.c 0), .op .mux (.n 20) (.n 8) (.n 0),
   .op .mux (.n 20) (.n 10) (.n 1), .op .mux (.n 20) (.n 12) (.n 2),
   .op .mux (.n 20) (.n 14) (.n 3), .op .mux (.n 20) (.n 16) (.n 4),
   .op .mux (.n 20) (.n 18) (.n 5)]

/-- Then `n + 102` in place of `n - 102`, with the other sign, and the shift. -/
def recodeFn : Fn := ⟨6, oddBody ++ [
   .op .xor (.n 21) (.c 0xecec196accc5290d) (.c 0), .op .xor (.n 22) (.c 0x581a0db248b0a77a) (.c 0),
   .op .or (.n 27) (.n 28) (.c 0), .op .xor (.n 23) (.c 0xc7634d81f4372ddf) (.c 0),
   .op .or (.n 29) (.n 30) (.c 0), .op .xor (.n 24) (.c 0xffffffffffffffff) (.c 0),
   .op .or (.n 31) (.n 32) (.c 0), .op .xor (.n 25) (.c 0xffffffffffffffff) (.c 0),
   .op .or (.n 33) (.n 34) (.c 0), .op .xor (.n 26) (.c 0xffffffffffffffff) (.c 0),
   .op .or (.n 35) (.n 36) (.c 0), .op .eqz (.n 37) (.c 0) (.c 0),
   .op .sub (.c 0) (.n 38) (.c 0), .cat [⟨.c 0, 0, 2⟩, ⟨.n 39, 2, 2⟩, ⟨.c 0, 0, 2⟩, ⟨.n 39, 6, 2⟩],
   .op .add (.n 21) (.n 40) (.c 0), .op .xor (.n 7) (.c 0xffffffffffffffff) (.c 0),
   .op .ltu (.n 38) (.c 1) (.c 0), .op .mux (.n 43) (.n 7) (.n 42),
   .cat [⟨.n 41, 1, 63⟩, ⟨.n 22, 0, 1⟩], .cat [⟨.n 22, 1, 63⟩, ⟨.n 23, 0, 1⟩],
   .cat [⟨.n 23, 1, 63⟩, ⟨.n 24, 0, 1⟩], .cat [⟨.n 24, 1, 63⟩, ⟨.n 25, 0, 1⟩],
   .cat [⟨.n 25, 1, 63⟩, ⟨.n 26, 0, 1⟩], .cat [⟨.n 26, 1, 63⟩, ⟨.c 1, 0, 1⟩]],
  [.n 45, .n 46, .n 47, .n 48, .n 49, .n 50, .n 44]⟩

/-- For the comb: the shift only, and the mask once more with the bits of `c` turned. -/
def signsFn (c : W) : Fn := ⟨6, oddBody ++ [
   .cat [⟨.n 21, 1, 63⟩, ⟨.n 22, 0, 1⟩], .cat [⟨.n 22, 1, 63⟩, ⟨.n 23, 0, 1⟩],
   .cat [⟨.n 23, 1, 63⟩, ⟨.n 24, 0, 1⟩], .cat [⟨.n 24, 1, 63⟩, ⟨.n 25, 0, 1⟩],
   .cat [⟨.n 25, 1, 63⟩, ⟨.n 26, 0, 1⟩], .cat [⟨.n 26, 1, 63⟩, ⟨.c 1, 0, 1⟩],
   .op .xor (.n 7) (.c c) (.c 0)],
  [.n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 7, .n 33]⟩

def ones (b : Bool) : W := if b then -1 else 0

theorem even_mask (a : W) : Op.eval .xor (Op.eval (.sext 1) a 0 0) 0xffffffffffffffff 0 = ones (decide (a.toNat % 2 ≠ 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h <;> simp only [Op.eval, W.sval, Nat.pow_one, h] <;> decide

theorem mux_ones (b : Bool) (x y : W) : Op.eval .mux (Op.eval .ltu (Op.eval .eqz (ones b) 0 0) 1 0) x y = if b then x else y := by
  cases b <;> rfl

theorem xor_zero {a b r : W} (h : r = Op.eval .xor a b 0) : r.toNat = 0 ↔ a.toNat = b.toNat := by
  subst h
  simp only [Op.eval]
  rw [← BitVec.toNat_eq, ← BitVec.xor_eq_zero_iff, BitVec.toNat_eq]; rfl

theorem odd_words {F : Calls} {σ : Nat → W} {r : List Stmt} (hs : Sat F σ 6 (oddBody ++ r)) (lt : wv (seg σ 0 6) < params384.n) :
    wv (seg σ 21 6) = (makeOdd params384.n (wv (seg σ 0 6))).1 ∧ σ 7 = ones (makeOdd params384.n (wv (seg σ 0 6))).2 ∧ Sat F σ 27 r := by
  simp only [oddBody, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, atom_c, atom_n, Nat.reduceAdd] at hs
  obtain ⟨s, m, d0, b0, d1, b1, d2, b2, d3, b3, d4, b4, d5, z, c, k0, k1, k2, k3, k4, k5, hr⟩ := hs
  have d0 : σ 8 = Op.eval .sbb 0xecec196accc52973 (σ 0) 0 := d0.trans (by simp [Op.eval])
  have p0 := sbb_pair d0 b0 (by decide)
  have p1 := sbb_pair d1 b1 p0.2
  have p2 := sbb_pair d2 b2 p1.2
  have p3 := sbb_pair d3 b3 p2.2
  have p4 := sbb_pair d4 b4 p3.2
  have p5 := sbb_pair d5 rfl p4.2
  rw [s, even_mask] at m
  rw [c, z, m, mux_ones] at k0 k1 k2 k3 k4 k5
  have hn : params384.n = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 := rfl
  have par : wv (seg σ 0 6) % 2 = (σ 0).toNat % 2 := by
    simp only [seg, val, Nat.reducePow]; omega
  refine ⟨?_, ?_, hr⟩
  · unfold makeOdd
    rw [par]
    by_cases h : (σ 0).toNat % 2 = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at k0 k1 k2 k3 k4 k5
      simp only [h, ite_true, seg, Nat.reduceAdd, Nat.zero_add, k0, k1, k2, k3, k4, k5]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true] at k0 k1 k2 k3 k4 k5
      have := (σ 8).isLt; have := (σ 10).isLt; have := (σ 12).isLt; have := (σ 14).isLt; have := (σ 16).isLt; have := (σ 18).isLt
      simp only [h, ite_false, seg, Nat.reduceAdd, Nat.zero_add, k0, k1, k2, k3, k4, k5, val, hn, Nat.reducePow, BitVec.reduceToNat] at *
      omega
  · rw [m, makeOdd, par]
    by_cases h : (σ 0).toNat % 2 = 1 <;> simp [h]

theorem recode_words (F : Calls) (x : List W) (lt : wv (sub x 0 6) < params384.n) :
    wv (sub (recodeFn.eval F x) 0 6) = Models.Portable.halved 384 (Models.Portable.recode params384.n (wv (sub x 0 6))).1 ∧
      (recodeFn.eval F x).getD 6 0 = ones (Models.Portable.recode params384.n (wv (sub x 0 6))).2 := by
  have hin := fun i h => recodeFn.nodes_in F x i h
  have hs := recodeFn.nodes_sat F x (by decide +kernel)
  unfold Fn.eval
  generalize recodeFn.nodes F.fn x = σ at hin hs
  have e0 : sub x 0 6 = seg σ 0 6 := seg_congr fun k hk => (hin _ (show 0 + k < 6 by omega)).symm
  rw [e0] at lt ⊢
  obtain ⟨eK, em, hs⟩ := odd_words hs lt
  rw [show Models.Portable.recode params384.n (wv (seg σ 0 6)) = avoid params384.n (params384.n - 102) (makeOdd params384.n (wv (seg σ 0 6))) from
    (ite_eq_left (by decide +kernel)).trans (by rw [show badScalar params384.n 6 = params384.n - 102 by decide +kernel])]
  generalize makeOdd params384.n (wv (seg σ 0 6)) = q at eK em
  simp only [Sat, Stmt.Sat, Stmt.width, atom_c, atom_n, Nat.reduceAdd] at hs
  obtain ⟨x0, x1, o1, x2, o2, x3, o3, x4, o4, x5, o5, z, h, d, a, m', c, m, h0, h1, h2, h3, h4, h5, -⟩ := hs
  have x0 := xor_zero x0; have x1 := xor_zero x1; have x2 := xor_zero x2; have x3 := xor_zero x3; have x4 := xor_zero x4; have x5 := xor_zero x5
  have o1 := or_zero o1; have o2 := or_zero o2; have o3 := or_zero o3; have o4 := or_zero o4; have o5 := or_zero o5
  have sh := P384Adx.shifted (half_nodes h0) (half_nodes h1) (half_nodes h2) (half_nodes h3) (half_nodes h4) (half_top h5)
  have hn : params384.n = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 := rfl
  change wv [σ 45, σ 46, σ 47, σ 48, σ 49, σ 50] = _ ∧ σ 44 = _
  have := (σ 21).isLt; have := (σ 22).isLt; have := (σ 23).isLt; have := (σ 24).isLt; have := (σ 25).isLt; have := (σ 26).isLt
  simp only [BitVec.reduceToNat] at x0 x1 x2 x3 x4 x5
  have hit : σ 37 = 0 ↔ q.1 = params384.n - 102 := by
    rw [← eK, BitVec.toNat_eq, show (0 : W).toNat = 0 from rfl, o5, o4, o3, o2, o1, x0, x1, x2, x3, x4, x5, hn]
    simp only [seg, val, Nat.reduceAdd, Nat.reducePow]
    omega
  rw [sh, avoid, Models.Portable.halved]
  by_cases e : q.1 = params384.n - 102
  · have z : σ 38 = 1 := by rw [z, hit.2 e]; rfl
    have d : σ 40 = 204 := by
      rw [d]; simp only [catEval, catNat, atom_c, atom_n, h, z]; decide
    have a : (σ 41).toNat = (σ 21).toNat + 204 := by
      have := x0.1 (o1.1 (o2.1 (o3.1 (o4.1 (o5.1 (congrArg BitVec.toNat (hit.2 e))).1).1).1).1).1
      rw [a, d]; simp only [Op.eval, BitVec.toNat_add, BitVec.reduceToNat]; omega
    rw [ite_eq_left e]
    refine ⟨?_, by rw [m, c, z, m', em]; cases q.2 <;> rfl⟩
    rw [e, hn] at eK
    simp only [seg, val, Nat.reduceAdd, Nat.reducePow, hn, a] at eK ⊢
    omega
  · have z : σ 38 = 0 := by
      rw [z]; simp only [Op.eval, mt hit.1 e]; rfl
    have d : σ 40 = 0 := by
      rw [d]; simp only [catEval, catNat, atom_c, atom_n, h, z]; decide
    have a : σ 41 = σ 21 := by rw [a, d]; simp [Op.eval]
    rw [ite_eq_right e, a, ← eK]
    exact ⟨rfl, by rw [m, c, z, em]; rfl⟩

theorem signs_words (F : Calls) (c : W) (x : List W) (lt : wv (sub x 0 6) < params384.n) :
    wv (sub ((signsFn c).eval F x) 0 6) = Models.Portable.halved 384 (makeOdd params384.n (wv (sub x 0 6))).1 ∧
      ((signsFn c).eval F x).getD 6 0 = ones (makeOdd params384.n (wv (sub x 0 6))).2 ∧
      ((signsFn c).eval F x).getD 7 0 = ones (makeOdd params384.n (wv (sub x 0 6))).2 ^^^ c := by
  have hin := fun i h => (signsFn c).nodes_in F x i h
  have hs := (signsFn c).nodes_sat F x rfl
  unfold Fn.eval
  generalize (signsFn c).nodes F.fn x = σ at hin hs
  have e0 : sub x 0 6 = seg σ 0 6 := seg_congr fun k hk => (hin _ (show 0 + k < 6 by omega)).symm
  rw [e0] at lt ⊢
  obtain ⟨eK, em, hs⟩ := odd_words hs lt
  simp only [Sat, Stmt.Sat, Stmt.width, Nat.reduceAdd] at hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := hs
  have sh := P384Adx.shifted (half_nodes h0) (half_nodes h1) (half_nodes h2) (half_nodes h3) (half_nodes h4) (half_top h5)
  change wv [σ 27, σ 28, σ 29, σ 30, σ 31, σ 32] = _ ∧ σ 7 = _ ∧ σ 33 = _
  rw [sh, ← eK, h6, atom_n, atom_c, em]
  exact ⟨rfl, rfl, rfl⟩

/-- The recoded scalar and the sign of the result. -/
def digitsSide : Side := { words := [(6, ⟨-1, 0⟩)], sums := [canon 0], elems := [limbs 64 0 6, [(6, -1)]] }

/-- `r` gives the odd scalar and the sign. -/
def Recodes (r : Nat → Nat × Bool) (a b : List (ZMod params384.p)) : Prop :=
  (b.getD 0 0).val = Models.Portable.halved 384 (r (a.getD 0 0).val).1 ∧ b.getD 1 0 = if (r (a.getD 0 0).val).2 then 1 else 0

theorem recodes_of {g : List W → List W} {r : Nat → Nat × Bool} (hr : ∀ k < params384.n, (r k).1 ≤ params384.n + 102)
    (h : ∀ x, wv (sub x 0 6) < params384.n → wv (sub (g x) 0 6) = Models.Portable.halved 384 (r (wv (sub x 0 6))).1 ∧
      (g x).getD 6 0 = ones (r (wv (sub x 0 6))).2) :
    Meets params384.p (baseIn params384.n fmt384) digitsSide g (Recodes r) := by
  intro x hx
  have ek : (limbs 64 0 6).val [] x = (wv (sub x 0 6) : Nat) := limbs_val x (by decide) fun _ _ => rfl
  have hk := hx.2.1 _ (List.mem_singleton_self _)
  change 1 ≤ (limbs 64 0 6).val [] x ∧ (limbs 64 0 6).val [] x ≤ (params384.n : Int) - 1 at hk
  rw [ek] at hk
  have h2 : wv (sub x 0 6) < params384.n := by omega
  obtain ⟨e1, e6⟩ := h x h2
  generalize g x = y at *
  have eK : (limbs 64 0 6).val digitsSide.words y = (Models.Portable.halved 384 (r (wv (sub x 0 6))).1 : Nat) := by
    rw [limbs_val y (by decide) (by decide), e1]
  have i6 : digitsSide.words.int y 6 = if (r (wv (sub x 0 6))).2 then -1 else 0 := by
    rw [Ranges.int_lt _ _ (by decide), e6]; cases (r (wv (sub x 0 6))).2 <;> rfl
  have hl : Models.Portable.halved 384 (r (wv (sub x 0 6))).1 < params384.p := by
    have := hr _ h2
    have : (params384.n + 102) / 2 + 2 ^ 383 < params384.p := by decide +kernel
    unfold Models.Portable.halved; omega
  have ea : (((baseIn params384.n fmt384).res params384.p x).getD 0 0).val = wv (sub x 0 6) := by
    change (((limbs 64 0 6).val [] x : Int) : ZMod params384.p).val = _
    rw [ek, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) (h2.trans (by decide +kernel))]
  refine ⟨⟨?_, ?_, fun e he => (nomatch he), fun e he => (nomatch he)⟩, ?_, ?_⟩
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    change digitsSide.words.int y 6 ≤ 0
    rw [i6]; split <;> omega
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    rw [canon, eK]; change (0 : Int) ≤ _ ∧ _ ≤ (params384.p : Int) - 1; omega
  · rw [ea]
    change (((limbs 64 0 6).val digitsSide.words y : Int) : ZMod params384.p).val = _
    rw [eK, Int.cast_natCast, ZMod.val_cast_of_lt (n := params384.p) hl]
  · rw [ea]
    change ((-1 * digitsSide.words.int y 6 + 0 : Int) : ZMod params384.p) = _
    rw [i6]; cases (r (wv (sub x 0 6))).2 <;> simp

theorem makeOdd_le {k : Nat} (h : k < params384.n) : (makeOdd params384.n k).1 ≤ params384.n + 102 := by
  unfold makeOdd; split <;> simp only <;> omega

theorem recode_meets (F : Calls) :
    Meets params384.p (baseIn params384.n fmt384) digitsSide (recodeFn.eval F) (Recodes (Models.Portable.recode params384.n)) :=
  recodes_of (fun k hk => by
    have := makeOdd_le hk
    have b : badScalar params384.n 6 = params384.n - 102 := by decide +kernel
    have : 102 < params384.n := by decide +kernel
    unfold Models.Portable.recode avoid
    split
    · split
      · simp only [b]; omega
      · assumption
    · assumption) (recode_words F)

end NistP.Cores.A64P384
