import NistP.Cert.Inv.Bridge
/-!
# What the arithmetic specifications of the portable inversion say about integers
-/
namespace NistP.Cert.Inv
open Isa NistP.Arith

theorem Congr.at {m : Nat} {a b : List Int} (h : Congr m a b) (k : Nat) : (m : Int) ∣ a.getD k 0 - b.getD k 0 := h.2 k

theorem Congr.eq0 {a b : List Int} (h : Congr 0 a b) (k : Nat) : a.getD k 0 = b.getD k 0 := by
  have := h.2 k
  simp only [Nat.cast_zero, zero_dvd_iff] at this
  omega

theorem map_signed {rs : Ranges} {l : List Fe} (x : List W) (h : l.all (allRanged rs) = true) :
    l.map (valWith (at' rs x)) = l.map (valWith (sAt x)) :=
  List.map_congr_left fun e he => valWith_signed x (List.all_eq_true.mp h e he)

def sideOk (s : Side) : Bool := signedOk s.words && s.elems.all (allRanged s.words)

/-- A specification all of whose words have ranges. -/
theorem Spec.useSigned {s : Spec} {f : List W → List W} {P : List W → Prop} (h : s.Holds f P)
    (hi : sideOk s.inp = true) (ho : sideOk s.out = true) (hs : s.inp.sums = []) (hr : s.inp.rels = [])
    {x : List W} (hx : Within s.inp.words x) (hd : s.inp.dvds = [] := by rfl) :
    Within s.out.words (f x) ∧
    Congr s.m (s.out.elems.map (valWith (sAt (f x)))) (s.prog.eval (s.inp.elems.map (valWith (sAt x)))) := by
  simp only [sideOk, Bool.and_eq_true] at hi ho
  obtain ⟨a, -, c⟩ := Spec.use h hi.1 ho.1 hs hr hx hd
  rw [map_signed _ hi.2, map_signed _ ho.2] at c
  exact ⟨a, c⟩

/-- Long number `j` of a state: `f, g, d, e`. -/
def Shape.long (p : Shape) (x : List W) (j : Nat) : Int := num 60 (sAt x) (p.at j) p.n

def Shape.ok (p : Shape) : Bool :=
  sideOk p.rows.inp && sideOk p.rows.out && sideOk p.rowsZero.inp && sideOk p.rowsZero.out &&
  sideOk p.last.inp && sideOk p.last.out && sideOk p.lastZero.inp && sideOk p.lastZero.out &&
  (sideOk p.enter.out && signedOk p.enterWords) && sideOk p.fold.inp &&
  (signedOk p.fold.out.words && noneRanged p.fold.out.words (limbs 64 0 p.w 1)) &&
  (signedOk p.less.out.words && noneRanged p.less.out.words (limbs 64 (p.w + 1) p.w 1 ++ limbs 64 0 p.w (-1))) &&
  decide (2 ≤ p.n ∧ 1 ≤ p.w ∧ p.m % 2 = 1 ∧ 2 ≤ p.k ∧ p.k < 2 ^ 32 ∧ p.m < 2 ^ (64 * p.w) ∧ p.m < 2 ^ (60 * p.n) ∧ 2 * p.w + 1 < vbase)

theorem within_small {x : List W} {i : Nat} {r : Ranges} :
    Within (small i :: r) x ↔ (0 ≤ sAt x i ∧ sAt x i < 2 ^ 60) ∧ Within r x := by
  simp only [Within, List.forall_mem_cons, small]
  refine and_congr ?_ Iff.rfl
  omega

theorem within_coef {x : List W} {i : Nat} {r : Ranges} :
    Within (coef i :: r) x ↔ |sAt x i| ≤ 2 ^ 60 ∧ Within r x := by
  simp only [Within, List.forall_mem_cons, coef, abs_le]

theorem within_nil {x : List W} : Within [] x ↔ True := by simp [Within]

variable {p : Shape} {f : List W → List W} {P Q : List W → Prop}

theorem rows_facts (ok : p.ok = true) (h : p.rows.Holds f P) (hz : p.rowsZero.Holds f Q) {x : List W}
    (hc : ∀ i, i < 4 → |sAt x i| ≤ 2 ^ 60)
    (hl : ∀ j, j < 4 → Low x (p.at j) p.n ∧ |sAt x (p.at j + (p.n - 1))| ≤ p.top) :
    (∀ j, j < 4 → Low (f x) (p.at j) p.n) ∧ ∃ lf lg t t' : Int,
      2 ^ 60 * p.long (f x) 0 + lf = sAt x 0 * p.long x 0 + sAt x 1 * p.long x 1 ∧
      2 ^ 60 * p.long (f x) 1 + lg = sAt x 2 * p.long x 0 + sAt x 3 * p.long x 1 ∧
      (0 ≤ lf ∧ lf < 2 ^ 60) ∧ (0 ≤ lg ∧ lg < 2 ^ 60) ∧
      2 ^ 60 * p.long (f x) 2 = sAt x 0 * p.long x 2 + sAt x 1 * p.long x 3 + t * p.m ∧
      2 ^ 60 * p.long (f x) 3 = sAt x 2 * p.long x 2 + sAt x 3 * p.long x 3 + t' * p.m ∧
      |t| ≤ 2 ^ 60 ∧ |t'| ≤ 2 ^ 60 := by
  simp only [Shape.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ok
  have hx : Within p.rowsIn.words x := by
    simp only [Shape.rowsIn, within_append, within_limbs, within_coef, within_nil]
    exact ⟨⟨⟨⟨⟨hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), trivial⟩, hl 0 (by omega)⟩,
      hl 1 (by omega)⟩, hl 2 (by omega)⟩, hl 3 (by omega)⟩
  obtain ⟨a, c⟩ := Spec.useSigned h o1 o2 rfl rfl hx
  obtain ⟨-, z⟩ := Spec.useSigned hz o3 o4 rfl rfl hx
  simp only [side, Shape.rows, Shape.rowsOutWords, within_append, within_limbs, within_small] at a
  obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, t0, t1, l0, l1, l2, l3, -⟩ := a
  have c0 := Congr.eq0 c 0
  have c1 := Congr.eq0 c 1
  have c2 := Congr.eq0 c 2
  have c3 := Congr.eq0 c 3
  have z0 := Congr.at z 0
  have z1 := Congr.at z 1
  simp [side, Shape.rows, Shape.rowsZero, Shape.rowsIn, valWith, valWith_limbs, Slp.eval, Slp.runLines, comb, Expr.eval,
    -add_left_inj, -add_right_inj] at c0 c1 c2 c3 z0 z1
  refine ⟨fun j hj => ?_, _, _, sAt (f x) (p.at 4), sAt (f x) (p.at 4 + 1), ?_, ?_, l0, l1, ?_, ?_, ?_, ?_⟩
  · interval_cases j
    exacts [a0.1, a1.1, a2.1, a3.1]
  · unfold Shape.long; linarith
  · unfold Shape.long; linarith
  · have : sAt (f x) (p.at 4 + 8) = 0 := by omega
    unfold Shape.long; rw [this] at c2; linarith
  · have : sAt (f x) (p.at 4 + 9) = 0 := by omega
    unfold Shape.long; rw [this] at c3; linarith
  · rw [abs_le]; omega
  · rw [abs_le]; omega

theorem last_facts (ok : p.ok = true) (h : p.last.Holds f P) (hz : p.lastZero.Holds f Q) {x : List W}
    (h0 : |sAt x (p.at 4)| ≤ 2 ^ 60) (h1 : |sAt x (p.at 4 + 1)| ≤ 2 ^ 60)
    (hl : ∀ j, 2 ≤ j → j < 4 → Low x (p.at j) p.n ∧ |sAt x (p.at j + (p.n - 1))| ≤ p.top) :
    Low (f x) 0 p.n ∧ ∃ t : Int, |t| ≤ 2 ^ 60 ∧
      2 ^ 60 * num 60 (sAt (f x)) 0 p.n = sAt x (p.at 4) * p.long x 2 + sAt x (p.at 4 + 1) * p.long x 3 + t * p.m := by
  simp only [Shape.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, o1⟩, o2⟩, o3⟩, o4⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := ok
  have hx : Within p.lastIn.words x := by
    simp only [Shape.lastIn, within_append, within_limbs, within_coef, within_nil]
    exact ⟨⟨⟨h0, h1, trivial⟩, hl 2 (by omega) (by omega)⟩, hl 3 (by omega) (by omega)⟩
  obtain ⟨a, c⟩ := Spec.useSigned h o1 o2 rfl rfl hx
  obtain ⟨-, z⟩ := Spec.useSigned hz o3 o4 rfl rfl hx
  simp only [side, Shape.last, within_append, within_limbs, within_small] at a
  obtain ⟨a0, t0, l0, -⟩ := a
  have c0 := Congr.eq0 c 0
  have z0 := Congr.at z 0
  simp [side, Shape.last, Shape.lastZero, Shape.lastIn, valWith, valWith_limbs, Slp.eval, Slp.runLines, comb, Expr.eval,
    -add_left_inj, -add_right_inj] at c0 z0
  refine ⟨a0.1, sAt (f x) p.n, by rw [abs_le]; omega, ?_⟩
  have : sAt (f x) (p.n + 2) = 0 := by omega
  unfold Shape.long; rw [this] at c0; linarith

theorem uAt_bounds (y : List W) (s n : Nat) : 0 ≤ num 64 (uAt y) s n ∧ num 64 (uAt y) s n < 2 ^ (64 * n) :=
  num_bounds fun i _ => by have := (y.getD (s + i) 0).isLt; unfold uAt; omega

theorem enter_facts (ok : p.ok = true) (h : p.enter.Holds f P) {x : List W} (hx : num 64 (uAt x) 0 p.w < p.m) :
    Low (f x) 1 p.n ∧ num 60 (sAt (f x)) 1 p.n = num 64 (uAt x) 0 p.w := by
  simp only [Shape.ok, sideOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨-, o1, o2⟩, -⟩, -⟩, -⟩, -, hw, -, -, -, -, -, hv⟩ := ok
  have key : Within p.enterWords x ∧ ∀ i, i < vbase → at' p.enterWords x i = uAt x i := by
    unfold Shape.enterWords at *
    split at o2
    · rename_i c; rw [ite_eq_left c]; exact ⟨within_nil.2 trivial, fun i hi => by simp [at', hi]⟩
    · rename_i c; rw [ite_eq_right c]
      obtain ⟨k, hk⟩ : ∃ k, p.w = k + 1 := ⟨p.w - 1, by omega⟩
      simp only [signedOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at o2
      have b := o2.1.2
      rw [hk] at hx b ⊢
      simp only [Nat.add_sub_cancel, num, Nat.zero_add] at hx b ⊢
      have := (uAt_bounds x 0 k).1
      have le : uAt x k ≤ p.m / 2 ^ (64 * k) := Int.le_ediv_of_mul_le (by positivity) (by omega)
      have e : sAt x k = uAt x k := by
        unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      refine ⟨fun r hr => ?_, fun i hv => ?_⟩
      · rw [List.mem_singleton] at hr; subst hr
        simp only [e]; exact ⟨by unfold uAt; omega, le⟩
      · unfold at'
        rw [ite_eq_left hv]
        by_cases hi : i = k
        · subst hi; simp [e]
        · have : (i == k) = false := by simpa using hi
          simp [List.lookup, this]
  obtain ⟨a, -, c⟩ := Spec.use h o2 o1.1 rfl rfl key.1
  rw [map_signed _ o1.2] at c
  have c0 := Congr.eq0 c 0
  simp [side, Shape.enter, valWith_limbs, Slp.eval, Slp.runLines] at c0
  exact ⟨(within_limbs.1 a).1, c0.trans (num_congr fun i hi => key.2 _ (by omega))⟩

theorem bit_of {y : List W} {i : Nat} (h : Within [bitRange i] y) :
    (y.getD i 0 = 0 ∧ sAt y i = 0) ∨ (y.getD i 0 = 1 ∧ sAt y i = 1) := by
  have := h _ List.mem_cons_self
  simp only [bitRange, sAt] at this ⊢
  generalize y.getD i 0 = w at *
  have e : w = BitVec.ofInt 64 w.toInt := BitVec.ofInt_toInt.symm
  have : w.toInt = 0 ∨ w.toInt = 1 := by omega
  rcases this with h | h <;> rw [h] at e <;> simp [e]

/-- The words chosen between the folded number and its trial difference are the residue. -/
theorem fold_facts (ok : p.ok = true) (h : p.fold.Holds f P) (hz : p.less.Holds f Q) {x : List W}
    (hl : Low x 0 p.n) (ht : |sAt x (0 + (p.n - 1))| ≤ p.top) :
    let o := (f x).getD p.w 0
    let b := (f x).getD (2 * p.w + 1) 0
    (o = 0 ∨ o = 1) ∧ (b = 0 ∨ b = 1) ∧
    num 64 (uAt (f x)) (if o = 0 ∧ b = 1 then 0 else p.w + 1) p.w = num 60 (sAt x) 0 p.n % p.m := by
  simp only [Shape.ok, sideOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨-, o1⟩, o2⟩, o3⟩, -, -, hodd, -, -, hm, -, hv⟩ := ok
  have hx : Within (limbRanges 0 p.n p.top) x := within_limbs.2 ⟨hl, ht⟩
  obtain ⟨a, s, c⟩ := Spec.use h o1.1 o2.1 rfl rfl hx
  obtain ⟨a', -, c'⟩ := Spec.use hz o1.1 o3.1 rfl rfl hx
  rw [map_signed _ o1.2] at c
  have c0 := Congr.at c 0
  have c1 := Congr.eq0 c' 0
  have s0 := s _ List.mem_cons_self
  have e1 := valWith_unsigned (f x) o2.2
  have e2 := valWith_unsigned (f x) o3.2
  have e3 : at' [bitRange p.w] (f x) p.w = sAt (f x) p.w := by simp [at', bitRange, show p.w < vbase by omega]
  have e4 : at' [bitRange (2 * p.w + 1)] (f x) (2 * p.w + 1) = sAt (f x) (2 * p.w + 1) := by simp [at', bitRange, hv]
  simp only [side, Shape.fold, Shape.less] at e1 e2 a a'
  simp only [side, Shape.fold, Shape.less, List.map_cons, List.map_nil, valWith, e1, e2, e3, e4, valWith_append,
    valWith_limbs, Slp.eval, Slp.runLines, Expr.eval, List.getD_cons_zero, List.nil_append, one_mul, Int.cast_id] at c0 c1 s0
  obtain ⟨u0, u1⟩ := uAt_bounds (f x) 0 p.w
  obtain ⟨v0, v1⟩ := uAt_bounds (f x) (p.w + 1) p.w
  have hm' : (p.m : Int) < 2 ^ (64 * p.w) := by exact_mod_cast hm
  have hp : (0 : Int) < p.m := by omega
  have key : ∀ r : Int, 0 ≤ r → r < p.m → (p.m : Int) ∣ r - num 60 (sAt x) 0 p.n → r = num 60 (sAt x) 0 p.n % p.m :=
    fun r r0 r1 d => by rw [← Int.emod_eq_of_lt r0 r1]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d)
  generalize (2 : Int) ^ (64 * p.w) = B at *
  intro o b
  rcases bit_of a with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases bit_of a' with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;>
    rw [x2] at c0 s0 <;> rw [y2] at c1 <;> simp only [o, b, x1, y1] <;> refine ⟨by simp, by simp, ?_⟩
  · rw [ite_eq_right (by simp)]
    refine key _ v0 (by omega) ?_
    convert c0.sub (dvd_refl _) using 1; linarith
  · rw [ite_eq_left (by simp)]
    exact key _ u0 (by omega) (by simpa using c0)
  · omega
  · rw [ite_eq_right (by simp)]
    refine key _ v0 (by omega) ?_
    convert c0.sub (dvd_refl _) using 1; linarith

end NistP.Cert.Inv
