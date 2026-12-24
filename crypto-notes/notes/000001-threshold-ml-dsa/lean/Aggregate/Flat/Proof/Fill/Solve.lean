import Aggregate.Circuit.Statement.Gates

/-! # Rows that define one bit each have a solution

Let each bit have a rank, and let some bits be given by functions of the bits of lower rank. Then each choice of the other
bits extends to a solution. A test on a list of AND words finds the bit that each position defines. -/

namespace Aggregate.Full
open Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ

variable (rank : ℕ → ℕ → ℕ)
/-- The two instances agree on the bits of rank below `n`. -/
def Below (n : ℕ) (z z' : ℕ → W) : Prop := ∀ j s, rank j s < n → (z j).getLsbD s = (z' j).getLsbD s
def ofBits (f : ℕ → Bool) : W := (BitVec.ofBoolListLE ((List.range 64).map f)).cast (by simp)
theorem ofBits_bit (f : ℕ → Bool) (s : ℕ) : (ofBits f).getLsbD s = (decide (s < 64) && f s) := by
  rw [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : s < 64 <;> simp [h, List.getD_eq_getElem?_getD]

theorem solve (F : ℕ → ℕ → Option ((ℕ → W) → Bool))
    (hF : ∀ j s, ∀ f ∈ F j s, ∀ z z', Below rank (rank j s) z z' → f z = f z') (z₀ : ℕ → W) :
    ∃ z : ℕ → W, ∀ j, ∀ s < 64, (z j).getLsbD s = (F j s).elim ((z₀ j).getLsbD s) (· z) := by
  let step (z : ℕ → W) : ℕ → W := fun j => ofBits fun s => (F j s).elim ((z₀ j).getLsbD s) (· z)
  have one : ∀ {n z z'}, Below rank n z z' → Below rank (n + 1) (step z) (step z') := fun {n z z'} h j s hr => by
    simp only [step, ofBits_bit]
    cases e : F j s with
    | none => rfl
    | some f => rw [Option.elim_some, Option.elim_some, hF j s f e z z' fun j' s' h' => h j' s' (by omega)]
  have stay : ∀ n m, Below rank n (step^[n] z₀) (step^[n + m] z₀) := fun n => by
    induction n with
    | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro m
      rw [Nat.add_right_comm, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact one (ih m)
  refine ⟨fun j => ofBits fun s => (step^[rank j s + 1] z₀ j).getLsbD s, fun j s hs => ?_⟩
  rw [ofBits_bit, Function.iterate_succ_apply']
  simp only [step, ofBits_bit, hs, decide_true, Bool.true_and]
  cases e : F j s with
  | none => rfl
  | some f =>
    refine hF j s f e _ _ fun j' s' h' => ?_
    rw [ofBits_bit]
    by_cases hs' : s' < 64
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show rank j' s' + 1 ≤ rank j s from h')
      rw [hm, ← stay _ m j' s' (Nat.lt_succ_self _), decide_eq_true hs', Bool.true_and]
    · simp [hs', BitVec.getLsbD_of_ge _ _ (not_lt.1 hs')]

/-! ## The bits that a position reads -/

def termAt (i : ℕ) : Term → Option (ℕ × ℕ)
  | .rot j m r => let s := (i + (64 - r % 64)) % 64; bif m.toNat.testBit s then some (j, s) else none
  | .spread j b m => bif m.toNat.testBit i then some (j, b) else none
def reads (e : WordExpr) (i : ℕ) : List (ℕ × ℕ) := e.terms.filterMap (termAt i)
def sum (z : ℕ → W) (l : List (ℕ × ℕ)) : Bool := l.foldr (fun p b => (z p.1).getLsbD p.2 ^^ b) false

theorem eval_bit (z : ℕ → W) (e : WordExpr) {i : ℕ} (hi : i < 64) :
    (e.eval z).getLsbD i = (e.konst.getLsbD i ^^ sum z (reads e i)) := by
  rw [WordExpr.eval, BitVec.getLsbD_xor, reads]
  congr 1
  induction e.terms with
  | nil => simp [evalTerms, sum]
  | cons t l ih =>
    rw [evalTerms, BitVec.getLsbD_xor, ih, List.filterMap_cons]
    cases t with
    | rot j m r =>
      simp only [Term.eval, termAt, getLsbD_rotl _ _ _ hi, BitVec.getLsbD_and, BitVec.testBit_toNat]
      cases m.getLsbD _ <;> simp [sum]
    | spread j b m =>
      simp only [Term.eval, termAt, BitVec.testBit_toNat]
      cases h : m.getLsbD i <;> cases g : (z j).getLsbD b <;> simp [sum, h, g]
theorem sum_congr {n : ℕ} {z z' : ℕ → W} (h : Below rank n z z') :
    ∀ {l : List (ℕ × ℕ)}, (l.all fun p => Nat.blt (rank p.1 p.2) n) = true → sum z l = sum z' l
  | [], _ => rfl
  | p :: l, hl => by
    rw [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    exact congrArg₂ xor (h _ _ hl.1) (sum_congr h hl.2)

/-- The bit of the highest rank in a list, and the other bits. -/
def top : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | [] => none
  | p :: l => match top l with
    | none => some (p, [])
    | some (q, r) => bif Nat.blt (rank p.1 p.2) (rank q.1 q.2) then some (q, p :: r) else some (p, q :: r)
theorem top_sum (z : ℕ → W) : ∀ {l q r}, top rank l = some (q, r) → sum z l = ((z q.1).getLsbD q.2 ^^ sum z r)
  | p :: l, q, r, h => by
    rw [top] at h
    cases e : top rank l with
    | none =>
      cases l with
      | nil => rw [e] at h; cases h; rfl
      | cons a l =>
        rw [top] at e
        split at e
        · cases e
        · rw [Bool.cond_eq_ite] at e; split_ifs at e
    | some x =>
      have ih := top_sum z e
      rw [e] at h
      cases c : Nat.blt (rank p.1 p.2) (rank x.1.1 x.1.2) <;> simp only [c, cond] at h <;> cases h <;>
        simp only [sum, List.foldr_cons] at ih ⊢ <;> rw [ih]
      simp only [← Bool.xor_assoc, Bool.xor_comm ((z p.1).getLsbD p.2)]

def word : Term → ℕ
  | .rot j _ _ => j
  | .spread j _ _ => j
variable (lo hi : ℕ → ℕ) (free : ℕ → ℕ → Bool)
/-- The terms on words that may reach the rank `n`, and the other terms. `hi` bounds the ranks in a word. -/
def hot (n : ℕ) (e : WordExpr) : WordExpr := ⟨e.terms.filter fun t => Nat.ble n (hi (word t)), 0⟩
def cold (n : ℕ) (e : WordExpr) : WordExpr := ⟨e.terms.filter fun t => !Nat.ble n (hi (word t)), e.konst⟩
theorem eval_split (n : ℕ) (e : WordExpr) (z : ℕ → W) : e.eval z = (cold hi n e).eval z ^^^ (hot hi n e).eval z := by
  simp only [WordExpr.eval, hot, cold, BitVec.xor_assoc]
  congr 1
  induction e.terms with
  | nil => simp [evalTerms]
  | cons t l ih =>
    rw [evalTerms, ih, List.filter_cons, List.filter_cons]
    cases Nat.ble n (hi (word t)) <;> simp only [evalTerms, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
      if_false] <;> ac_rfl
theorem cold_congr (hhi : ∀ j, ∀ s < 64, rank j s ≤ hi j) {n m : ℕ} (hn : n ≤ m) {z z' : ℕ → W} (h : Below rank m z z')
    (e : WordExpr) : (cold hi n e).eval z = (cold hi n e).eval z' := by
  simp only [WordExpr.eval, cold]
  congr 1
  induction e.terms with
  | nil => rfl
  | cons t l ih =>
    rw [List.filter_cons]
    cases c : Nat.ble n (hi (word t))
    · have : z (word t) = z' (word t) := BitVec.eq_of_getLsbD_eq fun s hs => h _ s (by
        have := hhi (word t) s hs
        have : ¬ n ≤ hi (word t) := fun a => by rw [Nat.ble_eq.mpr a] at c; cases c
        omega)
      simp only [Bool.not_false, if_true, evalTerms, ih]
      cases t <;> simp only [Term.eval, word] at this ⊢ <;> rw [this]
    · exact ih
/-- A guess below the ranks of the bits that a row defines. -/
def floor (x : AndW) : ℕ := x.2.2.1.terms.foldr (fun t n => bif Nat.blt n (lo (word t)) then lo (word t) else n) 0
/-- The bit that position `i` of `x` defines, if it is free and all other bits that the position reads lie below it. -/
def out (x : AndW) (i : ℕ) : Option (ℕ × ℕ) := (top rank (reads (hot hi (floor lo x) x.2.2.1) i)).bind fun y =>
  let n := rank y.1.1 y.1.2
  bif free y.1.1 y.1.2 && Nat.blt y.1.2 64 && Nat.ble (floor lo x) n && (y.2 ++ reads (hot hi (floor lo x) x.1) i ++
    reads (hot hi (floor lo x) x.2.1) i).all fun p => Nat.blt (rank p.1 p.2) n then some y.1 else none
/-- The positions of the rows, each under its mask. -/
def places (rows : List (AndW × W)) : List (AndW × ℕ) :=
  rows.flatMap fun x => ((List.range 64).filter fun i => x.2.toNat.testBit i).map (x.1, ·)
/-- Each position defines a bit of its own. `seen` marks the bits that are taken, and `m` those of the word `cur`. -/
def run : List (AndW × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | e :: l, cur, m, seen => match out rank lo hi free e.1 e.2 with
    | none => false
    | some (j, s) => bif Nat.beq j cur then !m.testBit s && run l cur (m ||| 1 <<< s) seen else
      let seen' := seen ||| m <<< (64 * cur)
      let m' := seen' >>> (64 * j) % 2 ^ 64
      !m'.testBit s && run l j (m' ||| 1 <<< s) seen'
/-- The same run, where the positions after each change of word are evaluated as a value of their own. -/
def runEach : List (AndW × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | e :: l, cur, m, seen => match out rank lo hi free e.1 e.2 with
    | none => false
    | some (j, s) => bif Nat.beq j cur then !m.testBit s && runEach l cur (m ||| 1 <<< s) seen else
      let seen' := seen ||| m <<< (64 * cur)
      let m' := seen' >>> (64 * j) % 2 ^ 64
      !m'.testBit s && (runEach l j (m' ||| 1 <<< s) seen' && true)
theorem run_eq (l : List (AndW × ℕ)) : run rank lo hi free l = runEach rank lo hi free l := by
  induction l with
  | nil => rfl
  | cons e l ih => funext cur m seen; simp only [run, runEach, ih, Bool.and_true]

variable {rank lo hi free}
theorem out_lt {x i p} (h : out rank lo hi free x i = some p) : free p.1 p.2 = true ∧ p.2 < 64 ∧ ∃ r,
    top rank (reads (hot hi (floor lo x) x.2.2.1) i) = some (p, r) ∧ floor lo x ≤ rank p.1 p.2 ∧
      ((r ++ reads (hot hi (floor lo x) x.1) i ++ reads (hot hi (floor lo x) x.2.1) i).all fun q =>
        Nat.blt (rank q.1 q.2) (rank p.1 p.2)) = true := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  split_ifs at h with c
  cases h
  exact ⟨c.1.1.1, c.1.1.2, y.2, hy, c.1.2, by simpa only [Nat.blt_eq] using c.2⟩
theorem run_spec : ∀ {l : List (AndW × ℕ)} {cur m seen : ℕ}, run rank lo hi free l cur m seen = true →
    (∀ s < 64, seen.testBit (64 * cur + s) = true → m.testBit s = true) →
    (∀ e ∈ l, ∃ p, out rank lo hi free e.1 e.2 = some p ∧ seen.testBit (64 * p.1 + p.2) = false ∧
      (p.1 = cur → m.testBit p.2 = false)) ∧ l.Pairwise fun e e' => out rank lo hi free e.1 e.2 ≠ out rank lo hi free e'.1 e'.2
  | [], _, _, _, _, _ => by simp
  | e :: l, cur, m, seen, h, inv => by
    rw [run] at h
    cases hp : out rank lo hi free e.1 e.2 with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨j, s⟩ := p
      have hs : s < 64 := (out_lt hp).2.1
      have new (m : ℕ) : (m ||| 1 <<< s).testBit s = true := by simp [Nat.testBit_or, Nat.one_shiftLeft]
      have fin {cur' m' seen'} (e1 : j = cur') (h : run rank lo hi free l cur' (m' ||| 1 <<< s) seen' = true)
          (i' : ∀ s < 64, seen'.testBit (64 * cur' + s) = true → m'.testBit s = true) :
          (∀ e ∈ l, ∃ p, out rank lo hi free e.1 e.2 = some p ∧ seen'.testBit (64 * p.1 + p.2) = false ∧
            (p.1 = cur' → m'.testBit p.2 = false)) ∧
          (e :: l).Pairwise fun e e' => out rank lo hi free e.1 e.2 ≠ out rank lo hi free e'.1 e'.2 := by
        obtain ⟨h1, h2⟩ := run_spec h fun t ht a => by rw [Nat.testBit_or, i' t ht a, Bool.true_or]
        refine ⟨fun e' he' => ?_, List.pairwise_cons.2 ⟨fun e' he' q => ?_, h2⟩⟩ <;> obtain ⟨p', a, b, c⟩ := h1 e' he'
        · exact ⟨p', a, b, fun d => by have := c d; rw [Nat.testBit_or, Bool.or_eq_false_iff] at this; exact this.1⟩
        · obtain rfl : (j, s) = p' := Option.some.inj (hp.symm.trans (q.trans a))
          have := c e1
          rw [new] at this; cases this
      simp only [hp, Bool.cond_eq_ite, Nat.beq_eq] at h
      split_ifs at h with c <;> simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      · obtain ⟨h1, h2⟩ := fin c h.2 inv
        refine ⟨fun e' he' => (List.mem_cons.1 he').elim (fun a => ⟨(j, s), a ▸ hp, ?_, fun _ => h.1⟩) (h1 e'), h2⟩
        exact Bool.eq_false_iff.2 fun a => by rw [inv s hs (c ▸ a)] at h; exact absurd h.1 (by simp)
      · have load : ∀ t < 64, ((seen ||| m <<< (64 * cur)) >>> (64 * j) % 2 ^ 64).testBit t =
            (seen ||| m <<< (64 * cur)).testBit (64 * j + t) := fun t ht => by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true ht, Bool.true_and]
        obtain ⟨h1, h2⟩ := fin rfl h.2 fun t ht a => (load t ht).trans a
        refine ⟨fun e' he' => ?_, h2⟩
        rcases List.mem_cons.1 he' with rfl | he'
        · have := (load s hs).symm.trans h.1
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact ⟨(j, s), hp, this.1, fun a => (c a).elim⟩
        · obtain ⟨p', a, b, -⟩ := h1 e' he'
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at b
          exact ⟨p', a, b.1, fun d => by simpa [d, Nat.testBit_shiftLeft] using b.2⟩
theorem out_mono {free' : ℕ → ℕ → Bool} (h : ∀ j s, free j s = true → free' j s = true) {x i p}
    (o : out rank lo hi free x i = some p) : out rank lo hi free' x i = some p := by
  obtain ⟨a, b, r, t, d, c⟩ := out_lt o
  simp only [out, t, Option.bind_some, h _ _ a, c, Nat.blt_eq.mpr b, Nat.ble_eq.mpr d, Bool.and_self, cond_true]

/-- Rows that pass the test, beside other rules `G` for bits that are not free, have a solution over any other bits. -/
theorem solve_rows (hhi : ∀ j, ∀ s < 64, rank j s ≤ hi j) {l : List (AndW × ℕ)} (h64 : ∀ e ∈ l, e.2 < 64)
    (h1 : ∀ e ∈ l, (out rank lo hi free e.1 e.2).isSome)
    (h2 : l.Pairwise fun e e' => out rank lo hi free e.1 e.2 ≠ out rank lo hi free e'.1 e'.2)
    (G : ℕ → ℕ → Option ((ℕ → W) → Bool))
    (hG : ∀ j s, ∀ f ∈ G j s, ∀ z z', Below rank (rank j s) z z' → f z = f z') (z₀ : ℕ → W) :
    ∃ z : ℕ → W, (∀ j, ∀ s < 64, free j s = false → (z j).getLsbD s = (G j s).elim ((z₀ j).getLsbD s) (· z)) ∧
      ∀ e ∈ l, (e.1.1.eval z &&& e.1.2.1.eval z).getLsbD e.2 = (e.1.2.2.1.eval z).getLsbD e.2 := by
  classical
  let f (e : AndW × ℕ) (z : ℕ → W) : Bool := ((e.1.1.eval z &&& e.1.2.1.eval z).getLsbD e.2 ^^
    ((cold hi (floor lo e.1) e.1.2.2.1).eval z).getLsbD e.2) ^^
    sum z ((top rank (reads (hot hi (floor lo e.1) e.1.2.2.1) e.2)).elim [] (·.2))
  obtain ⟨z, hz⟩ := solve rank (fun j s => if h : ∃ e ∈ l, out rank lo hi free e.1 e.2 = some (j, s) then some (f h.choose)
    else G j s) (fun j s g hg z z' hb => by
      split_ifs at hg with h
      · obtain rfl : f h.choose = g := Option.some.inj hg
        obtain ⟨m, o⟩ := h.choose_spec
        obtain ⟨-, -, r, t, d, a⟩ := out_lt o
        simp only [List.all_append, Bool.and_eq_true] at a
        have one (e : WordExpr) (w) : (e.eval w).getLsbD h.choose.2 = (((cold hi (floor lo h.choose.1) e).eval w).getLsbD h.choose.2
            ^^ sum w (reads (hot hi (floor lo h.choose.1) e) h.choose.2)) := by
          rw [eval_split hi (floor lo h.choose.1) e, BitVec.getLsbD_xor, eval_bit _ (hot ..) (h64 _ m)]; simp [hot]
        simp only [f, t, Option.elim_some, BitVec.getLsbD_and, one h.choose.1.1, one h.choose.1.2.1, sum_congr rank hb a.1.1,
          sum_congr rank hb a.1.2, sum_congr rank hb a.2, cold_congr rank hi hhi d hb]
      · exact hG j s g hg z z' hb) z₀
  refine ⟨z, fun j s hs hf => ?_, fun e he => ?_⟩
  · rw [hz j s hs, dif_neg]
    rintro ⟨e, -, o⟩
    rw [(out_lt o).1] at hf; cases hf
  · obtain ⟨p, o⟩ := Option.isSome_iff_exists.1 (h1 e he)
    obtain ⟨-, hs, r, t, -, -⟩ := out_lt o
    have ex : ∃ e ∈ l, out rank lo hi free e.1 e.2 = some (p.1, p.2) := ⟨e, he, o⟩
    have same : ex.choose = e := by_contra fun ne => by
      haveI : Std.Symm fun e e' : AndW × ℕ => out rank lo hi free e.1 e.2 ≠ out rank lo hi free e'.1 e'.2 := ⟨fun _ _ h => h.symm⟩
      exact h2.forall ex.choose_spec.1 he ne (ex.choose_spec.2.trans o.symm)
    have := hz p.1 p.2 hs
    rw [dif_pos ex, Option.elim_some, same] at this
    rw [eval_split hi (floor lo e.1) e.1.2.2.1, BitVec.getLsbD_xor, eval_bit z (hot ..) (h64 e he), top_sum rank z t, this]
    simp only [f, t, Option.elim_some]
    rw [show (hot hi (floor lo e.1) e.1.2.2.1).konst.getLsbD e.2 = false from BitVec.getLsbD_zero]
    generalize (e.1.1.eval z &&& e.1.2.1.eval z).getLsbD e.2 = a
    cases a <;> cases ((cold hi (floor lo e.1) e.1.2.2.1).eval z).getLsbD e.2 <;> cases sum z r <;> rfl

end Aggregate.Full
