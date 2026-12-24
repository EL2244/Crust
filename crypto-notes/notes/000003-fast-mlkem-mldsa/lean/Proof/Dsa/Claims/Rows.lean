import Proof.Dsa.Claims.Forward
/-! # The routines that multiply a row of the matrix and apply the inverse NTT -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes
open Spec.Keccak (little)

/-- The word that holds entry i of an NTT. -/
def Shape.word (S : Shape) (i : Nat) : Nat :=
  let n := S.π 1
  if n = 1 then i else i / (2 * n) * (2 * n) + i % 2 * n + i % n / 2 * 2 + i / n % 2

def Shape.ok (S : Shape) : Bool := (List.range 256).all (fun i => Nat.blt (S.word i) 256 && Nat.beq (S.π (S.word i)) i &&
  Nat.blt (S.σ i) 256) && decide (S.hatScale * S.hatScale = 1 ∧ (S.t1Scale * S.cScale + S.hatScale * 8192) % q = 0)

/-- Variables 256 j + k are the words of l entries of the matrix and l NTTs, and of c and t₁ if `both`. From `free` on:
products, their sums, the layers, and the result with the variables `add i`. -/
def rowLines (S : Shape) (l : Nat) (both : Bool) (free : Nat) (add : Nat → List (Int × Nat)) : List Line :=
  let n := l + both.toNat
  block (256 * n) (fun t => let i := t / n; let j := t % n
    if j < l then .mul (256 * j + i) (256 * (l + j) + S.word i) else .mul (256 * (2 * l) + i) (256 * (2 * l + 1) + S.word i)) ++
  (block 256 (fun i => .lin ⟨0, (List.range n).map fun j => (1, free + (n * i + j))⟩ true true) ++
  (layers bwdLine (free + 256 * n) ups ++
  (block 256 (fun i => .lin ⟨0, (S.hatScale * 8347681, free + 256 * n + 2048 + i) :: add i⟩ false false) ++
  block 256 fun i => .red (free + 256 * n + 2304 + i))))

/-- The first of the reduced results. -/
def reduced (l : Nat) (both : Bool) (free : Nat) : Nat := free + 256 * (l + both.toNat) + 2560

theorem length_rowLines (S l both free add) : free + (rowLines S l both free add).length = reduced l both free + 256 := by
  simp only [rowLines, reduced, List.length_append, length_block, length_layers, show ups.length = 8 from rfl]; omega

theorem fold_cast {i : Nat} (hi : i < 256) : ∀ (L : List (Poly × Poly)) (w : Poly),
    Math.Dsa.cast (L.foldl (fun w (a, b) => addNTT w (multiplyNTT a b)) w) i = Math.Dsa.cast w i + (L.map fun p => Math.Dsa.cast p.1 i * Math.Dsa.cast p.2 i).sum
  | [], _ => by simp
  | p :: L, w => by
    rw [List.foldl_cons, fold_cast hi L, List.map_cons, List.sum_cons, ← add_assoc]
    have := cast_multiply p.1 p.2 i hi
    simp only [Math.Dsa.cast, addNTT, at_map2 _ _ _ hi, cast_mod, Int.cast_add] at this ⊢
    rw [this]

theorem rowSum_cast (l : Nat) (a v : Nat → Poly) {i : Nat} (hi : i < 256) :
    Math.Dsa.cast (rowSum ((List.range l).map a) ((List.range l).map v)) i = ((List.range l).map fun j => Math.Dsa.cast (a j) i * Math.Dsa.cast (ntt (v j)) i).sum := by
  rw [rowSum, fold_cast hi, List.map_map, List.zip_map', List.map_map]
  simp [Math.Dsa.cast, at_zero, Function.comp_def]

theorem nttInvZ_scale (a : Z) (f : Nat → Z) (i : Nat) : nttInvZ (fun i => a * f i) i = a * nttInvZ f i := by
  have z := nttInvZ_lin 1 (fun _ => 0) (fun _ => 0) i
  have := nttInvZ_lin a (fun _ => 0) f i
  simp only [zero_add, mul_zero, one_mul] at z this
  rw [this, left_eq_add.1 z, zero_add]

theorem ntt_scale (c : Int) (t : Poly) {i : Nat} (hi : i < 256) : Math.Dsa.cast (ntt (t.map (· * c))) i = c * Math.Dsa.cast (ntt t) i := by
  rw [ntt_cast (fun _ _ => rfl) i hi, ntt_cast (fun _ _ => rfl) i hi, nttZ_eval _ hi, nttZ_eval _ hi, eval, eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Math.Dsa.cast, at_map _ _ (Finset.mem_range.1 hj), Math.Dsa.cast]; push_cast; ring

theorem sum_cast (g : Nat → Int) (n : Nat) : ((((List.range n).map g).sum : Int) : Z) = ((List.range n).map fun j => (g j : Z)).sum := by
  rw [Int.cast_list_sum, List.map_map]; rfl

variable {S : Shape} {small : List (List Step)} {ν : Nat → Int}

/-- The reduced results, if the sums of products are hatScale times u. -/
theorem row_view {l both free add} (ok : S.ok = true) (d : Def q small ν free (rowLines S l both free add)) {u : Poly}
    (hu : ∀ i < 256, ((List.range l).map fun j => view ν (256 * j) i * view ν (256 * (l + j)) (S.word i)).sum +
      (if both then view ν (256 * (2 * l)) i * view ν (256 * (2 * l + 1)) (S.word i) else 0) = S.hatScale * Math.Dsa.cast u i)
    {i : Nat} (hi : i < 256) : ν (reduced l both free + i) = ((nttInv u).at i + sumTerms ν (add i)) % q := by
  simp only [Shape.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  have sq : (S.hatScale : Z) * S.hatScale = 1 := by exact_mod_cast congrArg (Int.cast (R := Z)) ok.2.1
  generalize hn : l + both.toNat = n
  have d1 := d.left
  have d2 := d.right (length_block ..)
  have d3 := d2.right (length_block ..)
  have d4 := d3.right (n := 2048) (length_layers ..)
  have d5 := (d4.right (length_block ..)).at hi
  have d4 := d4.left.at hi
  rw [hn] at d1 d2 d3 d4 d5
  have sums : Same (view ν (free + 256 * n)) fun i => S.hatScale * Math.Dsa.cast u i := fun i hi => by
    have p : ∀ j < n, ν (free + (n * i + j)) = if j < l then ν (256 * j + i) * ν (256 * (l + j) + S.word i)
        else ν (256 * (2 * l) + i) * ν (256 * (2 * l + 1) + S.word i) := fun j hj => by
      have b : n * (i + 1) ≤ n * 256 := Nat.mul_le_mul_left n hi
      rw [d1.at (by rw [Nat.mul_succ] at b; omega)]
      simp only [Nat.mul_add_div (show n > 0 by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.add_zero]
      split <;> rfl
    rw [view, d2.left.at hi, Line.eval, Lin.eval, sumTerms_each 1 _ _ n p]
    dsimp only
    rw [← hu i hi, Int.zero_add, Int.one_mul, sum_cast, ← hn,
      List.range_add, List.map_append, List.sum_append]
    refine congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun j hj => ?_)) ?_
    · rw [ite_eq_left (List.mem_range.1 hj), Int.cast_mul]; rfl
    · cases both <;> simp [view]
  have back := backward_view sums d3.left i hi
  rw [nttInvZ_scale, ← nttInv_cast (fun _ _ => rfl) i hi] at back
  rw [reduced, hn, show free + 256 * n + 2560 + i = free + 256 * n + 256 + 2048 + 256 + i by omega, d5, Line.eval,
    show free + 256 * n + 2304 + i = free + 256 * n + 256 + 2048 + i by omega, d4, Line.eval, Lin.eval, sumTerms]
  refine mod_of_cast ?_
  simp only [view, Math.Dsa.cast] at back
  push_cast
  linear_combination (S.hatScale : Z) * back + ((nttInv u).at i : Z) * sq

/-! ## The inputs -/

theorem cut_blocks (n : Nat) (r : List Nat) (x : List W) :
    cut (List.replicate n 1024 ++ r) x = ((List.range n).map fun j => bytesOf (x.drop (128 * j)) 1024) ++ cut r (x.drop (128 * n)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, cut, ih, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    simp [Function.comp_def, Nat.mul_succ, Nat.add_comm]

/-- Polynomial j of those from word w on. -/
def entry (x : List W) (w j : Nat) : Bytes := bytesOf (x.drop (w + 128 * j)) 1024

theorem entry_lane (x : List W) (w j : Nat) {k : Nat} (hk : k < 256) : (piece w 32 (256 * j + k) true).of x = (large (entry x w j)).at k := by
  rw [entry, ← lane_field x _ hk, piece, piece, show w + 32 * (256 * j + k) / 64 = w + 128 * j + 32 * k / 64 by omega,
    show 32 * (256 * j + k) % 64 = 32 * k % 64 by omega]

theorem row_parts {l w : Nat} {x : List W} {i rest : List Bytes} {v : List Poly} (hi : i = (List.range (l + l)).map (entry x w) ++ rest)
    (h : Row S.target l i v) : matrix l i = (List.range l).map (fun j => large (entry x w j)) ∧ v = (List.range l).map (v.getD · 0) ∧
      (∀ j < l, ∀ k < 256, 0 ≤ (large (entry x w j)).at k ∧ (large (entry x w j)).at k < q) ∧
      ∀ j < l, S.target.Hat (entry x w (l + j)) (v.getD j 0) := by
  have t : i.take l = (List.range l).map (entry x w) := by
    rw [hi, List.range_add, List.map_append, List.append_assoc, List.take_left' (by simp)]
  have u : (i.drop l).take l = (List.range l).map fun j => entry x w (l + j) := by
    rw [hi, List.range_add, List.map_append, List.append_assoc, List.drop_left' (by simp), List.map_map, List.take_left' (by simp)]
    simp only [Function.comp_def]
  obtain ⟨a, b⟩ := h
  rw [u, List.forall₂_iff_get] at b
  have len : v.length = l := by simpa using b.1.symm
  refine ⟨by rw [matrix, t, List.map_map]; rfl, as_range len, fun j hj => a _ (t ▸ List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), fun j hj => ?_⟩
  simpa [len, hj] using b.2 j (by simpa using hj) (by omega)

theorem lanes_range {x : List W} {w j n : Nat} {lo hi : Int} {r : List Words}
    (h : ∀ t < n, ∀ k < 256, lo ≤ (large (entry x w (j + t))).at k ∧ (large (entry x w (j + t))).at k ≤ hi)
    (rest : InRange x (w + 128 * (j + n)) r) : InRange x (w + 128 * j) (⟨128 * n, 32, true, lo, hi⟩ :: r) := by
  refine inRange_cons (r := 2) rfl (fun i hi => ?_) (by rwa [Nat.add_assoc, ← Nat.mul_add])
  have := h (i / 256) (by omega) (i % 256) (by omega)
  rw [← entry_lane x w _ (by omega), piece] at this
  rwa [piece, show w + 128 * j + 32 * i / 64 = w + 32 * (256 * (j + i / 256) + i % 256) / 64 by omega,
    show 32 * i % 64 = 32 * (256 * (j + i / 256) + i % 256) % 64 by omega]

def rowWords (S : Shape) (l : Nat) : List Words := [⟨128 * l, 32, true, 0, 8380416⟩, ⟨128 * l, 32, true, -S.hatBound, S.hatBound⟩]

theorem row_range {l w : Nat} {x : List W} {i rest : List Bytes} {v : List Poly} {r} (hi : i = (List.range (l + l)).map (entry x w) ++ rest)
    (h : Row S.target l i v) (more : InRange x (w + 128 * (l + l)) r) : InRange x w (rowWords S l ++ r) := by
  obtain ⟨-, -, a, b⟩ := row_parts hi h
  refine lanes_range (j := 0) (fun t ht k hk => ?_) (by
    rw [Nat.zero_add]; exact lanes_range (fun t ht k hk => by have := (b t ht k hk).1; omega) more)
  have := a t ht k hk
  rw [q_cast] at this; rw [Nat.zero_add]; omega

theorem hat_view {π scale bound b f} (ok : S.ok = true) (hπ : π = S.π) (h : Transform π scale bound b f) {i : Nat} (hi : i < 256) :
    Math.Dsa.cast (large b) (S.word i) = scale * Math.Dsa.cast (ntt f) i := by
  simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq, Nat.beq_eq] at ok
  have := cast_of_mod (h _ (ok.1 i hi).1.1).2
  rw [hπ, (ok.1 i hi).1.2] at this
  rw [Math.Dsa.cast, this, Int.cast_mul]; rfl

theorem row_sum {l w : Nat} {x : List W} {i rest : List Bytes} {v : List Poly} (ok : S.ok = true)
    (hi : i = (List.range (l + l)).map (entry x w) ++ rest) (h : Row S.target l i v)
    (a : ∀ t < 256 * (l + l), ν t = (piece w 32 t true).of x) {k : Nat} (hk : k < 256) :
    ((List.range l).map fun j => view ν (256 * j) k * view ν (256 * (l + j)) (S.word k)).sum = S.hatScale * Math.Dsa.cast (rowSum (matrix l i) v) k := by
  obtain ⟨m, e, -, b⟩ := row_parts hi h
  have wk : S.word k < 256 := by
    simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at ok; exact (ok.1 k hk).1.1
  rw [m, e, rowSum_cast _ _ _ hk, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.1 hj
  have := hat_view ok rfl (b j hj) hk
  rw [view, view, a _ (by omega), a _ (by omega), entry_lane _ _ _ hk, entry_lane _ _ _ wk]
  simp only [Math.Dsa.cast] at *
  rw [this]; ring

theorem sizes_polys (l : Nat) : ((List.range l).map fun j => ((1024 * j, 1024 * j + 1024) : Span)).map (fun s => s.2 - s.1) = List.replicate l 1024 := by
  simp [List.map_map, Function.comp_def]

theorem cut_rows (n : Nat) (r : List Nat) (x : List W) (w : Nat) :
    cut (List.replicate n 1024 ++ r) (x.drop w) = (List.range n).map (entry x w) ++ cut r (x.drop (w + 128 * n)) := by
  rw [cut_blocks]; simp only [List.drop_drop]; rfl

theorem at_rest {α : Type} [Inhabited α] (f : Nat → α) (n k : Nat) (r : List α) : ((List.range n).map f ++ r)[n + k]! = r[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]

/-! ## Key generation -/

def roundHigh : List Step := [.div ⟨4095, [(1, 0)]⟩ 8192]
def roundLow : List Step := [.div ⟨4095, [(1, 0)]⟩ 8192, .lin ⟨4096, [(-1, 0), (8192, 1)]⟩]

theorem round_eval (t : Int) : Small.eval roundHigh [t % q] = (power2Round t).1 ∧ Small.eval roundLow [t % q] = 4096 - (power2Round t).2 ∧
    0 ≤ (power2Round t).1 ∧ (power2Round t).1 < 1024 ∧ -4096 < (power2Round t).2 ∧ (power2Round t).2 ≤ 4096 := by
  have := modPM_cases (t % q) (2 ^ d)
  simp only [Small.eval, roundHigh, roundLow, runSteps, Step.eval, Lin.eval, sumTerms, power2Round, List.cons_append, List.nil_append,
    List.getLastD_cons, List.getLastD_nil, List.getD_cons_zero, List.getD_cons_succ, q_cast] at *
  rw [show ((2 ^ d : Nat) : Int) = 8192 from rfl] at this
  rw [show (2 : Int) ^ d = 8192 from rfl]
  omega

def keyRowClaim (S : Shape) (P : Params) : Claim :=
  let n := 256 * (P.l + P.l)
  let r := reduced P.l false (n + 256)
  { q := q, free := n + 256, small := [roundHigh, roundLow]
    lines := rowLines S P.l false (n + 256) (fun i => [(1, n + i)]) ++ (block 256 (fun i => .fn 0 [r + i]) ++ block 256 fun i => .fn 1 [r + i])
    words := rowWords S P.l ++ [⟨32, 8, true, -4, 4⟩]
    pre := named (n + 256) fun v => if v < n then piece 0 32 v true else piece (128 * (P.l + P.l)) 8 (v - n) true
    post := packed 0 10 (r + 256) ++ packed 40 13 (r + 512) }

theorem keyRow_done {S : Shape} {s P f} (ok : (S.ok && ordered (keyRowClaim S P).free (keyRowClaim S P).lines &&
    fits (keyRow S.target s P)) = true) (m : (keyRowClaim S P).Met f) : Done (keyRow S.target s P) f := by
  simp only [Bool.and_eq_true] at ok
  refine done_of (fun x => ?_) ok.2 m
  have e : cut (keyRow S.target s P).sig.inSizes x = (List.range (P.l + P.l)).map (entry x 0) ++ cut [256, 64] (x.drop (0 + 128 * (P.l + P.l))) := by
    rw [← cut_rows, List.drop_zero, List.replicate_add]
    simp only [keyRow, sig, Sig.inSizes, polys, loose, scratch, Param.output, Param.scratch, List.flatMap_cons, List.flatMap_nil, sizes_polys,
      List.map_cons, List.map_nil, List.append_nil, List.append_assoc, List.nil_append]
  have e2 : (cut (keyRow S.target s P).sig.inSizes x)[2 * P.l]! = bytesOf (x.drop (128 * (P.l + P.l))) 256 := by
    rw [e, show 2 * P.l = P.l + P.l + 0 by omega, at_rest, Nat.zero_add]; rfl
  rw [show (keyRow S.target s P).sig.outSizes = [320, 416] from rfl]
  generalize cut (keyRow S.target s P).sig.inSizes x = i at *
  simp only [keyRow, e2, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceDiv]
  rintro ⟨⟨v0, h0⟩, hs⟩
  obtain ⟨ν, a, d, p⟩ := named_values (keyRowClaim S P) rfl ok.1.2 x
  dsimp only [keyRowClaim] at a d
  refine ⟨ν, p (row_range e h0 (inRange_cons (r := 8) rfl (fun k hk => ?_) trivial)) nofun, fun y hy v hv => ?_⟩
  · have := hs k hk
    rw [Nat.zero_add, byte_field x _ hk]; omega
  generalize ht : Poly.map2 (· + ·) _ _ = t
  have r (k : Nat) (hk : k < 256) : ν (reduced P.l false (256 * (P.l + P.l) + 256) + k) = t.at k % q := by
    rw [row_view ok.1.1 d.left (fun k hk => by
      rw [ite_eq_right (by simp), add_zero]
      exact row_sum ok.1.1 e hv (fun t h => by rw [a t (Nat.lt_add_right _ h), ite_eq_left h]) hk) hk, ← ht, at_map2 _ _ _ hk, ← byte_field x _ hk]
    simp only [sumTerms, Int.one_mul, Int.add_zero]
    rw [a _ (Nat.add_lt_add_left hk _), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have d := d.right rfl
  rw [length_rowLines] at d
  have hi (k : Nat) (hk : k < 256) := (d.left.at hk).trans (by simp only [Line.eval, List.map_cons, List.map_nil, r k hk]; exact (round_eval _).1)
  have lo (k : Nat) (hk : k < 256) := ((d.right (length_block ..)).at hk).trans
    (by simp only [Line.eval, List.map_cons, List.map_nil, r k hk]; exact (round_eval _).2.1)
  constructor
  · rw [simpleBitPack_eq (x := fun k => (power2Round (t.at k)).1.toNat) fun k hk => by
      have := round_eval (t.at k); rw [at_map _ _ hk, widths.1]; omega, widths.1]
    exact packed_bytes (w := 0) (fun k hk => by have := round_eval (t.at k); rw [hi k hk]; omega) fun p hp => hy p (List.mem_append_left _ hp)
  · rw [bitPack_eq (x := fun k => (4096 - (power2Round (t.at k)).2).toNat) fun k hk => by
      have := round_eval (t.at k); rw [at_map _ _ hk, widths.2.2.1, show ((2 ^ (Spec.Dsa.d - 1) : Nat) : Int) = 4096 from rfl]; omega, widths.2.2.1]
    exact packed_bytes (w := 40) (fun k hk => by have := round_eval (t.at k); erw [lo k hk]; omega) fun p hp => hy p (List.mem_append_right _ hp)

/-! ## The commitment -/

/-- After the arguments, of which number a is r: the quotient u of r by 2γ, rounded to nearest with ties down; whether u is the last value; r₁ and r₀. -/
def parts (γ : Nat) (a : Nat) : List Step :=
  let m := (q - 1) / (2 * γ)
  [.div ⟨γ - 1, [(1, a)]⟩ (2 * γ), .div ⟨0, [(1, a + 1)]⟩ m, .mod ⟨0, [(1, a + 1)]⟩ m, .lin ⟨0, [(1, a), (-(2 * γ), a + 1), (-1, a + 2)]⟩]

theorem parts_eq {γ : Nat} (g : Gamma γ) (t : Int) : let u := (γ - 1 + t % q) / (2 * γ : Nat); let m := (((q - 1) / (2 * γ) : Nat) : Int)
    highBits γ t = u % m ∧ lowBits γ t = t % q - 2 * γ * u - u / m := by
  have := decompose_of g (r := t) (h := (γ - 1 + t % q) / (2 * γ : Nat) % ((q - 1) / (2 * γ) : Nat))
    (l := t % q - 2 * γ * ((γ - 1 + t % q) / (2 * γ : Nat)) - (γ - 1 + t % q) / (2 * γ : Nat) / ((q - 1) / (2 * γ) : Nat))
  simp only [highBits, lowBits]
  rw [this] <;> first | exact ⟨rfl, rfl⟩ | (rcases g with rfl | rfl <;> simp only [q] <;> omega)

theorem parts_eval {γ : Nat} (g : Gamma γ) (t : Int) :
    Small.eval ((parts γ 0).take 3) [t % q] = highBits γ t ∧ Small.eval (parts γ 0) [t % q] = lowBits γ t := by
  have := parts_eq g t
  simp only [Small.eval, parts, runSteps, Step.eval, Lin.eval, sumTerms, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.getLastD_cons, List.getLastD_nil, List.getD_cons_zero, List.getD_cons_succ, this.1, this.2, Int.one_mul, Int.add_zero, Int.zero_add]
  exact ⟨trivial, by ring⟩

theorem high_fits {P : Params} (g : Gamma P.γ2) {h : Int} (h0 : 0 ≤ h) (h1 : h < ((q - 1) / (2 * P.γ2) : Nat)) :
    h = h.toNat ∧ h.toNat < 2 ^ bitlen (w1Max P) := by
  rcases g with g | g <;> rw [g] at h1 <;> rw [w1Max, g] <;> simp only [q] at h1 <;> refine ⟨by omega, ?_⟩
  · show _ < 64; omega
  · show _ < 16; omega

theorem high_lt {γ : Nat} (g : Gamma γ) (t : Int) : 0 ≤ highBits γ t ∧ highBits γ t < ((q - 1) / (2 * γ) : Nat) := by
  have := decompose_range g t
  rcases g with rfl | rfl <;> simp only [q] at * <;> omega

instance (γ : Nat) : Decidable (Gamma γ) := inferInstanceAs (Decidable (_ ∨ _))

def commitRowClaim (S : Shape) (P : Params) : Claim :=
  let n := 256 * (P.l + P.l)
  let r := reduced P.l false n
  let c := bitlen (w1Max P)
  { q := q, free := n, small := [(parts P.γ2 0).take 3, parts P.γ2 0]
    lines := rowLines S P.l false n (fun _ => []) ++ (block 256 (fun i => .fn 0 [r + i]) ++ block 256 fun i => .fn 1 [r + i])
    words := rowWords S P.l ++ []
    pre := named n (piece 0 32 · true)
    post := packed 0 c (r + 256) ++ (List.range 256).map fun k => .same [(1, piece (4 * c) 32 k true)] ⟨S.low P, [(sign S.lowFlip, r + 512 + S.σ k)]⟩ }

theorem commitRow_gives {S : Shape} {s P} (ok : (decide (Gamma P.γ2) && S.ok && ordered (commitRowClaim S P).free (commitRowClaim S P).lines &&
    fits (commitRow S.target s P)) = true) : (commitRowClaim S P).Gives (commitRow S.target s P) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨g, ok⟩, o⟩, -⟩ := ok
  intro x
  have e : cut (commitRow S.target s P).sig.inSizes x = (List.range (P.l + P.l)).map (entry x 0) ++ cut [] (x.drop (0 + 128 * (P.l + P.l))) := by
    rw [← cut_rows, List.drop_zero, List.replicate_add]
    simp only [commitRow, sig, Sig.inSizes, polys, scratch, Param.output, Param.scratch, List.flatMap_cons, List.flatMap_nil, sizes_polys,
      List.map_nil, List.append_nil, List.nil_append]
  rw [show (commitRow S.target s P).sig.outSizes = [w1Bytes P, 1024] from rfl]
  generalize cut (commitRow S.target s P).sig.inSizes x = i at *
  simp only [commitRow, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, w1Bytes,
    show (32 * bitlen (w1Max P) + 7) / 8 = 4 * bitlen (w1Max P) by omega]
  rintro ⟨v0, h0⟩
  obtain ⟨ν, a, d, p⟩ := named_values (commitRowClaim S P) rfl o x
  dsimp only [commitRowClaim] at a d
  refine ⟨ν, p (row_range e h0 trivial) nofun, fun y hy v hv => ?_⟩
  generalize ht : nttInv _ = t
  have r (k : Nat) (hk : k < 256) : ν (reduced P.l false (256 * (P.l + P.l)) + k) = t.at k % q := by
    rw [row_view ok d.left (fun k hk => by rw [ite_eq_right (by simp), add_zero]; exact row_sum ok e hv a hk) hk, ht]
    simp only [sumTerms, Int.add_zero]
  have d := d.right rfl
  rw [length_rowLines] at d
  have hi (k : Nat) (hk : k < 256) := (d.left.at hk).trans (by simp only [Line.eval, List.map_cons, List.map_nil, r k hk]; exact (parts_eval g _).1)
  have lo (k : Nat) (hk : k < 256) := ((d.right (length_block ..)).at hk).trans
    (by simp only [Line.eval, List.map_cons, List.map_nil, r k hk]; exact (parts_eval g _).2)
  have fit (k : Nat) := high_fits g (high_lt g (t.at k)).1 (high_lt g (t.at k)).2
  refine ⟨?_, fun k hk => ?_⟩
  · rw [simpleBitPack_eq (x := fun k => (highBits P.γ2 (t.at k)).toNat) fun k hk => by rw [at_map _ _ hk]; exact fit k]
    exact packed_bytes (w := 0) (fun k hk => (hi k hk).trans (fit k).1) fun p hp => hy p (List.mem_append_left _ hp)
  · have σ : S.σ k < 256 := by
      simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at ok; exact (ok.1 k hk).2
    have := hy _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    simp only [Fact.Holds, sumFields, Lin.eval, sumTerms, lane_field y _ hk] at this
    erw [lo _ σ] at this
    rw [at_map _ _ σ]; simpa using this

theorem commitRow_done {S : Shape} {s P f} (ok : (decide (Gamma P.γ2) && S.ok && ordered (commitRowClaim S P).free (commitRowClaim S P).lines &&
    fits (commitRow S.target s P)) = true) (m : (commitRowClaim S P).Met f) : Done (commitRow S.target s P) f :=
  done_of (commitRow_gives ok) (Bool.and_eq_true _ _ ▸ ok).2 m

/-! ## Verification -/

/-- The index of the half interval in which r lies, counted from `first`; UseHint is computed from it. -/
def half (γ first : Nat) : List Step := [.div ⟨-1, [(1, 0)]⟩ γ, .mod ⟨first, [(1, 1)]⟩ ((q - 1) / γ)]
def hinted (γ first : Nat) : List Step :=
  [.mod ⟨1 - first, [(1, 1)]⟩ ((q - 1) / γ), .div ⟨0, [(1, 2)]⟩ 2, .mod ⟨-1, [(-3, 3), (2, 2)]⟩ ((q - 1) / (2 * γ)),
    .ite ⟨0, [(1, 0)]⟩ ⟨0, [(1, 4)]⟩ ⟨0, [(1, 3)]⟩]

theorem hinted_eval {γ first : Nat} (g : Gamma γ) {h : Int} (hh : h = 0 ∨ h = 1) (t : Int) :
    Small.eval (hinted γ first) [h, Small.eval (half γ first) [t % q]] = useHint γ h t ∧
    0 ≤ useHint γ h t ∧ useHint γ h t < ((q - 1) / (2 * γ) : Nat) := by
  have a := decompose_range g t
  have u : useHint γ h t = if h = 1 ∧ lowBits γ t > 0 then (highBits γ t + 1) % ((q - 1) / (2 * γ) : Nat)
      else if h = 1 ∧ lowBits γ t ≤ 0 then (highBits γ t - 1) % ((q - 1) / (2 * γ) : Nat) else highBits γ t := rfl
  have v : (1 - first + (first + (-1 + t % q) / γ) % ((q - 1) / γ : Nat)) % ((q - 1) / γ : Nat) =
      2 * highBits γ t + if 0 < lowBits γ t then 1 else 0 := by
    rw [Int.add_emod_emod, show 1 - first + (first + (-1 + t % q) / γ) = 1 + (-1 + t % q) / γ by omega, ← a.2.2.2.2.1]
    generalize highBits γ t = r1 at *
    generalize lowBits γ t = r0 at *
    clear u
    obtain ⟨a1, a2, a3, a4, -, a6⟩ := a
    by_cases c : 0 ≤ r1 * (2 * γ) + r0
    · rw [Int.emod_eq_of_lt c (by rcases g with rfl | rfl <;> simp only [q] at * <;> omega)]
      rcases g with rfl | rfl <;> simp only [q] at * <;> split <;> omega
    · obtain rfl : r1 = 0 := by rcases g with rfl | rfl <;> omega
      rcases g with rfl | rfl <;> simp only [q] at * <;> split <;> omega
  simp only [Small.eval, hinted, half, runSteps, Step.eval, Lin.eval, sumTerms, List.cons_append, List.nil_append,
    List.getLastD_cons, List.getLastD_nil, List.getD_cons_zero, List.getD_cons_succ, Int.one_mul, Int.add_zero, Int.zero_add, v]
  rw [u]
  generalize highBits γ t = r1 at *
  generalize lowBits γ t = r0 at *
  obtain ⟨a1, a2, -⟩ := a
  clear u v
  rcases g with rfl | rfl <;> simp only [q] at * <;> rcases hh with rfl | rfl <;> by_cases c : 0 < r0 <;> simp [c] <;> omega

theorem mask_digit (m : Nat) {k : Nat} (hk : k < 256) : (digit 1 m k : Int) = (ofMask m).at k ∧ ((ofMask m).at k = 0 ∨ (ofMask m).at k = 1) := by
  rw [ofMask_at _ hk, digit, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
  generalize m / 2 ^ k = n
  by_cases c : n % 2 = 1 <;> simp [c]
  omega

def verifyRowClaim (S : Shape) (P : Params) : Claim :=
  let n := 256 * (P.l + P.l + 2)
  let r := reduced P.l true (n + 256)
  { q := q, free := n + 256, small := [half P.γ2 (!S.a64).toNat, hinted P.γ2 (!S.a64).toNat]
    lines := rowLines S P.l true (n + 256) (fun _ => []) ++ (block 256 (fun i => .fn 0 [r + i]) ++ block 256 fun i => .fn 1 [n + i, r + 256 + i])
    words := ⟨4, 1, false, 0, (2 ^ 1 : Nat) - 1⟩ :: (rowWords S P.l ++ [⟨128 * 1, 32, true, -S.cBound, S.cBound⟩, ⟨128 * 1, 32, true, -S.t1Bound, S.t1Bound⟩])
    pre := named (n + 256) fun v => if v < n then piece 4 32 v true else piece 0 1 (v - n)
    post := packed 0 (bitlen (w1Max P)) (r + 512) }

theorem verifyRow_done {S : Shape} {s P further f} (ok : (decide (Gamma P.γ2) && S.ok &&
    ordered (verifyRowClaim S P).free (verifyRowClaim S P).lines && fits (verifyRow S.target s P further)) = true)
    (m : (verifyRowClaim S P).Met f) : Done (verifyRow S.target s P further) f := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨g, ok⟩, o⟩, fit⟩ := ok
  refine done_of (fun x => ?_) fit m
  have e : cut (verifyRow S.target s P further).sig.inSizes x = bytesOf x 32 ::
      ((List.range (P.l + P.l)).map (entry x 4) ++ [entry x 4 (P.l + P.l), entry x 4 (P.l + P.l + 1)]) := by
    have := cut_rows (P.l + P.l + 2) [] x 4
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc, List.append_assoc] at this
    refine Eq.trans ?_ (congrArg _ this)
    simp only [verifyRow, sig, Sig.inSizes, polys, scratch, Param.scratch, List.flatMap_cons, List.flatMap_nil, sizes_polys,
      List.replicate_add, List.map_cons, List.map_nil, Nat.add_sub_cancel_left, List.append_nil, List.append_assoc]
    rfl
  rw [show (verifyRow S.target s P further).sig.outSizes = [w1Bytes P] from rfl, e]
  have e1 := at_rest (entry x 4) (P.l + P.l) 0 [entry x 4 (P.l + P.l), entry x 4 (P.l + P.l + 1)]
  have e2 := at_rest (entry x 4) (P.l + P.l) 1 [entry x 4 (P.l + P.l), entry x 4 (P.l + P.l + 1)]
  simp only [verifyRow, Verifying, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, w1Bytes, List.drop_succ_cons, List.drop_zero,
    Nat.two_mul, Nat.add_zero] at e1 e2 ⊢
  rw [e1, e2]
  rintro ⟨v0, c0, t0, h0, hc, ht⟩
  obtain ⟨ν, a, d, p⟩ := named_values (verifyRowClaim S P)
    (place := fun v => if v < 256 * (P.l + P.l + 2) then piece 4 32 v true else piece 0 1 (v - 256 * (P.l + P.l + 2))) (by unfold verifyRowClaim; dsimp only) o x
  dsimp only [verifyRowClaim] at a d
  have r1 : InRange x (4 + 128 * (P.l + P.l + 1)) [⟨128 * 1, 32, true, -S.t1Bound, S.t1Bound⟩] := lanes_range (fun t h k hk => by
    obtain rfl : t = 0 := by omega
    have := (ht k hk).1; rw [Nat.add_zero]; omega) trivial
  have r2 := row_range rfl h0 (lanes_range (lo := -S.cBound) (hi := S.cBound) (fun t h k hk => by
    obtain rfl : t = 0 := by omega
    have := (hc k hk).1; rw [Nat.add_zero]; omega) r1)
  refine ⟨ν, p (inRange_cons (r := 64) rfl (fun k _ => piece_full x 0 1 k) r2) nofun, fun y hy v c t1 h => ?_⟩
  clear hc ht
  obtain ⟨hv, hc, ht⟩ := h
  generalize hw : nttInv _ = w
  have lane (t : Nat) (h : t < 256 * (P.l + P.l + 2)) : ν t = (piece 4 32 t true).of x := by rw [a t (Nat.lt_add_right _ h), ite_eq_left h]
  have r (k : Nat) (hk : k < 256) : ν (reduced P.l true (256 * (P.l + P.l + 2) + 256) + k) = w.at k % q := by
    rw [← hw, row_view ok d.left (fun k hk => ?_) hk]
    · simp only [sumTerms, Int.add_zero]; rfl
    have wk : S.word k < 256 := by
      simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at ok; exact (ok.1 k hk).1.1
    have sc : (S.t1Scale : Z) * S.cScale + S.hatScale * 8192 = 0 := by
      simp only [Shape.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact_mod_cast cast_of_mod (ok.2.2.trans (Int.zero_emod _).symm)
    have c1 := cast_of_mod (hc k hk).2
    have c2 := hat_view ok rfl ht hk
    have c3 := cast_multiply (ntt c) (ntt (t1.map (· * 2 ^ Spec.Dsa.d))) k hk
    simp only [ntt_scale _ _ hk] at c3
    rw [row_sum ok rfl hv (fun t h => lane t (by omega)) hk, ite_eq_left rfl, view, view, lane _ (by omega), lane _ (by omega),
      entry_lane _ _ _ hk, entry_lane _ _ _ wk, Nat.two_mul]
    simp only [Math.Dsa.cast, at_map2 _ _ _ hk, Int.cast_sub, Int.cast_mul, id, show (2 : Int) ^ Spec.Dsa.d = 8192 from rfl] at *
    rw [c1, c2, c3]; push_cast
    linear_combination ((ntt c).at k : Z) * ((ntt t1).at k : Z) * sc
  have d := d.right rfl
  rw [length_rowLines] at d
  have bit (k : Nat) (hk : k < 256) : ν (256 * (P.l + P.l + 2) + k) = (ofMask (little (bytesOf x 32))).at k ∧
      ((ofMask (little (bytesOf x 32))).at k = 0 ∨ (ofMask (little (bytesOf x 32))).at k = 1) := by
    rw [a _ (Nat.add_lt_add_left hk _), ite_eq_right (by omega), Nat.add_sub_cancel_left, piece_of x 0 32 1 k (by omega) (by omega), List.drop_zero]
    exact mask_digit _ hk
  have u (k : Nat) (hk : k < 256) := hinted_eval (first := (!S.a64).toNat) g (bit k hk).2 (w.at k)
  have fit (k : Nat) (hk : k < 256) := high_fits g (u k hk).2.1 (u k hk).2.2
  rw [simpleBitPack_eq (x := fun k => (useHint P.γ2 ((ofMask (little (bytesOf x 32))).at k) (w.at k)).toNat) fun k hk => by
    rw [at_map2 _ _ _ hk]; exact fit k hk]
  exact packed_bytes (w := 0) (fun k hk => (((d.right (length_block ..)).at hk).trans (by
    simp only [Line.eval, List.map_cons, List.map_nil, d.left.at hk, r k hk, (bit k hk).1]; exact (u k hk).1)).trans (fit k hk).1) hy

end PQ.Dsa
