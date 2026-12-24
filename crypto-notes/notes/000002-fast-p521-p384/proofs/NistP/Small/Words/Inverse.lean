import NistP.Small.Check.Inverse
import NistP.Small.Words.Bridge
import NistP.Small.Words.InverseSpecs
import NistP.Cert.Inv.PortableArith
import NistP.Inversion.InverseWord
import NistP.Inversion.InverseLag
import NistP.Inversion.Count
/-! # INVERT from its parts -/
namespace NistP.Small.Inv
variable [rt : Routines]
open Isa NistP.Arith NistP.Cert.Inv NistP.Inversion
set_option maxHeartbeats 400000
set_option exponentiation.threshold 700
variable {F : Calls} {σ : ℕ → W} {p : Cert.Inv.Shape}

/-! ## Values of the functions that tie -/

def seg (σ : ℕ → W) (s k : ℕ) : List W := (List.range k).map fun i => σ (s + i)
omit rt in
@[simp] theorem seg_length (s k : ℕ) : (seg σ s k).length = k := by simp [seg]
omit rt in
theorem seg_getD {s k i : ℕ} (h : i < k) : (seg σ s k).getD i 0 = σ (s + i) := by simp [seg, h]
omit rt in
theorem nodes_eval (s k : ℕ) : (nodes s k).map (·.eval σ) = seg σ s k := by simp [nodes, seg, Atom.eval]
omit rt in
theorem seg_add (s a b : ℕ) : seg σ s (a + b) = seg σ s a ++ seg σ (s + a) b := by simp [seg, List.range_add, Function.comp_def, Nat.add_assoc]
omit rt in
theorem seg_of {s k : ℕ} {y : List W} (h : ∀ j, j < k → σ (s + j) = y.getD j 0) (l : y.length = k) : y = seg σ s k := by
  rw [← Cert.Inv.range_map_getD l]; exact List.map_congr_left fun j hj => (h j (List.mem_range.1 hj)).symm
omit rt in
theorem consts_eval (l : List W) : (l.map Atom.c).map (·.eval σ) = l := by simp [Function.comp_def, Atom.eval]
omit rt in
theorem evC (v : W) : (Atom.c v).eval σ = v := rfl
omit rt in
theorem evN (n : ℕ) : (Atom.n n).eval σ = σ n := rfl

omit rt in
theorem all_nodes {s k i : ℕ} : (nodes s k).all (·.lt i) = true ↔ k = 0 ∨ s + k ≤ i := by
  simp only [nodes, List.all_map, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq]
  exact ⟨fun h => by by_cases c : k = 0; exacts [.inl c, .inr (by have := h (k - 1) (by omega); omega)], fun h j hj => by omega⟩
omit rt in
theorem all_consts {l : List W} {i : ℕ} : (l.map Atom.c).all (·.lt i) = true ↔ True := by simp [Atom.lt]
omit rt in
theorem lt_n {j i : ℕ} : (Atom.n j).lt i = true ↔ j < i := by simp [Atom.lt]
omit rt in
theorem lt_c {v : W} {i : ℕ} : (Atom.c v).lt i = true ↔ True := by simp [Atom.lt]
macro "well_formed " f:ident : tactic => `(tactic| (simp only [$f:ident, dot, o, k, List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, List.all_cons,
  List.all_append, List.all_nil, Bool.and_eq_true, all_nodes, all_consts, lt_n, lt_c, and_true, true_and]; omega))

omit rt in
theorem opened (f : Fn) (x : List W) (w : wfBody f.nIn f.body = true) (l : x.length = f.nIn) :
    ∃ σ, Sat F σ f.nIn f.body ∧ x = seg σ 0 f.nIn ∧ f.eval F x = f.outs.map (·.eval σ) :=
  ⟨_, f.nodes_sat F x w, seg_of (fun j hj => by rw [Nat.zero_add, f.nodes_in F x j hj]) l, rfl⟩

omit rt in
theorem chain_wf (f w : ℕ) : ∀ t s, wfBody (s + w) (chain f w t s) = true
  | 0, _ => rfl
  | t + 1, s => by simp [chain, wfBody, Stmt.atoms, Stmt.width, nodes, Atom.lt, chain_wf f w t (s + w)]

omit rt in
theorem chain_keeps {f w} (R : ℕ → List W → Prop) (len : ∀ i x, R i x → x.length = w) (N : ℕ) (step : ∀ i x, i < N → R i x → R (i + 1) (F.fn f x)) :
    ∀ t s i, i + t ≤ N → Sat F σ (s + w) (chain f w t s) → R i (seg σ s w) → R (i + t) (seg σ (s + t * w) w)
  | 0, _, _, _, _, r => by simpa using r
  | t + 1, s, i, h, c, r => by
    have a := step i _ (by omega) r
    have e := c.1
    simp only [Stmt.Sat, nodes_eval] at e
    have := chain_keeps R len N step t (s + w) (i + 1) (by omega) c.2 (seg_of e (len _ _ a) ▸ a)
    rwa [show i + 1 + t = i + (t + 1) by omega, show s + w + t * w = s + (t + 1) * w by ring] at this

omit rt in
/-- What each call keeps, the repeated calls keep. -/
theorem repeat_keeps {f w t} (R : ℕ → List W → Prop) (len : ∀ i x, R i x → x.length = w) (step : ∀ i x, i < t → R i x → R (i + 1) (F.fn f x))
    {x} (r : R 0 x) : R t ((repeatFn f w t).eval F x) := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (repeatFn f w t) x (by simpa [repeatFn] using chain_wf f w t 0) (len _ _ r)
  have := chain_keeps (σ := σ) R len t step t 0 0 (by omega) (by simpa [repeatFn] using s) (e ▸ r)
  rw [z]; simpa [repeatFn, nodes_eval] using this

omit rt in
theorem take_seg {s a b : ℕ} : (seg σ s (a + b)).take a = seg σ s a := by rw [seg_add, List.take_left' (seg_length ..)]

omit rt in
theorem pass_eval {n gr ex md} (hn : 0 < n) {f g d e : List W} {t : W} (lf : f.length = n) (lg : g.length = n) (ld : d.length = n) (le : e.length = n)
    (lx : ∀ y, (F.fn ex y).length = 2 * n + 2) (lm : ∀ y, (F.fn md y).length = 2 * n + 4) {u v q r t' u' v' q' r' t'' : W}
    (h1 : F.fn gr [f.getD 0 0, g.getD 0 0, t] = [u, v, q, r, t'])
    (h2 : F.fn gr [(u * f.getD 0 0 + v * g.getD 0 0) >>> 30, (q * f.getD 0 0 + r * g.getD 0 0) >>> 30, t'] = [u', v', q', r', t'']) :
    (passFn n gr ex md).eval F (f ++ g ++ (d ++ e) ++ [t]) =
      (F.fn ex ([u' * u + v' * q, u' * v + v' * r, q' * u + r' * q, q' * v + r' * r] ++ (f ++ g))).take (2 * n) ++
      (F.fn md ([u' * u + v' * q, u' * v + v' * r, q' * u + r' * q, q' * v + r' * r] ++ (d ++ e))).take (2 * n) ++ [t''] := by
  obtain ⟨σ, s, x, z⟩ := opened (F := F) (passFn n gr ex md) (f ++ g ++ (d ++ e) ++ [t])
    (by well_formed passFn) (by simp only [passFn, List.length_append, lf, lg, ld, le, List.length_singleton]; omega)
  rw [z]; clear z
  simp only [passFn] at s x ⊢
  rw [show 4 * n + 1 = 2 * n + 2 * n + 1 by omega, seg_add 0 _ 1, seg_add 0 (2 * n)] at x
  obtain ⟨x, xt⟩ := List.append_inj x (by simp [lf, lg, ld, le]; omega)
  obtain ⟨x1, x2⟩ := List.append_inj x (by simp [lf, lg]; omega)
  have f0 : σ 0 = f.getD 0 0 := by rw [← seg_getD (σ := σ) (s := 0) (k := 2 * n) (i := 0) (by omega), ← x1, List.getD_append _ _ _ _ (by omega)]
  have g0 : σ n = g.getD 0 0 := by
    have := seg_getD (σ := σ) (s := 0) (k := 2 * n) (i := n) (by omega)
    rw [← x1, List.getD_append_right _ _ _ _ (by omega), lf, Nat.sub_self, Nat.zero_add] at this; exact this.symm
  have t0 : σ (4 * n) = t := by rw [show 4 * n = 0 + (2 * n + 2 * n) + 0 by omega]; simpa [seg] using xt.symm
  generalize 4 * n + 1 = N at *
  simp only [dot, o, k, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil, List.map_append,
    nodes_eval, Nat.add_assoc N, Nat.reduceAdd, Op.eval] at s ⊢
  obtain ⟨a, h5, h6, h7, h8, h9, h10, h11, h12, b, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, c, c', -⟩ := s
  rw [f0, g0, t0, h1] at a
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega); have a4 := a 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at a0 a1 a2 a3 a4
  rw [show σ (N + 8) = (u * f.getD 0 0 + v * g.getD 0 0) >>> 30 by rw [h8, h7, h6, h5, a0, a1, f0, g0]; rfl,
    show σ (N + 12) = (q * f.getD 0 0 + r * g.getD 0 0) >>> 30 by rw [h12, h11, h10, h9, a2, a3, f0, g0]; rfl, a4, h2] at b
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega); have b4 := b 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  simp only [← Nat.add_assoc N] at c c'
  have c := seg_of c (lx _); have c' := seg_of c' (lm _)
  simp only [h20, h19, h18, h23, h22, h21, h26, h25, h24, h29, h28, h27, a0, a1, a2, a3, b0, b1, b2, b3, ← x1, ← (Nat.zero_add _ ▸ x2)] at c c'
  rw [c, c', take_seg, take_seg, b4, Nat.add_assoc N]

omit rt in
theorem limbsOf_length (n v) : (limbsOf n v).length = n := by simp [limbsOf]

omit rt in
theorem start_eval {n m scale en} {x : List W} (l : x.length = 9) (le : (F.fn en x).length = n) :
    (startFn n m scale en).eval F x = limbsOf n (-m) ++ F.fn en x ++ (limbsOf n 0 ++ limbsOf n (64 * scale % m)) ++ [word (-1)] := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (startFn n m scale en) x (by rfl) l
  simp only [startFn, Sat, Stmt.Sat, nodes_eval] at s e
  rw [z, seg_of (e ▸ s.1) le]
  simp only [startFn, List.map_append, consts_eval, nodes_eval]; rfl

omit rt in
theorem tail_eval {n m sg md lv rd} (hn : 0 < n) {f g d e : List W} {t s : W} (lf : f.length = n) (lg : g.length = n) (ld : d.length = n) (le : e.length = n)
    (hs : F.fn sg [f.getD 0 0] = [s]) (lm : ∀ y, (F.fn md y).length = 2 * n + 4) (ll : ∀ y, (F.fn lv y).length = 9) (lr : ∀ y, (F.fn rd y).length = 9) :
    (tailFn n m sg md lv rd).eval F (f ++ g ++ (d ++ e) ++ [t]) =
      F.fn rd (F.fn lv ((F.fn md ([s, word (2 ^ 59), 0, 0] ++ (d ++ limbsOf n m))).take n)) := by
  obtain ⟨σ, c, x, z⟩ := opened (F := F) (tailFn n m sg md lv rd) (f ++ g ++ (d ++ e) ++ [t])
    (by well_formed tailFn) (by simp only [tailFn, List.length_append, lf, lg, ld, le, List.length_singleton]; omega)
  rw [z]; clear z
  simp only [tailFn] at c x ⊢
  rw [show 4 * n + 1 = n + n + (n + n) + 1 by omega, seg_add 0 _ 1, seg_add 0 (n + n), seg_add 0 n, seg_add _ n] at x
  obtain ⟨x, -⟩ := List.append_inj x (by simp [lf, lg, ld, le])
  obtain ⟨x1, x2⟩ := List.append_inj x (by simp [lf, lg])
  have x1 := (List.append_inj x1 (by simp [lf])).1
  have x2 := (List.append_inj x2 (by simp [ld])).1
  have f0 : σ 0 = f.getD 0 0 := by rw [x1, seg_getD hn]
  generalize 4 * n + 1 = N at *
  simp only [k, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil, List.map_append, nodes_eval, consts_eval] at c ⊢
  obtain ⟨a, b, c, d', -⟩ := c
  have a := a 0 (by omega)
  rw [f0, hs] at a
  have b := seg_of b (lm _); have c := seg_of c (ll _); have d' := seg_of d' (lr _)
  rw [show σ N = s from a, show seg σ (2 * n) n = d by rw [x2]; congr 1; omega, List.append_assoc] at b
  rw [← d', ← c]
  erw [b]
  rw [show 2 * n + 4 = n + (n + 4) by omega, take_seg]

omit rt in
theorem inverse_eval {n st ps tl} {x : List W} (l : x.length = 9) (l1 : (F.fn st x).length = 4 * n + 1) (l2 : (F.fn ps (F.fn st x)).length = 4 * n + 1)
    (l3 : ∀ y, (F.fn tl y).length = 9) : (inverseFn n st ps tl).eval F x = F.fn tl (F.fn ps (F.fn st x)) := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (inverseFn n st ps tl) x (by simp [inverseFn, wfBody, Stmt.atoms, Stmt.width, nodes, Atom.lt]) l
  simp only [inverseFn, Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e
  obtain ⟨a, b, c, -⟩ := s
  rw [← e] at a
  rw [← seg_of a l1] at b
  rw [← seg_of b l2] at c
  rw [z, seg_of c (l3 _)]; exact nodes_eval ..

/-! ## Long numbers -/

structure Long (n : ℕ) (l : List W) (v : ℤ) : Prop where
  len : l.length = n
  low : Low l 0 n
  val : num 60 (sAt l) 0 n = v

def longOk (n : ℕ) (v : ℤ) : Bool :=
  (List.range (n - 1)).all (fun i => decide (0 ≤ sAt (limbsOf n v) (0 + i) ∧ sAt (limbsOf n v) (0 + i) < 2 ^ 60)) && num 60 (sAt (limbsOf n v)) 0 n == v

omit rt in
theorem Long.of {n v} (h : longOk n v = true) : Long n (limbsOf n v) v := by
  simp only [longOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨limbsOf_length .., h.1, h.2⟩

omit rt in
theorem s_of_u {x : List W} {i : ℕ} (h : uAt x i < 2 ^ 60) : sAt x i = uAt x i := by
  unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
omit rt in
theorem u_of_s {x : List W} {i : ℕ} (h : 0 ≤ sAt x i) : uAt x i = sAt x i := by
  have := (x.getD i 0).isLt
  unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond] at *; split at h <;> split <;> omega

omit rt in
theorem Long.low_dvd {n : ℕ} {l : List W} {v : ℤ} (h : Long n l v) (hn : 2 ≤ n) : (2 : ℤ) ^ 60 ∣ (l.getD 0 0).toNat - v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨r, e⟩ := num_two (b := 60) (s := 0) (n := k) (v := sAt l)
  have := u_of_s (h.low 0 (by omega)).1
  rw [← h.val, e]
  exact ⟨-(sAt l 1 + 2 ^ 60 * r), by simp only [uAt, Nat.zero_add] at *; rw [this]; ring⟩

omit rt in
theorem wsum_num (b : ℕ) (l : List W) : ∀ n, n ≤ l.length → (wsum ((List.range n).map (b * ·)) l : ℤ) = num b (uAt l) 0 n
  | 0, _ => by simp [wsum, num]
  | n + 1, h => by
    have := wsum_num b l n (by omega)
    have e : ((List.range (n + 1)).map (b * ·)).zip l = ((List.range n).map (b * ·)).zip l ++ [(b * n, l.getD n 0)] := by
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases c : i < n
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · obtain rfl : i = n := by simp at h1; omega
        rw [List.getElem_append_right (by simp)]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]
    simp only [wsum, e, List.map_append, List.sum_append, num, uAt] at this ⊢
    rw [Nat.cast_add, this]; simp [mul_comm]

def sixty (n : ℕ) : Group := .limbs (List.range n) ((List.range n).map (60 * ·)) (.replicate n (2 ^ 60 - 1)) none

omit rt in
theorem sixty_holds {n l v} (len : l.length = n) : (sixty n).Holds l v ↔ (∀ i < n, uAt l i < 2 ^ 60) ∧ num 60 (uAt l) 0 n = v := by
  have w : words l (List.range n) = l := Cert.Inv.range_map_getD len
  simp only [sixty, Group.Holds, Class.Fits, w, len, List.length_replicate, true_and, Option.not_mem_none, false_imp_iff, implies_true, and_true,
    ← wsum_num 60 l n len.ge, Nat.cast_inj]
  refine and_congr_left' ⟨fun h i hi => ?_, fun h e he => ?_⟩
  · have := h (l[i], 2 ^ 60 - 1) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    simp only [uAt, List.getD_eq_getElem _ _ (show i < l.length by omega)] at this ⊢; omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi : i < l.length := by simp at hi; omega
    have := h i (by omega)
    simp only [uAt, List.getD_eq_getElem _ _ hi, List.getElem_zip, List.getElem_replicate] at this ⊢; omega

omit rt in
theorem Long.unsigned {n l v} (h : Long n l v) (hn : 1 ≤ n) (h0 : 0 ≤ v) (h1 : v < 2 ^ (60 * n)) : (sixty n).Holds l v.toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b0, b1⟩ := num_bounds (b := 60) h.low
  have e := h.val
  simp only [Nat.add_sub_cancel, num, Nat.mul_succ, pow_add, Nat.zero_add] at b0 b1 e h1
  have hp : (0 : ℤ) < 2 ^ (60 * k) := by positivity
  have all : ∀ i < k + 1, 0 ≤ sAt l i ∧ sAt l i < 2 ^ 60 := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · simpa using h.low i c
    · constructor <;> by_contra c <;> nlinarith
  refine (sixty_holds h.len).2 ⟨fun i hi => by rw [u_of_s (all i hi).1]; exact (all i hi).2, ?_⟩
  rw [num_congr (v' := sAt l) (s' := 0) fun i hi => u_of_s (all _ (by omega)).1, h.val, Int.toNat_of_nonneg h0]

omit rt in
theorem Long.ofUnsigned {n v : ℕ} {l : List W} (len : l.length = n) (h : (sixty n).Holds l v) : Long n l v := by
  obtain ⟨h, e⟩ := (sixty_holds len).1 h
  refine ⟨len, fun i hi => ?_, e ▸ num_congr fun i hi => s_of_u (h _ (by omega))⟩
  rw [Nat.zero_add, s_of_u (h i (by omega))]; exact ⟨Int.natCast_nonneg _, h i (by omega)⟩

def Mat.words (T : Mat) : List W := [word T.u, word T.v, word T.q, word T.r]

def fine (p : Cert.Inv.Shape) : Bool :=
  sideOk (pairIn p) && sideOk (exactSpec p).out && sideOk (modSpec p).out && sideOk (zeroSpec p).inp && sideOk (zeroSpec p).out &&
  linkIn (enterSpec p).inp [.number (List.range 9) p.m] && linkOut (enterSpec p).out p.n 1 [sixty p.n] &&
  linkIn (leaveSpec p).inp [sixty p.n] && linkOut (leaveSpec p).out 9 1 [.result (List.range 9) none] &&
  decide (2 ≤ p.n ∧ p.k = 32 ∧ p.m % 2 = 1 ∧ 1 < p.m ∧ 64 * p.m < 2 ^ (60 * p.n))

omit rt in
theorem pair_in (n2 : 2 ≤ p.n) (k32 : p.k = 32) {a b A B} {T : Mat} (ha : Long p.n a A) (hb : Long p.n b B) (sa : |A| ≤ 32 * p.m) (sb : |B| ≤ 32 * p.m)
    (hT : T.RowsLe (2 ^ 60)) : let x := Mat.words T ++ (a ++ b)
    Within (pairIn p).words x ∧ sAt x 0 = T.u ∧ sAt x 1 = T.v ∧ sAt x 2 = T.q ∧ sAt x 3 = T.r ∧
      num 60 (sAt x) 4 p.n = A ∧ num 60 (sAt x) (4 + p.n) p.n = B := by
  intro x
  obtain ⟨r1, r2⟩ := hT
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have w : ∀ z : ℤ, |z| ≤ 2 ^ 60 → (word z).toInt = z := fun z hz => by rw [abs_le] at hz; exact word_toInt (by omega) (by omega)
  have u : sAt x 0 = T.u := w _ (by omega)
  have v : sAt x 1 = T.v := w _ (by omega)
  have q : sAt x 2 = T.q := w _ (by omega)
  have r : sAt x 3 = T.r := w _ (by omega)
  have l (i) (hi : i < p.n) : sAt x (4 + i) = sAt a (0 + i) := by
    simp [x, sAt, Mat.words, add_comm 4, List.getElem?_append_left (ha.len ▸ hi)]
  have l' (i) (hi : i < p.n) : sAt x (4 + p.n + i) = sAt b (0 + i) := by
    rw [show 4 + p.n + i = p.n + i + 4 by omega]; simp [x, sAt, Mat.words, List.getElem?_append_right, ha.len]
  have eA := (num_congr (b := 60) l).trans ha.val
  have eB := (num_congr (b := 60) l').trans hb.val
  have la : Low x 4 p.n := fun i hi => by rw [l i (by omega)]; exact ha.low i hi
  have lb : Low x (4 + p.n) p.n := fun i hi => by rw [l' i (by omega)]; exact hb.low i hi
  refine ⟨?_, u, v, q, r, eA, eB⟩
  simp only [pairIn, side, within_append, within_limbs, within_coef, within_nil, u, v, q, r, Shape.top, k32]
  exact ⟨⟨⟨by omega, by omega, by omega, by omega, trivial⟩, la, top_le (by omega) la (eA ▸ sa)⟩, lb, top_le (by omega) lb (eB ▸ sb)⟩

omit rt in
theorem halves {n j} {y : List W} (len : y.length = 2 * n + j) (l0 : Low y 0 n) (l1 : Low y n n) :
    ∃ a b, y.take (2 * n) = a ++ b ∧ Long n a (num 60 (sAt y) 0 n) ∧ Long n b (num 60 (sAt y) n n) := by
  have a1 : ∀ i < n, sAt (y.take n) (0 + i) = sAt y (0 + i) := fun i hi => by simp [sAt, hi]
  have a2 : ∀ i < n, sAt ((y.drop n).take n) (0 + i) = sAt y (n + i) := fun i hi => by simp [sAt, hi]
  exact ⟨y.take n, (y.drop n).take n, by rw [two_mul, List.take_add], ⟨by simp; omega, fun i hi => a1 i (by omega) ▸ l0 i hi, num_congr a1⟩,
    ⟨by simp; omega, fun i hi => a2 i (by omega) ▸ l1 i hi, num_congr a2⟩⟩

/-- What the parts do. -/
structure Parts (p : Cert.Inv.Shape) (F : Calls) (gr ex md sg en lv rd : ℕ) : Prop where
  group : ∀ f g t, |(Nat.repeat halvedStep 30 (halvedInit 30 (f &&& word (2 ^ 30 - 1)) (g &&& word (2 ^ 30 - 1)) t)).a.toInt| ≤ 2 ^ 61 →
    F.fn gr [f, g, t] = let A := halvedGroup 30 (f &&& word (2 ^ 30 - 1)) (g &&& word (2 ^ 30 - 1)) t 0 0; [A.2.u, A.2.v, A.2.q, A.2.r, A.1]
  exact : (∃ P, (exactSpec p).Holds (F.fn ex) P) ∧ ∀ y, (F.fn ex y).length = 2 * p.n + 2
  mod : (∃ P, (modSpec p).Holds (F.fn md) P) ∧ (∃ P, (zeroSpec p).Holds (F.fn md) P) ∧ ∀ y, (F.fn md y).length = 2 * p.n + 4
  sign : ∀ f, F.fn sg [f] = [(1 - (f &&& 2)) <<< 54]
  enter : (∃ P, (enterSpec p).Holds (F.fn en) P) ∧ ∀ y, (F.fn en y).length = p.n
  leave : (∃ P, (leaveSpec p).Holds (F.fn lv) P) ∧ ∀ y, (F.fn lv y).length = 9
  reduce : ∀ y, (F.fn rd y).length = 9 ∧ (y.length = 9 → number y < 2 * p.m → number (F.fn rd y) = number y % p.m)

variable {gr ex md sg en lv rd : ℕ}

macro "rows_at " h:ident : tactic => `(tactic| simp [side, exactSpec, modSpec, zeroSpec, pairIn, valWith, valWith_limbs, Slp.eval, Slp.runLines, comb, NistP.Expr.eval,
  -add_left_inj, -add_right_inj] at $h:ident)

omit rt in
theorem Parts.exactly (H : Parts p F gr ex md sg en lv rd) (ok : fine p) {a b A B A' B'} {T : Mat} (ha : Long p.n a A) (hb : Long p.n b B)
    (sa : |A| ≤ 32 * p.m) (sb : |B| ≤ 32 * p.m) (hT : T.RowsLe (2 ^ 60)) (e1 : 2 ^ 60 * A' = T.u * A + T.v * B) (e2 : 2 ^ 60 * B' = T.q * A + T.r * B) :
    ∃ a' b', (F.fn ex (Mat.words T ++ (a ++ b))).take (2 * p.n) = a' ++ b' ∧ Long p.n a' A' ∧ Long p.n b' B' := by
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, n2, k32, -⟩ := ok
  obtain ⟨w, u, v, q, r, eA, eB⟩ := pair_in n2 k32 ha hb sa sb hT
  obtain ⟨⟨_, h⟩, len⟩ := H.exact
  obtain ⟨z, c⟩ := Spec.useSigned h o1 o2 rfl rfl w
  simp only [exactSpec, both, side, within_append, within_limbs, within_small] at z
  obtain ⟨⟨z0, z1⟩, k0, k1, -⟩ := z
  obtain ⟨a', b', e, la, lb⟩ := halves (len _) z0.1 z1.1
  have c0 := Congr.eq0 c 0; have c1 := Congr.eq0 c 1
  generalize Mat.words T ++ (a ++ b) = x at *
  rows_at c0; rows_at c1
  rw [u, v, eA, eB] at c0; rw [q, r, eA, eB] at c1
  exact ⟨a', b', e, (eq_of_quotient (f' := num 60 (sAt (F.fn ex x)) 0 p.n) e1 (by linarith) k0.1 k0.2).1 ▸ la,
    (eq_of_quotient (f' := num 60 (sAt (F.fn ex x)) p.n p.n) e2 (by linarith) k1.1 k1.2).1 ▸ lb⟩

omit rt in
theorem Parts.modulo (H : Parts p F gr ex md sg en lv rd) (ok : fine p) {a b A B} {T : Mat} (ha : Long p.n a A) (hb : Long p.n b B)
    (sa : |A| ≤ 32 * p.m) (sb : |B| ≤ 32 * p.m) (hT : T.RowsLe (2 ^ 60)) :
    ∃ a' b' A' B' j k, (F.fn md (Mat.words T ++ (a ++ b))).take (2 * p.n) = a' ++ b' ∧ Long p.n a' A' ∧ Long p.n b' B' ∧ (0 ≤ j ∧ j < 2 ^ 60) ∧ (0 ≤ k ∧ k < 2 ^ 60) ∧
      2 ^ 60 * A' = T.u * A + T.v * B + j * p.m ∧ 2 ^ 60 * B' = T.q * A + T.r * B + k * p.m := by
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, -⟩, o2⟩, o3⟩, o4⟩, -⟩, -⟩, -⟩, -⟩, n2, k32, -⟩ := ok
  obtain ⟨w, u, v, q, r, eA, eB⟩ := pair_in n2 k32 ha hb sa sb hT
  obtain ⟨⟨_, h⟩, ⟨_, hz⟩, len⟩ := H.mod
  obtain ⟨z, c⟩ := Spec.useSigned h o1 o2 rfl rfl w
  obtain ⟨-, y⟩ := Spec.useSigned hz o3 o4 rfl rfl w
  simp only [modSpec, both, side, within_append, within_limbs, within_small] at z
  obtain ⟨⟨z0, z1⟩, k0, k1, k2, k3, -⟩ := z
  obtain ⟨a', b', e, la, lb⟩ := halves (len _) z0.1 z1.1
  have c0 := Congr.eq0 c 0; have c1 := Congr.eq0 c 1; have y0 := Congr.at y 0; have y1 := Congr.at y 1
  generalize Mat.words T ++ (a ++ b) = x at *
  rows_at c0; rows_at c1; rows_at y0; rows_at y1
  rw [u, v, eA, eB, show sAt (F.fn md x) (2 * p.n) = 0 by omega] at c0
  rw [q, r, eA, eB, show sAt (F.fn md x) (2 * p.n + 1) = 0 by omega] at c1
  exact ⟨a', b', _, _, _, _, e, la, lb, k2, k3, by linarith, by linarith⟩

omit rt in
theorem and_low {f : W} {a : ℤ} (h : (2 : ℤ) ^ 30 ∣ f.toNat - a) : f &&& word (2 ^ 30 - 1) = word (a % 2 ^ 30) := by
  rw [← word_of_toNat f, word_and_low _ (by omega), emod_eq_of_dvd_sub h]

omit rt in
theorem Parts.groups (H : Parts p F gr ex md sg en lv rd) (s : Inversion.State) (f g : W) (ho : s.f % 2 = 1) (hy : |s.y| ≤ 2 ^ 40)
    (hf : (2 : ℤ) ^ 30 ∣ f.toNat - -s.f) (hg : (2 : ℤ) ^ 30 ∣ g.toNat - s.g) :
    F.fn gr [f, g, word (-(s.y + 1))] = Mat.words (mat halfDelta s 30).conj ++ [word (-((run halfDelta s 30).y + 1))] := by
  obtain ⟨e, fit⟩ := halvedInit_eq (N := 30) (by omega) (by omega) s ho
  have b := (run_abs_le halfDelta (s.halvedPacked 30) fit.1 (B := 2 ^ 61 + 2 ^ 30) (by simp only [State.halvedPacked]; rw [abs_le]; omega)
    (by simp only [State.halvedPacked]; rw [abs_le]; omega) 30).1
  rw [H.group _ _ _ (by
    rw [and_low hf, and_low hg, e, halved_run fit 30 (by simp only [State.halvedPacked]; omega)]
    rw [abs_le] at b ⊢
    simp only [halvedRegs]
    rw [word_toInt (by omega) (by omega)]; omega), and_low hf, and_low hg]
  obtain ⟨a, u, v, q, r, -⟩ := halvedGroup_holds (N := 30) (k := 30) (by omega) (by omega) (by omega) (by omega) s ho (by omega)
    (fh := word (-s.f / 2 ^ 30)) (gh := word (s.g / 2 ^ 30)) (dvd_word (by omega) (by simp)) (dvd_word (by omega) (by simp))
  simp only [Mat.words, ← a, ← u, ← v, ← q, ← r, halvedGroup, halvedFinish, List.cons_append, List.nil_append]

omit rt in
theorem next_low {u v a b r : ℤ} {f g : W} (hf : (2 : ℤ) ^ 60 ∣ f.toNat - a) (hg : (2 : ℤ) ^ 60 ∣ g.toNat - b) (e : 2 ^ 30 * r = u * a + v * b) :
    (2 : ℤ) ^ 30 ∣ ((word u * f + word v * g) >>> 30).toNat - r := by
  have h : (2 : ℤ) ^ 60 ∣ (word u * f + word v * g).toNat - 2 ^ 30 * r := by
    rw [← word_of_toNat f, ← word_of_toNat g, word_mul, word_mul, word_add, e]
    exact dvd_word (by omega) (by convert (hf.mul_left u).add (hg.mul_left v) using 1; ring)
  generalize word u * f + word v * g = w at *
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The state after i passes on X, from e = c. -/
def At (p : Cert.Inv.Shape) (X c : ℤ) (i : ℕ) (x : List W) : Prop :=
  ∃ f g d e D E, x = f ++ g ++ (d ++ e) ++ [word (-((run halfDelta (start p.m X) (60 * i)).y + 1))] ∧
    Long p.n f (-(run halfDelta (start p.m X) (60 * i)).f) ∧ Long p.n g (run halfDelta (start p.m X) (60 * i)).g ∧ Long p.n d D ∧ Long p.n e E ∧
    Tracks p.m X c (-(run halfDelta (start p.m X) (60 * i)).f) D ∧ Tracks p.m X c (run halfDelta (start p.m X) (60 * i)).g E ∧
    |D| ≤ (i + 1) * p.m ∧ |E| ≤ (i + 1) * p.m ∧ (X = 0 → (p.m : ℤ) ∣ D)

omit rt in
theorem At.length {X c i x} (h : At p X c i x) : x.length = 4 * p.n + 1 := by
  obtain ⟨f, g, d, e, _, _, rfl, a, b, c, k, -⟩ := h
  simp [a.len, b.len, c.len, k.len]; omega

omit rt in
theorem sizes (ok : fine p) : 2 ≤ p.n ∧ p.k = 32 ∧ p.m % 2 = 1 ∧ 1 < p.m ∧ 64 * p.m < 2 ^ (60 * p.n) := by
  simp only [fine, Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.2

omit rt in
theorem Parts.pass (H : Parts p F gr ex md sg en lv rd) (ok : fine p) {X c : ℤ}
    (h0 : 0 ≤ X) (hX : X ≤ p.m) {i : ℕ} (hi : i < 31) {x : List W} (h : At p X c i x) : At p X c (i + 1) ((passFn p.n gr ex md).eval F x) := by
  obtain ⟨n2, -, odd, m1, -⟩ := sizes ok
  have hM : (p.m : ℤ) % 2 = 1 := by omega
  obtain ⟨f, g, d, e, D0, E0, rfl, lf, lg, ld, le, td, te, sd, se, z⟩ := h
  have ho := run_odd halfDelta (start p.m X) hM (60 * i)
  have hy := run_y_abs_le halfDelta (start p.m X) (60 * i)
  have hb := run_abs_le halfDelta (start p.m X) hM (B := p.m) (by simp only [start]; rw [abs_le]; omega) (by simp only [start]; rw [abs_le]; omega) (60 * i)
  have hz : X = 0 → (run halfDelta (start p.m X) (60 * i)).g = 0 := fun h => (run_of_g_zero halfDelta (start p.m X) (Nat.zero_le _) h).1
  have es : run halfDelta (start p.m X) (60 * (i + 1)) = run halfDelta (run halfDelta (start p.m X) (60 * i)) (30 + 30) := by
    rw [show 60 * (i + 1) = 60 * i + (30 + 30) by ring, run_add, halfDelta_drop]
  simp only [start, abs_zero, zero_add] at hy
  unfold At
  rw [es]
  change |(run halfDelta (start p.m X) (60 * i)).y| ≤ _ at hy
  generalize run halfDelta (start p.m X) (60 * i) = s at *
  have f0 := lf.low_dvd n2; have g0 := lg.low_dvd n2
  have cut : (2 : ℤ) ^ 30 ∣ 2 ^ 60 := by norm_num
  obtain ⟨a1, a2⟩ := mat_spec halfDelta s ho 30
  have hy2 := run_y_abs_le halfDelta s 30
  have h1 := H.groups s _ _ ho (by omega) (cut.trans f0) (cut.trans g0)
  have h2 := H.groups (run halfDelta s 30) _ _ (run_odd _ _ ho 30) (by omega)
    (next_low (u := (mat halfDelta s 30).conj.u) (v := (mat halfDelta s 30).conj.v) f0 g0 (by simp only [Mat.conj]; linear_combination -a1))
    (next_low (u := (mat halfDelta s 30).conj.q) (v := (mat halfDelta s 30).conj.r) f0 g0 (by simp only [Mat.conj]; linear_combination a2))
  have er : run halfDelta (run halfDelta s 30) 30 = run halfDelta s (30 + 30) := by rw [run_add, halfDelta_drop]
  have em : (mat halfDelta (run halfDelta s 30) 30).conj.mul (mat halfDelta s 30).conj = (mat halfDelta s (30 + 30)).conj := by
    rw [mat_add, Mat.conj_mul, halfDelta_drop]
  rw [pass_eval (by omega) lf.len lg.len ld.len le.len H.exact.2 H.mod.2.2 h1 h2, er]
  simp only [word_mul, word_add]
  have rows : (mat halfDelta s (30 + 30)).conj.RowsLe (2 ^ 60) := (mat_rowsLe _ _ _).conj
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (30 + 30)
  have e1 : 2 ^ 60 * -(run halfDelta s (30 + 30)).f = (mat halfDelta s (30 + 30)).conj.u * -s.f + (mat halfDelta s (30 + 30)).conj.v * s.g := by
    simp only [Mat.conj]; linear_combination -m1
  have e2 : 2 ^ 60 * (run halfDelta s (30 + 30)).g = (mat halfDelta s (30 + 30)).conj.q * -s.f + (mat halfDelta s (30 + 30)).conj.r * s.g := by
    simp only [Mat.conj]; linear_combination m2
  have hi' : ((i : ℤ) + 1) * p.m ≤ 32 * p.m := mul_le_mul_of_nonneg_right (by omega) (by omega)
  obtain ⟨f', g', x1, lf', lg'⟩ := H.exactly ok lf lg (by rw [abs_neg]; omega) (by omega) rows e1 e2
  obtain ⟨d', e', D1, E1, j, k, x2, ld', le', hj, hk, r1, r2⟩ := H.modulo ok ld le (by omega) (by omega) rows
  rw [← em] at x1 x2
  refine ⟨f', g', d', e', D1, E1, ?_, lf', lg', ld', le', ?_, ?_, ?_, ?_, fun h => ?_⟩
  · rw [← x1, ← x2]; simp only [Mat.words, Mat.mul]
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e1 (by rw [r1]; simp) (by simp)
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e2 (by rw [r2]; simp) (by simp)
  · have := update_size (j := 0) (N := 60) (by omega) rows.1 sd se (by rw [abs_le]; omega) r1
    push_cast; linarith
  · have := update_size (j := 0) (N := 60) (by omega) rows.2 sd se (by rw [abs_le]; omega) r2
    push_cast; linarith
  · refine odd_dvd_of_dvd_pow_mul hM 60 ?_
    rw [r1, mat_of_g_zero _ _ (hz h)]
    simp only [Mat.conj, neg_zero, zero_mul, add_zero]
    exact ((z h).mul_left _).add (Dvd.intro_left _ rfl)

/-- The loop has ended, after all passes or at g = 0. -/
def Ended (p : Cert.Inv.Shape) (X c : ℤ) (N : ℕ) (x : List W) : Prop :=
  ∃ i, i ≤ N ∧ At p X c i x ∧ (i = N ∨ (run halfDelta (start p.m X) (60 * i)).g = 0)

omit rt in
theorem sign_word {f : W} : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (1 - (f &&& 2)) <<< 54 = word (s * 2 ^ 54) ∧
    ∀ a : ℤ, a = 1 ∨ a = -1 → (2 : ℤ) ^ 60 ∣ f.toNat - a → s = a := by
  have e : (f &&& 2).toNat = 2 * (f.toNat / 2 % 2) := by
    rw [BitVec.toNat_and, show (2 : W).toNat = 2 ^ 1 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with h | h <;> simp [h]
  rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with b | b <;> rw [b] at e
  · exact ⟨1, .inl rfl, by rw [show f &&& 2 = 0 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩
  · exact ⟨-1, .inr rfl, by rw [show f &&& 2 = 2 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩

omit rt in
theorem Parts.tail (H : Parts p F gr ex md sg en lv rd) (ok : fine p) (km : longOk p.n p.m) {f g d e : List W} {t} {A D : ℤ} (lf : Long p.n f A) (lg : g.length = p.n)
    (ld : Long p.n d D) (le : e.length = p.n) (sd : |D| ≤ 31 * p.m) :
    ∃ (s : ℤ) (Y : ℕ), (A = 1 ∨ A = -1 → s = A) ∧ Y = number ((tailFn p.n p.m sg md lv rd).eval F (f ++ g ++ (d ++ e) ++ [t])) ∧ Y < p.m ∧ (p.m : ℤ) ∣ 64 * Y - s * D := by
  obtain ⟨n2, -, odd, m1, m64⟩ := sizes ok
  have m64 : 64 * (p.m : ℤ) < 2 ^ (60 * p.n) := by exact_mod_cast m64
  obtain ⟨s, hs, e', k⟩ := sign_word (f := f.getD 0 0)
  obtain ⟨d', e'', D1, _, j, _, x, ld', -, hj, -, r, -⟩ := H.modulo ok (T := ⟨s * 2 ^ 54, 2 ^ 59, 0, 0⟩) ld (.of km) (by omega) (by rw [abs_le]; omega)
    (by rcases hs with rfl | rfl <;> simp [Mat.RowsLe])
  rw [tail_eval (by omega) lf.len lg ld.len le (H.sign _) H.mod.2.2 H.leave.2 fun y => (H.reduce y).1, e']
  have x' := congrArg (List.take p.n) x
  rw [List.take_take, min_eq_left (by omega), List.take_left' ld'.len] at x'
  erw [x']
  simp only at r
  rw [abs_le] at sd
  have : 0 ≤ j * p.m ∧ j * p.m ≤ 2 ^ 60 * p.m := by constructor <;> nlinarith
  have d0 : 0 ≤ D1 ∧ D1 < 2 * p.m := by rcases hs with rfl | rfl <;> constructor <;> linarith
  simp only [fine, Bool.and_eq_true] at ok
  obtain ⟨⟨_, L⟩, ll⟩ := H.leave
  obtain ⟨y, t1, t2⟩ := through1 L.refines ok.1.1.2 ok.1.2 (.cons (ld'.unsigned (by omega) d0.1 (by omega)) .nil)
  rw [Cert.Inv.range_map_getD (ll _)] at t1
  have t1 := (result_holds t1).1
  rw [show words (F.fn lv d') (List.range 9) = _ from Cert.Inv.range_map_getD (ll _)] at t1
  have l : (number (F.fn lv d') : ℤ) = D1 := by
    have : (1 : ℤ) * (y : ℤ) = (D1.toNat : ℤ) := List.head_eq_of_cons_eq t2
    omega
  refine ⟨s, _, fun h => k A h (lf.low_dvd n2), rfl, ?_⟩
  rw [(H.reduce _).2 (ll _) (by omega)]
  refine ⟨Nat.mod_lt _ (by omega), odd_dvd_of_dvd_pow_mul (by omega) 54 ?_⟩
  have : (p.m : ℤ) ∣ D1 - D1 % p.m := Int.dvd_self_sub_emod
  push_cast
  rw [l]
  convert (Dvd.intro_left (2 ^ 59 + j) rfl : (p.m : ℤ) ∣ _).sub (this.mul_left (2 ^ 60)) using 1
  linear_combination r

/-- What is checked by computation of the numbers of a modulus. -/
def numbersOk (p : Cert.Inv.Shape) (scale passes bits : ℕ) : Bool :=
  fine p && longOk p.n p.m && longOk p.n (-p.m) && longOk p.n 0 && longOk p.n (64 * scale % p.m) &&
    decide (passes ≤ 30 ∧ 129 * bits ≤ 56 * (60 * passes) + 110 ∧ p.m ≤ 2 ^ bits)

omit rt in
theorem Parts.start (H : Parts p F gr ex md sg en lv rd) {scale N bits} (ok : numbersOk p scale N bits) {x : List W} (l : x.length = 9) (hx : number x < p.m) :
    At p (number x) (64 * scale % p.m) 0 ((startFn p.n p.m scale en).eval F x) := by
  simp only [numbersOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ok, -⟩, k0⟩, k1⟩, k2⟩, -⟩ := ok
  obtain ⟨-, -, -, m1, -⟩ := sizes ok
  simp only [fine, Bool.and_eq_true] at ok
  obtain ⟨⟨_, E⟩, le⟩ := H.enter
  have w : words x (List.range 9) = x := Cert.Inv.range_map_getD l
  obtain ⟨y, t1, t2⟩ := through1 E.refines ok.1.1.1.1.2 ok.1.1.1.2 (.cons (number_holds (w.symm ▸ hx)) .nil)
  rw [Cert.Inv.range_map_getD (le _)] at t1
  have : (1 : ℤ) * (y : ℤ) = (number (words x (List.range 9)) : ℤ) := List.head_eq_of_cons_eq t2
  obtain rfl : y = number x := by rw [w] at this; omega
  have mp : (0 : ℤ) < p.m := by omega
  have c0 := Int.emod_nonneg (64 * scale) mp.ne'; have c1 := Int.emod_lt_of_pos (64 * scale) mp
  exact ⟨_, _, _, _, 0, _, start_eval l (le x), .of k0, .ofUnsigned (le x) t1, .of k1, .of k2, by simp [Tracks, Inversion.start, run],
    by simp [Tracks, Inversion.start, run, mul_comm], by simp, by rw [abs_le]; push_cast; omega, fun _ => dvd_zero _⟩

omit rt in
theorem Parts.finish (H : Parts p F gr ex md sg en lv rd) {scale N bits} (ok : numbersOk p scale N bits) [hp : _root_.Fact p.m.Prime] {X : ℕ} (hx : X < p.m) {z}
    (h : Ended p X (64 * scale % p.m) N z) : number ((tailFn p.n p.m sg md lv rd).eval F z) = ((scale : ZMod p.m) / X).val := by
  simp only [numbersOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ok, km⟩, -⟩, -⟩, -⟩, hN⟩ := ok
  obtain ⟨n2, -, odd, m1, -⟩ := sizes ok
  have mp : (0 : ℤ) < p.m := by omega
  obtain ⟨i, hi, ⟨f, g, d, e, D, E', rfl, lf, lg', ld, le', td, -, sd, -, z⟩, fin⟩ := h
  obtain ⟨s, y, hs, hY, y1, y2⟩ := H.tail ok km lf lg'.len ld le'.len (sd.trans (mul_le_mul_of_nonneg_right (by omega) mp.le))
  rw [← hY]
  refine val_of y1 ?_
  have cast : ∀ {a : ℤ}, (p.m : ℤ) ∣ a → (a : ZMod p.m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := p.m) (a := y) (by omega) 6 (by
      convert y2.add ((z (by omega)).mul_left s) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd p.m X = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : -(run halfDelta (Inversion.start p.m X) (60 * i)).f = 1 ∨ -(run halfDelta (Inversion.start p.m X) (60 * i)).f = -1 := by
      rcases fin with rfl | fin
      · have := halfDelta_unit hN.2.1 (Input.of_le (b := bits) (f := p.m) (g := X) (by omega) (by omega) (by omega) (by exact_mod_cast hN.2.2)) gcd
        omega
      · have := run_gcd halfDelta (Inversion.start p.m X) (show (p.m : ℤ) % 2 = 1 by omega) (60 * i)
        rw [fin, Int.gcd_zero_right] at this
        replace this := this.trans gcd
        omega
    rw [← hs unit] at td
    have ss : s * s = 1 := by rw [hs unit]; rcases unit with h | h <;> rw [h] <;> rfl
    have c : (p.m : ℤ) ∣ 64 * scale - 64 * scale % p.m := Int.dvd_self_sub_emod
    have := cast (odd_dvd_of_dvd_pow_mul (M := p.m) (a := y * X - scale) (by omega) 6 (by
      convert ((y2.mul_left X).add (td.mul_left s)).sub c using 1
      linear_combination (64 * scale % p.m : ℤ) * ss))
    have nz : (X : ZMod p.m) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_div_iff nz]; exact sub_eq_zero.1 this

omit rt in
/-- STATUS: with all passes, the parts give scale/x modulo m. -/
theorem Parts.inverts (H : Parts p F gr ex md sg en lv rd) {scale N bits} (ok : numbersOk p scale N bits) [_root_.Fact p.m.Prime] {st ps pa tl}
    (h1 : ∀ x, F.fn st x = (startFn p.n p.m scale en).eval F x) (h2 : ∀ x, F.fn pa x = (passFn p.n gr ex md).eval F x)
    (h3 : ∀ x, F.fn ps x = (repeatFn pa (4 * p.n + 1) N).eval F x) (h4 : ∀ x, F.fn tl x = (tailFn p.n p.m sg md lv rd).eval F x)
    {x : List W} (l : x.length = 9) (hx : number x < p.m) : number ((inverseFn p.n st ps tl).eval F x) = ((scale : ZMod p.m) / number x).val := by
  have o := ok
  simp only [numbersOk, Bool.and_eq_true, decide_eq_true_eq] at o
  have a := H.start ok l hx
  rw [← h1] at a
  have b := repeat_keeps (F := F) (f := pa) (t := N) (At p (number x) (64 * scale % p.m)) (fun _ _ => At.length)
    (fun i y hi r => h2 y ▸ H.pass o.1.1.1.1.1 (by omega) (by omega) (by omega) r) a
  rw [← h3] at b
  rw [inverse_eval l a.length b.length (fun y => by rw [h4]; simp [Fn.eval, tailFn, nodes]), h4]
  exact H.finish ok hx ⟨N, le_rfl, b, .inl rfl⟩

/-- The lane of INVERT, from a function that inverts. -/
theorem inverse_lane {C : Curve} {R : C.S} {X : Format C.p} {f : List W → List W} {m : ℕ} (len : ∀ x, (f x).length = 9) (cut : ∀ x, f x = f (words x (List.range 9)))
    (h : ∀ x, x.length = 9 → number x < m → number (f x) = if m = C.n then (R / 2 / (number x : C.S)).val else ((number x : C.F)⁻¹).val) (x) :
    Lane.Holds X (ideal C R) x ((List.range 9).map ((f x).getD · 0)) { name := "inverse", ins := [.const m, .data 0 (List.range 9)], outs := [.data 0 (List.range 9) 0] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [m] := h1
  have h2 : _ = [number (words x (List.range 9))] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, Cert.Inv.range_map_getD (len x),
    show words (f x) (List.range 9) = f x from Cert.Inv.range_map_getD (len x)]
  rw [cut, h _ (by simp [words]) pre.2]

omit rt in
theorem eval_cut (g : Fn) (x : List W) : g.eval F x = g.eval F (words x (List.range g.nIn)) := by
  have : (List.range g.nIn).map ((words x (List.range g.nIn)).getD · 0) = (List.range g.nIn).map (x.getD · 0) :=
    List.map_congr_left fun i hi => by simp [words, List.mem_range.1 hi]
  simp only [Fn.eval, Fn.nodes, this]

end NistP.Small.Inv
