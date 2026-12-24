import NistP.GoSmall.Words.ModulusModel
import NistP.Word.NormSound
import NistP.Cert.Inv.PortableArith
import NistP.Cert.Inv.PortableParts
import NistP.Inversion.InverseWord
/-! # The values of the parts -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv NistP.Inversion

set_option maxHeartbeats 400000
set_option maxRecDepth 10000
variable {F : Calls} {σ : Nat → W}

theorem evC (v : W) : (Atom.c v).eval σ = v := rfl
theorem evN (n : Nat) : (Atom.n n).eval σ = σ n := rfl

abbrev Gives (F : Calls) (T : Table) : Prop := ∀ i g, T[i]?.join = some g → ∀ x, F.fn i x = g.eval F x

theorem Gives.inlines {T} (h : Gives F T) (p : Nat → Bool) : Inlines F (pickTable p T 0) :=
  fun i g hg => h i g (by have := (pickTable_get T 0 i g hg).2; simp at this; simp [this])

theorem isFn_sound {T l i g} (h : Gives F T) (c : isFn T l i g = true) (x : List W) : F.fn i x = g.eval F x := by
  unfold isFn at c
  split at c
  · rw [h _ _ ‹_›, sameFn_sound (h.inlines _) c]
  · cases c

theorem Gives.part {T E : Table} {b n : Nat} (h : Gives F T) (c : ((T.drop b).take n == E) = true) {i g} (e : E[i]? = some (some g)) :
    ∀ x, F.fn (b + i) x = g.eval F x := by
  refine h _ _ ?_
  rw [← beq_iff_eq.1 c, List.getElem?_take] at e
  split at e
  · rw [List.getElem?_drop] at e; simp [e]
  · cases e

def seg (σ : Nat → W) (s k : Nat) : List W := (List.range k).map fun i => σ (s + i)

@[simp] theorem seg_length (s k : Nat) : (seg σ s k).length = k := by simp [seg]
theorem seg_getD {s k i : Nat} (h : i < k) : (seg σ s k).getD i 0 = σ (s + i) := by simp [seg, h]
theorem nodes_eval (s k : Nat) : (nodesTo s k).map (·.eval σ) = seg σ s k := by simp [nodesTo, seg, Atom.eval]
theorem seg_add (s a b : Nat) : seg σ s (a + b) = seg σ s a ++ seg σ (s + a) b := by
  simp [seg, List.range_add, Function.comp_def, Nat.add_assoc]
theorem seg_of {s k : Nat} {y : List W} (h : ∀ j, j < k → σ (s + j) = y.getD j 0) (l : y.length = k) : y = seg σ s k := by
  rw [← range_map_getD l]; exact List.map_congr_left fun j hj => (h j (List.mem_range.1 hj)).symm

theorem opened (f : Fn) (x : List W) (w : wfBody f.nIn f.body = true) (l : x.length = f.nIn) :
    ∃ σ, Sat F σ f.nIn f.body ∧ x = seg σ 0 f.nIn ∧ f.eval F x = f.outs.map (·.eval σ) :=
  ⟨_, f.nodes_sat F x w, seg_of (fun j hj => by rw [Nat.zero_add, f.nodes_in F x j hj]) l, rfl⟩

theorem wf_nodes {s k i : Nat} (h : s + k ≤ i) : (nodesTo s k).all (·.lt i) = true := by
  simp only [nodesTo, List.all_map, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq]; omega

theorem consts_eval (b n v) : (consts b n v).map (·.eval σ) = (consts b n v).map (·.eval fun _ => 0) := by
  simp [consts, k, Function.comp_def, Atom.eval]
theorem wf_consts (b n v i) : (consts b n v).all (·.lt i) = true := by simp [consts, k, Atom.lt]
def constWords (b n : Nat) (v : Int) : List W := (consts b n v).map (·.eval fun _ => 0)
theorem consts_words (b n v) : (consts b n v).map (·.eval σ) = constWords b n v := consts_eval ..
@[simp] theorem constWords_length (b n v) : (constWords b n v).length = 9 := by simp [constWords, consts]

def cover (l : List W) : List W := l.map (· ^^^ veil)
@[simp] theorem cover_length (l) : (cover l).length = l.length := by simp [cover]
theorem flip_flip (a : W) : a ^^^ veil ^^^ veil = a := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem cover_getD {l : List W} {i} (h : i < l.length) : (cover l).getD i 0 = l.getD i 0 ^^^ veil := by simp [cover, List.getD_eq_getElem?_getD, h]
theorem cover_cover (l) : cover (cover l) = l := by simp [cover, Function.comp_def, flip_flip]
theorem covered_words (b n v) : (covered (consts b n v)).map (·.eval σ) = cover (constWords b n v) := by simp [covered, cover, constWords, Function.comp_def, Atom.eval]
theorem flips_sat {s n i : Nat} {r} (h : Sat F σ i (flips s n ++ r)) : seg σ i n = cover (seg σ s n) ∧ Sat F σ (i + n) r := by
  induction n generalizing r with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    rw [flips, List.range_succ, List.map_append, List.append_assoc] at h
    obtain ⟨a, b, c⟩ := ih h
    refine ⟨?_, c⟩
    rw [seg_add, seg_add, a, cover, cover, List.map_append]
    exact congrArg _ (by simpa [seg, o, Stmt.Sat, Op.eval, Atom.eval] using b)

theorem id_eval {n} {x : List W} (l : x.length = n) : (idFn n).eval F x = x := by
  obtain ⟨σ, -, e, r⟩ := opened (F := F) (idFn n) x rfl l
  rw [r, e]; exact nodes_eval ..

theorem comp_eval {n f g} {x : List W} (l : x.length = n) (lf : (F.fn f x).length = n) (lg : (F.fn g (F.fn f x)).length = n) :
    (compFn n f g).eval F x = F.fn g (F.fn f x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (compFn n f g) x (by
    simp only [compFn, wfBody, Stmt.atoms, Stmt.width, wf_nodes (show 0 + n ≤ n by omega), wf_nodes (Nat.le_refl (n + n))]; rfl) l
  rw [r]; clear r
  simp only [compFn, Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e ⊢
  rw [← e] at s
  rw [← seg_of s.1 lf] at s
  rw [seg_of s.2.1 lg, two_mul]

/-- What each call keeps, the repeated calls keep. -/
theorem repeats_keep {T b n f m} (h : Gives F T) (c : ((T.drop b).take (m + 1) == repeats n f b m) = true) (R : Nat → List W → Prop)
    (len : ∀ i x, R i x → x.length = n) (N : Nat) (step : ∀ i x, i < N → R i x → R (i + 1) (F.fn f x)) :
    ∀ j, j ≤ m → ∀ i x, i + j ≤ N → R i x → R (i + j) (F.fn (b + j) x)
  | 0, _, i, x, _, r => by rw [h.part c (i := 0) rfl, id_eval (len _ _ r)]; exact r
  | j + 1, hj, i, x, hi, r => by
    have a := step i x (by omega) r
    have z := repeats_keep h c R len N step j (by omega) (i + 1) _ (by omega) a
    rw [h.part c (g := compFn n f (b + j)) (by simp [repeats, show j < m by omega]), comp_eval (len _ _ r) (len _ _ a) (len _ _ z)]
    rwa [show i + (j + 1) = i + 1 + j by omega]

theorem step_eval (a g c : W) : stepFn.eval F [a, g, c] =
    [(halvedStep ⟨a, g, c⟩).a, (halvedStep ⟨a, g, c⟩).g, (halvedStep ⟨a, g, c⟩).c] := by
  simp [stepFn, o, k, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop, halvedStep, sar]

theorem and_ones (a : W) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
theorem xor_ones (a : W) : a ^^^ 18446744073709551615#64 = ~~~a := BitVec.xor_allOnes

theorem shl_mul (a b : W) (n : Nat) : a <<< n * b = a * (b <<< n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]; ac_rfl

theorem column_eq (f v g i : W) : (f <<< 30 - v * g) * i = f * (i <<< 30) - v * (g * i) := by
  simp only [← shl_mul, BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul, BitVec.mul_assoc]

theorem group_eval {s} (hs : ∀ a g c, F.fn s [a, g, c] = [(Nat.repeat halvedStep 30 ⟨a, g, c⟩).a, (Nat.repeat halvedStep 30 ⟨a, g, c⟩).g,
    (Nat.repeat halvedStep 30 ⟨a, g, c⟩).c]) (f g t : W) :
    (groupFn s).eval F [f, g, t] =
      let A := halvedGroup 30 (f &&& word (2 ^ 30 - 1)) (g &&& word (2 ^ 30 - 1)) t 0 0
      [A.2.u, A.2.v, A.2.q, A.2.r, A.1] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (groupFn s) [f, g, t] (by rfl) rfl
  rw [r]; clear r
  simp only [groupFn, newton, column, o, k, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil,
    hs, Nat.reduceAdd, Op.eval, seg, List.range, List.range.loop, List.cons.injEq] at s e ⊢
  obtain ⟨rfl, rfl, rfl, -⟩ := e
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h21, h22, h23, h24, h25, h26,
    h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, -⟩ := s
  have a := h18 0 (by omega); have b := h18 1 (by omega); have c := h18 2 (by omega)
  have i : σ 15 = inv40 (σ 3) := by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5]; rfl
  have w : halvedInit 30 (σ 3) (σ 4) (σ 2) = ⟨σ 16, σ 17, σ 2⟩ := by rw [h16, h17]; rfl
  change σ 3 = σ 0 &&& word (2 ^ 30 - 1) at h3
  change σ 4 = σ 1 &&& word (2 ^ 30 - 1) at h4
  simp only [← h3, ← h4, halvedGroup, w, ← i, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.reduceAdd] at a b c ⊢
  rw [← a, ← b, ← c]
  have v : σ 22 = sar (σ 18 + word (2 ^ (30 - 1))) 30 := by rw [h22, h21]; rfl
  have z : σ 24 = sar (σ 19 + word (2 ^ 30)) (30 + 1) := by rw [h24, h23]; rfl
  simp only [halvedFinish, ← v, ← z, List.cons.injEq, and_true, true_and]
  constructor
  · rw [h34, h33, h32, h31, h30, h29, h28, h27, h26, h25, ← column_eq]; rfl
  · rw [h42, h41, h40, h39, h38, h37, h36, h35, ← column_eq]; rfl

theorem tie_eval {f c} {x : List W} (l : x.length = 22) (lf : (F.fn f (x ++ [c])).length = 18) : (tieFn f c).eval F x = F.fn f (x ++ [c]) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (tieFn f c) x (by rfl) l
  rw [r]; clear r
  simp only [tieFn, Sat, Stmt.Sat, nodes_eval, List.map_append, List.map_cons, List.map_nil, evC, evN] at s e ⊢
  rw [← e] at s
  rw [seg_of s.1 lf]

theorem via_eval {g n} (hn : 1 ≤ n ∧ n ≤ 9) {x t : List W} (l : x.length = 18) (lt : t.length = 4) (lg : ∀ y, (F.fn g y).length = 22) :
    (viaFn g n).eval F (cover x ++ t) = (List.range 18).map fun i => (if i % 9 < n then
      (F.fn g (x ++ t ++ [sar (x.getD (n - 1) 0) 63, sar (x.getD (9 + (n - 1)) 0) 63])).getD i 0 else 0) ^^^ veil := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (viaFn g n) (cover x ++ t) (by obtain ⟨h1, h2⟩ := hn; interval_cases n <;> rfl) (by simp [viaFn, l, lt])
  rw [r]; clear r
  simp only [viaFn, List.append_assoc] at s e ⊢
  rw [seg_add 0 18 4] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [l])
  obtain ⟨u, s⟩ := flips_sat s
  rw [← e1, cover_cover] at u
  simp only [o, k, Sat, Stmt.Sat, Stmt.width, nodes_eval, List.cons_append, List.nil_append, List.map_append, List.map_cons, List.map_nil, evC, evN, Op.eval, Nat.reduceAdd] at s
  have a : σ 40 = sar (x.getD (n - 1) 0) 63 := by rw [s.1, ← u, seg_getD (by omega)]; rfl
  have b : σ 41 = sar (x.getD (9 + (n - 1)) 0) 63 := by rw [s.2.1, ← u, seg_getD (by omega), ← Nat.add_assoc]; rfl
  have c := seg_of s.2.2.1 (lg _)
  have d := (flips_sat (r := []) (by simpa using s.2.2.2)).1
  rw [a, b, u, ← e2] at c
  rw [List.map_map, c]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  simp only [Function.comp]
  split
  · rw [evN, ← seg_getD (σ := σ) (s := 64) hi, d, cover_getD (by simpa using hi), seg_getD hi, seg_getD (by omega)]
  · rw [evC]; rfl

theorem pass_eval {gr up inv} {f g d e : List W} {t : W} (lf : f.length = 9) (lg : g.length = 9) (ld : d.length = 9) (le : e.length = 9)
    (lu : ∀ y, (F.fn up y).length = 18) {u v q r t' u' v' q' r' t'' : W}
    (h1 : F.fn gr [f.getD 0 0, g.getD 0 0, t] = [u, v, q, r, t'])
    (h2 : F.fn gr [sar (u * f.getD 0 0 + v * g.getD 0 0) 30, sar (q * f.getD 0 0 + r * g.getD 0 0) 30, t'] = [u', v', q', r', t'']) :
    (passFn gr up inv).eval F (cover f ++ cover g ++ (d ++ e) ++ [t]) =
      F.fn up (cover f ++ cover g ++ [u' * u + v' * q, u' * v + v' * r, q' * u + r' * q, q' * v + r' * r, 0]) ++
      F.fn up (d ++ e ++ [u' * u + v' * q, u' * v + v' * r, q' * u + r' * q, q' * v + r' * r, inv]) ++ [t''] := by
  obtain ⟨σ, s, x, z⟩ := opened (F := F) (passFn gr up inv) (cover f ++ cover g ++ (d ++ e) ++ [t]) (by rfl)
    (by simp [passFn, lf, lg, ld, le])
  rw [z]; clear z
  simp only [passFn, dot, o, k, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil, List.map_append,
    nodes_eval, Nat.reduceAdd, Op.eval] at s x ⊢
  rw [seg_add 0 36 1, seg_add 0 18 18] at x
  obtain ⟨x, xt⟩ := List.append_inj x (by simp [lf, lg, ld, le])
  obtain ⟨x1, x2⟩ := List.append_inj x (by simp [lf, lg])
  have t0 : σ 36 = t := by simpa [seg] using xt.symm
  obtain ⟨h37, h38, a, h44, h45, h46, h47, h48, h49, h50, h51, b, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, c, c', -⟩ := s
  have f0 : σ 37 = f.getD 0 0 := by
    rw [h37, ← seg_getD (σ := σ) (s := 0) (k := 18) (i := 0) (by omega), ← x1, List.getD_append _ _ _ _ (by simp [lf]), cover_getD (by omega), flip_flip]
  have g0 : σ 38 = g.getD 0 0 := by
    rw [h38, ← seg_getD (σ := σ) (s := 0) (k := 18) (i := 9) (by omega), ← x1, List.getD_append_right _ _ _ _ (by simp [lf]), cover_length, lf, cover_getD (by omega), flip_flip]
  rw [f0, g0, t0, h1] at a
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega); have a4 := a 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.reduceAdd] at a0 a1 a2 a3 a4
  rw [show σ 47 = sar (u * f.getD 0 0 + v * g.getD 0 0) 30 by rw [h47, h46, h45, h44, a0, a1, f0, g0]; rfl,
    show σ 51 = sar (q * f.getD 0 0 + r * g.getD 0 0) 30 by rw [h51, h50, h49, h48, a2, a3, f0, g0]; rfl, a4, h2] at b
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega); have b4 := b 4 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.reduceAdd] at b0 b1 b2 b3 b4
  have c := seg_of c (lu _); have c' := seg_of c' (lu _)
  simp only [h59, h58, h57, h62, h61, h60, h65, h64, h63, h68, h67, h66, a0, a1, a2, a3, b0, b1, b2, b3, ← x1, ← x2, Nat.zero_add] at c c'
  rw [seg_add 69 18 18, b4, ← c, ← c']; rfl

theorem stop_eval {pass rest} {x : List W} (l : x.length = 37) (lp : (F.fn pass x).length = 37) (lr : (F.fn rest (F.fn pass x)).length = 37) :
    (stopFn pass rest).eval F x = F.fn rest (F.fn pass x) ∨
    (stopFn pass rest).eval F x = F.fn pass x ∧ ∀ i, i < 9 → (F.fn pass x).getD (9 + i) 0 ^^^ veil = 0 := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (stopFn pass rest) x (by rfl) l
  rw [r]; clear r
  have m : ∀ i, i < 37 → σ (129 + i) = if σ 91 = 0 then σ (37 + i) else σ (92 + i) := by
    have := s
    simp only [stopFn, flips, o, k, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN,
      Nat.reduceAdd, Op.eval] at this
    intro i hi; interval_cases i <;> simp only [Nat.reduceAdd, this]
  simp only [stopFn, flips, o, k, List.range_succ (n := 6), List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width,
    evC, evN, Nat.reduceAdd, Op.eval, nodes_eval] at s e ⊢
  obtain ⟨a, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, b, -⟩ := s
  rw [← e] at a
  have a := seg_of a lp
  rw [← a] at b
  have b := seg_of b lr
  by_cases c : σ 90 = 0
  · have : σ 91 = 0 := h91.trans (if_pos c)
    refine .inr ⟨by rw [a]; exact List.map_congr_left fun i hi => by rw [m i (List.mem_range.1 hi), if_pos this], fun i hi => ?_⟩
    rw [h90, h89, h88, h87, h86, h85, h84, h83, h82, h81, h80, h79, h78, h77, h76, h75, h74] at c
    simp only [BitVec.or_eq_zero_iff, BitVec.ofNat_eq_ofNat] at c
    rw [a, seg_getD (by omega)]
    interval_cases i <;> simp only [Nat.reduceAdd, Nat.add_zero, BitVec.ofNat_eq_ofNat, c]
  · have : σ 91 ≠ 0 := fun z => absurd ((h91.trans (if_neg c)).symm.trans z) (by decide)
    exact .inl (by rw [b]; exact List.map_congr_left fun i hi => by rw [m i (List.mem_range.1 hi), if_neg this])

theorem tail_eval {p up lv rd inv} {f d : List W} (lf : f.length = 9) (ld : d.length = 9) (lu : ∀ y, (F.fn up y).length = 18)
    (ll : ∀ y, (F.fn lv y).length = 9) (lr : ∀ y, (F.fn rd y).length = 9) :
    (tailFn p up lv rd inv).eval F (cover f ++ d) =
      F.fn rd (F.fn lv (cover ((F.fn up (d ++ cover (constWords 60 p.n p.m) ++ [(1 - (f.getD 0 0 &&& 2)) <<< 54, word (2 ^ 59), 0, 0, inv])).take 9))) := by
  obtain ⟨σ, s, x, z⟩ := opened (F := F) (tailFn p up lv rd inv) (cover f ++ d) (by rfl) (by simp [tailFn, lf, ld])
  rw [z]; clear z
  simp only [tailFn, List.cons_append, List.nil_append, List.append_assoc] at s
  obtain ⟨h18, h19, h20, h21, a, s⟩ := s
  obtain ⟨u, b, c, -⟩ := flips_sat s
  simp only [tailFn, o, k, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil, List.map_append, nodes_eval, covered_words,
    Nat.reduceAdd, Op.eval] at h18 h19 h20 h21 a u b c x ⊢
  rw [seg_add 0 9 9] at x
  obtain ⟨x1, x2⟩ := List.append_inj x (by simp [lf])
  have a := seg_of a (lu _); have b := seg_of b (ll _); have c := seg_of c (lr _)
  have f0 : σ 18 = f.getD 0 0 := by rw [h18, ← seg_getD (σ := σ) (s := 0) (k := 9) (i := 0) (by omega), ← x1, cover_getD (by omega), flip_flip]
  rw [show σ 21 = (1 - (f.getD 0 0 &&& 2)) <<< 54 by rw [h21, h20, h19, f0]; rfl, ← x2] at a
  rw [← c, ← b, u, List.append_assoc]
  change _ = F.fn rd (F.fn lv (cover (List.take 9 (F.fn up (d ++ (cover (constWords 60 p.n p.m) ++ [_, BitVec.ofInt 64 (2 ^ 59), BitVec.ofInt 64 0, BitVec.ofInt 64 0, inv]))))))
  rw [a, seg_add 22 9 9, List.take_left' (seg_length ..)]

theorem inverse_eval {p : Shape} {scale en rest tl : Nat} {x : List W} (l : x.length = 9) (le : (F.fn en x).length = 9) (lt : ∀ y, (F.fn tl y).length = 9)
    {f g d e : List W} {t : W} (lf : f.length = 9) (lg : g.length = 9) (ld : d.length = 9) (le' : e.length = 9)
    (h : F.fn rest (cover (constWords 60 p.n (-p.m)) ++ cover (F.fn en x) ++ (cover (constWords 60 p.n 0) ++ cover (constWords 60 p.n (64 * scale % p.m))) ++ [word (-1)]) =
      f ++ g ++ (d ++ e) ++ [t]) : (inverseFn p scale en rest tl).eval F x = F.fn tl (f ++ d) := by
  obtain ⟨σ, s, x', z⟩ := opened (F := F) (inverseFn p scale en rest tl) x (by rfl) l
  rw [z]; clear z
  obtain ⟨a, s⟩ := s
  obtain ⟨u, b, c, -⟩ := flips_sat s
  simp only [inverseFn, k, Sat, Stmt.Sat, Stmt.width, evC, evN, List.map_cons, List.map_nil, List.map_append, nodes_eval, covered_words,
    Nat.reduceAdd] at a u b c x' ⊢
  rw [← x'] at a
  rw [u, ← seg_of a le, List.append_assoc (_ ++ _) (cover (constWords 60 p.n 0))] at b
  erw [h] at b
  have b := seg_of b (by simp [lf, lg, ld, le'])
  rw [seg_add 27 36 1, seg_add 27 18 18, seg_add 27 9 9, seg_add _ 9 9] at b
  obtain ⟨b, -⟩ := List.append_inj b (by simp [lf, lg, ld, le'])
  obtain ⟨b1, b2⟩ := List.append_inj b (by simp [lf, lg])
  rw [(List.append_inj b1 (by simp [lf])).1, (List.append_inj b2 (by simp [ld])).1]
  exact (seg_of c (lt _)).symm

theorem mask_eval {m sub : Nat} {x z : List W} {c : W} (l : x.length = 9) (lz : z.length = 9) (h : F.fn sub (x ++ constWords 64 9 m) = z ++ [c]) :
    (c = 0 → (maskFn m sub).eval F x = z) ∧ (c = 1 → (maskFn m sub).eval F x = x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (maskFn m sub) x (by rfl) l
  rw [r]; clear r
  simp only [maskFn, o, k, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat,
    Stmt.width, evC, evN, Nat.reduceAdd, Nat.reduceMul, Op.eval, List.map_append, nodes_eval, consts_words] at s e ⊢
  obtain ⟨a, h19, s⟩ := s
  rw [← e, h] at a
  have a := seg_of a (by simp [lz])
  rw [seg_add 9 9 1] at a
  obtain ⟨a, a'⟩ := List.append_inj a (by simp [lz])
  have hc : σ 18 = c := by simpa [seg] using a'.symm
  rw [a, e]
  constructor <;> rintro rfl <;> simp [seg, List.range, List.range.loop, s, h19, hc, and_ones, ← BitVec.xor_assoc]

theorem range_eval {m sub zero : Nat} {x z : List W} {c n : W} (l : x.length = 9) (lz : z.length = 9) (h : F.fn sub (x ++ constWords 64 9 m) = z ++ [c])
    (hz : F.fn zero x = [n]) : (rangeFn m sub zero).eval F x = [c &&& ~~~n] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (rangeFn m sub zero) x (by rfl) l
  rw [r]; clear r
  simp only [rangeFn, o, k, List.map, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, List.map_append, nodes_eval, consts_words] at s e ⊢
  obtain ⟨a, b, h20, h21, -⟩ := s
  rw [← e] at a b
  have a := a 9 (by omega); have b := b 0 (by omega)
  rw [h, List.getD_append_right _ _ _ _ (by omega), lz] at a
  rw [hz] at b
  rw [h21, h20, a, b]
  simp [xor_ones]

open Classical in
theorem zero_eval {x : List W} (l : x.length = 9) : zeroFn.eval F x = [if ∀ i, i < 9 → x.getD i 0 = 0 then 1 else 0] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) zeroFn x rfl l
  rw [r]; clear r
  simp only [zeroFn, o, k, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evC, evN,
    Nat.reduceAdd, Op.eval] at s e ⊢
  obtain ⟨h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, -⟩ := s
  have : (∀ i, i < 9 → x.getD i 0 = 0) ↔ σ 16 = 0 := by
    rw [h16, h15, h14, h13, h12, h11, h10, h9, e]
    simp only [BitVec.or_eq_zero_iff, BitVec.ofNat_eq_ofNat]
    refine ⟨fun h => ?_, fun h i hi => (seg_getD hi).trans (by interval_cases i <;> simp [h])⟩
    have := fun i hi => (seg_getD (σ := σ) (s := 0) hi).symm.trans (h i hi)
    exact ⟨⟨⟨⟨⟨⟨⟨⟨this 0 (by omega), this 1 (by omega)⟩, this 2 (by omega)⟩, this 3 (by omega)⟩, this 4 (by omega)⟩, this 5 (by omega)⟩,
      this 6 (by omega)⟩, this 7 (by omega)⟩, this 8 (by omega)⟩
  rw [h20, h19, h18, h17]
  simp only [this]
  generalize σ 16 = a
  have : (if a = 0 then 1 else 0 : W) = ((a ||| 0 - a) >>> 63) ^^^ 1 := by
    split
    · subst a; decide
    · have lt := (a ||| 0 - a).isLt
      have l1 : a.toNat ≤ (a ||| 0 - a).toNat := by rw [BitVec.toNat_or]; exact Nat.left_le_or
      have l2 : (0 - a).toNat ≤ (a ||| 0 - a).toNat := by rw [BitVec.toNat_or]; exact Nat.right_le_or
      rw [show (a ||| 0 - a) >>> 63 = 1 by generalize a ||| 0 - a = b at *; bv_omega]; decide
  rw [this]; rfl

theorem mul_eval {fr rd} {x : List W} (l : x.length = 18) (lf : (F.fn fr x).length = 9) (lr : ∀ y, (F.fn rd y).length = 9) :
    (mulFn fr rd).eval F x = F.fn rd (F.fn fr x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (mulFn fr rd) x (by rfl) l
  rw [r]; clear r
  simp only [mulFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.reduceAdd] at s e ⊢
  rw [← e] at s
  rw [← seg_of s.1 lf] at s
  rw [seg_of s.2.1 (lr _)]
theorem unveil_eval {lv} {x : List W} (l : x.length = 9) (ll : ∀ y, (F.fn lv y).length = 9) : (unveilFn lv).eval F x = F.fn lv (cover x) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (unveilFn lv) x (by rfl) l
  rw [r]; clear r
  obtain ⟨a, s⟩ := flips_sat s
  simp only [unveilFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.reduceAdd] at a s e ⊢
  rw [e, ← a, seg_of s.1 (ll _)]

theorem halve_eval {ad sh} {a b : List W} (la : a.length = 9) (lb : b.length = 9) (l1 : ∀ y, (F.fn ad y).length = 9) (l2 : ∀ y, (F.fn sh y).length = 9) :
    (halveFn ad sh).eval F (a ++ b) = F.fn sh (F.fn ad (a ++ b.map (· &&& (0 - (a.getD 0 0 &&& 1))))) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (halveFn ad sh) (a ++ b) (by rfl) (by simp [la, lb]; rfl)
  rw [r]; clear r
  simp only [halveFn, o, k, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat,
    Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, List.map_append, nodes_eval] at s e ⊢
  obtain ⟨h18, h19, m0, m1, m2, m3, m4, m5, m6, m7, m8, s1, s2, -⟩ := s
  rw [seg_add 0 9 9] at e
  obtain ⟨ea, eb⟩ := List.append_inj e (by simp [la])
  have em : seg σ 20 9 = b.map (· &&& (0 - (a.getD 0 0 &&& 1))) := by
    rw [ea, eb]; simp [seg, List.range, List.range.loop, m0, m1, m2, m3, m4, m5, m6, m7, m8, h19, h18]
  rw [← ea, em] at s1
  rw [← seg_of s1 (l1 _)] at s2
  rw [seg_of s2 (l2 _)]

end NistP.GoSmall.Words.Modulus
