import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Constraints
import Aggregate.Outer.Statement.Words
import Refine.Aggregate.Proof.Field.MathTower

open Finset Aggregate.Iop Aggregate.Reader

namespace Refine.Aggregate.Math.Steps

section Lists
variable {E : Type} [Field E]

def Agree (n : ℕ) (l : List E) (f : ℕ → E) : Prop := l.length = n ∧ ∀ i < n, pt l i = f i

theorem agree_self (l : List E) : Agree l.length l (pt l) := ⟨rfl, fun _ _ => rfl⟩

theorem agree_ofFn {n : ℕ} (d : Fin n → E) : Agree n (List.ofFn d) (pt0 d) :=
  ⟨List.length_ofFn, fun i hi => by simp [pt, pt0, hi]⟩

theorem agree_map {n : ℕ} (f : ℕ → E) : Agree n ((List.range n).map f) f :=
  ⟨by simp, fun i hi => by simp [pt, hi]⟩

theorem Agree.congr {n : ℕ} {l : List E} {f g : ℕ → E} (h : Agree n l f) (e : ∀ i < n, f i = g i) : Agree n l g :=
  ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩

theorem pt_take (l : List E) {n i : ℕ} (hi : i < n) : pt (l.take n) i = pt l i := by
  simp [pt, List.getD_eq_getElem?_getD, hi]

theorem pt_drop (l : List E) (n i : ℕ) : pt (l.drop n) i = pt l (n + i) := by
  simp [pt, List.getD_eq_getElem?_getD]

theorem pt_append (a b : List E) (i : ℕ) :
    pt (a ++ b) i = if i < a.length then pt a i else pt b (i - a.length) := by
  simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

theorem Agree.append {a b : ℕ} {l m : List E} {f : ℕ → E} (hl : Agree a l f) (hm : Agree b m (drop a f)) :
    Agree (a + b) (l ++ m) f := by
  refine ⟨by rw [List.length_append, hl.1, hm.1], fun i hi => ?_⟩
  rw [pt_append, hl.1]
  split
  · exact hl.2 i ‹_›
  · rw [hm.2 _ (by omega), drop]
    congr 1
    omega

theorem Agree.set {n k : ℕ} {l : List E} {f : ℕ → E} (h : Agree n l f) (r : E) :
    Agree n (l.set k r) (Function.update f k r) := by
  refine ⟨by rw [List.length_set, h.1], fun i hi => ?_⟩
  have := h.2 i hi
  have hl := h.1
  by_cases e : i = k
  · subst e
    simp [pt, List.getD_eq_getElem?_getD, hl, hi]
  · rw [Function.update_of_ne e, ← this]
    simp [pt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

theorem Agree.resize {n N : ℕ} {l : List E} {f : ℕ → E} (h : Agree n l f) (hN : n ≤ N) :
    Agree N (l.resize N 0) fun i => if i < n then f i else 0 := by
  have e : l.resize N 0 = l ++ List.replicate (N - n) 0 := by
    simp [List.resize, h.1, List.take_of_length_le (h.1.le.trans hN)]
  refine ⟨by rw [e, List.length_append, List.length_replicate, h.1]; omega, fun i _ => ?_⟩
  rw [e, pt_append, h.1]
  dsimp only
  split
  · exact h.2 i ‹_›
  · simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ b < n, p b = q b) (j : ℕ) : eqv n p j = eqv n q j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.mp hb)]

theorem eqPt_congr {n : ℕ} {a a' b b' : ℕ → E} (ha : ∀ i < n, a i = a' i) (hb : ∀ i < n, b i = b' i) :
    eqPt n a b = eqPt n a' b' :=
  prod_congr rfl fun i hi => by rw [ha i (mem_range.mp hi), hb i (mem_range.mp hi)]

theorem Agree.table {n : ℕ} {r t : List E} {f : ℕ → E} (hr : Agree n r f)
    (ht : Agree (2 ^ r.length) t (eqv r.length (pt r))) : Agree (2 ^ n) t (eqv n f) := by
  rw [hr.1] at ht
  exact ht.congr fun i _ => eqv_congr hr.2 i

def dotS (a b : List E) : E := ∑ i ∈ range (min a.length b.length), pt a i * pt b i
def eqS (a b : List E) : E := eqPt (min a.length b.length) (pt a) (pt b)

theorem dotS_eq {n : ℕ} {a b : List E} {f g : ℕ → E} (hn : min a.length b.length = n)
    (ha : ∀ i < n, pt a i = f i) (hb : ∀ i < n, pt b i = g i) : dotS a b = ∑ i ∈ range n, f i * g i := by
  rw [dotS, hn]
  exact sum_congr rfl fun i hi => by rw [ha i (mem_range.mp hi), hb i (mem_range.mp hi)]

theorem eqS_eq {n : ℕ} {a b : List E} {f g : ℕ → E} (hn : min a.length b.length = n)
    (ha : ∀ i < n, pt a i = f i) (hb : ∀ i < n, pt b i = g i) : eqS a b = eqPt n f g := by
  rw [eqS, hn]
  exact eqPt_congr ha hb

theorem dotS_two {m : List E} {f : ℕ → E} (hm : Agree 2 m f) (a b : E) : dotS m [a, b] = f 0 * a + f 1 * b := by
  rw [dotS_eq (n := 2) (g := pt [a, b]) (by simp [hm.1]) hm.2 fun _ _ => rfl]
  simp [sum_range_succ, pt]

theorem row_low (claim c0 c2 c3 r : E) :
    c0 + r * (claim + c2 + c3 + r * (c2 + r * c3)) = c0 + r * (claim + c2 + c3) + r ^ 2 * c2 + r ^ 3 * c3 := by
  ring

theorem wl_eq {m : ℕ} {tau rx : List E} {τ x : ℕ → E} (hm : 5 ≤ m) (ht : Agree m tau τ) (hx : Agree m rx x) :
    (1 + pt tau 4) * (1 + pt rx 4) * eqS (tau.take 4) rx + pt tau 4 * pt rx 4 = wl τ x := by
  rw [eqS_eq (n := 4) (f := τ) (g := x) (by rw [List.length_take, ht.1, hx.1]; omega)
    (fun i hi => by rw [pt_take _ hi, ht.2 i (by omega)]) (fun i hi => hx.2 i (by omega)),
    ht.2 4 (by omega), hx.2 4 (by omega), wl]

def packedFrom (x : E) (s : List E) (z : ℕ) : E := ∑ i ∈ range (s.length - z), x ^ i * pt s (z + i)

theorem packedFrom_start (x : E) (s : List E) : packedFrom x s s.length = 0 := by simp [packedFrom]

theorem packedFrom_step (x : E) (s : List E) {z : ℕ} (hz : z < s.length) :
    packedFrom x s z = packedFrom x s (z + 1) * x + pt s z := by
  unfold packedFrom
  rw [show s.length - z = s.length - (z + 1) + 1 by omega, sum_range_succ', sum_mul, pow_zero, one_mul, add_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show z + (i + 1) = z + 1 + i by omega]; ring

theorem packedFrom_zero (x : E) (s : List E) : packedFrom x s 0 = ∑ i ∈ range s.length, x ^ i * pt s i := by
  simp [packedFrom]

def squaredBelow (s : List E) (j : ℕ) : List E := (s.take j).map (· ^ 2) ++ s.drop j

theorem squaredBelow_zero (s : List E) : squaredBelow s 0 = s := by simp [squaredBelow]

theorem squaredBelow_end (s : List E) : squaredBelow s s.length = s.map (· ^ 2) := by simp [squaredBelow]

theorem squaredBelow_step (s : List E) {j : ℕ} (hj : j < s.length) :
    squaredBelow s (j + 1) = (squaredBelow s j).set j (pt (squaredBelow s j) j ^ 2) := by
  induction s generalizing j with
  | nil => simp at hj
  | cons a s ih =>
    rcases j with _ | j
    · simp [squaredBelow, pt]
    · have := ih (j := j) (by simpa using hj)
      simp only [squaredBelow, pt] at this
      simp only [squaredBelow, pt, List.take_succ_cons, List.map_cons, List.drop_succ_cons, List.cons_append,
        List.set_cons_succ, List.getD_cons_succ, this]

def squares (i : ℕ) (s : List E) : List E := s.map (· ^ 2 ^ i)

theorem squares_zero (s : List E) : squares 0 s = s := by simp [squares]

theorem squares_succ (i : ℕ) (s : List E) : squares (i + 1) s = (squares i s).map (· ^ 2) := by
  simp [squares, pow_succ, pow_mul]

@[simp] theorem squares_length (i : ℕ) (s : List E) : (squares i s).length = s.length := by simp [squares]

theorem pt_squares (i : ℕ) (s : List E) (b : ℕ) : pt (squares i s) b = pt s b ^ 2 ^ i := by
  simp only [pt, squares, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[b]? <;> simp

def claimSums (x : E) (s : List E) (i : ℕ) : List E := (List.range i).map fun i => packedFrom x (squares i s) 0
def weightEach (rp p : List E) (i : ℕ) : List E := (List.range i).map fun i => eqS (squares i rp) p

theorem claimSums_succ (x : E) (s : List E) (i : ℕ) :
    claimSums x s (i + 1) = claimSums x s i ++ [packedFrom x (squares i s) 0] := by
  simp [claimSums, List.range_succ]

theorem weightEach_succ (rp p : List E) (i : ℕ) :
    weightEach rp p (i + 1) = weightEach rp p i ++ [eqS (squares i rp) p] := by
  simp [weightEach, List.range_succ]

def logicalList (lu : ℕ) (p : List E) : List E := (p.drop lu).take 6 ++ p.take lu ++ (p.drop lu).drop 6

theorem logicalList_agree {ly : Layout} {p : List E} {P : ℕ → E} (hl : ly.lu + 6 ≤ ly.mu) (hp : Agree ly.mu p P) :
    Agree ly.mu (logicalList ly.lu p) (logicalPt ly P) := by
  have h1 : ((p.drop ly.lu).take 6).length = 6 := by rw [List.length_take, List.length_drop, hp.1]; omega
  have h2 : (p.take ly.lu).length = ly.lu := by rw [List.length_take, hp.1]; omega
  refine ⟨by simp only [logicalList, List.length_append, h1, h2, List.length_drop, hp.1]; omega, fun i hi => ?_⟩
  rw [logicalList, pt_append, pt_append, List.length_append, h1, h2, logicalPt]
  by_cases c1 : i < 6
  · rw [if_pos (by omega), if_pos c1, if_pos c1, pt_take _ c1, pt_drop, hp.2 _ (by omega)]
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : i < 6 + ly.lu
    · rw [if_pos c2, if_pos c2, pt_take _ (by omega), hp.2 _ (by omega)]
    · rw [if_neg c2, if_neg c2, pt_drop, pt_drop, show ly.lu + (6 + (i - (6 + ly.lu))) = i by omega, hp.2 i hi]

def stackList (MU M lty ty : ℕ) (y rx rs : List E) : List E :=
  (y.resize MU 0 ++ rx).resize (MU + M) 0 ++ rs ++ (List.range lty).map (bitsOf ty)

end Lists

section System
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4] (S : Sys K E E4)

theorem switch_weight_eq {coins rp p : List E} {δ ρ P : ℕ → E} (hc : Agree 64 coins (eqv 6 δ))
    (hn : min rp.length p.length = S.ly.mu) (hr : ∀ i < S.ly.mu, pt rp i = ρ i) (hp : ∀ i < S.ly.mu, pt p i = P i) :
    dotS coins (weightEach rp p coins.length) = S.switchWeight δ ρ P := by
  rw [hc.1, weightEach, dotS_eq (n := 64) (by simp [hc.1]) hc.2 (agree_map _).2]
  refine sum_congr rfl fun i _ => ?_
  rw [eqS_eq (by simpa using hn) (fun b hb => by rw [pt_squares, hr b hb]) hp]

theorem row_claim_eq {t : List E} {rs : ℕ → E} (ht : Agree 4 t (eqv 2 rs)) (rh : E) (v : E4 × E4 × E4) :
    dotS t [S.lam rh v.1, S.lam rh v.2.1, S.lam rh v.2.2] = S.rowClaim rs rh v := by
  rw [dotS_eq (n := 3) (f := eqv 2 rs) (by simp [ht.1]) (fun i hi => ht.2 i (by omega)) fun _ _ => rfl]
  simp [sum_range_succ, pt, Sys.rowClaim]

theorem stackList_agree (hS : S.Ok) {y rx rs : List E} {Y RX RS : ℕ → E} (hy : Agree S.ly.mu y Y)
    (hx : Agree S.ly.m rx RX) (hs : Agree 2 rs RS) :
    Agree (S.MU + S.M + 2 + S.lty) (stackList S.MU S.M S.lty S.ty y rx rs) (S.stackPt Y RX RS) := by
  obtain ⟨-, h1, h2, -⟩ := hS
  have a1 : Agree S.MU (y.resize S.MU 0) (S.stackPt Y RX RS) :=
    (hy.resize h1).congr fun i hi => by simp [Sys.stackPt, hi]
  have a2 : Agree (S.MU + S.ly.m) _ (S.stackPt Y RX RS) := a1.append (hx.congr fun i hi => by
    rw [drop, Sys.stackPt, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
  have a3 : Agree (S.MU + S.M) _ (S.stackPt Y RX RS) := (a2.resize (N := S.MU + S.M) (by omega)).congr fun i hi => by
    split
    · rfl
    · rw [Sys.stackPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]
  refine (a3.append (hs.congr fun i hi => ?_)).append ((agree_map _).congr fun i _ => ?_)
  · rw [drop, Sys.stackPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [drop, Sys.stackPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]

theorem mlam_congr (ρ : E) {P Q : ℕ → E} (h : ∀ i < S.MU + S.M + 2 + S.lty, P i = Q i) :
    S.tabLam ρ P = S.tabLam ρ Q := by
  unfold Sys.tabLam
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [eqv_congr (p := drop (S.MU + S.M + 2) P) (q := drop (S.MU + S.M + 2) Q)
      (fun b hb => h _ (by omega)),
    eqv_congr (p := drop (S.MU + S.M) P) (q := drop (S.MU + S.M) Q) (fun b hb => h _ (by omega)),
    eqv_congr (p := drop S.MU P) (q := drop S.MU Q) (fun b hb => h _ (by omega)),
    eqv_congr (p := P) (q := Q) (fun b hb => h _ (by omega))]

theorem st_weight_eq (hS : S.Ok) {ts y : List E} {TS Y : ℕ → E} (ht : Agree S.ly.sl ts TS) (hy : Agree S.ly.mu y Y) :
    eqS ts y * eqv (y.drop S.ly.sl).length (pt (y.drop S.ly.sl)) ((S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl) =
      S.stWeight TS Y := by
  obtain ⟨-, -, -, h, -⟩ := hS
  rw [eqS_eq (n := S.ly.sl) (by rw [ht.1, hy.1]; omega) ht.2 (fun i hi => hy.2 i (by omega)), List.length_drop, hy.1,
    eqv_congr (q := drop S.ly.sl Y) fun b hb => by rw [pt_drop, hy.2 _ (by omega)]; rfl]
  rfl

def closeWeight (coins rp rx rs : List E) (rh : E) (ts m p : List E) : E :=
  let y := logicalList S.ly.lu p
  dotS coins (weightEach rp p coins.length) +
    dotS m [S.tabLam rh (pt (stackList S.MU S.M S.lty S.ty y rx rs)),
      eqS ts y * eqv (y.drop S.ly.sl).length (pt (y.drop S.ly.sl)) ((S.ly.top - 2 ^ S.ly.sl) >>> S.ly.sl)]

theorem close_weight_eq (hS : S.Ok) {coins rp rx rs ts m p : List E} {δ ρ RX RS TS MM P : ℕ → E} (rh : E)
    (hc : Agree 64 coins (eqv 6 δ)) (hr : Agree S.ly.mu rp ρ) (hx : Agree S.ly.m rx RX) (hs : Agree 2 rs RS)
    (ht : Agree S.ly.sl ts TS) (hm : Agree 2 m MM) (hp : Agree S.ly.mu p P) :
    closeWeight S coins rp rx rs rh ts m p = S.om0 δ ρ RX RS rh TS (MM 0) (MM 1) P := by
  have hy := logicalList_agree hS.2.2.2.2.2.1 hp
  unfold closeWeight Sys.om0
  dsimp only
  rw [switch_weight_eq S hc (by rw [hr.1, hp.1, min_self]) hr.2 hp.2, dotS_two hm, st_weight_eq S hS ht hy,
    mlam_congr S rh (stackList_agree S hS hy hx hs).2, add_assoc]

variable [Algebra K E]

theorem switch_claim_eq {x : K} (hβ : ∀ z : Fin 64, S.β z = x ^ (z : ℕ)) {coins s : List E} {δ : ℕ → E}
    {sl : Fin 64 → E} (hc : Agree 64 coins (eqv 6 δ)) (hs : Agree 64 s (pt0 sl)) :
    dotS coins (claimSums (algebraMap K E x) s coins.length) = S.switchClaim δ sl := by
  rw [hc.1, claimSums, dotS_eq (n := 64) (by simp [hc.1]) hc.2 (agree_map _).2]
  refine sum_congr rfl fun i _ => ?_
  rw [packedFrom_zero, squares_length, hs.1,
    ← Fin.sum_univ_eq_sum_range (fun z => algebraMap K E x ^ z * pt (squares i s) z) 64]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [hβ, map_pow, pt_squares, hs.2 z z.2, pt0, dif_pos z.2]

theorem st_claim_eq {t : List E} {ts : ℕ → E} (ht : Agree (2 ^ S.ly.sl) t (eqv S.ly.sl ts))
    (hl : S.stmt.length ≤ 2 ^ S.ly.sl) : dotS t (S.stmt.map (algebraMap K E)) = S.stClaim ts := by
  refine dotS_eq (by rw [ht.1, List.length_map]; omega) (fun i hi => ht.2 i (by omega)) fun i hi => ?_
  simp [pt, List.getD_eq_getElem?_getD, hi]

theorem batch_claim_eq {x : K} (hβ : ∀ z : Fin 64, S.β z = x ^ (z : ℕ)) {coins s tr tt m : List E}
    {δ rs ts MM : ℕ → E} {sl : Fin 64 → E} (rh : E) (v : E4 × E4 × E4) (hc : Agree 64 coins (eqv 6 δ))
    (hs : Agree 64 s (pt0 sl)) (hr : Agree 4 tr (eqv 2 rs)) (ht : Agree (2 ^ S.ly.sl) tt (eqv S.ly.sl ts))
    (hl : S.stmt.length ≤ 2 ^ S.ly.sl) (hm : Agree 2 m MM) :
    dotS coins (claimSums (algebraMap K E x) s coins.length) +
        dotS m [dotS tr [S.lam rh v.1, S.lam rh v.2.1, S.lam rh v.2.2], dotS tt (S.stmt.map (algebraMap K E))] =
      S.switchClaim δ sl + MM 0 * S.rowClaim rs rh v + MM 1 * S.stClaim ts := by
  rw [switch_claim_eq S hβ hc hs, dotS_two hm, row_claim_eq S hr, st_claim_eq S ht hl, add_assoc]

end System

theorem type_bit (ty i : ℕ) : Fields.of2 (ty >>> i &&& 1) 0 = bitsOf ty i := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, bitsOf, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (ty / 2 ^ i) with h | h <;>
    simp [h, Field.of2_zero, Field.of2_one]

end Refine.Aggregate.Math.Steps
