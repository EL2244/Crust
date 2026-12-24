import WordProgramProof.WeightValues
/-! Values of the pads' weights, of mu, of c_k. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier Cx
variable {Msg Cell : Type} [Fintype Cell] {C : Cx Msg Cell} {π : FamilyFormats.Par} {s : Sh} {P : Prog}
attribute [local irreducible] instFintypeQ
theorem fq (x : Q) : x ^ 2 ^ 128 = x := by rw [← card_Q]; exact FiniteField.pow_card x
theorem fq_add (x : Q) (n) : x ^ 2 ^ (128 + n) = x ^ 2 ^ n := by rw [pow_add, pow_mul, fq]
theorem fq_mod (x : Q) {n k m} (h : n < 256) (e : n + k = 128 + m) : (x ^ 2 ^ (n % 128)) ^ 2 ^ k = x ^ 2 ^ m := by
  rw [← pow_mul, ← pow_add]
  by_cases c : n < 128
  · rw [Nat.mod_eq_of_lt c, e, fq_add]
  · rw [show n % 128 + k = m by omega]
theorem D_pcT (t) : ∀ r : LV, C.dl (pcT r t).1 = (pw (C.dl r)).map (C.D t * ·) ∧ C.D (pcT r t).2 = C.D t * (C.dl r).prod
  | [] => ⟨rfl, (mul_one _).symm⟩
  | x :: r => by
    have := D_pcT t r; simp only [pcT, dl, D] at this
    simp only [pcT, dl, D, List.foldr_cons, List.map_cons, pw_cons, this, den_mul, den_add, den_fr, List.prod_cons, pow_one, mul_assoc, mul_comm (den _ _ x), and_self]
theorem D_yT (x) (c : CT) : ∃ r, C.dl (yT c) = (0 :: pw (C.dl c.u)) ++ r ∧ (F0 π s P x).y (c.v C) = List.replicate (1 + 2 * s.LR) 0 ++ r := by
  refine ⟨_, ?_, rfl⟩
  have a := fun t r => (D_pcT (C := C) t r).1; have b := fun t r => (D_pcT (C := C) t r).2
  have e : C.dl (c.rho.zipIdx.flatMap fun x => [g c.ta x.2 + x.1, g c.ta x.2 + fr x.1 1]) = ew (C.dl c.ta) (C.dl c.rho) := by
    simp only [ew, ← D_g]; simp [dl, List.map_flatMap, List.zipIdx_map, List.flatMap_map]
  have ap : ∀ x y, C.dl (x ++ y) = C.dl x ++ C.dl y := fun _ _ => List.map_append
  have mp : ∀ (x : LV) t, C.dl (x.map (· * t)) = (C.dl x).map (C.D t * ·) := fun _ _ => by simp [dl, mul_comm]
  rw [yT, ap, ap, ap, ap, ap, ap, mp, e, a, a, b, b, show ∀ l, C.dl (0 :: l) = 0 :: C.dl l from fun _ => rfl, a]
  simp only [dl, D] at b
  simp [CT.v, dl, b, mul_assoc, mul_comm (List.prod _) (_ + _)]
theorem D_rwT {c : CT} (h : c.u.length = s.LR) (w : s.w ≤ 5) : (Prog.rwT s c).length = s.w ∧ ∀ i < s.w, C.D (g (Prog.rwT s c) i) = C.D c.be * eqT (C.dl c.u) i := by
  have l : s.w ≤ 2 ^ s.LR ∧ s.LR ≤ 128 := by unfold Sh.LR; generalize s.w = n at *; interval_cases n <;> decide
  have := D_eqs (C := C) (r := c.u) (a := 0) (n := s.LR) (by omega) l.2
  refine ⟨by simp [Prog.rwT, tn_len, this.1, l.1], fun i m => ?_⟩
  rw [show g (Prog.rwT s c) i = g (tn [c.be] (eqs c.u 0 s.LR)) i by simp [Prog.rwT, g, m], D_tn1 _ this.1 (by omega), this.2 _ (by omega), sl, List.drop_zero, List.take_of_length_le (by simp [dl, h])]
theorem fs {α} (p : α → Prop) [DecidablePred p] (f : α → Q) : ∀ l : List α, ((l.filter (p ·)).map f).sum = (l.map fun y => if p y then f y else 0).sum
  | [] => rfl
  | a :: l => by by_cases h : p a <;> simp [h, fs p f l]
theorem D_muT (o : P.rows.length ≤ 512) {kap e : Array Tm} (z : ∀ k, P.kinds.length ≤ k → C.D (ga kap k) = 0) (x b j) : C.D (ga (P.muT kap e x b) j) = if j < P.NW / 2 then
    ∑ c ∈ range 512, C.D (ga e c) * ((P.row c).map fun t => if t.1 / 2 = j then C.D (ga kap t.2) ^ 2 ^ b * (if t.1 % 2 = 0 then 1 - C.D x ^ 2 ^ b else C.D x ^ 2 ^ b) else 0).sum else 0 := by
  rw [Prog.muT, ga_tb', D_ite]; split; swap; rfl
  generalize hq : tb _ _ = q
  have e0 : ∀ (l : List ((ℕ × ℕ) × ℕ)) y, C.D (if l = [] then 0 else sm (l.map (ga e ·.2)) * y) = (l.map fun t => C.D (ga e t.2) * C.D y).sum := fun l y => by
    split
    · simp [*]
    · simp [List.sum_map_mul_right, Function.comp_def]
  have fm : ∀ (l : List (List (ℕ × ℕ) × ℕ)) (F : _ → List Q), (l.flatMap F).sum = (l.map fun x => (F x).sum).sum := fun l F => by induction l <;> simp [*]
  simp only [D_sT, e0, fs, List.map_flatMap, fm, List.map_map, Function.comp_def, sum_ls]
  refine (rows_sum o (fun r i => (r.map fun t => ∑ n ∈ range (2 * P.kinds.length), if t.1 / 2 = j then if t = (2 * j + n % 2, n / 2) then C.D (ga e i) * C.D (ga q n) else 0 else 0).sum) fun _ => rfl).trans (sum_congr rfl fun i _ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  split; swap; simp
  rw [sum_eq_single (2 * t.2 + t.1 % 2) (fun n _ d => if_neg fun y => d (by rw [y]; dsimp only; omega)) fun n => by rw [← hq, ga_tb', if_neg (mem_range.not.1 n)]; simp, if_pos (Prod.ext (by dsimp only; omega) (by dsimp only; omega)), ← hq, ga_tb']
  congr 1; split
  · simp only [show (2 * t.2 + t.1 % 2) / 2 = t.2 by omega, show (2 * t.2 + t.1 % 2) % 2 = t.1 % 2 by omega]; split <;> simp [CharTwo.sub_eq_add, mul_add, add_comm]
  · rw [z _ (by omega)]; simp
/-- mu_j^(2^b) -/
theorem D_mu (o : P.rows.length ≤ 512) (x) {c : CT} (h : c.Len s) (b j) :
    C.D (ga (P.muT (tb P.kinds.length fun k => sT 64 fun l => g (tn (eqs c.r 3 3) (eqs c.r 0 3)) l * ga (P.kT (gT c.s c.th)) (64 * k + l)) (eT c.rho b) (g c.r 6) b) j) = if j < P.NW / 2 then (F0 π s P x).mu (c.v C) j ^ 2 ^ b else 0 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have k : ∀ k, C.D (ga (tb P.kinds.length fun k => sT 64 fun l => g (tn (eqs c.r 3 3) (eqs c.r 0 3)) l * ga (P.kT (gT c.s c.th)) (64 * k + l)) k) = P.kap ((F0 π s P x).gW (C.dl c.s) (C.D c.th)) ((C.dl c.r).take 6) k := fun k => by
    rw [ga_tb', Prog.kap]; split
    · rw [D_sT]; refine sum_congr rfl fun l m => ?_
      have m := mem_range.1 m
      rw [D, den_mul, ← D, ← D, D_tn _ (D_eqs (C := C) (by omega) (by omega)).1 (by omega), D_kT (D_gT (π := π) (s := s) (P := P) h2 _ x) _ m]; exact congrArg (· * _) (eq6 (by omega) m)
    · simp [Prog.kern, List.getElem?_eq_none (Nat.le_of_not_lt ‹_›)]
  rw [D_muT o fun k l => by rw [ga_tb', if_neg (by omega)]; rfl]; split; swap; rfl
  have r : (c.v C).r = (C.dl c.r).take 6 ++ [C.D (g c.r 6)] := by
    show C.dl c.r = _
    match c.r, h3 with | [_, _, _, _, _, _, _], _ => rfl
  rw [Fr.mu, r, Prog.mu_eq _ _ _ (by simp [dl, h3]), sum_pow_char_pow]
  refine sum_congr rfl fun i m => ?_
  rw [D_eT h1 _ (mem_range.1 m), mul_pow, ls_fr, List.map_map]
  refine congrArg _ (congrArg _ (List.map_congr_left fun t _ => ?_))
  simp only [k, Function.comp]; split; swap; simp
  rw [mul_pow]; congr 1; split <;> simp [sub_pow_char_pow]
theorem D_cf1 (c : CT) {k} (h : k < 128) (l) : C.D (cf1 c k l) ^ 2 ^ (k - k % 4) = (1 + fi k (tQ l) * (1 + C.D (g c.r ((l + 3) % 7)))) ^ 2 ^ k * if k.testBit l then C.D (g c.sg l) ^ 2 ^ (k - k % 2 ^ (l + 1)) else 1 := by
  have e : C.D (.sc (sq (128 - k + k % 4) (tQ l)) (fr (g c.r ((l + 3) % 7)) (k % 4)) + .con (sq (128 - k + k % 4) (tQ l) + 1)) ^ 2 ^ (k - k % 4) = (1 + fi k (tQ l) * (1 + C.D (g c.r ((l + 3) % 7)))) ^ 2 ^ k := by
    simp only [D, den_add, den_sc, den_con, den_fr, ReferenceVerifier.sq_eq, fi, add_pow_char_pow, mul_pow, one_pow, ← pow_mul, ← pow_add, show 128 - k + k % 4 + (k - k % 4) = 128 by omega, show 128 - k + k = 128 by omega, show k % 4 + (k - k % 4) = k by omega, fq]; ring
  have := Nat.mod_le k (2 ^ (l + 1))
  rw [cf1]; split
  · rw [D, den_mul, mul_pow, den_fr, fq_mod (m := k - k % 2 ^ (l + 1)) _ (by omega) (by omega)]; exact congrArg (· * _) e
  · rwa [mul_one]
theorem D_cf (x) {c : CT} (h : c.Len s) {k} (l : k < 128) : C.D (cf c k) ^ 2 ^ (k - k % 4) = cs (c.v C).sg k (ck (F0 π s P x).τ (c.v C).r k) := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  have e : ck (F0 π s P x).τ (c.v C).r k = ∏ l ∈ range 7, (1 + fi k (tQ l) * (1 + C.D (g c.r ((l + 3) % 7)))) := by
    show ck ([4, 5, 6, 0, 1, 2, 3].map tQ) (C.dl c.r) k = _
    match c.r, h3 with | [_, _, _, _, _, _, _], _ => simp only [ck, dl, g, List.map, List.zipWith, List.prod_cons, List.prod_nil, prod_range_succ, prod_range_zero, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero]; ac_rfl
  rw [cs_eq, e, show (c.v C).sg.length = 7 from (dl_len _).trans h4, show k % 2 ^ 7 = k by omega, ← prod_pow, ← prod_mul_distrib]
  simp only [CT.v, ← D_g, ← D_cf1 c l, cf, D, den_mul, mul_pow, prod_range_succ, prod_range_zero, one_mul, mul_assoc]
end TowerProofs.SlotPrograms
