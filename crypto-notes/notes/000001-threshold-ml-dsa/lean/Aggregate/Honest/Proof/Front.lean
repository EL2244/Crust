import Aggregate.Flat.Proof.Hashed.Live
import Aggregate.Outer.Proof.Constraints.Batch
import Aggregate.Outer.Proof.Keccak.Top
import Aggregate.Outer.Statement.Transcript
open Aggregate.Iop Aggregate.Reader

/-! # The rounds of the outer proof before its opening, run by run

A witness passes each run of draws whenever the nonce's test does. The proofs follow those of the sum checks. -/

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Keccak Aggregate.Hashed
open scoped Classical

namespace Aggregate.Honest
variable {S T : Type} {ks ks' : List ℚ}

/-- If P holds, some prover passes run i with chance ks[i] and ends in R. -/
def Keeps (ks : List ℚ) (P : Prop) (R : S → Prop) (p : Prot S) : Prop := P → SurvBy R ks p

theorem sv_weaken {R R' : S → Prop} (hR : ∀ s, R s → R' s) {p : Prot S} (h : SurvBy R ks p) : SurvBy R' ks p :=
  sv_mono hR (List.forall₂_same.2 fun _ _ => le_rfl) h
theorem Keeps.congr {P P' : Prop} {R R' : S → Prop} {p : Prot S} (h : Keeps ks P R p) (hP : P' → P)
    (hR : ∀ s, R s → R' s) : Keeps ks P' R' p := fun hp => sv_weaken hR (h (hP hp))
theorem keeps_ret {P : Prop} {R : S → Prop} {s : S} (h : P → R s) : Keeps [] P R (ret s) := fun hp => sv_ret (h hp)
theorem Keeps.bind {P : Prop} {R : S → Prop} {R' : T → Prop} {p : Prot S} {q : S → Prot T} (hp : Keeps ks P R p)
    (hq : ∀ s, Keeps ks' (R s) R' (q s)) : Keeps (ks ++ ks') P R' (p.bind q) := fun hP => sv_bind hq (hp hP)
theorem Keeps.last {P : Prop} {R : S → Prop} {R' : T → Prop} {p : Prot S} {q : S → Prot T} (hp : Keeps ks P R p)
    (hq : ∀ s, R s → SurvBy R' [] (q s)) : Keeps ks P R' (p.bind q) := fun hP => by
  simpa using sv_bind hq (hp hP)
theorem sv_and {I R : S → Prop} : ∀ {p : Prot S} {ks : List ℚ}, Always I p → SurvBy R ks p →
    SurvBy (fun s => I s ∧ R s) ks p
  | .done none, _, _, h => h.elim
  | .done (some _), _, hI, h => ⟨h.1, hI, h.2⟩
  | .send _ _, _, hI, ⟨m, h⟩ => ⟨m, sv_and (hI m) h⟩
  | .chal .., [], _, h => h.elim
  | .chal .., _ :: _, hI, h => le_trans h (MeasureTheory.measure_mono fun c hc => sv_and (hI c) hc)

variable {E : Type} [Field E] [Fintype E]

theorem keeps_poly {n : ℕ} (hn : n ≤ 5) {M : Type} (poly : M → E[X]) (h : E[X]) {P : Prop} (hP : P → ∃ m, poly m = h)
    {out : M → E → E} (hout : ∀ m r, out m r = (poly m).eval r) :
    Keeps [Iop.pass (powG n)] P (fun d => d.1 = h.eval d.2) (send M fun m => ground (powG n) E fun r => ret (out m r, r)) :=
  fun hp => let ⟨m, hm⟩ := hP hp
    sv_send m (sv_ground (powG_ok (by omega)) fun r => sv_ret (by simp [hout, hm]))

variable [CharP E 2] {ly : Layout}

theorem keeps_eqRound {n : ℕ} (hn : n ≤ 5) (o claim : E)
    (h : E[X]) (hh : h.natDegree ≤ n) :
    Keeps [Iop.pass (powG n)] (claim = (1 + o) * h.eval 0 + o * h.eval 1) (fun d => d.1 = h.eval d.2)
      (eqRound n o claim) := by
  let poly : (Fin n → E) → E[X] := fun m =>
    C (claim + o * ∑ i, m i) + ∑ i : Fin n, C (m i) * X ^ (i.1 + 1)
  have hout : ∀ (m : Fin n → E) (r : E), claim + o * ∑ i, m i + ∑ i : Fin n, r ^ (i.1 + 1) * m i =
      (poly m).eval r := fun m r => by
    simp only [poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, mul_comm]
  have hP : claim = (1 + o) * h.eval 0 + o * h.eval 1 → ∃ m, poly m = h := by
    have e0 := eval_eq_coeff_sum hh 0
    have e1 := eval_eq_coeff_sum hh 1
    simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      add_zero] at e0 e1
    intro hc
    refine ⟨fun i => h.coeff (i.1 + 1), ?_⟩
    have hc0 : claim + o * ∑ i : Fin n, h.coeff (i.1 + 1) = h.coeff 0 := by
      rw [e0, e1] at hc
      linear_combination hc +
        (o * h.coeff 0 + o * ∑ i : Fin n, h.coeff (i.1 + 1)) * two_zero (E := E)
    simp only [poly]
    rw [hc0]
    exact (eq_const_add_shift hh).symm
  exact keeps_poly (by omega) poly h hP hout

theorem keeps_cubic (claim : E) (h : E[X]) (hh : h.natDegree ≤ 3) :
    Keeps [Iop.pass (powG 3)] (claim = 1 * h.eval 0 + 1 * h.eval 1) (fun d => d.1 = h.eval d.2) (cubic claim) := by
  let poly : E × E × E → E[X] := fun c =>
    C c.1 + C claim * X + C c.2.1 * (X * (X + 1)) + C c.2.2 * (X * (X + 1) ^ 2)
  have hout : ∀ (c : E × E × E) (r : E), c.1 + r * (claim + (r + 1) * (c.2.1 + (r + 1) * c.2.2)) =
      (poly c).eval r := fun c r => by
    simp only [poly, eval_add, eval_C, eval_mul, eval_X, eval_pow, eval_one]; ring
  have hP : claim = 1 * h.eval 0 + 1 * h.eval 1 → ∃ c, poly c = h := by
    have e := eval_eq_coeff_sum hh
    have hs := eq_const_add_shift hh
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at e hs
    intro hc
    refine ⟨(h.coeff 0, h.coeff 2, h.coeff 3), ?_⟩
    have hc0 : claim = h.coeff 1 + h.coeff 2 + h.coeff 3 := by
      rw [e 0, e 1] at hc
      linear_combination hc + h.coeff 0 * two_zero (E := E)
    simp only [poly, hc0, map_add]
    linear_combination -hs + (C (h.coeff 2) * X + C (h.coeff 3) * X + C (h.coeff 3) * X ^ 2) *
      (CharTwo.two_eq_zero : (2 : E[X]) = 0)
  exact keeps_poly (by omega) poly h hP hout

theorem keeps_column (claim : E) (h : E[X]) (hh : h.natDegree ≤ 2) :
    Keeps [Iop.pass (powG 2)] (claim = 1 * h.eval 0 + 1 * h.eval 1) (fun d => d.1 = h.eval d.2)
      (column claim) := by
  let poly : E × E → E[X] := fun c => C c.1 + C claim * X + C c.2 * (X + X ^ 2)
  have hout : ∀ (c : E × E) (r : E), c.1 + r * (claim + c.2 + r * c.2) = (poly c).eval r :=
    fun c r => by simp only [poly, eval_add, eval_C, eval_mul, eval_X, eval_pow]; ring
  have hP : claim = 1 * h.eval 0 + 1 * h.eval 1 → ∃ c, poly c = h := by
    have e := eval_eq_coeff_sum hh
    have hs := eq_const_add_shift hh
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at e hs
    intro hc
    refine ⟨(h.coeff 0, h.coeff 2), ?_⟩
    have hc0 : claim = h.coeff 1 + h.coeff 2 := by
      rw [e 0, e 1] at hc
      linear_combination hc + h.coeff 0 * two_zero (E := E)
    simp only [poly, hc0, map_add]
    linear_combination -hs + (C (h.coeff 2) * X) * (CharTwo.two_eq_zero : (2 : E[X]) = 0)
  exact keeps_poly (by omega) poly h hP hout

theorem keeps_close (w B : Fin 5 → E) (claim rest : E) :
    Keeps [Iop.pass (powG 5)] (claim = ∑ x, w x * chi5 B x + rest)
      (fun d => d.1 = ∑ x : Fin 5, d.2 ^ (x.1 + 1) * B x + rest) (close w claim) := by
  let poly : (Fin 5 → E) → E[X] := fun m =>
    C (claim + ∑ x, w x * (m x + m (x + 2) + m (x + 1) * m (x + 2))) +
      ∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)
  let h : E[X] := C rest + ∑ i : Fin 5, C (B i) * X ^ (i.1 + 1)
  have hsum : ∀ (m : Fin 5 → E) (η : E), (∑ i : Fin 5, C (m i) * X ^ (i.1 + 1)).eval η =
      ∑ x : Fin 5, η ^ (x.1 + 1) * m x := fun m η => by
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hout : ∀ (m : Fin 5 → E) (η : E),
      claim + ∑ x, w x * (m x + m (x + 2) + m (x + 1) * m (x + 2)) +
        ∑ x : Fin 5, η ^ (x.1 + 1) * m x = (poly m).eval η := fun m η => by
    simp only [poly, eval_add, eval_C, hsum]
  have hP : claim = ∑ x, w x * chi5 B x + rest → ∃ m, poly m = h := by
    simp only [chi5]
    intro hc
    refine ⟨B, ?_⟩
    have : claim + ∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) = rest := by
      linear_combination hc +
        (∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2))) * two_zero (E := E)
    simp only [poly, h, this]
  refine (keeps_poly (by omega) poly h hP hout).congr id fun d => ?_
  simp only [h, eval_add, eval_C, hsum]
  rw [add_comm rest]
  exact id

omit [Fintype E] [CharP E 2] in
theorem keeps_rounds {round : ℕ → E → Prot (E × E)} (a b : ℕ → E) (deg g : ℕ → ℕ) (n : ℕ)
    (hround : ∀ k < n, ∀ (claim : E) (h : E[X]), h.natDegree ≤ deg k →
      Keeps [Iop.pass (g k)] (claim = a k * h.eval 0 + b k * h.eval 1) (fun d => d.1 = h.eval d.2)
        (round k claim))
    (G : (ℕ → E) → E) (hG : ∀ k < n, DegIn (deg k) k G) (claim : E) :
    Keeps ((List.range n).map fun k => Iop.pass (g k)) (claim = ∑ j ∈ range (2 ^ n),
        (∏ k ∈ range n, if j.testBit k then b k else a k) * G (bitsOf j))
      (fun o => o.1 = G o.2) (rounds round claim n) := by
  induction n generalizing G with
  | zero =>
    have e : (bitsOf 0 : ℕ → E) = 0 := by funext b; simp [bitsOf]
    unfold rounds
    exact keeps_ret (by simp [e])
  | succ n ih =>
    let G' : (ℕ → E) → E := fun p =>
      a n * G (Function.update p n 0) + b n * G (Function.update p n 1)
    have hupd : ∀ (c : E), ∀ k < n, DegIn (deg k) k fun p => G (Function.update p n c) := by
      intro c k hk p
      obtain ⟨q, hq, he⟩ := hG k (by omega) (Function.update p n c)
      exact ⟨q, hq, fun r => by rw [← he r, Function.update_comm (by omega)]⟩
    have hG' : ∀ k < n, DegIn (deg k) k G' := fun k hk =>
      (((degIn_const (a n)).mul (hupd 0 k hk)).add
        ((degIn_const (b n)).mul (hupd 1 k hk))).mono (by omega)
    have h1 := ih (fun k hk => hround k (by omega)) G' hG'
    unfold rounds
    rw [List.range_succ, List.map_append]
    refine (h1.bind fun o => ?_).congr (Iff.mp ?_) fun _ => id
    · obtain ⟨q, hq, he⟩ := hG n (by omega) o.2
      refine ((hround n (by omega) o.1 q hq).congr (by simp only [G', he]; exact id) fun _ => id).last
        fun d hd => sv_ret (by simp only [he]; exact hd)
    · have e2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [e2, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Iff.symm <| Eq.congr_right (Finset.sum_congr rfl fun j hj => ?_)
      have hj' : j < 2 ^ n := Finset.mem_range.1 hj
      have hn0 : j.testBit n = false := Nat.testBit_lt_two_pow hj'
      have hn1 : (2 ^ n + j).testBit n = true := by rw [Nat.testBit_two_pow_add_eq, hn0]; rfl
      have hlow : ∀ k < n, (2 ^ n + j).testBit k = j.testBit k := fun k hk =>
        Nat.testBit_two_pow_add_gt hk j
      have b0 : Function.update (bitsOf j : ℕ → E) n 0 = bitsOf j := by
        rw [Function.update_eq_self_iff]; simp [bitsOf, hn0]
      have b1 : Function.update (bitsOf j : ℕ → E) n 1 = bitsOf (2 ^ n + j) := by
        funext k
        rcases lt_trichotomy k n with hk | rfl | hk
        · rw [Function.update_of_ne hk.ne]; simp only [bitsOf, hlow k hk]
        · simp [bitsOf, hn1]
        · have hp : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          rw [Function.update_of_ne hk.ne']
          simp only [bitsOf]
          rw [Nat.testBit_lt_two_pow (by omega : j < 2 ^ k),
            Nat.testBit_lt_two_pow (by omega : 2 ^ n + j < 2 ^ k)]
      have hprod : (∏ k ∈ range n, if (2 ^ n + j).testBit k then b k else a k) =
          ∏ k ∈ range n, if j.testBit k then b k else a k :=
        Finset.prod_congr rfl fun k hk => by rw [hlow k (Finset.mem_range.1 hk)]
      simp only [G', Finset.prod_range_succ, b0, b1, hn0, hn1, hprod]
      simp
      ring

open Aggregate.Iop.Keccak.Top in
theorem keeps_top (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E) :
    Keeps (Iop.pass (powG (13 + ly.fv)) :: (((List.range (9 + ly.fv)).map fun k => Iop.pass (powG (deg ly k))) ++ [Iop.pass (powG 5)]))
      (∀ t < 2 ^ ly.fv, ∀ y < 8, ∀ z x, err ly w x t y z = 0) (fun g => g.claim = formValue ly w 5 g) (top ly) := by
  intro hP
  have hv := fv_le h
  refine sv_ground (powG_ok (by omega)) fun d => ?_
  refine (keeps_rounds (fun k => 1 + if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0)
    (fun k => if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0) (deg ly) (fun k => powG (deg ly k)) (9 + ly.fv)
    (fun k _ claim q hq => ?_) (G ly w d.1) (fun k _ => degIn_G h w d.1 k) 0).bind (fun o => ?_) ?_
  · exact keeps_eqRound (n := deg ly k) (by unfold deg; split_ifs <;> omega) _ claim q hq
  · refine ((keeps_close (topWeight ly d.1 o.2) (extB ly w o.2) o.1
      (∑ x, topWeight ly d.1 o.2 x * extO ly w o.2 x)).congr ?_ fun _ => id).last fun c hc => sv_ret ?_
    · simp only [G, mul_add, Finset.sum_add_distrib]; exact id
    · exact hc.trans (form_value w _ c.1 _ _)
  · symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have ht : j / 512 < 2 ^ ly.fv := by
      rw [pow_add] at hj'
      omega
    rw [G_bitsOf h w _ hj']
    simp [hP _ ht _ (Nat.mod_lt _ (by norm_num : 0 < 8))]

theorem keeps_lower (w : ℕ → ℕ → Fin 64 → E) (i : ℕ) (f : Form E) :
    Keeps (((List.range (9 + ly.fv)).map fun k => Iop.pass (powG (if k < 9 then 3 else 2))) ++ [Iop.pass (powG 5)])
      (f.claim = formValue ly w (i + 1) f) (fun g => g.claim = formValue ly w i g) (lower ly i f) := by
  have hr := keeps_rounds (round := fun k => if k < 9 then cubic else eqRound 2 (f.r k))
    (fun k => if k < 9 then 1 else 1 + f.r k) (fun k => if k < 9 then 1 else f.r k)
    (fun k => if k < 9 then 3 else 2) (fun k => powG (if k < 9 then 3 else 2)) (9 + ly.fv) (fun k _ claim h hh => by
      by_cases hk : k < 9
      · simp only [hk, if_true] at hh ⊢
        exact keeps_cubic claim h hh
      · simp only [hk, if_false] at hh ⊢
        exact keeps_eqRound (by norm_num) _ claim h hh)
    (Low.G ly w i f) (fun k _ => by
      by_cases hk : k < 9
      · simp only [hk, if_true]
        exact Low.degIn_G_low
      · simp only [hk, if_false]
        exact Low.degIn_G_high (by omega)) f.claim
  rw [Low.sum_G] at hr
  refine hr.bind fun o => ?_
  refine (keeps_close (lowWeight f o.2) (Low.Bx ly w i o.2) o.1 (Low.rest ly w i f o.2)).last fun c hc => sv_ret ?_
  exact hc.trans (Low.close_value o.2 c.1 c.2)

theorem keeps_lincheck (h : Fits ly) {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (W : ℕ → K) (f : Form E) (hf : CarOk f) :
    Keeps ((List.range (6 + ly.lf)).map fun _ => Iop.pass (powG 2)) (f.claim = formValue ly (wordsIn ly β W) 0 f)
      (fun o => Slices β ly.mu W o.1 o.2) (lincheck ly f) := by
  have hr := keeps_rounds (round := fun _ => column) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (fun _ => powG 2) (6 + ly.lf) (fun _ _ claim g hg => keeps_column claim g hg)
    (fun p => lastSum ly f p (trueSlices ly (wordsIn ly β W) f p)) (fun k _ => degIn_lastSum k)
    (f.claim + known ly f)
  simp only [ite_self, prod_const_one, one_mul] at hr
  rw [sum_lastSum h hf] at hr
  refine (hr.congr ?_ fun _ => id).last fun o ho => ?_
  · rw [formValue_zero h hf]
    intro e
    rw [e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact sv_send _ (sv_check ho.symm (sv_ret ((slices_iff h β W o.2 _).1 rfl)))

variable {K E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E4] [Algebra E E4] [Algebra K E] [Algebra K E4]
  [IsScalarTower K E E4] (S : Sys K E E4)
open Aggregate.Iop.Front

omit [Algebra K E] [IsScalarTower K E E4] in
theorem rows_sv (W : ℕ → K) (τ : ℕ → E) (ρ : E) : ∀ (k : ℕ) (st : E × (ℕ → E)), st.1 = S.rowSum W τ ρ k st.2 →
    SurvBy (fun st' => st'.1 = S.rowSum W τ ρ 0 st'.2)
      ((List.range k).reverse.map fun k => Iop.pass (powG (if 5 ≤ k then 3 else 4))) (rowRounds τ k st)
  | 0, st, h => sv_ret h
  | k + 1, st, h => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum S W τ ρ k st.2
    have hs := rowSum_succ S W τ ρ k st.2
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    unfold rowRounds
    split_ifs at hT hs ⊢ with hk
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine sv_send (a 1 + a 2, a 2) (sv_ground (by decide) fun r => rows_sv W τ ρ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (τ k * a 0 + τ k * (a 1 + a 2) + r * a 2) * h2
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine sv_send (a 0, a 2, a 3) (sv_ground (by decide) fun r => rows_sv W τ ρ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (r * (a 0 + a 2 + a 3)) * h2

theorem batch_sv (hS : Lay S) {W : ℕ → K} (hW : S.Items1to4 W) {rp : ℕ → E} {s : Fin 64 → E}
    (hs : Slices S.β S.ly.mu W rp s) : SurvBy (fun o => S.valueOf W o.2 = o.1) (Iop.pass (powG (S.ly.m + 7)) ::
      (((List.range S.ly.m).reverse.map fun k => Iop.pass (powG (if 5 ≤ k then 3 else 4))) ++ [Iop.pass S.gm])) (S.steps456 rp s) := by
  have : CharP E4 2 := charP_of_injective_algebraMap (algebraMap E E4).injective 2
  have hg := hS.2.2.2.2.2.2.2.2.2.2
  rw [steps456_eq]
  refine sv_ground ((Nat.mod_le _ _).trans hg) fun d => ?_
  refine sv_bind (fun st hst => ?_) (rows_sv S W _ (drop 6 (pt0 d) S.ly.m) _ _ (by rw [rowSum_top, rowTotal_zero S hW.1]))
  refine sv_send (S.ext W 0 st.2, S.ext W 1 st.2, S.ext W 2 st.2)
    (sv_check (by rw [hst, rowSum_zero]) (sv_ground hS.2.2.2.2.2.2.2.2.2.1 fun d' => sv_ret (CharTwo.add_eq_zero.1 ?_)))
  have e3 : S.ext W 3 st.2 = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hW.2.1 x (Finset.mem_range.1 hx), zero_mul]
  have eg : ∀ j, S.gaps W st.2 (S.ext W 0 st.2, S.ext W 1 st.2, S.ext W 2 st.2) j = 0 := by
    intro j
    fin_cases j
    · exact CharTwo.add_self_eq_zero _
    · exact CharTwo.add_self_eq_zero _
    · exact CharTwo.add_self_eq_zero _
    · simpa [Sys.gaps] using e3
  rw [gap6_eq S hS, gap6, show s = Front.slice S W rp from funext hs, switch_true,
    CharTwo.add_self_eq_zero, Finset.sum_eq_zero (s := range _) fun i hi => by
      rw [(stGap_eq_zero S).2 (hW.2.2 i (Finset.mem_range.1 hi)), mul_zero]]
  simp [eg, lam_zero]

/-- **The rounds before the opening.** -/
theorem front_sv (hS : S.Ok) (h : Fits S.ly) {W : ℕ → K} (hW : S.Witness W) :
    SurvBy (fun o => ∑ y ∈ range (2 ^ S.ly.mu), o.2 y * algebraMap K E (W y) = o.1)
      ((frontGrinds S.ly S.gm).map Iop.pass) (S.front (step3 S.ly)) := by
  have low := fun i => keeps_lower (E := E) (ly := S.ly) (wordsIn S.ly S.β W) i
  have six := (((((keeps_top (E := E) h (wordsIn S.ly S.β W)).bind (low 4)).bind (low 3)).bind (low 2)).bind (low 1)).bind (low 0)
    ((item5_iff h S.β W).1 hW.2.2)
  have three := sv_bind (fun f hf => keeps_lincheck h S.β W f hf.1 hf.2) (sv_and (always_layers [4, 3, 2, 1, 0] always_top) six)
  have all := sv_bind (fun o ho => sv_map (f := fun c : E × ((ℕ → E) → E) => (c.1, fun y => c.2 (bitsOf y)))
    (R' := fun o => ∑ y ∈ range (2 ^ S.ly.mu), o.2 y * algebraMap K E (W y) = o.1) (fun c hc => hc)
    (batch_sv S (lay_of_ok hS) hW.2.1 ho)) three
  refine cast (congrArg (SurvBy _ · _) ?_) all
  simp [frontGrinds, Top.deg, List.range_succ, Function.comp_def]

end Aggregate.Honest
