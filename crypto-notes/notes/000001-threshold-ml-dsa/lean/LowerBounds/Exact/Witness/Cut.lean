import LowerBounds.Exact.Witness.KeyOnly
import Common.KeyOnly.Statement.Challenge
import Common.Ladder.Proof.Room
import Common.Ladder.Proof.Convolve
/-! # A signer that cuts an attempt when `c s` is large

The signer `cutting` is `once`, but gives no reply where a coefficient of `c s₁` or `c s₂` passes 186. The simulator is that
of `once`. For each challenge a stock key is cut with chance under `2^-106`, and this is the error of an attempt if the error
may read the challenges. If it reads the key alone, it is at least 1 at each good key that some challenge cuts. -/
noncomputable section
namespace LowerBounds.Exact.Once
open Classical Function Common Common.KeyOnly Common.Ladder Common.Regularity Finset
open scoped ENNReal BigOperators

def Large (o : Out) (s : Pair) : Prop := 186 < size (scale (sampleInBall o) s.1) ∨ 186 < size (scale (sampleInBall o) s.2)
def reply (k : Key) (m : Bytes) (s : Armed) (o : Out) (y : Vec 5 Fq) : Option Outcome × Armed :=
  if Large o k.2 then (none, s) else (some (outcome k o y), s ++ noted m (outcome k o y))
@[reducible] def cutting (C : Caps) : Signer := { once C with
  step := fun k => fun
    | none, s => .ret (k.pub, s)
    | some m, s => .ask (.attempt m (opening k)) fun
      | none => .ret (none, s)
      | some r => .ask (.ball (seedOf (r.1.headD (0, 0)).2)) fun o => .ret (reply k m s o r.2) }
@[reducible] def sparingCut (C : Caps) : Sparing (cutting C) :=
  ⟨Unit, Out × Outcome, (), (sparing C).step, (sparing C).fix⟩
/-- The chance that an attempt is cut. -/
def share (ball : Seed → Out) (k : Key) : ℝ≥0∞ := mean (unif Out) fun a => ind (Large (ball (seedOf a)) k.2)
def stage (C : Caps) (δ : ℝ) : Reading := ⟨1, 1, fun ball k => C.Q * (δ + (share ball k).toReal), C.Q * (δ + 1 / 2 ^ 106)⟩

/-! ## The tail over the key -/
theorem entry {w : ℤ} (h : |w| ≤ 1) : mean (interval (-4) 8) (fun x => .ofReal ((8 : ℝ) ^ (w * x))) ≤ 521 ^ w.natAbs := by
  rw [interval, pmf_map, KeyOnly.mean_map', mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.div_le_of_le_mul (ENNReal.ofReal_le_of_le_toReal ?_)
  obtain rfl | rfl | rfl : w = -1 ∨ w = 0 ∨ w = 1 := by have := abs_le.1 h; omega
  all_goals simp [Fin.sum_univ_succ]; try norm_num
theorem form_tail {n : ℕ} (w : Fin n → ℤ) (h1 : ∀ j, |w j| ≤ 1) (h2 : ∑ j, |w j| ≤ 49) :
    8 ^ 187 * mean (each n fun _ => interval (-4) 8) (fun v => ind (187 ≤ ∑ j, w j * v j)) ≤ 521 ^ 49 := by
  have prod (f : Fin n → ℤ) (s : Finset (Fin n)) : ∏ j ∈ s, (8 : ℝ) ^ f j = 8 ^ ∑ j ∈ s, f j :=
    s.induction_on (by simp) fun a s h ih => by rw [prod_insert h, sum_insert h, ih, zpow_add₀ (by norm_num)]
  refine le_trans (mul_le_mul_right (mean_ind_mono _ fun v _ h => ?_) _) ((markov _ (fun v => ∏ j,
    .ofReal ((8 : ℝ) ^ (w j * v j))) _).trans ?_)
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, prod, ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_pow (by norm_num), ← zpow_natCast]
    exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) h)
  · rw [mean_each_prod (fun _ => interval (-4) 8) fun j x => .ofReal ((8 : ℝ) ^ (w j * x))]
    refine (prod_le_prod' fun j _ => entry (h1 j)).trans ?_
    rw [prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : ((∑ j, (w j).natAbs : ℕ) : ℤ) ≤ 49 := by simpa only [Nat.cast_sum, Int.natCast_natAbs] using h2
    exact_mod_cast this
theorem sum_block {n : ℕ} (b : Fin n) (g : Fin 256 → Fin (n * 256) → ℤ) :
    ∑ j : Fin (n * 256), (if j.divNat = b then g j.modNat j else 0) = ∑ e, g e (finProdFinEquiv (b, e)) := by
  have d (x : Fin n) (e : Fin 256) : (finProdFinEquiv (x, e)).divNat = x := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (x, e))
  have m (x : Fin n) (e : Fin 256) : (finProdFinEquiv (x, e)).modNat = e := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (x, e))
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [d, m, sum_ite_eq', mem_univ, if_true]
theorem entry_tail {n : ℕ} (o : Out) (i : Fin (n * 256)) {σ : ℤ} (hσ : |σ| = 1) :
    8 ^ 187 * mean (boxInt n (-4) 8) (fun v => ind (187 ≤ σ * scale (sampleInBall o) v i)) ≤ 521 ^ 49 := by
  let a (e : Fin 256) : ℤ := σ * if e ≤ i.modNat then sampleInBall o (i.modNat - e) else -sampleInBall o (i.modNat - e)
  have ha (e) : |a e| = |sampleInBall o (i.modNat - e)| := by
    simp only [a, abs_mul, hσ, one_mul]; split_ifs <;> simp
  have := form_tail (fun j : Fin (n * 256) => if j.divNat = i.divNat then a j.modNat else 0)
    (fun j => by split_ifs; exacts [(ha _).trans_le (abs_sampleInBall_le ..), by simp]) (by
      simp only [apply_ite abs, abs_zero, ha]
      rw [sum_block i.divNat fun e _ => |sampleInBall o (i.modNat - e)|]
      exact ((Equiv.subLeft i.modNat).sum_comp fun e => |sampleInBall o e|).trans_le (sum_abs_sampleInBall o))
  rw [boxInt_eq]
  refine le_trans (le_of_eq (congrArg _ (mean_congr _ fun v _ => ind_congr (iff_of_eq (congrArg _ ?_))))) this
  simp only [ite_mul, zero_mul]
  rw [sum_block i.divNat fun e j => a e * v j]
  simp only [scale, ringMul, Int.cast_id, mul_sum, a, mul_assoc]
theorem block_tail (n : ℕ) (o : Out) : 8 ^ 187 * mean (boxInt n (-4) 8) (fun v => ind (186 < size (scale (sampleInBall o) v))) ≤
    (n * 256 : ℕ) * (2 * 521 ^ 49) := by
  have : mean (boxInt n (-4) 8) (fun v => ind (186 < size (scale (sampleInBall o) v))) ≤ ∑ i : Fin (n * 256),
      (mean (boxInt n (-4) 8) (fun v => ind (187 ≤ 1 * scale (sampleInBall o) v i)) +
        mean (boxInt n (-4) 8) fun v => ind (187 ≤ -1 * scale (sampleInBall o) v i)) := by
    refine le_trans (mean_ind_mono _ fun v _ h => ?_) ((mean_ind_exists_le univ _ fun i v =>
      187 ≤ 1 * scale (sampleInBall o) v i ∨ 187 ≤ -1 * scale (sampleInBall o) v i).trans
        (sum_le_sum fun i _ => mean_ind_or_le ..))
    by_contra! c
    refine absurd (Common.size_le_iff.2 fun i => ?_) (not_le.2 h)
    have := c i (mem_univ i); omega
  refine (mul_le_mul_right this _).trans ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (2 * 521 ^ 49) fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [mul_add, two_mul]
  exact add_le_add (entry_tail o i abs_one) (entry_tail o i (by simp))
set_option exponentiation.threshold 700 in
/-- Each challenge cuts a stock key with chance under `2^-106`. -/
theorem large_rare (o : Out) : mean Stock.key (fun s => ind (Large o s)) ≤ (2 ^ 106)⁻¹ := by
  have : mean Stock.key (fun s => ind (Large o s)) ≤ mean (boxInt 5 (-4) 8) (fun v => ind (186 < size (scale (sampleInBall o) v))) +
      mean (boxInt 6 (-4) 8) fun v => ind (186 < size (scale (sampleInBall o) v)) := by
    show mean (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)) _ ≤ _
    simp only [mean_bind, mean_pure]
    rw [← mean_add_const]
    exact mean_mono _ fun a _ => (mean_ind_or_le ..).trans_eq (congrArg (· + _) (mean_const _ (ind (186 < size (scale (sampleInBall o) a)))))
  have h := (mul_le_mul_right this (8 ^ 187)).trans ((mul_add ..).trans_le (add_le_add (block_tail 5 o) (block_tail 6 o)))
  rw [ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_le_mul_iff_right (a := 8 ^ 187) (by simp) (by simp), ← mul_assoc]
  refine (mul_le_mul_left h _).trans ?_
  exact_mod_cast (by norm_num : (5 * 256 * (2 * 521 ^ 49) + 6 * 256 * (2 * 521 ^ 49)) * 2 ^ 106 ≤ 8 ^ 187 * 1)
theorem share_le_one (ball k) : share ball k ≤ 1 := mean_ind_le_one ..
theorem mean_share (ball : Seed → Out) : mean (ideal Stock.key) (share ball) ≤ (2 ^ 106)⁻¹ := by
  show mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ ≤ _
  simp only [mean_bind, mean_pure, share]
  exact mean_le _ fun _ _ => (mean_comm ..).trans_le (mean_le _ fun _ _ => large_rare _)

/-! ## The cut costs its chance -/
variable {C : Caps} {δ : ℝ} {k : Key} (h1 : δ ≤ 1) (hm : 1 ≤ C.m) (hε : 1 / 2 ^ 6141 ≤ C.ε) (good : Good δ k)
include h1 hm hε good
theorem mean_cutting (ball : Seed → Out) (m : Bytes) (s : Armed × ℕ) (F) : mean (detached (cutting C) C ball k (some m) s) F =
    if s.2 < C.Q then mean nonce fun y => mean (unif Out) fun a => F (((reply k m s.1 (ball (seedOf a)) y).1,
      [(m, [(highBits (k.1.2.app y), a)])]), (reply k m s.1 (ball (seedOf a)) y).2, s.2 + 1)
    else F ((none, []), s) := by
  rw [detached, KeyOnly.mean_map', lawWith, mean_bind, detach]
  split_ifs with a b b
  · show mean (PMF.bind _ fun z => PMF.bind _ fun y => PMF.pure _) _ = _
    simp only [mean_bind, mean_pure, opening, KeyOnly.mean_map', ← one_value]
    refine mean_congr _ fun y _ => mean_congr _ fun v _ => ?_
    simp only [lawWith, detach, mean_bind]
    refine (mean_pure ..).trans ((mean_pure ..).trans ?_)
    simp only [List.ofFn_succ, List.ofFn_zero, List.length_cons, List.length_nil, List.headD_cons, List.nil_append]
    exact congrArg (fun w => F ((_, [(m, [(w, v 0)])]), _)) (List.getElem_cons_zero ..)
  · exact absurd ((allow_opening h1 hm hε good _).1 a) b
  · exact absurd ((allow_opening h1 hm hε good _).2 b) a
  · exact (mean_pure ..).trans (mean_pure ..)
theorem cut_le (ball : Seed → Out) {α : Type} (D : Prog (Option Bytes) (fun x => Reply x × Writes) α) (E : α × Armed × ℕ → Prop) :
    ((lawWith (detached (cutting C) C ball k) D ([], 0)).toOuterMeasure {r | E r}).toReal ≤
      ((lawWith (detached (once C) C ball k) D ([], 0)).toOuterMeasure {r | E r}).toReal + C.Q * (share ball k).toReal := by
  have top := ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one ball k)
  rw [← mean_ind, ← mean_ind, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine Common.toReal_le_add (mean_ind_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) top)
    (adaptive _ _ id id (fun s => C.Q - s.2) _ ?_ (fun _ _ h => h) D ([], 0))
  rintro (_ | m) s F F' one le
  · rw [detached, detached, KeyOnly.mean_map', KeyOnly.mean_map']
    simp only [lawWith, mean_pure]
    exact le _ s
  · rw [id, mean_cutting h1 hm hε good, mean_detached h1 hm hε good]
    split_ifs with h
    · rw [show C.Q - s.2 = C.Q - (s.2 + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc,
        ← mean_add_const, ← mean_add_const]
      refine mean_mono _ fun y _ => ?_
      rw [share, ← mean_add, ← mean_add_const]
      refine mean_mono _ fun a _ => (le _ _).trans (add_le_add_left ?_ _)
      by_cases c : Large (ball (seedOf a)) k.2
      · rw [ind_pos c]; exact (one _).trans le_add_self
      · rw [ind_neg c, add_zero, reply, if_neg c]; rfl
    · exact le _ s
omit h1 hm hε good
theorem spared_cut (ball : Seed → Out) (k : Public) : spared C (sparingCut C) ball k = spared C (sparing C) ball k := by
  have : spare C (sparingCut C) ball = spare C (sparing C) ball := by funext y s; cases y <;> rfl
  funext x s
  rw [spared, this]; rfl
/-- **The premises of `OrdinaryReading` and `ReleasedReading` hold for the signer that cuts,** with one stage whose mean
error is `δ + 2^-106` for each attempt. The other premises are those of `stock_attempt_fits`. -/
theorem cut_fits (C : Caps) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) (hm : 1 ≤ C.m) (hε : 1 / 2 ^ 6141 ≤ C.ε) :
    (∀ ball, ((stage C δ).on ball).Ok (cutting C).key) ∧
    (∀ ball k, Good δ k → CloseAt (cutting C) C ball k (chain [((stage C δ).on ball).at k]) ∧
      CloseStrictAt C (sparingCut C) (fun st m w => (m, w) ∈ st) ball k (chain [((stage C δ).on ball).at k])) ∧
    Light (cutting C) 2 ∧ Fresh (cutting C) C (Good δ) := by
  obtain ⟨close, strict, light, -⟩ := stock_attempt_fits C δ h0 h1 hm hε
  refine ⟨fun ball => ⟨⟨one_pos, one_pos, le_rfl, by show 0 ≤ C.Q * (δ + 1 / 2 ^ 106); positivity⟩,
    fun k => by show 0 ≤ C.Q * (δ + _); positivity, ?_⟩, fun ball k good => ⟨fun D => ?_, fun D => ?_⟩, ⟨?_, light.sim⟩, ?_⟩
  · show mean (ideal Stock.key) (fun k => .ofReal (C.Q * (δ + (share ball k).toReal))) ≤ .ofReal (C.Q * (δ + 1 / 2 ^ 106))
    have e (k) : ENNReal.ofReal (C.Q * (δ + (share ball k).toReal)) = .ofReal C.Q * (share ball k + .ofReal δ) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add h0.le ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one ..)), add_comm]
    simp only [e]
    rw [mean_mul, mean_add_const, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_add h0.le (by positivity), add_comm, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (add_le_add_right (mean_share ball) _) _
  · refine (cut_le h1 hm hε good ball D fun r => r.1 ∧ True).trans ((add_le_add_left (close ball k D good) _).trans_eq ?_)
    simp only [chain, stage, Reading.on, Varying.at]; ring
  · refine (cut_le h1 hm hε good ball D fun r => r.1.1 ∧ True ∧ ¬ (r.1.2.1, r.1.2.2) ∈ r.2.1).trans
      ((add_le_add_left (strict ball k D good) _).trans_eq ?_)
    simp only [chain, stage, Reading.on, Varying.at]
    rw [add_assoc, ← mul_add, spared_cut]
  · rintro k (_ | m) s
    · trivial
    · exact ⟨by simp, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rintro k (_ | m) s good
    · trivial
    · exact ⟨fun n hn => (allow_opening h1 hm hε good n).2 hn, fun | none => trivial | some _ => ⟨trivial, fun _ => trivial⟩⟩
/-- Control: an error that reads the key alone is at least 1 at each good key that some challenge cuts, and such keys exist. -/
theorem worst_challenge (C : Caps) (δ : ℝ) (h0 : 1 / 2 ^ 395 ≤ δ) (h1 : δ ≤ 1) (hQ : 0 < C.Q) (hm : 1 ≤ C.m) (hε : 1 / 2 ^ 6141 ≤ C.ε) :
    (∀ k o e, Good δ k → Large o k.2 → Close (cutting C) C (· = k) (chain [⟨1, 1, e⟩]) → 1 ≤ e) ∧
    ∃ k o, Good δ k ∧ Large o k.2 := by
  refine ⟨fun k o e good large close => ?_, ?_⟩
  · have h := close (fun _ => o) k (.ask (some []) fun r => .ret (r.1 = none)) rfl
    rw [← mean_ind (E := fun r : Prop × Armed × ℕ => r.1 ∧ True), ← mean_ind (E := fun r : Prop × Armed × ℕ => r.1)] at h
    simp only [lawWith, mean_bind, mean_pure] at h
    rw [mean_cutting h1 hm hε good, if_pos hQ] at h
    change _ ≤ chain _ (mean (fixed _ (if 0 < C.Q then _ else _)) _).toReal at h
    rw [if_pos hQ] at h
    simpa [reply, large, fixed, mean_bind, mean_pure, mean_const, chain, ind] using h
  · obtain ⟨A, hA⟩ := regular_exists
    let s : Vec 5 ℤ := fun i => if i.val = 0 then 4 else -4
    refine ⟨((0, A), s, 0), 0, ⟨hA.trans h0, Common.size_le_iff.2 fun i => ?_, Common.size_le_iff.2 fun i => by simp⟩,
      .inl (lt_of_lt_of_le ?_ (natAbs_le_size _ 0))⟩
    · simp only [s]; split_ifs <;> simp
    · show 186 < (scale (sampleInBall 0) (fun i : Fin (5 * 256) => if i.val = 0 then (4 : ℤ) else -4) 0).natAbs
      decide +kernel
end LowerBounds.Exact.Once
