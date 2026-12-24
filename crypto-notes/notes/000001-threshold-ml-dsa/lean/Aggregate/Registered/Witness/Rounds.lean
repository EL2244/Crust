import Aggregate.Flat3.Proof.Fields
import Aggregate.Registered.Proof.RoundsSound
import Aggregate.Registered.Proof.TreesPow
open Aggregate.Flat

/-! # The rounds over the two primes: the two fields in use, and a control -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat3 (nine_onto five_onto)
open Classical Finset Polynomial Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat Aggregate.Flat.DigestRing Aggregate.Iop.Complete
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

/-- A control. Let the slots meet the relation, with zero rows in the slots that hold no signature. Then some prover
passes the first rounds with true claims, a second table holds the true folds and records, and on it some prover passes
the later rounds with true sums. Each round is passed with a chance above 2^-27. -/
def RoundsLive : Prop := ∀ {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (A : Flat.Ext F) (B : Flat.Ext G) (P : Pub) (L : Keys) (z : ℕ → ℕ → W), A.Ok 8380417 7 → B.Ok p 4 → A.d = 9 → B.d = 5 →
  A.x ^ 9 = 2 → B.x ^ 5 = 2 → A.read.Surjective → B.read.Surjective → P.Ok →
  (∀ g, (∀ a ∈ g, a ≤ 26) → P.Holds L z →
    (∀ j, P.s ≤ j → ∀ u, (∀ k < 6, Decode.yv (Decode.blk (z j)) k u = 0) ∧ Decode.bits (Decode.blk (z j)) 252 4 u = 0) →
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (P.True A B L z) (P.first A B g)) ∧
  ∀ o, ∃ c, ∀ g leaf, g ≤ 26 → L.Tree P.n leaf → P.True A B L z o →
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) (fun u => (∀ y t, u.V y t < 2 ^ P.top) ∧ (P.rows A B u).Summed z c)
      (ground g (P.Query A B) fun d => P.second A B o d fun i => leaf (position (d.1 i)))

theorem nine_ok : Flat3.nine.Ok 8380417 7 := ⟨by decide, Flat3.nine_ok.2⟩
theorem five_ok : Flat3.five.Ok p 4 := ⟨by decide, Flat3.five_ok.2⟩
theorem generator_pow {m d : ℕ} : AdjoinRoot.root (X ^ d - C 2 : (ZMod m)[X]) ^ d = 2 := by
  have := AdjoinRoot.eval₂_root (X ^ d - C 2 : (ZMod m)[X])
  rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, map_ofNat] at this
theorem nine_pow : Flat3.nine.x ^ 9 = 2 := generator_pow
theorem five_pow : Flat3.five.x ^ 5 = 2 := generator_pow

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  {P : Pub} {L : Keys} {z : ℕ → ℕ → W}
private abbrev Passes {S : Type} (R : S → Prop) (q : Prot S) : Prop := ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 27 : ℚ)) R q

theorem nd_all {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {R : S → Prop} {g : Option ℕ} (hg : ∀ a ∈ g, a ≤ 26)
    (h : ∀ c, Passes R (k c)) : Passes R (drawn g C k) := by
  have u {D : Type} [Fintype D] [Nonempty D] : Compressed.chance (Set.univ : Set D) = 1 := by
    rw [OpFrame.chance_eq, Set.ncard_univ, Nat.card_eq_fintype_card, div_self (by exact_mod_cast Fintype.card_ne_zero)]
  cases g with
  | none => exact nd_draw Set.univ (by norm_num) (by rw [u]; norm_num) fun c _ => h c
  | some a =>
    have := hg a rfl
    exact nd_ground (by omega) Set.univ (by norm_num) (by rw [u, mul_one]; exact slim_pass this) fun c _ => h c
theorem nd_nonce {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {R : S → Prop} {g : ℕ} (hg : g ≤ 26)
    (h : ∀ c, Passes R (k c)) : Passes R (ground g C k) := nd_all (g := some g) (by simpa using hg) h

/-- Some message keeps a true claim true at each challenge. -/
def Meets {R : Type} [Field R] (step : ℕ → R → R → R → R → R) (Tr : ℕ → (ℕ → R) → R) : Prop :=
  ∀ k q, ∃ m₁ m₂, ∀ x, step k (Tr (k + 1) q) m₁ m₂ x = Tr k (Function.update q k x)
theorem eval_two {R : Type} [Field R] {h : R[X]} (hd : h.natDegree ≤ 2) (x : R) :
    h.eval x = h.coeff 0 + h.coeff 1 * x + h.coeff 2 * x ^ 2 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]; simp [sum_range_succ]
theorem meets_plain {R : Type} [Field R] {Φ : (ℕ → R) → R} (hΦ : Deg 2 Φ) : Meets (fun _ => after) (cube Φ) := fun k q => by
  obtain ⟨h, hd, hx, h01⟩ := hΦ.cube k q
  exact ⟨h.coeff 0, h.coeff 2, fun x => by rw [hx, ← h01, eval_two hd, eval_two hd, eval_two hd]; simp only [after]; ring⟩
theorem meets_slots {Φ : (ℕ → F) → F} (hΦ : Deg 2 Φ) (t : ℕ → F) :
    Meets (fun k c m₁ m₂ x => c - t k * (m₁ + m₂) + x * (m₁ + x * m₂)) fun k q => cube (fun q => both k t q * Φ q) k q :=
  fun k q => by
    obtain ⟨h, hd, hx, h01⟩ := slot_round hΦ t k q
    exact ⟨h.coeff 1, h.coeff 2, fun x => by beta_reduce; rw [hx, ← h01, eval_two hd, eval_two hd, eval_two hd]; ring⟩
theorem both_pass (a : A.read.Surjective) (b : B.read.Surjective) {step Tr Tr'} (h : Meets step Tr)
    (h' : Meets (fun _ => after) Tr') : ∀ k st, st.1.1 = Tr k st.1.2 → st.2.1 = Tr' k st.2.2 →
      Passes (fun o => o.1.1 = Tr 0 o.1.2 ∧ o.2.1 = Tr' 0 o.2.2) (bothRounds A B none step (List.range k).reverse st)
  | 0, _, e, e' => fun hd => hd ⟨e, e'⟩
  | k + 1, st, e, e' => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, hm⟩ := h k st.1.2
    obtain ⟨n₁, n₂, hn⟩ := h' k st.2.2
    obtain ⟨w₁, rfl⟩ := a m₁
    obtain ⟨w₂, rfl⟩ := a m₂
    obtain ⟨v₁, rfl⟩ := b n₁
    obtain ⟨v₂, rfl⟩ := b n₂
    exact nd_send ((w₁, w₂), v₁, v₂) (nd_all (by simp) fun x =>
      both_pass a b h h' k _ (by rw [← hm, ← e]) (by rw [← hn, ← e']))
theorem digits_pass (b : B.read.Surjective) {Tr} (h : Meets (fun _ => after) Tr) (lo : ℕ) : ∀ k st, st.1 = Tr (lo + k) st.2 →
    Passes (fun o => o.1 = Tr lo o.2) (digitRounds B (List.range' lo k).reverse st)
  | 0, _, e => fun hd => hd e
  | k + 1, st, e => by
    rw [List.range'_concat, List.reverse_append, one_mul]
    obtain ⟨n₁, n₂, hn⟩ := h (lo + k) st.2
    obtain ⟨v₁, rfl⟩ := b n₁
    obtain ⟨v₂, rfl⟩ := b n₂
    exact nd_send (v₁, v₂) (nd_all (g := none) (by simp) fun x => digits_pass b h lo k _ (by rw [← hn]; exact congrArg (after · _ _ _) e))

theorem first_passes (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (a : A.read.Surjective) (b : B.read.Surjective)
    (hP : P.Ok) {g : Option ℕ} (hg : ∀ a ∈ g, a ≤ 26) (h : P.Holds L z)
    (h0 : ∀ j, P.s ≤ j → ∀ u, (∀ k < 6, Decode.yv (Decode.blk (z j)) k u = 0) ∧ Decode.bits (Decode.blk (z j)) 252 4 u = 0) :
    Passes (P.True A B L z) (P.first A B g) := by
  have zero (j : ℕ) (i) : rowsR A P L z j i = 0 := by
    rcases lt_or_ge j P.s with hj | hj
    · exact (rowsR_zero L z hA hj).2 (h.1 j hj) i
    · have l (u) : (∀ k < 6, Decode.yv (Decode.blk (live P z j)) k u = 0) ∧ Decode.bits (Decode.blk (live P z j)) 252 4 u = 0 := by
        unfold live
        split_ifs
        · exact h0 j hj u
        · simp [Decode.yv, Decode.bits, Decode.plane, Decode.blk, Circuit.Compact.bit]
      have no : ¬ j < (whole P L).s := hj.not_gt
      simp [rowsR, rows, fac, no, hj.not_gt, Flat.transform_form, sum_range_succ, Flat.seg, fun u => (l u).2, fun u k hk => (l u).1 k hk]
  unfold Pub.first
  refine nd_all hg fun d => ?_
  have start := start_eq B L z (B.draw d.2.2) hP
  have none' (v) (hv : v ∈ range 4096) : B.draw d.2.2 ^ v * ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) *
      (algebraMap _ G (gap P L z ci 0 v) + B.x * algebraMap _ G (gap P L z ci 1 v)) = 0 :=
    mul_eq_zero_of_right _ (sum_eq_zero fun ci hc => by
      rw [(opens_iff P L z).1 h.2 ci (mem_range.1 hc) 0 v (mem_range.1 hv),
        (opens_iff P L z).1 h.2 ci (mem_range.1 hc) 1 v (mem_range.1 hv), map_zero, mul_zero, add_zero, mul_zero])
  rw [sum_eq_zero none', sub_eq_zero] at start
  dsimp only
  rw [start]
  have hΦ : Deg 2 fun xs => cube (lastR A P L z (point (A.draw ∘ d.2.1)) xs) 8 0 := Deg.sum _ fun u _ => deg_lastR_xs A P L z _ _
  refine nd_bind (fun x hx => nd_bind (fun y hy => nd_bind (fun c hc => ?_)
    (List.range_eq_range' ▸ digits_pass b (meets_plain ((deg_yg (n := P.n) (d := 4 + P.cut.lc)
      (T := factor B P L (B.draw d.2.2)) x.2.2 y.2.2).mul (deg_yg (n := P.n) (d := 4 + P.cut.lc) (T := digits P z) x.2.2 y.2.2)))
      0 _ _ (by rw [zero_add]; exact hy.2.trans (cube_zero _ _))))
    (both_pass a b (meets_plain (deg_lastR_xu A P L z (point (A.draw ∘ d.2.1)) x.1.2)) (meets_plain (deg_onDigits (n := P.n)
      (d := 4 + P.cut.lc) (T := factor B P L (B.draw d.2.2)) (T' := digits P z) x.2.2)) 8 _ ?_ (hx.2.trans (cube_zero _ _))))
    (both_pass a b (meets_slots hΦ _) (meets_plain deg_onPlaces) P.n _ ?_ rfl)
  · choose m hm using fun k : Fin 7 => a (keyOf A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 k)
    obtain ⟨m', hm'⟩ := b (matOf B P L (B.draw d.2.2) x.2.2 y.2.2 c.2)
    have hk (k) (hk : k < 7) : point (A.read ∘ m) k = keyOf A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 k := by
      rw [point, dif_pos hk]; exact hm ⟨k, hk⟩
    have fit := meets_plain (deg_onHalves B P L (B.draw d.2.2) x.2.2 y.2.2 c.2)
    refine nd_send (m, m') (nd_all (g := none) (by simp) fun φ => nd_bind (fun o ho => nd_bind (fun t ht => ?_)
      (both_pass a b (meets_plain (deg_onColumns A P L (point (A.draw ∘ d.2.1)) x.1.2 y.1.2 (point (A.draw ∘ φ)))) fit 2 _
        ((sum_congr rfl fun k h => congrArg _ (hk k (mem_range.1 h))).trans (cube_onColumns A P L _ _ _ _).symm) ho))
      (digits_pass b fit 2 4 _ (hm'.trans (cube_onHalves B P L _ _ _ _).symm)))
    refine fun hd => doomed_ret.1 hd ?_
    rw [cube_zero, cube_zero] at ht
    rw [cube_zero] at hc hy
    have back (o : Mid F G) h1 h3 h4 := fun key cl a b c h => (true_iff (B := B) (L := L) (z := z) hP o).2 ⟨⟨h1,
      (target_iff (key := key) (cl := cl) hA dA hP o a b c).2 h⟩, h3, h4⟩
    have m (l) (hl : l ∈ range 64) (i : ℕ) : (l + 64 * i) / 64 = i ∧ (l + 64 * i) % 64 = l := by
      have := mem_range.1 hl; omega
    refine back _ ?_ ?_ ?_ (point (A.read ∘ _)) y.1.1 hk rfl rfl hy.1
    · rw [onKeys_sum hP.2.2.2]
      exact ht.1.trans (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l hl => by
        rw [foldF, (m l hl _).1, (m l hl _).2]; rfl))
    · rw [onKeys_sum hP.2.2.2]
      exact ht.2.trans (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun l hl => by
        rw [foldG, (m l hl _).1, (m l hl _).2]; rfl))
    · rw [sums_right L z hB hP]
      rw [factor_ext B L _ hP, ← hm'] at hc
      exact hc
  · have := hx.1
    rwa [cube_zero, both, prod_range_zero, one_mul] at this
  · simp only [cube, both_mix]
    exact (sum_eq_zero fun j hj => by rw [← cube, lastR_bool A L z _ hP (mem_range.1 hj)]; simp [zero]).symm

/-! ## Words from bits -/

theorem testBit_sum (q : ℕ → Bool) : ∀ n i, (∑ b ∈ range n, if q b then 2 ^ b else 0 : ℕ).testBit i = (decide (i < n) && q i)
  | 0, _ => by simp
  | n + 1, i => by
    have lt : ∀ n, (∑ b ∈ range n, if q b then 2 ^ b else 0 : ℕ) < 2 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, pow_succ]; split_ifs <;> omega
    rw [sum_range_succ]
    split_ifs with h
    · rw [add_comm, ← mul_one (2 ^ n), Nat.testBit_two_pow_mul_add _ (lt n), testBit_sum q n]
      rcases lt_trichotomy i n with c | rfl | c
      · simp [c, c.le, Nat.lt_succ_iff]
      · simp [h]
      · rw [if_neg c.not_gt, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]; simp; omega
    · rw [add_zero, testBit_sum q n]
      rcases eq_or_ne i n with rfl | c
      · simp [h]
      · congr 1; simp only [decide_eq_decide]; omega
theorem sum_testBit {n a : ℕ} (h : a < 2 ^ n) : (∑ b ∈ range n, if a.testBit b then 2 ^ b else 0 : ℕ) = a :=
  Nat.eq_of_testBit_eq fun i => by
    rw [testBit_sum]
    by_cases c : i < n
    · simp [c]
    · simp [c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]
/-- Word `w` of the integer with the bits `q`. -/
def pack (q : ℕ → Bool) (w : ℕ) : W := BitVec.ofNat 64 (∑ b ∈ range 64, if q (b + 64 * w) then 2 ^ b else 0)
theorem pack_bit (q : ℕ → Bool) (w : ℕ) {b : ℕ} (h : b < 64) : (pack q w).getLsbD b = q (b + 64 * w) := by
  rw [pack, BitVec.getLsbD_ofNat, testBit_sum (fun b => q (b + 64 * w)), decide_eq_true h]; rfl
/-- A field of `n` bits from bit `s` on gives its value. -/
theorem window {N s n a : ℕ} (hN : s + n ≤ N) (h : a < 2 ^ n) (q : ℕ → Bool) (hq : ∀ b < n, q (s + b) = a.testBit b) (m : ℕ) :
    ∑ k ∈ range N, (if q k then if s ≤ k ∧ k < s + n then m * 2 ^ (k - s) else 0 else 0) = m * a := by
  rw [← sum_subset (s₁ := Ico s (s + n)) (fun k hk => mem_range.2 ((mem_Ico.1 hk).2.trans_le hN)) fun k _ hk => by
    rw [if_neg (mt mem_Ico.2 hk), ite_self], sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  conv_rhs => rw [← sum_testBit h, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_range.1 hb
  rw [hq b hb, if_pos (show s ≤ s + b ∧ s + b < s + n by omega), Nat.add_sub_cancel_left]
  split_ifs <;> simp
/-- The bits of a record with the values `v`. Values below the moduli have no quotient, as in the fields of an entry. -/
def recordBit (v : ℕ → ℕ) (k : ℕ) : Bool :=
  if k < 207 then (v (k / 23) % 8380417).testBit (k % 23) else if k < 412 then (v (9 + (k - 207) / 41) % p).testBit ((k - 207) % 41)
  else if k < 448 then false else if k < 763 then (v ((k - 448) / 35) / 8380417).testBit ((k - 448) % 35)
  else (v (9 + (k - 763) / 26) / p).testBit ((k - 763) % 26)
theorem record_sum {v : ℕ → ℕ} {t : ℕ} (ht : t < 14) (h : v t < if t < 9 then 8380417 * 2 ^ 35 else p * 2 ^ 26) :
    ∑ k ∈ range 1024, (if recordBit v k then record k t else 0) = v t := by
  have split (s n s' n' m : ℕ) (e : ∀ k, record k t = if s ≤ k ∧ k < s + n then 2 ^ (k - s) else
      if s' ≤ k ∧ k < s' + n' then m * 2 ^ (k - s') else 0) (l : s + n ≤ s') (l' : s' + n' ≤ 1024) (h1 : v t % m < 2 ^ n)
      (h2 : v t / m < 2 ^ n') (q1 : ∀ b < n, recordBit v (s + b) = (v t % m).testBit b)
      (q2 : ∀ b < n', recordBit v (s' + b) = (v t / m).testBit b) :
      ∑ k ∈ range 1024, (if recordBit v k then record k t else 0) = v t := by
    rw [← Nat.mod_add_div (v t) m, ← one_mul (v t % m), ← window (N := 1024) (by omega) h1 _ q1, ← window l' h2 _ q2,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [e]; split_ifs <;> first | omega | simp
  split_ifs at h with c
  · refine split (23 * t) 23 (448 + 35 * t) 35 8380417 (fun k => by simp only [record, if_pos c]) (by omega) (by omega)
      (by omega) (by omega) (fun b hb => ?_) fun b hb => ?_
    · rw [recordBit, if_pos (by omega), show (23 * t + b) / 23 = t by omega, show (23 * t + b) % 23 = b by omega]
    · rw [recordBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (448 + 35 * t + b - 448) / 35 = t by omega, show (448 + 35 * t + b - 448) % 35 = b by omega]
  · refine split (207 + 41 * (t - 9)) 41 (763 + 26 * (t - 9)) 26 p (fun k => by simp only [record, if_neg c]) (by omega)
      (by omega) ((Nat.mod_lt _ (by norm_num)).trans (by norm_num)) (Nat.div_lt_of_lt_mul h) (fun b hb => ?_) fun b hb => ?_
    · rw [recordBit, if_neg (by omega), if_pos (by omega), show 9 + (207 + 41 * (t - 9) + b - 207) / 41 = t by omega,
        show (207 + 41 * (t - 9) + b - 207) % 41 = b by omega]
    · rw [recordBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 9 + (763 + 26 * (t - 9) + b - 763) / 26 = t by omega, show (763 + 26 * (t - 9) + b - 763) % 26 = b by omega]

/-! ## The honest second table -/

theorem record_high {v : ℕ → ℕ} (h : ∀ t, v t < if t < 9 then 8380417 else p) {k : ℕ} (hk : 448 ≤ k) : recordBit v k = false := by
  rw [recordBit, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split_ifs with c
  · have := h ((k - 448) / 35)
    rw [if_pos (by omega)] at this
    rw [Nat.div_eq_of_lt this, Nat.zero_testBit]
  · have := h (9 + (k - 763) / 26)
    rw [if_neg (by omega)] at this
    rw [Nat.div_eq_of_lt this, Nat.zero_testBit]
theorem entry_pack {R : Type} [CommRing R] {X : Flat.Ext R} {s : ℕ → ℕ} {β : ℕ → R} (hβ : ∀ k, X.of (fun t => record k (s t)) = β k)
    (hs : ∀ t < X.d, s t < 14) {v : ℕ → ℕ} (h : ∀ t, v t < if t < 9 then 8380417 else p) {c : ℕ → ℕ → W} {x : ℕ}
    (hc : ∀ w < 7, c x w = pack (recordBit v) w) : entry β c x = X.of fun t => v (s t) := by
  have lt (t) : v t < if t < 9 then 8380417 * 2 ^ 35 else p * 2 ^ 26 := by
    have := h t
    split_ifs at this ⊢ <;> omega
  rw [of_sums X (a := range 16) (b := range 64) (on := fun w b => recordBit v (b + 64 * w))
    (f := fun w b t => record (b + 64 * w) (s t)) fun t ht => by
      rw [← record_sum (hs t ht) (lt _), show 1024 = 64 * 16 from rfl, sum_split], entry,
    ← sum_subset (range_subset_range.2 (show 7 ≤ 16 by norm_num)) fun w _ hw => sum_eq_zero fun b _ => by
      rw [record_high h (by rw [mem_range] at hw; omega)]; rfl]
  exact sum_congr rfl fun w hw => sum_congr rfl fun b hb => by rw [hc w (mem_range.1 hw), pack_bit _ _ (mem_range.1 hb), hβ]
theorem sums_small (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (o : Mid F G) (y t : ℕ) :
    sums A B P L z o y t < if t < 9 then 8380417 * 2 ^ 35 else p * 2 ^ 26 := by
  let wt (l : ℕ) : ℕ := (if l % 4 + 4 * (l / 256) < 252 then part (l % 4 + 4 * (l / 256))
    else some (12, 2 ^ (l % 4 + 4 * (l / 256) - 252))).elim 0 Prod.snd
  have all : ∑ j ∈ range 256, ∑ l ∈ range 64, wt (64 * j + l) ≤ 2 ^ 34 := by decide +kernel
  have bd : 0 < P.cut.bd ∧ P.cut.bd ≤ 7 := by unfold Pub.cut cutOf; split_ifs <;> decide
  have one (l : ℕ) : P.onSlots A B o l t ≤ if t < 9 then wt l * 8380417 else 2 ^ 7 * p := by
    simp only [Pub.onSlots, wt]
    by_cases h : t < 9
    · simp only [if_pos h]
      generalize (if l % 4 + 4 * (l / 256) < 252 then part (l % 4 + 4 * (l / 256))
        else some (12, 2 ^ (l % 4 + 4 * (l / 256) - 252))) = a
      split_ifs
      · cases a with
        | none => exact Nat.zero_le _
        | some a => exact Nat.mul_le_mul_left _ (hA.2.1 _ _).le
      · exact Nat.zero_le _
    · simp only [if_neg h]
      split_ifs
      · cases (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 256) with
        | none => exact Nat.zero_le _
        | some i => exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ((Nat.mod_lt i bd.1).le.trans bd.2)) (hB.2.1 _ _).le
      · exact Nat.zero_le _
  refine lt_of_le_of_lt (sum_le_sum fun j _ => sum_le_sum fun l _ => (show _ ≤ _ by
    split_ifs; exacts [le_rfl, Nat.zero_le _]).trans (one (64 * j + l))) ?_
  split_ifs
  · simp only [← sum_mul]; omega
  · simp [p]

theorem long_small (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (hP : P.Ok) (u : Out F G) {c} (y : ℕ) {k : ℕ} (hk : k < 14) :
    ∑ xh ∈ range (2 ^ (P.e - 4)), (P.rows A B u).node z c 1 xh y k < 2 ^ if k < 9 then 64 else P.top := by
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ _ fun xh _ => Rows.node_most _ (rows_ok hA hB hP u) z c xh y k) ?_
  have : ∀ x ∈ [(6, 4, 68), (8, 5, 70), (10, 6, 70), (12, 7, 71), (14, 9, 71)], ∀ k < 14, 2 ^ (x.1 + 6 - x.2.1 - 4) *
    (17 * ∑ i ∈ range 412, Rows.full.field 0 i k) < 2 ^ if k < 9 then 64 else x.2.2 := by decide +kernel
  rw [card_range]
  exact this _ hP.1 k hk
theorem long_onto (hP : P.Ok) (V : ℕ → ℕ → ℕ) :
    ∃ v : (Fin (2 ^ P.r) → Fin 14 → Word) × (Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word),
    ∀ y < 2 ^ P.r, ∀ k < 14, V y k < (2 ^ if k < 9 then 64 else P.top) → (point (point v.1 y) k).val + (if 9 ≤ k then
      2 ^ 64 * field (fun i => (point v.2 i).val) ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0) = V y k := by
  have t := (sizes hP).2.2.2.2.2.1
  obtain ⟨m, hm⟩ : ∃ m, P.top = 64 + m := ⟨P.top - 64, by omega⟩
  have m0 : 0 < m := by omega
  let q (i : ℕ) : Bool := (V (i / m / 5) (9 + i / m % 5) / 2 ^ 64).testBit (i % m)
  refine ⟨(fun y k => .ofNat _ (V y k), fun i => (pack q i).toFin), fun y hy k hk h => ?_⟩
  simp only [point, dif_pos hy, dif_pos hk, Fin.val_ofNat, hm, Nat.add_sub_cancel_left] at h ⊢
  by_cases c : k < 9
  · rw [if_pos c] at h
    rw [if_neg (by omega)]
    exact Nat.mod_eq_of_lt h
  · rw [if_neg c] at h
    rw [if_pos (by omega), field, sum_congr rfl fun i hi => ?_, sum_testBit (a := V y k / 2 ^ 64) (Nat.div_lt_of_lt_mul (by rwa [← pow_add])),
      Nat.mod_add_div]
    have hi := mem_range.1 hi
    have lt : m * (5 * y + (k - 9)) + i < 5 * m * 2 ^ P.r := by
      have : m * (5 * y + (k - 9) + 1) ≤ m * (5 * 2 ^ P.r) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; rw [mul_comm 5 m, mul_assoc]; omega
    rw [dif_pos (by omega), show ∀ (w : W) b, (w.toFin : ℕ).testBit b = w.getLsbD b from fun _ _ => rfl,
      pack_bit _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_div]
    simp only [q, Nat.mul_add_div m0, Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, add_zero,
      show (5 * y + (k - 9)) / 5 = y by omega, show 9 + (k - 9) % 5 = k by omega]

theorem second_passes (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (dB : B.d = 5) (xA : A.x ^ 9 = 2) (xB : B.x ^ 5 = 2)
    (a : A.read.Surjective) (b : B.read.Surjective) (hP : P.Ok) (o : Mid F G) : ∃ c, ∀ g leaf, g ≤ 26 → L.Tree P.n leaf →
    P.True A B L z o → Passes (fun u => (∀ y t, u.V y t < 2 ^ P.top) ∧ (P.rows A B u).Summed z c)
      (ground g (P.Query A B) fun d => P.second A B o d fun i => leaf (position (d.1 i))) := by
  let fv (x t : ℕ) : ℕ := if t < 9 then A.coord (foldF A L o x) t else B.coord (foldG B L o x) (t - 9)
  let c (x w : ℕ) : W := if w < 7 then pack (recordBit (fv x)) w else pack (recordBit (sums A B P L z o (x / 16))) (x % 16)
  have small (x t) : fv x t < if t < 9 then 8380417 else p := by
    simp only [fv]; split_ifs; exacts [hA.2.1 _ _, hB.2.1 _ _]
  have eF (x) : entry (bitF A) c x = foldF A L o x := (entry_pack (s := id) (of_record_left dA)
    (fun t ht => by rw [dA] at ht; exact ht.trans (by norm_num)) (small x) fun w hw => if_pos hw).trans
    ((sum_congr rfl fun t ht => by rw [dA, mem_range] at ht; simp only [fv, id, if_pos ht]).trans (hA.2.2.1 _))
  have eG (x) : entry (bitG B) c x = foldG B L o x := (entry_pack (s := (9 + ·)) (of_record_right dB)
    (fun t ht => by rw [dB] at ht; omega) (small x) fun w hw => if_pos hw).trans
    ((sum_congr rfl fun t _ => by simp only [fv, if_neg (show ¬ 9 + t < 9 by omega), Nat.add_sub_cancel_left]).trans (hB.2.2.1 _))
  have two (u : Out F G) (xh y t) (ht : t < 14) :
      (P.rows A B u).node z c 2 xh y t = sums A B P L z o (xh + 2 ^ (P.e - 4) * y) t := by
    rw [← record_sum ht (sums_small hA hB o _ t), show 1024 = 64 * 16 from rfl, sum_split, Rows.node,
      ← sum_subset (range_subset_range.2 (show 16 ≤ 256 by norm_num)) fun l _ hl =>
        sum_eq_zero fun b _ => by simp [Rows.bit, mt mem_range.2 hl]]
    refine sum_congr rfl fun l hl => sum_congr rfl fun b hb => ?_
    have hl := mem_range.1 hl
    simp only [Rows.bit, Rows.power, c, hl, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, and_self, lt_irrefl, if_true,
      if_false, Pub.rows, show ∀ y, (l + 16 * y) / 16 = y by omega, show ∀ y, (l + 16 * y) % 16 = l by omega,
      pack_bit _ _ (mem_range.1 hb)]
  obtain ⟨h1, h2, -, -, -, h3, -⟩ := sizes hP
  have tie (u : Out F G) (hu : u.toMid = o) (hV : ∀ y < 2 ^ P.r, ∀ t < 14,
      u.V y t = ∑ xh ∈ range (2 ^ (P.e - 4)), (P.rows A B u).node z c 1 xh y t) : (P.rows A B u).Summed z c :=
    fun y hy t ht => ⟨hV y hy t ht, fun xh _ => by rw [node_zero hP L, two u xh y t ht, hu]⟩
  clear_value c
  refine ⟨c, fun g leaf hg hL h => ?_⟩
  refine nd_nonce hg fun d => ?_
  have kept' (y) : kept (bitF A) c y = A.of (sums A B P L z o y) ∧ kept (bitG B) c y = B.of fun t => sums A B P L z o y (9 + t) := by
    have u : Out F G := ⟨o, 0, 0, 0, 0, 0, 0, 0⟩
    have two' (t) (ht) := two u y 0 t ht
    have a := node_two (o := P.rows A B u) (z := z) (c := c) (s := id) (of_record_left dA) y 0
    have b := node_two (o := P.rows A B u) (z := z) (c := c) (s := (9 + ·)) (of_record_right dB) y 0
    simp only [mul_zero, add_zero] at two' a b
    rw [← a, ← b]
    exact ⟨sum_congr rfl fun t ht => by rw [dA, mem_range] at ht; beta_reduce; rw [id, two' t (by omega)],
      sum_congr rfl fun t ht => by rw [dB, mem_range] at ht; beta_reduce; rw [two' (9 + t) (by omega)]⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := (true_iff hP o).1 h
  simp only [← (kept' _).1] at a2
  simp only [← (kept' _).2] at b2
  unfold Pub.second
  refine nd_bind (fun t ht => ?_) (both_pass a b
    (meets_plain (((deg_extR _ fun x => onKeys P 2 o.xs o.ph (onPlace o.ρ o.xu) x + ∑ i, A.draw d.2.1 ^ (i.val + 1) *
      algebraMap _ F (pointQ (position (d.1 i))) ^ x).mul (deg_extR _ (entry (bitF A) c))).add ((deg_extR _ fun x =>
      if x % 16 = 0 then A.draw d.2.1 ^ (P.tq + 1) * 1 * eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) (x / 16) else 0).mul
      (deg_extR _ fun x => kept (bitF A) c (x / 16)))))
    (meets_plain (((deg_extR _ fun x => onKeys P 6 o.ys o.ph' (onShift o.ρ' o.yu o.yg) x + ∑ i, B.draw d.2.2 ^ (i.val + 1) *
      algebraMap _ G (pointP (position (d.1 i))) ^ x).mul (deg_extR _ (entry (bitG B) c))).add ((deg_extR _ fun x =>
      if x % 16 = 0 then B.draw d.2.2 ^ (P.tq + 1) * o.S * eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) (x / 16) else 0).mul
      (deg_extR _ fun x => kept (bitG B) c (x / 16))))) (P.n + 6) _
    (by simp only [(leaf_folds (B := B) hL o _).1]; rw [funext eF]; exact start_true _ _ _ _ _ _ _ _ _ _ a1 a2)
    (by simp only [(leaf_folds (A := A) hL o _).2]; rw [funext eG]; exact start_true _ _ _ _ _ _ _ _ _ _ b1 b2))
  rw [cube_zero, cube_zero, ← entries_ext hP.2.2.2 2, ← entries_ext hP.2.2.2 6, records_ext, records_ext, mul_one] at ht
  simp only [pw, ← map_pow] at ht
  have last (b₀ b₁ : F) (b₀' b₁' : G)
      (e : t.1.1 = b₀ * extR (P.n + 6) (entry (bitF A) c) t.1.2 + b₁ * extR (P.n + 6) (fun x => kept (bitF A) c (x / 16)) t.1.2)
      (e' : t.2.1 = b₀' * extR (P.n + 6) (entry (bitG B) c) t.2.2 + b₁' * extR (P.n + 6) (fun x => kept (bitG B) c (x / 16)) t.2.2) :
      ∃ v : (Fin (2 ^ P.r) → Fin 14 → Word) × (Fin ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) → Word),
      let V (y k : ℕ) : ℕ := (point (point v.1 y) k).val + if 9 ≤ k then
        2 ^ 64 * field (fun i => (point v.2 i).val) ((P.top - 64) * (5 * y + (k - 9))) (P.top - 64) else 0
      ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => t.1.2 (P.e + k)) y * A.of (V y) = t.1.1 ∧
      ∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => t.2.2 (P.e + k)) y * B.of (fun k => V y (9 + k)) = t.2.1 ∧
      (∀ y t, V y t < 2 ^ P.top) ∧ (P.rows A B ⟨o, V, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩).Summed z c := by
    obtain ⟨v, hv⟩ := long_onto hP fun y k => ∑ xh ∈ range (2 ^ (P.e - 4)),
      (P.rows A B ⟨o, 0, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩).node z c 1 xh y k
    have sm := tie ⟨o, _, b₀, b₁, b₀', b₁', t.1.2, t.2.2⟩ rfl fun y hy k hk => hv y hy k hk (long_small hA hB hP _ y hk)
    exact ⟨v, (summed hA hB dA dB xA xB hP sm).1.trans e.symm, (summed hA hB dA dB xA xB hP sm).2.trans e'.symm,
      long_lt hP v, sm⟩
  obtain ⟨v, e, e', hv⟩ := last _ _ _ _ ht.1 ht.2
  exact nd_send v (nd_check e (nd_check e' fun hd => doomed_ret.1 hd hv))

theorem roundsLive : RoundsLive := fun _ _ _ _ _ hA hB dA dB xA xB a b hP => by
  exact ⟨fun _ hg h h0 => first_passes hA hB dA a b hP hg h h0, second_passes hA hB dA dB xA xB a b hP⟩

end Aggregate.Registered
