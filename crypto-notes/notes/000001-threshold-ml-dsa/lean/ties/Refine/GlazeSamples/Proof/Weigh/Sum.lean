import Refine.GlazeSamples.Proof.Weigh.Parts
/-! # The weighted sum of all constraints -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
open GlazeJoined (low high)
open GlazeJoined.Prover (shl64)

/-- The entries of a list under the weights c from o on. -/
def under (c : ℕ → Kq) : ℕ → List Kq → Kq | _, [] => 0 | o, x :: l => c o * x + under c (o + 1) l
theorem under_zip (l : List Kq) : ∀ (L : List Kq) (o : ℕ), o + L.length ≤ l.length → (List.zipWith (· * ·) (l.drop o) L).sum = under (l[·]!) o L
  | [], _, _ => by simp [under]
  | x :: L, o, h => by
    have : o < l.length := by simp at h; omega
    rw [List.drop_eq_getElem_cons this, List.zipWith_cons_cons, List.sum_cons, under_zip l L (o + 1) (by simp at h; omega), under, getElem!_pos l o this]
theorem under_append (c) : ∀ (A B : List Kq) (o), under c o (A ++ B) = under c o A + under c (o + A.length) B
  | [], _, _ => by simp [under]
  | x :: A, B, o => by rw [List.cons_append, under, under, under_append c A B, List.length_cons, show o + 1 + A.length = o + (A.length + 1) by omega, add_assoc]
theorem under_shift (c : ℕ → Kq) (N) : ∀ (L : List Kq) (o), under c (N + o) L = under (fun i => c (N + i)) o L
  | [], _ => rfl
  | x :: L, o => by rw [under, under, add_assoc N, under_shift c N L]
theorem under_range (c) (f : ℕ → Kq) : ∀ (m a o : ℕ), under c o ((List.range' a m).map f) = ∑ i ∈ range m, c (o + i) * f (a + i)
  | 0, _, _ => by simp [under]
  | m + 1, a, o => by
    rw [List.range'_succ, List.map_cons, under, under_range c f m, sum_range_succ', add_comm]; simp only [add_assoc, add_comm 1, add_zero]
theorem tables_eq (s : Input) (ρ K : ℕ → Kq) (D : Kq) :
    ∑ u ∈ range 32, stage (tableJ s ρ) 5 u * (two K D 385 467 u * one K D 387 2 u * one K D 388 3 u * one K D 389 4 u) =
      -ρ 15 * onJ s K D (fun j => if j = 31 then 1 else 0) + ρ 17 * onJ s K D (fun j => if j = 31 then 0 else high[j]!) - ρ 16 * onJ s K D (fun j => if j = 31 then 0 else low[j]!) ∧
    ∑ u ∈ range 32, stage (tableJ' s ρ) 5 u * (two K D 390 468 u * two K D 392 469 (u / 4) * one K D 394 4 u) = ρ 17 * onJ' s K D (high[·]!) - ρ 16 * onJ' s K D (low[·]!) := by
  constructor
  · have : tableJ s ρ = fun j => -ρ 15 * ((if (j + s.shifts.1) % 32 = 31 then 1 else 0 : ℤ) : Kq) + ρ 17 * ((if (j + s.shifts.1) % 32 = 31 then 0 else high[(j + s.shifts.1) % 32]! : ℤ) : Kq) +
        -ρ 16 * ((if (j + s.shifts.1) % 32 = 31 then 0 else low[(j + s.shifts.1) % 32]! : ℤ) : Kq) := by
      funext j; unfold tableJ; dsimp only; split <;> push_cast <;> ring
    simp only [this, onJ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun u hu => by rw [stage_add, stage_add, stage_five _ _ (mem_range.1 hu), stage_five _ _ (mem_range.1 hu), stage_five _ _ (mem_range.1 hu)]; ring
  · have : tableJ' s ρ = fun j => ρ 17 * ((high[31 + (j + s.shifts.2) % 32]! : ℤ) : Kq) + -ρ 16 * ((low[31 + (j + s.shifts.2) % 32]! : ℤ) : Kq) := by
      funext j; unfold tableJ'; ring
    simp only [this, onJ', mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u hu => by rw [stage_add, stage_five _ _ (mem_range.1 hu), stage_five _ _ (mem_range.1 hu)]; ring
theorem tests_eq (G z : List ℤ) (ρ K : ℕ → Kq) (D : Kq) : ∑ j ∈ range 59, ρ (28 + j) *
      ((K (400 + j) * D + K 459 * ∑ i ∈ range 391, G[391 * j + i]! * K (if i < 385 then i else i + 75) - z[j]! * D ^ 2) * D ^ 2) =
    ((∑ j ∈ range 59, ρ (28 + j) * K (400 + j)) * D + K 459 * (∑ i ∈ range 385, K i * ∑ j ∈ range 59, (G[391 * j + i]! : Kq) * ρ (28 + j) +
      ∑ i ∈ range 6, K (460 + i) * ∑ j ∈ range 59, (G[391 * j + (385 + i)]! : Kq) * ρ (28 + j)) - (∑ j ∈ range 59, ρ (28 + j) * z[j]!) * D ^ 2) * D ^ 2 := by
  have : ∑ i ∈ range 385, K i * ∑ j ∈ range 59, (G[391 * j + i]! : Kq) * ρ (28 + j) + ∑ i ∈ range 6, K (460 + i) * ∑ j ∈ range 59, (G[391 * j + (385 + i)]! : Kq) * ρ (28 + j) =
      ∑ j ∈ range 59, ρ (28 + j) * ∑ i ∈ range 391, G[391 * j + i]! * K (if i < 385 then i else i + 75) := by
    simp only [mul_sum]; rw [sum_comm (s := range 59), sum_range_add _ 385 6]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_) (sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_)
    · rw [if_pos (mem_range.1 hi)]; ring
    · rw [if_neg (by omega), show 385 + i + 75 = 460 + i by omega]; ring
  rw [this, mul_sum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun j _ => by ring

variable [Quintic.Laws] {W : relation.weigh.Weights} {G z} {chi : List Kq} (st : relation.Statement) (ok' : InputOk st) (hf : (input st).Formed)
  (big : 472 ≤ count (input st).row.slack) (top : count (input st).row.slack ≤ 557) (lc : chi.length = count (input st).row.slack - 385)
  {ρ} (hW : Has W (input st) G z (chi[·]!) ρ) (hρ : (fun i => chi[count (input st).row.slack - 472 + i]!) = ρ)
include ok' hf big top lc hW hρ
attribute [local irreducible] stage onJ onJ' value in
theorem weigh_spec {O} {k maps : Slice field.K} {K d D} (hk : AreE k.val (count (input st).row.slack) K) (hm : AreE maps.val 770 (images (input st) O K)) (hd : IsE d D) :
    W.weigh st k maps d ⦃ r => IsE r (weighed (input st) O G z K D chi) ⦄ := by
  have := room
  obtain ⟨-, -, -, -, b0, b1, tau, -⟩ : (numbersOf st.numbers).Taken := hf.2.2.2.1
  dsimp only [numbersOf] at b0 b1 tau
  have n2 : relation.values.NORM * relation.values.NORM ⦃ r => r.val = 4101 ^ 2 ⦄ := by
    simp only [relation.values.NORM]; step as ⟨a, ea⟩; rw [ea]; rfl
  have b2 : st.numbers.b * st.numbers.b ⦃ r => r.val = st.numbers.b.val ^ 2 ⦄ := by
    have : st.numbers.b.val * st.numbers.b.val ≤ 45200 * 45200 := mul_le_mul b1 b1 b0.le (by norm_num)
    have : 0 ≤ st.numbers.b.val * st.numbers.b.val := mul_self_nonneg _
    step as ⟨a, ea⟩; rw [ea, sq]
  have bt (x : I64) (h : x.val = st.numbers.b.val ^ 2) : x / st.numbers.tau ⦃ r => r.val = st.numbers.b.val ^ 2 / st.numbers.tau.val ⦄ := by
    have : 0 ≤ x.val := h ▸ sq_nonneg _
    exact spec_mono (I64.div_spec (x := x) (by scalar_tac) (by scalar_tac)) fun a ea => by rw [ea, Int.tdiv_eq_ediv_of_nonneg this, h]
  have u513 : 256#usize + 257#usize ⦃ r => r.val = 513 ⦄ := by step as ⟨a, ea⟩; scalar_tac
  have s16 : 1#i64 <<< 16#i32 ⦃ r => r.val = 2 ^ 16 ⦄ := by step as ⟨a, ea⟩; rw [ea]; exact (shl64 1 16 (by norm_num)).trans (one_mul _)
  have s20 : 1#i64 <<< 20#i32 ⦃ r => r.val = 2 ^ 20 ⦄ := by step as ⟨a, ea⟩; rw [ea]; exact (shl64 1 20 (by norm_num)).trans (one_mul _)
  unfold relation.weigh.Weights.weigh
  simp only [relation.values.at.KAPPA, relation.values.at.BITS, relation.values.at.E, relation.values.at.Y, relation.values.at.SIGN, relation.values.at.ROOTS, relation.values.at.TOP, relation.values.at.RADIUS, relation.values.at.BETA, relation.values.range.GAP, relation.values.range.KAPPA, relation.values.range.LOW, relation.values.range.HIGH, relation.values.range.X1, relation.values.range.OTHER, relation.values.range.NA, relation.values.range.EA, relation.values.range.NB, relation.values.range.N0, relation.values.range.SLACK, relation.weigh.rule.BITS, relation.weigh.rule.SIGN, relation.weigh.rule.TOP, relation.weigh.rule.LOW, relation.weigh.rule.HIGH, relation.weigh.rule.NORM, relation.weigh.rule.KAPPA, relation.weigh.rule.PAD, relation.weigh.rule.FIRST, relation.weigh.rule.SECOND, relation.weigh.rule.SCORE, relation.weigh.rule.TEST, dim, zn, zd, zm, full, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (e_mul hd hd) fun d2 hd2 => ?_
  refine spec_bind (mid hk _ _ 460 6 rfl rfl (by omega)) fun g hg => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  refine spec_bind (e_times hd _ 3 rfl) fun three hthree => ?_
  refine spec_bind (e_add hd2 hd2) fun two htwo => ?_
  refine spec_bind (limbs_loop hk _ (by simp [hv.1, hW.limbs.1]) ⟨v⟩ (by simp) hthree htwo) fun terms1 hterms1 => ?_
  refine spec_bind (e_dot (dv _ ▸ hW.limbs) (dv _ ▸ hterms1) (by simp [hv.1, hW.limbs.1]) (by omega)) fun k1 hk1 => ?_
  refine spec_bind (lookups_spec hW hk hd big) fun k2 hk2 => ?_
  refine spec_bind (e_add hk1 hk2) fun four hfour => ?_
  refine spec_bind (bits_loop hk hd big _ (zeros 23)) fun second1 hsecond1 => ?_
  refine spec_bind (idx hk _ 459 rfl (by omega)) fun k3 hk3 => ?_
  refine spec_bind (idx hk _ 459 rfl (by omega)) fun k4 hk4 => ?_
  refine spec_bind (e_mul hk3 hk4) fun k5 hk5 => ?_
  refine spec_bind (e_sub hk5 hd2) fun k6 hk6 => ?_
  refine spec_bind (upd hsecond1 _ 11 rfl (by omega) hk6) fun a2 ha2 => ?_
  refine spec_bind (joins_loop hk hd big ⟨a2⟩ ha2) fun second2 hsecond2 => ?_
  refine spec_bind (idx hk _ 470 rfl (by omega)) fun r hr => ?_
  refine spec_bind (front hk _ 257 rfl (by omega)) fun a3 ha3 => ?_
  refine spec_bind (mid hk _ _ 257 128 rfl rfl (by omega)) fun kappa hkappa => ?_
  refine spec_bind (idx hk _ 466 rfl (by omega)) fun k7 hk7 => ?_
  refine spec_bind (e_mul hk7 hd) fun k8 hk8 => ?_
  refine spec_bind (upd hsecond2 _ 15 rfl (by omega) hk8) fun a5 ha5 => ?_
  refine spec_bind (value_spec hW hk hd _ 2 rfl (by omega)) fun k9 hk9 => ?_
  refine spec_bind (e_sub hr hk9) fun k10 hk10 => ?_
  refine spec_bind (e_mul hk10 hd) fun k11 hk11 => ?_
  refine spec_bind (upd ha5 _ 16 rfl (by omega) hk11) fun a7 ha7 => ?_
  refine spec_bind (value_spec hW hk hd _ 3 rfl (by omega)) fun k12 hk12 => ?_
  refine spec_bind (e_add hr hk12) fun k13 hk13 => ?_
  refine spec_bind (e_mul hk13 hd) fun k14 hk14 => ?_
  refine spec_bind (e_neg hk14) fun k15 hk15 => ?_
  refine spec_bind (idx hg _ 5 rfl (by omega)) fun k16 hk16 => ?_
  refine spec_bind (idx hg _ 5 rfl (by omega)) fun k17 hk17 => ?_
  refine spec_bind (e_mul hk16 hk17) fun k18 hk18 => ?_
  refine spec_bind (e_sub hk15 hk18) fun k19 hk19 => ?_
  refine spec_bind (upd ha7 _ 17 rfl (by omega) hk19) fun a9 ha9 => ?_
  refine spec_bind (e_dot ha3 ha3 (by omega) (by omega)) fun k20 hk20 => ?_
  refine spec_bind (front hg _ 2 rfl (by omega)) fun s2 hs2 => ?_
  refine spec_bind (front hg _ 2 rfl (by omega)) fun s3 hs3 => ?_
  refine spec_bind (e_dot hs2 hs3 (by omega) (by omega)) fun k21 hk21 => ?_
  refine spec_bind (e_add hk20 hk21) fun k22 hk22 => ?_
  refine spec_bind (value_spec hW hk hd _ 0 rfl (by omega)) fun k23 hk23 => ?_
  refine spec_bind (n2) fun i2 hi2 => ?_
  refine spec_bind (e_times hd _ _ hi2) fun k24 hk24 => ?_
  refine spec_bind (e_sub hk23 hk24) fun k25 hk25 => ?_
  refine spec_bind (e_mul hk25 hd) fun k26 hk26 => ?_
  refine spec_bind (e_add hk22 hk26) fun k27 hk27 => ?_
  refine spec_bind (upd ha9 _ 18 rfl (by omega) hk27) fun a11 ha11 => ?_
  refine spec_bind (e_dot hkappa hkappa (by omega) (by omega)) fun squares hsquares => ?_
  refine spec_bind (b2) fun i3 hi3 => ?_
  refine spec_bind (bt i3 hi3) fun i4 hi4 => ?_
  refine spec_bind (e_times hd _ _ hi4) fun top htop => ?_
  refine spec_bind (value_spec hW hk hd _ 1 rfl (by omega)) fun k28 hk28 => ?_
  refine spec_bind (e_sub htop hk28) fun k29 hk29 => ?_
  refine spec_bind (e_mul hk29 hd) fun k30 hk30 => ?_
  refine spec_bind (e_sub hk30 hsquares) fun k31 hk31 => ?_
  refine spec_bind (e_sub hk31 hsquares) fun k32 hk32 => ?_
  refine spec_bind (idx hkappa _ 0 rfl (by omega)) fun k33 hk33 => ?_
  refine spec_bind (idx hkappa _ 0 rfl (by omega)) fun k34 hk34 => ?_
  refine spec_bind (e_mul hk33 hk34) fun k35 hk35 => ?_
  refine spec_bind (e_add hk32 hk35) fun t ht => ?_
  refine spec_bind (mid hg _ _ 2 3 rfl rfl (by omega)) fun s4 hs4 => ?_
  refine spec_bind (mid hg _ _ 2 3 rfl rfl (by omega)) fun s5 hs5 => ?_
  refine spec_bind (e_dot hs4 hs5 (by omega) (by omega)) fun k36 hk36 => ?_
  refine spec_bind (e_sub ht hk36) fun t1 ht1 => ?_
  refine spec_bind (vidx hW.rules _ 19 rfl (by omega)) fun k37 hk37 => ?_
  refine spec_bind (range_at hW _ 1 rfl (by omega)) fun r1 hr1 => ?_
  refine spec_bind (e_times hd2 _ _ (congrArg Range.free hr1.2)) fun k38 hk38 => ?_
  refine spec_bind (e_sub ht1 hk38) fun k39 hk39 => ?_
  refine spec_bind (e_mul ht1 hk39) fun k40 hk40 => ?_
  refine spec_bind (e_mul hk37 hk40) fun k41 hk41 => ?_
  refine spec_bind (e_add hfour hk41) fun four1 hfour1 => ?_
  refine spec_bind (front hm _ 256 rfl (by omega)) fun u hu => ?_
  refine spec_bind (u513) fun i5 hi5 => ?_
  refine spec_bind (mid hm _ _ 256 257 rfl hi5 (by omega)) fun one hone => ?_
  refine spec_bind (u513) fun i6 hi6 => ?_
  refine spec_bind (back hm _ 513 257 hi6 rfl) fun other hother => ?_
  refine spec_bind (value_spec hW hk hd _ 4 rfl (by omega)) fun x hx => ?_
  refine spec_bind (value_spec hW hk hd _ 5 rfl (by omega)) fun k42 hk42 => ?_
  refine spec_bind (e_add hx hk42) fun k43 hk43 => ?_
  refine spec_bind (idx hk _ 471 rfl (by omega)) fun k44 hk44 => ?_
  refine spec_bind (e_add hk43 hk44) fun pad hpad => ?_
  refine spec_bind (e_dot hu hu (by omega) (by omega)) fun k45 hk45 => ?_
  refine spec_bind (e_mul hpad hpad) fun k46 hk46 => ?_
  refine spec_bind (e_add hk45 hk46) fun k47 hk47 => ?_
  refine spec_bind (e_add hx hx) fun k48 hk48 => ?_
  refine spec_bind (idx hk _ 471 rfl (by omega)) fun k49 hk49 => ?_
  refine spec_bind (e_add hk48 hk49) fun k50 hk50 => ?_
  refine spec_bind (b2) fun i7 hi7 => ?_
  refine spec_bind (e_times hd _ _ hi7) fun k51 hk51 => ?_
  refine spec_bind (e_sub hk50 hk51) fun k52 hk52 => ?_
  refine spec_bind (e_mul hk52 hd) fun k53 hk53 => ?_
  refine spec_bind (e_add hk47 hk53) fun k54 hk54 => ?_
  refine spec_bind (upd ha11 _ 20 rfl (by omega) hk54) fun a13 ha13 => ?_
  refine spec_bind (value_spec hW hk hd _ 6 rfl (by omega)) fun na hna => ?_
  refine spec_bind (value_spec hW hk hd _ 7 rfl (by omega)) fun ea hea => ?_
  refine spec_bind (value_spec hW hk hd _ 8 rfl (by omega)) fun nb hnb => ?_
  refine spec_bind (value_spec hW hk hd _ 9 rfl (by omega)) fun n0 hn0 => ?_
  refine spec_bind (e_dot hu hone (by omega) (by omega)) fun k55 hk55 => ?_
  refine spec_bind (idx hone _ 256 rfl (by omega)) fun k56 hk56 => ?_
  refine spec_bind (e_mul hpad hk56) fun k57 hk57 => ?_
  refine spec_bind (e_add hk55 hk57) fun k58 hk58 => ?_
  refine spec_bind (s16) fun i8 hi8 => ?_
  refine spec_bind (e_times hna _ _ hi8) fun k59 hk59 => ?_
  refine spec_bind (e_add hk59 hea) fun k60 hk60 => ?_
  refine spec_bind (e_mul hk60 hd) fun k61 hk61 => ?_
  refine spec_bind (e_sub hk58 hk61) fun k62 hk62 => ?_
  refine spec_bind (upd ha13 _ 21 rfl (by omega) hk62) fun a15 ha15 => ?_
  refine spec_bind (e_dot hu hother (by omega) (by omega)) fun k63 hk63 => ?_
  refine spec_bind (idx hother _ 256 rfl (by omega)) fun k64 hk64 => ?_
  refine spec_bind (e_mul hpad hk64) fun k65 hk65 => ?_
  refine spec_bind (e_add hk63 hk65) fun k66 hk66 => ?_
  refine spec_bind (s20) fun i9 hi9 => ?_
  refine spec_bind (e_times hnb _ _ hi9) fun k67 hk67 => ?_
  refine spec_bind (e_add hk67 hn0) fun k68 hk68 => ?_
  refine spec_bind (e_times hea _ 16 rfl) fun k69 hk69 => ?_
  refine spec_bind (e_sub hk68 hk69) fun k70 hk70 => ?_
  refine spec_bind (e_mul hk70 hd) fun k71 hk71 => ?_
  refine spec_bind (e_sub hk66 hk71) fun k72 hk72 => ?_
  refine spec_bind (upd ha15 _ 22 rfl (by omega) hk72) fun a17 ha17 => ?_
  refine spec_bind (Glaze.to_u64_spec _ (ok' _ (by simp))) fun i10 hi10 => ?_
  refine spec_bind (fp_reduce i10) fun f hf => ?_
  refine spec_bind (fp_from_i64 _) fun f1 hf1 => ?_
  refine spec_bind (fp_sub hf hf1) fun f2 hf2 => ?_
  refine spec_bind (e_scale hd hf2) fun sent hsent => ?_
  refine spec_bind (e_add hna hnb) fun k73 hk73 => ?_
  refine spec_bind (e_times hk73 _ _ rfl) fun k74 hk74 => ?_
  refine spec_bind (e_times hr _ _ rfl) fun k75 hk75 => ?_
  refine spec_bind (e_add hk74 hk75) fun k76 hk76 => ?_
  refine spec_bind (e_mul hr hk76) fun t2 ht2 => ?_
  refine spec_bind (idx hk _ 395 rfl (by omega)) fun k77 hk77 => ?_
  refine spec_bind (e_sub hsent hk77) fun k78 hk78 => ?_
  refine spec_bind (value_spec hW hk hd _ 10 rfl (by omega)) fun k79 hk79 => ?_
  refine spec_bind (e_sub hk78 hk79) fun k80 hk80 => ?_
  refine spec_bind (e_mul hk80 hd) fun k81 hk81 => ?_
  refine spec_bind (e_add ht2 hk81) fun t3 ht3 => ?_
  refine spec_bind (vidx hW.rules _ 23 rfl (by omega)) fun k82 hk82 => ?_
  refine spec_bind (range_at hW _ 10 rfl (by omega)) fun r2 hr2 => ?_
  refine spec_bind (e_times hd2 _ _ (congrArg Range.free hr2.2)) fun k83 hk83 => ?_
  refine spec_bind (e_sub ht3 hk83) fun k84 hk84 => ?_
  refine spec_bind (e_mul ht3 hk84) fun k85 hk85 => ?_
  refine spec_bind (e_mul hk82 hk85) fun k86 hk86 => ?_
  refine spec_bind (e_add hfour1 hk86) fun four2 hfour2 => ?_
  refine spec_bind (vback hW.rules _ 28 59 rfl rfl) fun s6 hs6 => ?_
  refine spec_bind (mid hk _ _ 400 59 rfl rfl (by omega)) fun s7 hs7 => ?_
  refine spec_bind (e_dot hs6 hs7 (by omega) (by omega)) fun k87 hk87 => ?_
  refine spec_bind (e_mul hW.constant hd) fun k88 hk88 => ?_
  refine spec_bind (e_add hk87 hk88) fun first hfirst => ?_
  refine spec_bind (link_loop hk big _ (fun w hw => ok' w (by simp [hw])) _ hW.rules hfirst) fun first1 hfirst1 => ?_
  refine spec_bind (front hk _ 385 rfl (by omega)) fun s8 hs8 => ?_
  refine spec_bind (e_dot hs8 (dv _ ▸ hW.turned) (by omega) (by omega)) fun k89 hk89 => ?_
  refine spec_bind (vback hW.turned _ 385 6 rfl rfl) fun s10 hs10 => ?_
  refine spec_bind (e_dot hg hs10 (by omega) (by omega)) fun k90 hk90 => ?_
  refine spec_bind (e_add hk89 hk90) fun turned hturned => ?_
  refine spec_bind (e_dot (show AreE (Array.to_slice a17).val 23 _ by rw [Array.val_to_slice]; exact ha17) (dv _ ▸ hW.rules) (by omega) (by omega)) fun k91 hk91 => ?_
  refine spec_bind (idx hk _ 459 rfl (by omega)) fun k92 hk92 => ?_
  refine spec_bind (e_mul hk92 hturned) fun k93 hk93 => ?_
  refine spec_bind (e_add hk91 hk93) fun k94 hk94 => ?_
  refine spec_bind (e_mul hfirst1 hd) fun k95 hk95 => ?_
  refine spec_bind (e_add hk94 hk95) fun all hall => ?_
  refine spec_bind (e_mul hall hd2) fun k96 hk96 => ?_
  refine spec_mono (e_add hfour2 hk96) fun r hr => hr.to ?_
  have ln : (constraints (input st) O G z K D).length = count (input st).row.slack - 385 := by simp [constraints]; omega
  have im0 (f : ℕ → Kq) : ∑ i ∈ range 256, images (input st) O K i * f i = ∑ i ∈ range 256, kc (input st) K i * f i :=
    sum_congr rfl fun i hi => by rw [images, if_pos (mem_range.1 hi)]
  have im1 (i) (h : i < 257) : images (input st) O K (256 + i) = Score.turned K O.1 i := by rw [images, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have im2 (i) (h : i < 257) : images (input st) O K (513 + i) = Score.turned K O.2 i := by rw [images, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have sq0 : ∑ i ∈ range 256, images (input st) O K i * images (input st) O K i = ∑ i ∈ range 256, kc (input st) K i ^ 2 :=
    sum_congr rfl fun i hi => by rw [images, if_pos (mem_range.1 hi), sq]
  have c1 : ∑ i ∈ range 256, images (input st) O K i * images (input st) O K (256 + i) = ∑ i ∈ range 256, kc (input st) K i * Score.turned K O.1 i :=
    (im0 _).trans (sum_congr rfl fun i hi => by rw [im1 i (by have := mem_range.1 hi; omega)])
  have c2 : ∑ i ∈ range 256, images (input st) O K i * images (input st) O K (513 + i) = ∑ i ∈ range 256, kc (input st) K i * Score.turned K O.2 i :=
    (im0 _).trans (sum_congr rfl fun i hi => by rw [im2 i (by have := mem_range.1 hi; omega)])
  have lm : ∑ i ∈ range (count (input st).row.slack - 472), chi[i]! * (K (472 + i) * (K (472 + i) - D * (3 : ℤ)) * (K (472 + i) * (K (472 + i) - D * (3 : ℤ)) + (D * D + D * D))) =
      ∑ i ∈ range (count (input st).row.slack - 472), chi[i]! * (K (472 + i) * (K (472 + i) - D) * (K (472 + i) - 2 * D) * (K (472 + i) - 3 * D)) :=
    sum_congr rfl fun i _ => by push_cast; ring
  have sc : inK ((i10.val : F) - st.numbers.constant.val) = (inK (input st).score - (input st).row.C : Kq) := by
    rw [hi10, ZMod.natCast_zmod_val, inK, map_sub, map_intCast]; rfl
  rw [weighed, ← List.drop_zero (l := chi), under_zip chi _ 0 (by omega), constraints]
  simp only [List.append_assoc]
  rw [under_append, under_range, List.length_map, List.length_range', zero_add, ← add_zero (count _ - 472), under_shift, hρ, add_zero, List.drop_zero,
    (tables_eq _ ρ K D).1, (tables_eq _ ρ K D).2, lm, sq0, c1, c2, sc, im1 256 (by omega), im2 256 (by omega), List.range_eq_range' (n := 59)]
  simp only [under_append, under_range, zero_add, tests_eq, List.length_map, List.length_cons, List.length_nil, List.length_ofFn, List.length_append, List.length_range',
    Nat.reduceAdd]
  rw [sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20]
  simp only [sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12,
    sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4,
    sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero, Function.update_apply, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff,
    if_true, if_false, and_self, and_true, false_and, and_false, Nat.reduceAdd, Nat.reduceSub, List.getElem!_cons_zero, List.getElem!_cons_succ, List.range', List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, under, List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_four, Fin.val_zero, Fin.val_succ, Fin.isValue, fit, Score.squares, sq]
  simp only [show (input st).row.b = st.numbers.b.val from rfl, show (input st).row.tau = st.numbers.tau.val from rfl, show (input st).row.m0 = st.numbers.m0.val from rfl,
    show (input st).row.m1 = st.numbers.m1.val from rfl, show (input st).lambda = Glaze.fourOf st.lambda from rfl, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show ((Fin.succ 0).succ : Fin 4) = 2 from rfl, show ((Fin.succ 0).succ.succ : Fin 4) = 3 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, zero_add, Nat.reduceAdd]
  generalize st.numbers.b.val * st.numbers.b.val / st.numbers.tau.val = q
  push_cast; ring

end Refine.GlazeSamples.Score.Weighing
