import Aggregate.Flat.Proof.Digest.Form
import Aggregate.Registered.Proof.Frame

/-! # Flat Moraine on registered keys: the theorems -/

set_option exponentiation.threshold 600

noncomputable section
namespace Aggregate.Registered
open Classical Common Finset Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Form Digest.Family Aggregate.Flat
open Aggregate.Iop.Fields (K E4)
open Fips204 (real ml65 verifyInternal)

theorem three_good : Good three := by
  refine ⟨three_ok, ?_, by unfold Shapes; decide +kernel, fun _ => List.mem_append_left _⟩
  rw [← Nat.card_eq_fintype_card, Fields.card_E4]
  unfold Lines
  decide +kernel
theorem one_good : Good one := by
  refine ⟨one_ok, ?_, by unfold Shapes; decide +kernel, fun _ => List.mem_append_right _⟩
  rw [card3]
  unfold Lines
  decide +kernel

theorem Proof.decoded : Decoded := serves

theorem Proof.members : Members := ⟨rfl, rfl, rfl⟩
theorem Proof.covers : Covers := by
  have key (n : ℕ) (h : Fin 2) (τ : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ (cutOf n).bd)
      (e : ∑ k : Fin (cutOf n).weights.length, (if (cutOf n).weights[k].1 = h then (cutOf n).weights[k].2 * l.getD k 0 else 0) = τ) :
      ∃ d : ℕ → ℕ, (∀ k, d k < 2 ^ (cutOf n).bd) ∧
        ∑ k : Fin (cutOf n).weights.length, (if (cutOf n).weights[k].1 = h then (cutOf n).weights[k].2 * d k else 0) = τ :=
    ⟨(l.getD · 0), fun k => by
      beta_reduce
      rw [List.getD_eq_getElem?_getD]
      cases hk : l[k]? with
      | none => exact Nat.two_pow_pos _
      | some x => exact hl x (List.mem_of_getElem? hk), e⟩
  have split (τ W m B : ℕ) (hW : W ≤ B) (h : τ < B + W * m) : ∃ e ≤ m, ∃ r < B, τ = r + W * e := by
    induction m with
    | zero => exact ⟨0, le_rfl, τ, by simpa using h, by simp⟩
    | succ m ih =>
      by_cases c : τ < B + W * m
      · obtain ⟨e, a, b⟩ := ih c; exact ⟨e, by omega, b⟩
      · rw [Nat.mul_succ] at h
        exact ⟨m + 1, le_rfl, τ - W * (m + 1), by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega⟩
  intro n hn h τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> fin_cases h
  · obtain ⟨e, he, r, hr, rfl⟩ := split τ 4000 127 (2 ^ 14) (by norm_num) (lt_of_lt_of_le hτ (by decide))
    refine key 10 0 _ [r % 128, r / 128, e] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 8, _ = _
    simp [Fin.sum_univ_succ, cutOf]; omega
  · obtain ⟨e, he, r, hr, rfl⟩ := split τ 65523616 127 (2 ^ 28) (by norm_num) (lt_of_lt_of_le hτ (by decide))
    refine key 10 1 _ [0, 0, 0, r % 128, r / 128 % 128, r / 2 ^ 14 % 128, r / 2 ^ 21, e] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 8, _ = _
    simp [Fin.sum_univ_succ, cutOf]; omega
  · obtain ⟨e, he, r, hr, rfl⟩ := split τ 904 127 (2 ^ 14) (by norm_num) (lt_of_lt_of_le hτ (by decide))
    refine key 12 0 _ [r % 128, r / 128, e] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 8, _ = _
    simp [Fin.sum_univ_succ, cutOf]; omega
  · obtain ⟨e, he, r, hr, rfl⟩ := split τ 6340996 127 (2 ^ 28) (by norm_num) (lt_of_lt_of_le hτ (by decide))
    refine key 12 1 _ [0, 0, 0, r % 128, r / 128 % 128, r / 2 ^ 14 % 128, r / 2 ^ 21, e] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 8, _ = _
    simp [Fin.sum_univ_succ, cutOf]; omega
  · obtain ⟨e, he, r, hr, rfl⟩ := split τ 30584 15 (2 ^ 16) (by norm_num) (lt_of_lt_of_le hτ (by decide))
    refine key 14 0 _ [r % 16, r / 16 % 16, r / 256 % 16, r / 4096, e] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 13, _ = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    show 1 * (r % 16) + (16 * (r / 16 % 16) + (256 * (r / 256 % 16) + (4096 * (r / 4096) + (30584 * e + 0)))) = r + 30584 * e
    omega
  · replace hτ : τ < 2 ^ 32 := hτ
    refine key 14 1 _ [0, 0, 0, 0, 0, τ % 16, τ / 16 % 16, τ / 2 ^ 8 % 16, τ / 2 ^ 12 % 16, τ / 2 ^ 16 % 16, τ / 2 ^ 20 % 16,
      τ / 2 ^ 24 % 16, τ / 2 ^ 28] (by simp [cutOf]; omega) ?_
    show ∑ k : Fin 13, _ = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    show 0 + (0 + (0 + (0 + (0 + (1 * (τ % 16) + (16 * (τ / 16 % 16) + (256 * (τ / 2 ^ 8 % 16) + (4096 * (τ / 2 ^ 12 % 16) +
      (65536 * (τ / 2 ^ 16 % 16) + (1048576 * (τ / 2 ^ 20 % 16) + (16777216 * (τ / 2 ^ 24 % 16) + (268435456 * (τ / 2 ^ 28) + 0)))))))))))) = τ
    omega
/-- A trapdoor is narrow if it is narrow for each member. -/
def narrow (K : sized.Trapdoor) (T : sized.Table) : Prop := ∀ k, Streams.narrow (p := member k) Ring.source K T
attribute [local irreducible] Ring.source
theorem tails : sized.Binds narrow ∧ sized.wide narrow ≤ 3 / 2 ^ 276 := by
  have w : ∀ k, Room (member k) ∧ (familyDigest (member k) Addr).wide (allNarrow (member k)) ≤ 1 / 2 ^ 276 := fun k =>
    ⟨fun _ _ u => (Nat.mul_le_mul_left _ (show _ ≤ 128 by
      show ![127, if u.val % 16 = 15 then 7 else 127, 15] k + 1 ≤ 128
      fin_cases k <;> simp
      split_ifs <;> omega)).trans
        (show (2 ^ 41 - 1318911) / 128 * 128 ≤ 2 ^ 41 - 1318911 by decide), match k with
      | 0 => (ringTails Addr (by simp) (flatRing, 276) (by simp)).2
      | 1 => (ringTails Addr (by simp) (flat12, 276) (by simp)).2
      | 2 => (ringTails Addr (by simp) (flat14, 276) (by simp)).2⟩
  have t := fun k => have c := Streams.carries (p := member k) Ring.source Addr
    And.intro (c.1 (w k).1) (c.2.1.trans (w k).2)
  refine ⟨fun K T α s d X hw hn hα _ ⟨hs, Y, hY, ho⟩ =>
    (congrArg (Sigma.mk d.1) ((t d.1).1 K T α s d.2 Y hw (hn d.1) hα hs ho)).trans (hY α hα).symm, ?_⟩
  have fin : ∀ P : sized.Trapdoor × sized.Table → Prop, ∑' z, sized.world z * ind (P z) ≠ ⊤ := fun P =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun z =>
      mul_le_of_le_one_right' (ind_le_one _)).trans_eq sized.world.tsum_coe)
  have each : ∀ k, (∑' z, sized.world z * ind (¬ Streams.narrow (p := member k) Ring.source z.1 z.2)).toReal ≤ 1 / 2 ^ 276 := fun k =>
    (wide_eq (D := Streams.digest (p := member k) Ring.source Addr) _).symm.trans_le (t k).2
  rw [wide_eq]
  calc _ ≤ (∑ k, ∑' z, sized.world z * ind (¬ Streams.narrow (p := member k) Ring.source z.1 z.2)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => fin _) ?_
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [← mul_sum]
        refine mul_le_mul_right ?_ _
        by_cases h : narrow z.1 z.2
        · rw [ind_false (not_not.2 h)]; exact zero_le
        · obtain ⟨k, hk⟩ := not_forall.1 h
          exact (ind_le_one _).trans ((ind_true hk).symm.trans_le
            (single_le_sum (f := fun k => ind (¬ Streams.narrow (p := member k) Ring.source z.1 z.2)) (fun _ _ => zero_le) (mem_univ k)))
    _ ≤ ∑ _k : Fin 3, (1 / 2 ^ 276 : ℝ) := by
        rw [ENNReal.toReal_sum fun k _ => fin _]; exact sum_le_sum fun k _ => each k
    _ = _ := by simp; ring
theorem hides (test) : sized.gap test ≤ Streams.lweOf Ring.source test := carried.2.2.1 test

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} [Fact (c.hw ≤ 8)]

theorem extracts_of (hc : Good c) : Extracts c := by
  have h := bounds hc
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, nums, Flat3.numsOf, Coins.κ, show (frame c).hw = c.hw from rfl]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (In c)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  exact congrArg (fun t : ℝ => Chains.yFR (nums c) q d (n + 2 ^ 25) t a e ^ 2)
    (by simp [nums, Flat3.numsOf, Coins.κ, div_eq_mul_inv]; norm_num)

theorem mem_places {x : Claim} {i} (hi : i ∈ x.signers) : addr (x.key i) ∈ x.places :=
  List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem ((mem_sort _).2 hi)))
omit [CharP E 2] in
theorem digest_local (b) : Lazy.Local (F := byDigest c b) Claim.places := by
  intro T T' (x : Claim) h
  refine ⟨fun _ => Prod.ext (funext fun α => ite_congr rfl (fun a => congrArg _ (h α a)) fun _ => rfl) rfl, fun _ => Iff.rfl, fun K w e _ => ?_⟩
  refine congrArg (fun G => Flat.unpack e.1 e.2 (inSevens ⟨x.size, decode (member x.size) K G x.value⟩))
    (sum_congr rfl fun β hβ => matrices_congr (h β ?_))
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hβ
  exact mem_places hi
omit [CharP E 2] in
theorem digest_faithful (b) : (byDigest c b).Faithful := by
  intro X s lists (x : Claim) w e _ hr he
  let T : Pairs := fun α => Ring.source.read (X α)
  obtain ⟨hx, hv, ⟨ho, ho'⟩, long⟩ : x.Sized ∧ x.Holds (x.only T) w := hr
  have inj := hx.2.2.2.2.2.1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  replace hj := (mem_sort _).1 hj
  let idx : Addr → ℕ := Function.invFunOn (fun i => addr (x.key i)) x.signers
  have hidx : ∀ i ∈ x.signers, idx (addr (x.key i)) = i := fun i hi => inj.leftInvOn_invFunOn hi
  have few := card_image_le (s := x.signers) (f := fun i => addr (x.key i)).trans (count_le hx)
  have lim : x.keys.length ≤ (member x.size).limit := by
    obtain ⟨h1, h2, -⟩ := indices hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rw [Claim.size]
    rcases h2 with e | e | e | e | e <;> rw [e] at h1 ⊢ <;> exact h1.trans (by decide)
  refine ⟨mem_image_of_mem _ hj, few.trans hx.1, fun α => ⟨x.size, digitsAt x.size (w (idx α))⟩,
    ⟨few.trans lim, fun α => digitsAt x.size (w (idx α)), fun _ _ => rfl, fun α hα => ?_, fun α hα => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    have := (long i hi).2
    rwa [Claim.only, if_pos (mem_places hi)] at this
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hα
    show InRange (member x.size) (digitsAt x.size (w (idx (addr (x.key i)))))
    rw [hidx i hi]; exact ho i hi
  · have e : ∑ α ∈ x.signers.image fun i => addr (x.key i), (T α).getD 0 * red (member x.size) (digitsAt x.size (w (idx α))) =
        ∑ i ∈ x.signers, (x.only T (addr (x.key i))).getD 0 * red (member x.size) (digitsAt x.size (w i)) :=
      (sum_image inj).trans (sum_congr rfl fun i hi => by rw [hidx i hi, Claim.only, if_pos (mem_places hi)])
    intro t g u a ha
    obtain ⟨τ, h1, h2⟩ := ho' t g u a ha
    exact ⟨τ, h1, h2.trans (congrFun (congrFun (congrFun e.symm t) g) u)⟩
  · show ∃ b', verifyInternal ml65 real b' _ _
      (Flat.unpack _ _ (inSevens ⟨x.size, digitsAt x.size (w (idx (addr (x.key j))))⟩)) = _
    rw [hidx j hj, sevens_digits]
    exact hv j hj
omit [CharP E 2] in
theorem extraction_faithful (b T) : (byExtraction c b T).Faithful := by
  intro _ s lists (x : Claim) w e _ hr he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ x.key j = x.key i}) ⟨i, (mem_sort _).1 hi, rfl⟩
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  have h := (show x.Sized ∧ x.Holds T w from hr).2.1 _ this.1
  rw [this.2] at h
  exact h

theorem on_any {St : Type} {S : ProofSystem St} {ok : St → Prop} {ε} (hE : S.Extracts ε) : (S.on ok).Extracts ε :=
  Flat.on_mono (ok := ⊤) (fun _ _ => trivial) (by
    rwa [show S.on ⊤ = S from congrArg (fun r => { S with rel := r }) (funext₂ fun _ _ => propext ⟨(· trivial), fun h _ => h⟩)])
theorem on_all {St : Type} {S : ProofSystem St} [Fintype S.In] [AddCommGroup S.Out] {ok : St → Prop} {ext ε}
    (hE : Quantum.QExtracts S ext ε) : Quantum.QExtracts (S.on ok) ext ε := by
  intro W _ K P ψ q d n hP hψ
  refine le_trans ?_ (hE W K P ψ q d n hP hψ)
  simp only [chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  exact wp_mono _ fun _ => ind_mono fun a => ⟨a.1, fun c => a.2 fun _ => c⟩
omit [CharP E 2] in
theorem fit (b) : Flat.FormOk (byDigest c b) addr (3 / 2 ^ 276) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨_, tails⟩, digest_faithful b⟩
theorem bounds_of (hc : Good c) : Bounds c := fun b => (fit b).classically hides (extraction_faithful b)
  (fun _ _ => on_any (extracts_of hc).1) fun _ _ _ => on_any (extracts_of hc).1
theorem onDemand_of (hc : Good c) : OnDemand c := fun b =>
  (fit b).lazily (P := entries) carried.2.2.2.1 (digest_local b) carried.2.2.2.2 fun _ _ => on_any (extracts_of hc).1
theorem quantum_of (hc : Good c) [Fintype (system c).In] [AddCommGroup (system c).Out] : QuantumBounds c :=
  fun b a e ha he => have h := (extracts_of hc).2 a e ha he
  (fit b).quantumly hides (extraction_faithful b) (fun _ _ => on_all h) fun _ _ _ => on_all h

/-- Category 3 and category 1. -/
theorem Proof.extracts : Extracts three ∧ Extracts one := ⟨extracts_of three_good, extracts_of one_good⟩
theorem Proof.classical : Bounds three ∧ Bounds one := ⟨bounds_of three_good, bounds_of one_good⟩
theorem Proof.onDemand : OnDemand three ∧ OnDemand one := ⟨onDemand_of three_good, onDemand_of one_good⟩
theorem Proof.quantumThree [Fintype (system three).In] [AddCommGroup (system three).Out] : QuantumBounds three :=
  quantum_of three_good
theorem Proof.quantumOne [Fintype (system one).In] [AddCommGroup (system one).Out] : QuantumBounds one := quantum_of one_good

end Aggregate.Registered
