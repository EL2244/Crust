import Aggregate.Flat.Statement.Rounds
import Aggregate.Inner.Proof.BoolHalf.Carried
import Aggregate.Inner.Proof.BoolHalf.Close
import Aggregate.Inner.Proof.BoolHalf.Pins
import Aggregate.Outer.Proof.Constraints.Lem
open Aggregate.Iop Aggregate.Iop.Fields Compressed

/-! # The circuit's constants, the claims on the last words and the ring switch -/

noncomputable section
namespace Aggregate.Flat.Boolean
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E2 E4)

/-! ## The circuit -/

theorem form_circuit : Form circuit := by
  obtain ⟨h1, h2, h3, h4⟩ := form_each
  unfold circuit
  generalize eachCirc = c at *
  refine ⟨h1, (List.length_modify ..).trans h2, h3, fun u h => ?_⟩
  have := h4 u (h.trans_eq (List.length_modify ..))
  simp only [List.getElem_modify]
  split_ifs <;> exact this

theorem remap_circuit : remap circuit (fun p k => if p ∈ pub then 0 else k) id = circuit := by
  have h : remap eachCirc (fun p k => if p ∈ pub then 0 else k) id = eachCirc := by
    rw [eachCirc, remap_remap]
    congr 1
    funext p k
    split_ifs <;> rfl
  unfold circuit
  generalize eachCirc = c at h ⊢
  conv_rhs => rw [← h]
  simp only [remap, List.length_modify, CCirc.mk.injEq, true_and, and_true]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_modify]
  split_ifs with e
  · congr 1
    funext l
    by_cases hl : l.val < 8 <;> simp [hl, wd]
  · rfl

variable (P : Pub)

theorem inSlot_any {E : Type} {a b c d e : K} {Y : E} {s j : ℕ} (hj : j < s) :
    (⟨a, b, c, d, e, Y, s, circuit, 0⟩ : Bool8 K E).inSlot j = circuit := by
  refine Eq.trans ?_ remap_circuit
  unfold Bool8.inSlot
  congr 1
  · funext p k
    simp only [if_pos hj, ite_self]
    rfl
  · funext r
    exact if_pos hj
theorem inSlot_eq {j : ℕ} (hj : j < P.s) : P.bool8.inSlot j = circuit := inSlot_any hj

theorem word_pow {b : ℕ} (hb : b < 64) : Fields.word (2 ^ b) = xK ^ b := by
  rw [Fields.word, sum_eq_single b, if_pos Nat.testBit_two_pow_self]
  · intro k _ hk
    rw [Nat.testBit_two_pow_of_ne hk.symm]; rfl
  · intro h; exact absurd (mem_range.2 hb) h

theorem bool8_ok : P.bool8.Ok Fields.β := by
  obtain ⟨h1, h2, -⟩ := pinned_ok 0 0
  refine ⟨h1, h2, Chi.pair_of_powers le_rfl (Chi.root_powers mod2 mod2_monic mod2_natDegree),
    fun z => ?_, form_circuit⟩
  rw [β_apply]
  exact congrArg (· ^ (z : ℕ)) ((word_pow (b := 1) (by norm_num)).trans (pow_one _)).symm

/-! ## Claims on the last words -/

theorem onBlock_iff {E : Type} [Field E] [CharP E 2] (n : ℕ) (l : Link E) (Z : ℕ → ℕ → W) :
    OnBlock n l Z ↔ mT n Z (Bool8.linkWeight 10 l) l.pl = l.val := by
  refine Eq.congr_left (sum_congr rfl fun j _ => ?_)
  rw [carried, sum_comm, mul_sum, show (2 : ℕ) ^ 6 = 64 by norm_num]
  refine sum_congr rfl fun b hb => ?_
  have e : ∑ i ∈ range (2 ^ 13), Bool8.linkWeight 10 l (bitsOf (2 ^ 13 * b + i)) * wb (Z j) i b =
      ∑ i ∈ range (2 ^ 13), if 7168 ≤ i ∧ i < 7168 + 2 ^ 10 then l.wt b (i - 7168) * wb (Z j) i b else 0 :=
    sum_congr rfl fun i hi => by
      rw [link_bits le_rfl l (by have := mem_range.1 hb; omega) (mem_range.1 hi), ite_mul, zero_mul]
  rw [e, ← sum_filter, show (range (2 ^ 13)).filter (fun j => 7168 ≤ j ∧ j < 7168 + 2 ^ 10) =
      Ico 7168 (7168 + 2 ^ 10) by ext j; simp only [mem_filter, mem_range, mem_Ico]; omega,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel_left, mul_assoc, wb, Chi.bit]

theorem word_bits {E : Type} [Field E] [Algebra K E] (w : W) : ∑ b ∈ range 64, algebraMap K E (Fields.word (2 ^ b)) * (if w.getLsbD b then 1 else 0) =
    algebraMap K E (Fields.word w.toNat) := by
  rw [Fields.word, map_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [word_pow (mem_range.1 hb), BitVec.testBit_toNat]
  split_ifs <;> simp

/-- The gap between word `i` of the last sixteen in slot `j` and the word that it should be. -/
def gap (E : Type) [Field E] [Algebra K E] (Z : ℕ → ℕ → W) (j i : ℕ) : E := algebraMap K E (Fields.word (Z j (8176 + i)).toNat) +
  if j < P.s then algebraMap K E (Fields.word (point (P.mu j) i).val) else 0

theorem onMu_iff {E : Type} [Field E] [Algebra K E] [CharP E 2] (hs : P.s ≤ 2 ^ P.n) (Z : ℕ → ℕ → W) (cs cw : ℕ → E) : OnBlock P.n (P.onMu cs cw) Z ↔
    ∑ i ∈ range (2 ^ 4), eqv 4 cw i * ∑ j ∈ range (2 ^ P.n), eqv P.n cs j * gap P E Z j i = 0 := by
  have a : ∀ j, ∑ i ∈ range 1024, ∑ b ∈ range 64, eqv P.n cs j * (P.onMu cs cw).wt b i *
      (if (Z j (7168 + i)).getLsbD b then 1 else 0) =
      ∑ i ∈ range 16, eqv 4 cw i * (eqv P.n cs j * algebraMap K E (Fields.word (Z j (8176 + i)).toNat)) := fun j => by
    rw [show 1024 = 1008 + 16 from rfl, sum_range_add, sum_eq_zero fun i hi => sum_eq_zero fun b _ => by
      simp only [Pub.onMu, if_neg (not_le.2 (mem_range.1 hi)), mul_zero, zero_mul], zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [← word_bits, mul_sum, mul_sum, show 7168 + (1008 + i) = 8176 + i by omega]
    refine sum_congr rfl fun b _ => ?_
    simp only [Pub.onMu, if_pos (Nat.le_add_right 1008 i), Nat.add_sub_cancel_left]
    ring
  have b : (P.onMu cs cw).val = ∑ j ∈ range (2 ^ P.n), ∑ i ∈ range 16, eqv 4 cw i * (eqv P.n cs j *
      if j < P.s then algebraMap K E (Fields.word (point (P.mu j) i).val) else 0) := by
    show ∑ j ∈ range P.s, eqv P.n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K E (Fields.word (P.mu j i)) = _
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (sum_subset (range_subset_range.2 hs) fun j _ hj =>
      sum_eq_zero fun i _ => by rw [if_neg (by simpa using hj), mul_zero, mul_zero])
    rw [← sum_subset (f := fun i => eqv 4 cw i * (eqv P.n cs j *
      if j < P.s then algebraMap K E (Fields.word (point (P.mu j) i).val) else 0))
      (range_subset_range.2 (show 8 ≤ 16 by norm_num)) fun i _ hi => by
      simp [point, Fields.word, show ¬ i < 8 by simpa using hi], mul_sum, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [if_pos (mem_range.1 hj), point, dif_pos i.2]
    ring
  unfold OnBlock
  rw [b, ← CharTwo.add_eq_zero, show (P.onMu cs cw).pl = cs from rfl, sum_congr rfl fun j _ => a j, ← sum_add_distrib]
  refine Eq.congr_left ?_
  simp only [← sum_add_distrib, mul_sum, gap, mul_add]
  exact sum_comm

theorem sampled_any {E : Type} [Field E] [Algebra K E] [CharP E 2] {B : Bool8 K E} (hx : B.x = Fields.word 2) (n : ℕ) (q : ℕ → E) (v : E) (Z : ℕ → ℕ → W) :
    Sampled n q v Z ↔ mT n Z (B.sampleWeight (drop n q)) q = v := by
  refine Eq.congr_left ?_
  simp only [mT, carried, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← word_bits, mul_sum, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [sample_bits _ _ (mem_range.1 hb) (mem_range.1 hi), word_pow (mem_range.1 hb), wb, Chi.bit, map_pow,
    hx.trans ((word_pow (b := 1) (by norm_num)).trans (pow_one _))]
  ring

theorem chance_two {E : Type} [Field E] [Fintype E] [CharP E 2] {n m j i : ℕ} (G : ℕ → ℕ → E) (hj : j < 2 ^ n)
    (hi : i < 2 ^ m) (h : G j i ≠ 0) : chance {c : (Fin n → E) × (Fin m → E) |
      ∑ i ∈ range (2 ^ m), eqv m (point c.2) i * ∑ j ∈ range (2 ^ n), eqv n (point c.1) j * G j i = 0} ≤
      (n : ℚ) / Fintype.card E + (m : ℚ) / Fintype.card E := by
  have one : ∀ {k x : ℕ} (F : ℕ → E), x < 2 ^ k → F x ≠ 0 →
      chance {d : Fin k → E | ∑ y ∈ range (2 ^ k), eqv k (point d) y * F y = 0} ≤ (k : ℚ) / Fintype.card E :=
    fun {k x} F hx hF => by
      have := chance_zero (aff_ext1 k F) ⟨bitsOf x, by rwa [sum_eqv_bits hx]⟩
      exact this
  refine le_trans (chance_mono ?_) (chance_fst_or_snd_le _ _ (one (fun j => G j i) hj h) (by positivity) fun d hd =>
    one (fun i => ∑ j ∈ range (2 ^ n), eqv n (point d) j * G j i) hi hd)
  intro c hc
  rw [Set.mem_ofPred_eq] at hc ⊢
  exact .inr hc

theorem chance_mu {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (hs : P.s ≤ 2 ^ P.n) (Z : ℕ → ℕ → W) {j : ℕ} (hj : j < P.s) (h : ¬ P.Mu j (Z j)) :
    chance {c : (Fin P.n → E) × (Fin 4 → E) | OnBlock P.n (P.onMu (point c.1) (point c.2)) Z} ≤
      (P.n : ℚ) / Fintype.card E + (4 : ℕ) / Fintype.card E := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  have hg : gap P E Z j i ≠ 0 := fun e => hi <| by
    rw [gap, if_pos hj, CharTwo.add_eq_zero, point, dif_pos i.2] at e
    exact word_injOn (Z j _).isLt (P.mu j i).2 ((algebraMap K E).injective e)
  refine le_trans (le_of_eq (congrArg chance (Set.ext fun c => onMu_iff P hs Z _ _)))
    (chance_two (gap P E Z) (hj.trans_le hs) (i.2.trans (by norm_num)) hg)

/-! ## The ring switch -/

theorem slices_zh (hn : 6 ≤ P.n) (T : ℕ → K) (zo p : ℕ → E2) {s : Fin 64 → E2}
    (h : Slices Fields.β (P.n + 13) T (cat (P.n - 6) zo (cat 13 p (drop (P.n - 6) zo))) s) :
    ∑ z : Fin 64, eqv 6 (drop 13 p) z * s z = zh P.n (slotOf P.n T) zo p := by
  obtain ⟨lo, e⟩ : ∃ lo, P.n = lo + 6 := ⟨P.n - 6, by omega⟩
  rw [zh, colExt, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b => ∑ j ∈ range (2 ^ 13),
    eqv 13 p j * eqv 6 (drop 13 p) b * ∑ i ∈ range (2 ^ P.n), eqv P.n zo i * wb (slotOf P.n T i) j b)]
  refine sum_congr rfl fun b _ => ?_
  rw [h b, e, Nat.add_sub_cancel, show lo + 6 + 13 = lo + (13 + 6) by omega, sum_eqv_add, sum_pow_add 13 6, sum_comm,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eqv_add, mul_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have hi := mem_range.1 hi
  have w : (wb (slotOf (lo + 6) T (2 ^ lo * h + l)) i b : E2) =
      if Iop.bit Fields.β (T (2 ^ lo * (2 ^ 13 * h + i) + l)) b = 1 then 1 else 0 := by
    rw [wb, slotOf, if_pos hi, BitVec.getLsbD_ofNat, testBit_word, Nat.add_sub_cancel, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hl, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl, add_zero,
      show l + 2 ^ lo * i + 2 ^ (lo + 6 + 7) * h = 2 ^ lo * (2 ^ 13 * h + i) + l by ring]
    simp [Chi.bit]
  rw [w, eqv_add hi, eqv_congr (n := lo) (p := cat lo zo _) (p' := zo) (fun k hk => if_pos hk),
    eqv_congr (n := 13) (p := fun k => cat lo zo _ (lo + k)) (p' := p) (fun k hk => by simp [cat, hk]),
    eqv_congr (n := 6) (p := fun k => cat lo zo _ (lo + (13 + k))) (p' := fun k => zo (lo + k))
      (fun k _ => by simp [cat, drop])]
  ring

theorem switch_doomed (hn : 6 ≤ P.n) (T : ℕ → K) (c : (ℕ → E2) × (ℕ → E2) × E2)
    (h : zh P.n (slotOf P.n T) c.1 c.2.1 ≠ c.2.2) :
    Doomed κ (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) (P.switch c) := by
  intro s
  refine doomed_check.2 fun hc => ?_
  let S : Sys K E2 E4 := ⟨⟨P.n + 13, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, Fields.β, []⟩
  refine doomed_ground_of (by decide) _ ((front_switch K E2 E4 S T _ s).2 fun hs =>
    h ((slices_zh P hn T _ _ hs).symm.trans hc)) ?_ fun δ hδ e => hδ e.symm
  rw [fintypeCard_E2, show powG 6 = 17 by decide]
  norm_num [Iop.pass, eighths]

end Aggregate.Flat.Boolean
