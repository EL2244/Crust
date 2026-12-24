import MoulinHelped.Live.Proof.Void.True
open MoulinMajority
open Moulin
noncomputable section
namespace MoulinHelped.Live
open Classical Finset MoulinHelped.Find
open Moulin (Fp)
open Moulin.Proof (Row)
variable {G : Setup} {v : Dealt}

def keyGate (d : ℕ → Fp) (c : ℕ) : ℕ := ∑ l ∈ range 44, 2 ^ l * (signBit (d (30720 + 44 * c + l))).toNat
def FewGates (d : ℕ → Fp) : Prop := ((List.range 6).filter fun c => keyGate d c < P).length < 2
def Marked (t : Task G) (d : Dealt) : Prop := Bad t d ∨ (∃ i < 5632, d true (33 + i) = 0) ∨ FewGates (d false)

theorem gate_value (x : Num Affine) (hg : x.g = 22) (hbits : ∀ j < 44, read v (x.bits j) = 0 ∨ read v (x.bits j) = 1)
    (hpairs : ∀ i < 22, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) :
    SureW v (fun z => read v z = if ∑ l ∈ range 44, 2 ^ l * (decide (read v (x.bits l) = 1)).toNat < P then 1 else 0) (x.less P) := by
  refine SureW.mono (fun z hz => ?_) (less_post x P)
  rw [hz, segments_eval]
  let f : ℕ → Bool := fun l => decide (read v (x.bits l) = 1)
  let N := ∑ l ∈ range 44, 2 ^ l * (f l).toNat
  have hf := testBit_of_bitsum 44 f N rfl
  have hbit : ∀ l < 44, read v (x.bits l) = ((N.testBit l).toNat : Fp) := fun l hl => by
    rw [← hf l hl]
    rcases hbits l hl with h | h <;> simp [f, h]
  have hseg : (Num.mk x.g (fun j => read v (x.bits j)) fun i => read v (x.pairs i)).segments P = (Num.ofNat 22 N).segments P :=
    segments_congr _ _ hg
      (fun j hj => by
        have hj' : j < 2 * x.g := hj
        rw [hg] at hj'
        exact hbit j (by omega))
      (fun i hi => by
        have hi' : i < x.g := hi
        rw [hg] at hi'
        show read v (x.pairs i) = ((N.testBit (2 * i + 1)).toNat : Fp) * ((N.testBit (2 * i)).toNat : Fp)
        rw [hpairs i hi', hbit _ (by omega), hbit _ (by omega)]) P
  have hN : N < 4 ^ 22 := (bitsum_lt 44 f).trans_eq (by norm_num)
  rw [hseg, less_value (r := 5) (by norm_num) hN (by norm_num)]
theorem good_value {lt : Affine} (h : read v lt = 0 ∨ read v lt = 1) : SureW v (fun y => y 0 = read v lt) (revealBits 1 fun _ => lt) := by
  unfold revealBits
  refine SureW.bind (fun y hy => ?_) sureW_tell
  have e : y 0 = read v lt := by rw [hy 0 one_pos]; simp [claimOf, Relation.truth, onPoints, read]
  unfold need
  rw [if_pos fun i hi => by rw [show i = 0 by omega, e]; exact h]
  exact e
theorem trits_sure {n : ℕ} {a : ℕ → Affine} (h : ∀ i < n, read v (a i) ≠ 0) : SureW v (fun _ => True) (trits n a) := by
  unfold trits
  refine SureW.bind (fun sq hsq => SureW.bind (fun y hy => ?_) sureW_tell) sureW_times
  unfold need
  rw [if_pos fun i hi => ?_]
  · trivial
  have e : y i = read v (a i) * read v (sq i) := by rw [hy i hi]; simp [claimOf, Relation.truth, onPoints, read]
  rw [e, hsq i hi]
  exact mul_ne_zero (h i hi) (mul_ne_zero (h i hi) (h i hi))
theorem any_masked {kept n p w} : SureW v (fun _ => True) (maskedOpen kept n p w) := SureW.mono (fun _ _ => trivial) sureW_masked
theorem keyTest_sure {r c x} : SureW v (fun _ => True) (keyTest r c x) := by
  unfold keyTest
  exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => any_masked)
    (SureW.all (Q := fun _ _ => True) fun _ _ => SureW.map (fun _ _ => trivial) (sure_rounds 4 _))) sureW_tell
theorem gram_sure {r s} : SureW v (fun _ => True) (gram r s) := by
  unfold gram
  exact SureW.bind (fun _ _ => SureW.bind (fun _ _ => SureW.pure' trivial) any_masked) any_masked
attribute [local irreducible] Find.SureW Find.Sure trits gram keyTest maskedOpen all Num.less revealBits
theorem making_sure (r : Row) {y : Vals} (hy : ∀ n < 30984, (y n).1 = v false n ^ 2 ∧ v false n ≠ 0) (cube : ∀ i < 5632, v true (33 + i) ≠ 0)
    (few : ¬ FewGates (v false)) : Find.Sure v (keygenProgram r (cell true) (signsOf y)) := by
  refine sure_of_sureW (Q := fun _ => True) ?_
  unfold keygenProgram
  refine SureW.bind (fun x hx => ?_) (SureW.par (Q := fun _ => True) (SureW.bind (fun _ _ => SureW.mono (fun _ _ => trivial)
    (SureW.par any_masked gram_sure)) (trits_sure cube))
    (SureW.all (Q := fun c x => x.2 = if keyGate (v false) c < P then 1 else 0) fun c hc => ?_))
  · obtain ⟨⟨tied, gm, x1⟩, gates⟩ := x
    have e : ((List.range 6).filter fun c => (gates c).2 = 1) = (List.range 6).filter fun c => keyGate (v false) c < P :=
      List.filter_congr fun c hc => by
        rw [show (gates c).2 = _ from hx.2 c (List.mem_range.1 hc)]
        by_cases h : keyGate (v false) c < P <;> simp [h]
    dsimp only
    unfold need
    rw [e, if_pos (not_lt.1 few)]
    refine SureW.bind (Q := fun _ => True) (fun _ _ => SureW.bind (Q := fun _ => True) (fun _ _ => SureW.pure' trivial) keyTest_sure)
      (SureW.pure' trivial)
  · have bits (j) (hj : j < 44) := bit_sign (hy (30720 + 44 * c + j) (by omega))
    refine SureW.bind (fun p hp => SureW.bind (fun lt hlt => SureW.bind (fun z hz => SureW.pure' ?_) (good_value ?_))
      (gate_value ⟨22, after (30720 + 44 * c) fun i => bit (signsOf y i), p⟩ rfl bits hp)) sureW_times
    · refine hz.trans (hlt.trans (if_congr (iff_of_eq (congrArg (· < P) (sum_congr rfl fun l hl => ?_))) rfl rfl))
      rw [signBit, ← (hy (30720 + 44 * c + l) (by have := mem_range.1 hl; omega)).1]
      rfl
    · rw [hlt]; split_ifs <;> simp

theorem walk_make (planned : Planned) {ρ : ℕ} {o : Party G → PartyState G} {l : List (Broadcast G)} (hG : G.Ok) (ht : (Task.keygen ρ : Task G).Ok)
    (hA : Agree (.keygen ρ) o) (hR : Replies (.keygen ρ) o l) {i : Party G} (hi : i ∈ (Task.keygen ρ : Task G).parties)
    (hm : ¬ Marked (.keygen ρ : Task G) (totals (.keygen ρ) o)) : Walks (fun _ _ => True) ((Task.keygen ρ : Task G).plan.party (.keygen ρ) i) l := by
  have hb : ¬ Bad (Task.keygen ρ : Task G) (totals (.keygen ρ) o) := fun h => hm (.inl h)
  have hk : (Task.keygen ρ : Task G).slots = 0 := rfl
  have hn : (Task.keygen ρ : Task G).receivers = ∅ := rfl
  match l with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | r0 :: r1 :: r2 :: l3 =>
    unfold Plan.party
    rw [walks_of_ends (ends_flight _ r0 _), List.drop_one, List.tail_cons, if_neg (not_not.2 hk), walks_of_ends (ends_flight _ r1 _), List.drop_one,
      List.tail_cons, if_pos hn]
    unfold Plan.engine
    rw [walks_of_ends (ends_flight _ r2 _), List.drop_one, List.tail_cons]
    have hT0 : TrueFor (Task.keygen ρ : Task G) o (fun j => ((Task.keygen ρ : Task G).plan.party (.keygen ρ) j).after [(r0, r0.list)]) (r1 :: r2 :: l3) :=
      fun m r hm => (hR (m + 1) r (by omega) (by simpa using hm)).1
    have hT1 := trueFor_tail' (fun j => rfl) hT0
    have hT2 : TrueFor (Task.keygen ρ : Task G) o (fun j => (Task.keygen ρ : Task G).plan.engine (.keygen ρ) j) (r2 :: l3) :=
      trueFor_congr (fun j => by simp only [PartySteps.bind]; exact if_pos hn) hT1
    have hsq := trueFor_head' (fun j => rfl) hT2
    have e2 (n : ℕ) (hn' : n < (Task.keygen ρ : Task G).plan.signs) : (r2.sum n).1 = totals (Task.keygen ρ : Task G) o false n ^ 2 := by
      rw [hsq]; exact sum_squares hG ht hn hA n hn'
    have hz (n : ℕ) (hn' : n < (Task.keygen ρ : Task G).plan.signs) : totals (Task.keygen ρ : Task G) o false n ≠ 0 :=
      fun h0 => hb (Or.inl ⟨n, hn', h0⟩)
    have hC : (∀ n < (Task.keygen ρ : Task G).plan.signs, (r2.sum n).1 ≠ 0 ∧ IsSquare (r2.sum n).1) ∧
        #r2.audited = (Task.keygen ρ : Task G).attempts ∧ r2.audited ⊆ range (2 * (Task.keygen ρ : Task G).attempts) :=
      ⟨fun n hn' => ⟨by rw [e2 n hn']; exact pow_ne_zero 2 (hz n hn'), ⟨_, by rw [e2 n hn', sq]⟩⟩, (hR 2 r2 (by omega) rfl).2 rfl⟩
    have hT3 := trueFor_tail' (fun j => rfl) hT2
    dsimp only
    rw [walks_bind]
    refine walks_require hC ?_
    have sure : Find.Sure (totals (Task.keygen ρ : Task G) o) ((Task.keygen ρ : Task G).plan.program (signsOf r2.sum) (candidateOf (.keygen ρ) r2)) :=
      making_sure (Task.keygen ρ : Task G).row (fun n hn' => ⟨e2 n hn', hz n hn'⟩) (fun i hi e => hm (.inr (.inl ⟨i, hi, e⟩)))
        fun e => hm (.inr (.inr e))
    refine shows_walk _ _ hG ht hn hA _ i _ _ _ _ _ _ _ sure
      ?_ (trueFor_congr (fun j => by dsimp only; exact require_bind hC _) hT3) ?_
    · intro e he
      obtain ⟨n, hn', rfl⟩ := List.mem_map.1 he
      rw [List.mem_range] at hn'
      simp only [onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [e2 n hn', sq]; exact (add_zero _).trans rfl
    · intro k b seen' hE hM' hT'
      have hw := shows_within planned hG ht hk r2 i _ l3 k b seen' (4 + k) (hE i)
      dsimp only
      refine check_walks planned hG ht hn hk hA hb _ i hi seen' (4 + k) hM' hw.1 hw.2 (l3.drop k) _ hT' fun L' => ?_
      cases L' <;> trivial
end MoulinHelped.Live
