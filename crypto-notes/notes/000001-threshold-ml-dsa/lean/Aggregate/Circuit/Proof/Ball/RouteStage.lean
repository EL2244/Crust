import Aggregate.Circuit.Proof.Ball.RouteCtl
import Aggregate.Circuit.Proof.BallBase.RouteStage

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8)

def tE8 (l v : ℕ) : WordExpr := wd (L.swW (16 * l + v))
def ctlE8 (l v : ℕ) : WordExpr := ((ctlRows L l).getD v (kc 0, 0)).1

def Wlo8 (l v : ℕ) (xa xb : WordExpr) : AndW :=
  ((ctlE8 L l v).mask ones, (dfE l xa ^^^ (dfE l xb).rot (loR l)).mask ones, (tE8 L l v).mask ones, ones)
def UloA8 (l v : ℕ) (e : WordExpr) : WordExpr := e ^^^ (tE8 L l v).mask (loLm l) ^^^ ((tE8 L l v).mask (loLm l)).rot (loR l)
def UloB8 (l v : ℕ) (e : WordExpr) : WordExpr :=
  e ^^^ (tE8 L l v).mask (~~~loLm l) ^^^ ((tE8 L l v).mask (~~~loLm l)).rot (-(loR l))

theorem stage_lo8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (hl : l < 3) :
    stage L acc x l = (List.range 16).foldl (fun st v => (st.1 ++ [Wlo8 L l v (st.2.getD (2 * v) default)
      (st.2.getD (2 * v + 1) default)], (st.2.modify (2 * v) (UloA8 L l v)).modify (2 * v + 1) (UloB8 L l v))) (acc, x) := by
  unfold stage
  simp only [hl, if_true]
  rfl

def Whi8 (l v : ℕ) (xa xb : WordExpr) : AndW := ((ctlE8 L l v).mask ones, (xa ^^^ xb).mask ones, (tE8 L l v).mask ones, ones)
def Uhi8 (l v : ℕ) (e : WordExpr) : WordExpr := e ^^^ tE8 L l v

theorem stage_hi8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (hl3 : 3 ≤ l) (hl7 : l < 7) :
    stage L acc x l = (List.range 16).foldl (fun st v => (st.1 ++ [Whi8 L l v (st.2.getD (lowerPos (l - 3) v) default)
      (st.2.getD (lowerPos (l - 3) v + 2 ^ l / 8) default)], (st.2.modify (lowerPos (l - 3) v) (Uhi8 L l v)).modify
        (lowerPos (l - 3) v + 2 ^ l / 8) (Uhi8 L l v))) (acc, x) := by
  unfold stage
  simp only [show ¬ l < 3 by omega, if_false, hl7, if_true]
  rfl

def Wlast8 (v : ℕ) (x : List WordExpr) : AndW :=
  ((ctlE8 L 7 v).mask ((ctlRows L 7).getD v (kc 0, 0)).2,
    (x.getD (lowerPos 4 v) default ^^^ x.getD (lowerPos 4 v + 2 ^ 7 / 8) default).mask ((ctlRows L 7).getD v (kc 0, 0)).2,
    (wd (L.jbW (v + 7 - 16)) ^^^ x.getD (lowerPos 4 v + 2 ^ 7 / 8) default).mask ((ctlRows L 7).getD v (kc 0, 0)).2,
    ((ctlRows L 7).getD v (kc 0, 0)).2)

theorem stage_last8 (acc : List AndW) (x : List WordExpr) :
    (stage L acc x 7).1 = acc ++ ((List.range 16).filter fun v => 16 ≤ v + 7).map fun v => Wlast8 L v x := by
  have := foldl_push_if (fun v => 16 ≤ v + 7) (fun v x => Wlast8 L v x) (List.range 16) acc x
  unfold stage
  simp only [show ¬ (7 < 3) by omega, if_false, show ¬ (7 < 7) by omega]
  show (List.foldl (fun st v => if 16 ≤ v + 7 then (st.1 ++ [Wlast8 L v st.2], st.2) else st) (acc, x) (List.range 16)).1 = _
  rw [this]

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

theorem lo_idx8 (l : ℕ) (hl : l < 3) (v B : ℕ) (hv : v < 16) (hB : B < 8) :
    (B / 2 ^ l % 2 = 0 →
      swOf l (8 * (2 * v) + B) = swAt l v B ∧ partner l (8 * (2 * v) + B) = 8 * (2 * v) + (B + 2 ^ l) ∧
      B + 2 ^ l < 8 ∧ swOf l (8 * (2 * v + 1) + B) = swAt l v (B + 2 ^ l) ∧
      partner l (8 * (2 * v + 1) + B) = 8 * (2 * v + 1) + (B + 2 ^ l)) ∧
    (B / 2 ^ l % 2 ≠ 0 →
      swOf l (8 * (2 * v) + B) = swAt l v (B - 2 ^ l) ∧ partner l (8 * (2 * v) + B) = 8 * (2 * v) + (B - 2 ^ l) ∧
      swOf l (8 * (2 * v + 1) + B) = swAt l v B ∧
      partner l (8 * (2 * v + 1) + B) = 8 * (2 * v + 1) + (B - 2 ^ l)) := by
  unfold swAt swOf partner
  interval_cases l <;> simp only [Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, pow_zero, pow_one,
    show (0 : ℕ) < 3 from by norm_num, show (1 : ℕ) < 3 from by norm_num, show (2 : ℕ) < 3 from by norm_num,
    if_true] <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> try refine ⟨?_, ?_⟩) <;>
    (try split_ifs) <;> omega

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def Rep8 (x : List WordExpr) (S : ℕ → ℕ) : Prop :=
  x.length = 32 ∧ ∀ w < 32, ∀ B < 8, ∀ i < 8, ((x.getD w default).eval z).getLsbD (8 * B + i) = (S (8 * w + B)).testBit i

theorem rep_lo8 (s : ℕ → ℕ) (l : ℕ) (hl : l < 3) (acc : List AndW) (x : List WordExpr) (hrep : Rep8 z x (net8 s l))
    (hand : ∀ v < 16, (Wlo8 L l v (x.getD (2 * v) default) (x.getD (2 * v + 1) default)).Ok z)
    (hctl : ∀ v < 16, ∀ B < 8, ∀ i < 8, ((ctlE8 L l v).eval z).getLsbD (8 * B + i) = ctl8 s l (swAt l v B)) :
    Rep8 z (stage L acc x l).2 (net8 s (l + 1)) := by
  obtain ⟨hlen, hx⟩ := hrep
  rw [stage_lo8 L acc x l hl]
  have H := foldl_disj (default : WordExpr) (fun v => 2 * v) (fun v => 2 * v + 1) (fun v xa xb => Wlo8 L l v xa xb)
    (UloA8 L l) (UloB8 L l) (List.range 16) acc x List.nodup_range
    (fun v hv => by simp at hv; omega) (fun v hv v' hv' hne => by simp at hv hv'; omega)
  obtain ⟨-, hlen', hval, -⟩ := H
  refine ⟨hlen'.trans hlen, fun w hw B hB i hi => ?_⟩
  have hq : 8 * B + i < 64 := by omega
  have hB8 : (8 * B + i) / 8 = B := by omega
  have hlowq : (8 * B + i) / 8 / 2 ^ l % 2 = B / 2 ^ l % 2 := by rw [hB8]
  obtain ⟨v, hwv⟩ := Nat.even_or_odd' w
  have hv16 : v < 16 := by omega
  obtain ⟨hva, hvb⟩ := hval v (List.mem_range.2 hv16)
  have hT : ∀ q < 64, ((tE8 L l v).eval z).getLsbD q = (((ctlE8 L l v).eval z).getLsbD q &&
      (((((x.getD (2 * v) default).eval z) ^^^ ((x.getD (2 * v) default).eval z).rotateLeft
          (64 - 8 * 2 ^ l)) &&& loLm l) ^^^
        (((((x.getD (2 * v + 1) default).eval z) ^^^ ((x.getD (2 * v + 1) default).eval z).rotateLeft
          (64 - 8 * 2 ^ l)) &&& loLm l).rotateLeft (8 * 2 ^ l))).getLsbD q) := by
    intro q hq
    have := and_ones_ok z _ _ _ (hand v hv16) q hq
    simp only [dfE, eval_xor, eval_mask, eval_rot, loR_pos l hl, loR_neg l hl] at this
    exact this
  obtain ⟨hi1, hi2⟩ := lo_idx8 l hl v B hv16 hB
  rcases hwv with rfl | rfl
  · have e : (UloA8 L l v (x.getD (2 * v) default)).eval z =
        (x.getD (2 * v) default).eval z ^^^ ((tE8 L l v).eval z &&& loLm l) ^^^
          ((tE8 L l v).eval z &&& loLm l).rotateLeft (8 * 2 ^ l) := by
      simp only [UloA8, eval_xor, eval_mask, eval_rot, loR_pos l hl]
    rw [hva, e, lo_a l hl _ _ _ _ hT _ hq, hlowq, net8_succ]
    by_cases hlow : B / 2 ^ l % 2 = 0
    · obtain ⟨s1, s2, s3, -, -⟩ := hi1 hlow
      rw [s1, s2, if_pos hlow, hctl _ hv16 B hB i hi,
        show 8 * B + i + 8 * 2 ^ l = 8 * (B + 2 ^ l) + i by ring, hx _ (by omega) _ s3 i hi,
        hx _ (by omega) B hB i hi, ite_testBit]
    · obtain ⟨s1, s2, -, -⟩ := hi2 hlow
      have hBl : 2 ^ l ≤ B := by
        by_contra h; exact hlow (by rw [Nat.div_eq_of_lt (by omega)])
      have h1 := hx (2 * v) (by omega) (B - 2 ^ l) (lt_of_le_of_lt (Nat.sub_le B (2 ^ l)) hB) i hi
      have h2 := hx (2 * v) (by omega) B hB i hi
      rw [s1, s2, if_neg hlow, show 8 * B + i - 8 * 2 ^ l = 8 * (B - 2 ^ l) + i by clear * - hBl; omega,
        hctl _ hv16 (B - 2 ^ l) (lt_of_le_of_lt (Nat.sub_le B (2 ^ l)) hB) i hi, h1, h2, ite_testBit]
  · have e : (UloB8 L l v (x.getD (2 * v + 1) default)).eval z =
        (x.getD (2 * v + 1) default).eval z ^^^ ((tE8 L l v).eval z &&& ~~~loLm l) ^^^
          ((tE8 L l v).eval z &&& ~~~loLm l).rotateLeft (64 - 8 * 2 ^ l) := by
      simp only [UloB8, eval_xor, eval_mask, eval_rot, loR_neg l hl]
    rw [hvb, e, lo_b l hl _ _ _ _ hT _ hq, hlowq, net8_succ]
    by_cases hlow : B / 2 ^ l % 2 = 0
    · obtain ⟨-, -, s3, s4, s5⟩ := hi1 hlow
      rw [s4, s5, if_pos hlow, show 8 * B + i + 8 * 2 ^ l = 8 * (B + 2 ^ l) + i by ring,
        hctl _ hv16 _ s3 i hi, hx _ (by omega) _ s3 i hi, hx _ (by omega) B hB i hi, ite_testBit]
    · obtain ⟨-, -, s3, s4⟩ := hi2 hlow
      have hBl : 2 ^ l ≤ B := by
        by_contra h; exact hlow (by rw [Nat.div_eq_of_lt (by omega)])
      have h1 := hx (2 * v + 1) (by omega) (B - 2 ^ l) (lt_of_le_of_lt (Nat.sub_le B (2 ^ l)) hB) i hi
      have h2 := hx (2 * v + 1) (by omega) B hB i hi
      rw [s3, s4, if_neg hlow, hctl _ hv16 B hB i hi, show 8 * B + i - 8 * 2 ^ l = 8 * (B - 2 ^ l) + i by clear * - hBl; omega,
        h1, h2, ite_testBit]

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def hiIdxB8 (l v B : ℕ) : Bool :=
  decide (lowerPos (l - 3) v < 32 ∧ lowerPos (l - 3) v + 2 ^ l / 8 < 32 ∧
    swOf l (8 * lowerPos (l - 3) v + B) = swAt l v B ∧
    partner l (8 * lowerPos (l - 3) v + B) = 8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B ∧
    swOf l (8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B) = swAt l v B ∧
    partner l (8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B) = 8 * lowerPos (l - 3) v + B)

theorem hi_idxB8 : [3, 4, 5, 6].all (fun l => (List.range 16).all fun v => (List.range 8).all (hiIdxB8 l v)) = true := by
  decide +kernel

theorem hi_idx8 (l v B : ℕ) (hl3 : 3 ≤ l) (hl7 : l < 7) (hv : v < 16) (hB : B < 8) :
    lowerPos (l - 3) v < 32 ∧ lowerPos (l - 3) v + 2 ^ l / 8 < 32 ∧
    swOf l (8 * lowerPos (l - 3) v + B) = swAt l v B ∧
    partner l (8 * lowerPos (l - 3) v + B) = 8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B ∧
    swOf l (8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B) = swAt l v B ∧
    partner l (8 * (lowerPos (l - 3) v + 2 ^ l / 8) + B) = 8 * lowerPos (l - 3) v + B := by
  have hl : l ∈ [3, 4, 5, 6] := by simp; omega
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hi_idxB8 l hl) v (List.mem_range.2 hv)) B
    (List.mem_range.2 hB)
  simpa [hiIdxB8] using this

def hiCoverB8 (l w : ℕ) : Bool :=
  (List.range 16).any fun v => decide (w = lowerPos (l - 3) v ∨ w = lowerPos (l - 3) v + 2 ^ l / 8)

theorem hi_coverB8 : [3, 4, 5, 6].all (fun l => (List.range 32).all (hiCoverB8 l)) = true := by decide +kernel

theorem hi_cover8 (l w : ℕ) (hl3 : 3 ≤ l) (hl7 : l < 7) (hw : w < 32) :
    ∃ v < 16, w = lowerPos (l - 3) v ∨ w = lowerPos (l - 3) v + 2 ^ l / 8 := by
  have hl : l ∈ [3, 4, 5, 6] := by simp; omega
  have := List.all_eq_true.1 (List.all_eq_true.1 hi_coverB8 l hl) w (List.mem_range.2 hw)
  simp only [hiCoverB8, List.any_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this

def hiDisjB8 (l : ℕ) : Bool :=
  (List.range 16).all fun v => (List.range 16).all fun v' => decide (v = v' ∨
    (lowerPos (l - 3) v ≠ lowerPos (l - 3) v' ∧ lowerPos (l - 3) v ≠ lowerPos (l - 3) v' + 2 ^ l / 8 ∧
     lowerPos (l - 3) v + 2 ^ l / 8 ≠ lowerPos (l - 3) v' ∧
     lowerPos (l - 3) v + 2 ^ l / 8 ≠ lowerPos (l - 3) v' + 2 ^ l / 8))

theorem hi_disjB8 : [3, 4, 5, 6].all hiDisjB8 = true := by decide +kernel

theorem hi_disj8 (l : ℕ) (hl3 : 3 ≤ l) (hl7 : l < 7) : ∀ v ∈ List.range 16, ∀ v' ∈ List.range 16, v ≠ v' →
    lowerPos (l - 3) v ≠ lowerPos (l - 3) v' ∧ lowerPos (l - 3) v ≠ lowerPos (l - 3) v' + 2 ^ l / 8 ∧
    lowerPos (l - 3) v + 2 ^ l / 8 ≠ lowerPos (l - 3) v' ∧
    lowerPos (l - 3) v + 2 ^ l / 8 ≠ lowerPos (l - 3) v' + 2 ^ l / 8 := by
  intro v hv v' hv' hne
  have hl : l ∈ [3, 4, 5, 6] := by simp; omega
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hi_disjB8 l hl) v hv) v' hv'
  simpa [hne] using this

theorem rep_hi8 (s : ℕ → ℕ) (l : ℕ) (hl3 : 3 ≤ l) (hl7 : l < 7) (acc : List AndW) (x : List WordExpr)
    (hrep : Rep8 z x (net8 s l))
    (hand : ∀ v < 16, (Whi8 L l v (x.getD (lowerPos (l - 3) v) default)
      (x.getD (lowerPos (l - 3) v + 2 ^ l / 8) default)).Ok z)
    (hctl : ∀ v < 16, ∀ B < 8, ∀ i < 8, ((ctlE8 L l v).eval z).getLsbD (8 * B + i) = ctl8 s l (swAt l v B)) :
    Rep8 z (stage L acc x l).2 (net8 s (l + 1)) := by
  obtain ⟨hlen, hx⟩ := hrep
  rw [stage_hi8 L acc x l hl3 hl7]
  have hpos : 0 < 2 ^ l / 8 := by interval_cases l <;> norm_num
  have H := foldl_disj (default : WordExpr) (fun v => lowerPos (l - 3) v) (fun v => lowerPos (l - 3) v + 2 ^ l / 8)
    (fun v xa xb => Whi8 L l v xa xb) (Uhi8 L l) (Uhi8 L l) (List.range 16) acc x List.nodup_range
    (fun v hv => by
      obtain ⟨a1, a2, -⟩ := hi_idx8 l v 0 hl3 hl7 (List.mem_range.1 hv) (by norm_num)
      exact ⟨by omega, by omega, by omega⟩) (hi_disj8 l hl3 hl7)
  obtain ⟨-, hlen', hval, -⟩ := H
  refine ⟨hlen'.trans hlen, fun w hw B hB i hi => ?_⟩
  have hq : 8 * B + i < 64 := by omega
  obtain ⟨v, hv16, hwv⟩ := hi_cover8 l w hl3 hl7 hw
  obtain ⟨hva, hvb⟩ := hval v (List.mem_range.2 hv16)
  obtain ⟨a1, a2, s1, s2, s3, s4⟩ := hi_idx8 l v B hl3 hl7 hv16 hB
  have hT := and_ones_ok z _ _ _ (hand v hv16) (8 * B + i) hq
  simp only [eval_xor, BitVec.getLsbD_xor] at hT
  have h1 := hx _ a1 B hB i hi
  have h2 := hx _ a2 B hB i hi
  rw [hctl v hv16 B hB i hi, h1, h2] at hT
  rcases hwv with rfl | rfl
  · rw [hva]
    simp only [Uhi8, eval_xor, BitVec.getLsbD_xor, hT, h1, net8_succ, s1, s2, sel]
    split_ifs <;> rfl
  · rw [hvb]
    simp only [Uhi8, eval_xor, BitVec.getLsbD_xor, hT, h2, net8_succ, s3, s4, sel']
    split_ifs <;> rfl

end Aggregate.Circuit.Rounds.Circ.Ball8

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def lastIdxB8 (v B : ℕ) : Bool :=
  decide (lowerPos 4 v = v ∧ swOf 7 (8 * (v + 16) + B) = swAt 7 v B ∧ partner 7 (8 * (v + 16) + B) = 8 * v + B)

theorem last_idxB8 : (List.range 16).all (fun v => (List.range 8).all (lastIdxB8 v)) = true := by decide +kernel

theorem last_idx8 (v B : ℕ) (hv : v < 16) (hB : B < 8) :
    lowerPos 4 v = v ∧ swOf 7 (8 * (v + 16) + B) = swAt 7 v B ∧ partner 7 (8 * (v + 16) + B) = 8 * v + B := by
  have := List.all_eq_true.1 (List.all_eq_true.1 last_idxB8 v (List.mem_range.2 hv)) B (List.mem_range.2 hB)
  simpa [lastIdxB8] using this

theorem jb_last8 (s : ℕ → ℕ) (x : List WordExpr) (hrep : Rep8 z x (net8 s 7))
    (hand : ∀ v < 16, 16 ≤ v + 7 → (Wlast8 L v x).Ok z)
    (hctl : ∀ v < 16, ∀ B < 8, ∀ i < 8, ((ctlE8 L 7 v).eval z).getLsbD (8 * B + i) =
      (decide (¬ skipped8 7 (swAt 7 v B)) && ctl8 s 7 (swAt 7 v B)))
    (hmask : ∀ v < 16, ∀ B < 8, ∀ i < 8,
      ((ctlRows L 7).getD v (kc 0, 0)).2.getLsbD (8 * B + i) = decide (¬ skipped8 7 (swAt 7 v B)))
    (v : ℕ) (hv1 : 9 ≤ v) (hv : v < 16) (B : ℕ) (hB : B < 8) (hk : ¬ skipped8 7 (swAt 7 v B)) (i : ℕ) (hi : i < 8) :
    (z (L.jbW (v + 7 - 16))).getLsbD (8 * B + i) = (net8 s 8 (8 * (v + 16) + B)).testBit i := by
  obtain ⟨-, hx⟩ := hrep
  have hq : 8 * B + i < 64 := by omega
  obtain ⟨e0, e1, e2⟩ := last_idx8 v B hv hB
  have hok := (AndW.ok_push_iff _ _ _ _ z).1 (hand v hv (by omega)) (8 * B + i) hq
    (by rw [hmask v hv B hB i hi]; simp [hk])
  simp only [eval_xor, eval_wd, BitVec.getLsbD_xor, e0, show (2 : ℕ) ^ 7 / 8 = 16 from rfl,
    hctl v hv B hB i hi, hk, not_false_eq_true, decide_true, Bool.true_and] at hok
  rw [hx v (by omega) B hB i hi, hx (v + 16) (by omega) B hB i hi] at hok
  rw [net8_succ, e1, e2]
  have hjb : (z (L.jbW (v + 7 - 16))).getLsbD (8 * B + i) =
      ((net8 s 7 (8 * (v + 16) + B)).testBit i ^^ (ctl8 s 7 (swAt 7 v B) &&
        ((net8 s 7 (8 * v + B)).testBit i ^^ (net8 s 7 (8 * (v + 16) + B)).testBit i))) := by
    rw [hok]; cases (z (L.jbW (v + 7 - 16))).getLsbD (8 * B + i) <;> cases (net8 s 7 (8 * (v + 16) + B)).testBit i <;> rfl
  rw [hjb, sel']
  split_ifs <;> rfl

end Aggregate.Circuit.Rounds.Circ.Ball8
