import Aggregate.Circuit.Proof.Ball.RouteStage

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Route

variable (L : SibLayout8) (z : ℕ → W)

def stSt8 : ℕ → List AndW × List WordExpr
  | 0 => ([], (List.range 32).map fun i => wd (L.xofW (i + 1)))
  | l + 1 => stage L (stSt8 l).1 (stSt8 l).2 l

theorem step3_eq8 : step3 L = (stSt8 L 8).1 := by
  have : ∀ n, (List.range n).foldl (fun (st : List AndW × List WordExpr) l => stage L st.1 st.2 l) (stSt8 L 0) =
      stSt8 L n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl
  unfold step3
  rw [← this 8]
  rfl

theorem stage_prefix8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (hx : x.length = 32) (hl : l < 8) :
    acc <+: (stage L acc x l).1 := by
  rcases Nat.lt_or_ge l 3 with h3 | h3
  · rw [stage_lo8 L acc x l h3]
    have H := foldl_disj (default : WordExpr) (fun v => 2 * v) (fun v => 2 * v + 1) (fun v xa xb => Wlo8 L l v xa xb)
      (UloA8 L l) (UloB8 L l) (List.range 16) acc x List.nodup_range
      (fun v hv => by simp at hv; omega) (fun v hv v' hv' hne => by simp at hv hv'; omega)
    rw [H.1]; exact List.prefix_append _ _
  · rcases Nat.lt_or_ge l 7 with h7 | h7
    · rw [stage_hi8 L acc x l h3 h7]
      have H := foldl_disj (default : WordExpr) (fun v => lowerPos (l - 3) v)
        (fun v => lowerPos (l - 3) v + 2 ^ l / 8) (fun v xa xb => Whi8 L l v xa xb) (Uhi8 L l) (Uhi8 L l)
        (List.range 16) acc x List.nodup_range
        (fun v hv => by
          have hpos : 0 < 2 ^ l / 8 := by interval_cases l <;> norm_num
          obtain ⟨a1, a2, -⟩ := hi_idx8 l v 0 h3 h7 (List.mem_range.1 hv) (by norm_num)
          exact ⟨by omega, by omega, by omega⟩) (hi_disj8 l h3 h7)
      rw [H.1]; exact List.prefix_append _ _
    · have : l = 7 := by omega
      subst this
      rw [stage_last8]; exact List.prefix_append _ _

theorem stage_words_lo8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (hl : l < 3) (hx : x.length = 32) :
    (∀ v < 16, Wlo8 L l v (x.getD (2 * v) default) (x.getD (2 * v + 1) default) ∈ (stage L acc x l).1) ∧
      (stage L acc x l).2.length = 32 := by
  rw [stage_lo8 L acc x l hl]
  have H := foldl_disj (default : WordExpr) (fun v => 2 * v) (fun v => 2 * v + 1) (fun v xa xb => Wlo8 L l v xa xb)
    (UloA8 L l) (UloB8 L l) (List.range 16) acc x List.nodup_range
    (fun v hv => by simp at hv; omega) (fun v hv v' hv' hne => by simp at hv hv'; omega)
  refine ⟨fun v hv => ?_, H.2.1.trans hx⟩
  rw [H.1]
  exact List.mem_append_right _ (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)

theorem stage_words_hi8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (h3 : 3 ≤ l) (h7 : l < 7)
    (hx : x.length = 32) :
    (∀ v < 16, Whi8 L l v (x.getD (lowerPos (l - 3) v) default) (x.getD (lowerPos (l - 3) v + 2 ^ l / 8) default) ∈
      (stage L acc x l).1) ∧ (stage L acc x l).2.length = 32 := by
  rw [stage_hi8 L acc x l h3 h7]
  have H := foldl_disj (default : WordExpr) (fun v => lowerPos (l - 3) v)
    (fun v => lowerPos (l - 3) v + 2 ^ l / 8) (fun v xa xb => Whi8 L l v xa xb) (Uhi8 L l) (Uhi8 L l)
    (List.range 16) acc x List.nodup_range
    (fun v hv => by
      have hpos : 0 < 2 ^ l / 8 := by interval_cases l <;> norm_num
      obtain ⟨a1, a2, -⟩ := hi_idx8 l v 0 h3 h7 (List.mem_range.1 hv) (by norm_num)
      exact ⟨by omega, by omega, by omega⟩) (hi_disj8 l h3 h7)
  refine ⟨fun v hv => ?_, H.2.1.trans hx⟩
  rw [H.1]
  exact List.mem_append_right _ (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)

theorem st_len8 : ∀ l ≤ 7, (stSt8 L l).2.length = 32
  | 0, _ => by simp [stSt8]
  | l + 1, hl => by
      have ih := st_len8 l (by omega)
      show (stage L (stSt8 L l).1 (stSt8 L l).2 l).2.length = 32
      rcases Nat.lt_or_ge l 3 with h3 | h3
      · exact (stage_words_lo8 L _ _ l h3 ih).2
      · exact (stage_words_hi8 L _ _ l h3 (by omega) ih).2

theorem st_prefix_aux8 : ∀ k l, l + k ≤ 8 → (stSt8 L l).1 <+: (stSt8 L (l + k)).1
  | 0, l, _ => List.prefix_refl _
  | k + 1, l, h => by
      have hp : (stSt8 L (l + k)).1 <+: (stSt8 L (l + k + 1)).1 :=
        stage_prefix8 L _ _ (l + k) (st_len8 L (l + k) (by omega)) (by omega)
      exact (st_prefix_aux8 k l (by omega)).trans hp

theorem st_prefix8 (l : ℕ) (hl : l ≤ 8) : (stSt8 L l).1 <+: (stSt8 L 8).1 := by
  have := st_prefix_aux8 L (8 - l) l (by omega)
  rwa [show l + (8 - l) = 8 by omega] at this

theorem mem_step3_8 (l : ℕ) (hl : l < 8) (a : AndW) (ha : a ∈ (stSt8 L (l + 1)).1) : a ∈ step3 L := by
  rw [step3_eq8]; exact (st_prefix8 L (l + 1) (by omega)).subset ha

theorem hctl_of8 (h2 : ∀ x ∈ step2 L, x.Ok z) (hC : CounterOk8 L z) (l : ℕ) (hl : l < 7) :
    ∀ v < 16, ∀ B < 8, ∀ i < 8, ((ctlE8 L l v).eval z).getLsbD (8 * B + i) = ctl8 (sbyte8 L z) l (swAt l v B) := by
  intro v hv B hB i hi
  obtain ⟨hs128, -⟩ := swAt_slot8 (show l < 8 by omega) hv hB
  have hk : ¬ skipped8 l (swAt l v B) := fun h => by unfold skipped8 at h; omega
  rw [ctlE8, (ctl8_bit L z l v B i (by omega) hv hB hi).1, cval8_eq L z h2 hC l _ (by omega) hs128]
  simp [hk]

theorem rep0_8 : Rep8 z (stSt8 L 0).2 (net8 (sbyte8 L z) 0) := by
  refine ⟨by simp [stSt8], fun w hw B hB i hi => ?_⟩
  simp only [stSt8, net8]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, eval_wd, sbyte8, testBit_bval]
  have e1 : (8 * w + B) / 8 = w := by omega
  have e2 : (8 * w + B) % 8 = B := by omega
  simp [e1, e2, hi, Nat.add_comm 1 w]

theorem rep_chain8 (h2 : ∀ x ∈ step2 L, x.Ok z) (h3 : ∀ x ∈ step3 L, x.Ok z) (hC : CounterOk8 L z) :
    ∀ l ≤ 7, Rep8 z (stSt8 L l).2 (net8 (sbyte8 L z) l)
  | 0, _ => rep0_8 L z
  | l + 1, hl => by
      have ih := rep_chain8 h2 h3 hC l (by omega)
      show Rep8 z (stage L (stSt8 L l).1 (stSt8 L l).2 l).2 (net8 (sbyte8 L z) (l + 1))
      have hlen := st_len8 L l (by omega)
      rcases Nat.lt_or_ge l 3 with hl3 | hl3
      · exact rep_lo8 L z _ l hl3 _ _ ih
          (fun v hv => h3 _ (mem_step3_8 L l (by omega) _ ((stage_words_lo8 L _ _ l hl3 hlen).1 v hv)))
          (hctl_of8 L z h2 hC l (by omega))
      · exact rep_hi8 L z _ l hl3 (by omega) _ _ ih
          (fun v hv => h3 _ (mem_step3_8 L l (by omega) _ ((stage_words_hi8 L _ _ l hl3 (by omega) hlen).1 v hv)))
          (hctl_of8 L z h2 hC l (by omega))

theorem net8_lt (s : ℕ → ℕ) (hs : ∀ p, s p < 256) : ∀ l p, net8 s l p < 256
  | 0, p => hs p
  | l + 1, p => by rw [net8_succ]; split_ifs <;> exact net8_lt s hs l _

def keptB8 (v B : ℕ) : Bool := decide (79 ≤ 8 * v + B → ¬ skipped8 7 (swAt 7 v B))

theorem keptB8_all : (List.range' 9 7).all (fun v => (List.range 8).all (keptB8 v)) = true := by decide +kernel

theorem kept8 (v B : ℕ) (hv1 : 9 ≤ v) (hv : v < 16) (hB : B < 8) (h79 : 79 ≤ 8 * v + B) :
    ¬ skipped8 7 (swAt 7 v B) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 keptB8_all v (List.mem_range'_1.2 ⟨hv1, by omega⟩)) B
    (List.mem_range.2 hB)
  simp only [keptB8, decide_eq_true_eq] at this
  exact this h79

theorem routeSound8 : RouteSound8 := by
  intro L z h2 h3 hC h49 t ht
  set s := sbyte8 L z with hsdef
  have hs256 : ∀ p, s p < 256 := fun p => by
    have := bval_lt (fun i => (z (L.xofW (1 + p / 8))).getLsbD (8 * (p % 8) + i)) 8
    rw [hsdef]; unfold sbyte8; simpa using this
  have hrep7 := rep_chain8 L z h2 h3 hC 7 le_rfl
  have hand : ∀ v < 16, 16 ≤ v + 7 → (Wlast8 L v (stSt8 L 7).2).Ok z := by
    intro v hv h16
    refine h3 _ (mem_step3_8 L 7 (by norm_num) _ ?_)
    show Wlast8 L v (stSt8 L 7).2 ∈ (stage L (stSt8 L 7).1 (stSt8 L 7).2 7).1
    rw [stage_last8]
    exact List.mem_append_right _ (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨List.mem_range.2 hv, by simpa using h16⟩, rfl⟩)
  have hctl7 : ∀ v < 16, ∀ B < 8, ∀ i < 8, ((ctlE8 L 7 v).eval z).getLsbD (8 * B + i) =
      (decide (¬ skipped8 7 (swAt 7 v B)) && ctl8 s 7 (swAt 7 v B)) := by
    intro v hv B hB i hi
    obtain ⟨hs128, -⟩ := swAt_slot8 (show 7 < 8 by norm_num) hv hB
    rw [ctlE8, (ctl8_bit L z 7 v B i (by norm_num) hv hB hi).1, cval8_eq L z h2 hC 7 _ (by norm_num) hs128]
  have hmask7 : ∀ v < 16, ∀ B < 8, ∀ i < 8,
      ((ctlRows L 7).getD v (kc 0, 0)).2.getLsbD (8 * B + i) = decide (¬ skipped8 7 (swAt 7 v B)) :=
    fun v hv B hB i hi => (ctl8_bit L z 7 v B i (by norm_num) hv hB hi).2
  have hv1 : 9 ≤ (7 + t) / 8 + 9 := by omega
  have hv16 : (7 + t) / 8 + 9 < 16 := by omega
  have hB8 : (7 + t) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hk := kept8 ((7 + t) / 8 + 9) ((7 + t) % 8) hv1 hv16 hB8 (by omega)
  have hpos : 8 * ((7 + t) / 8 + 9 + 16) + (7 + t) % 8 = 207 + t := by omega
  have hjw : (7 + t) / 8 + 9 + 7 - 16 = (7 + t) / 8 := by omega
  have hbits : ∀ b < 8, (z (L.jbW ((7 + t) / 8))).getLsbD (8 * ((7 + t) % 8) + b) =
      (net8 s 8 (207 + t)).testBit b := by
    intro b hb
    have := jb_last8 L z s (stSt8 L 7).2 hrep7 hand hctl7 hmask7 _ hv1 hv16 _ hB8 hk b hb
    rwa [hjw, hpos] at this
  unfold jbyte
  rw [proj_jbW, bval_congr hbits, bval_testBit _ 8 (by simpa using net8_lt s hs256 8 (207 + t)), net_final8 s h49 t ht]

end Aggregate.Circuit.Rounds.Circ.Ball8
