import MoulinMajority.Proof.ByteEncode
import MoulinMajority.Proof.LinkDeferBase
import MoulinMajority.Witness.Bytes.Rare
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority

def tbPad : ℕ := 1000000 * 2 ^ 24
def tbWord (v : ℕ → ℕ) (i : ℕ) : ℕ := if i < 2 ^ 22 then (if i % 2 = 0 then tbPad else v (i / 2)) else 0
def tbStream (v : ℕ → ℕ) : Stream := fun i => Fin.ofNat 256 (tbWord v (i.val / 6) / 256 ^ (i.val % 6))

theorem tb_nth (v : ℕ → ℕ) (n : ℕ) (hn : n < 2 ^ 25) :
    nth (tbStream v) n = Fin.ofNat 256 (tbWord v (n / 6) / 256 ^ (n % 6)) := by
  simp only [nth, dif_pos hn, tbStream]

theorem tb_read6 (v : ℕ → ℕ) (i : ℕ) (hi : 6 * i + 6 ≤ 2 ^ 25) : (tbStream v).read (6 * i) 6 = le 6 (tbWord v i) := by
  unfold Stream.read le
  refine List.map_congr_left fun b hb => ?_
  have hb6 := List.mem_range.1 hb
  rw [tb_nth v _ (by omega)]
  congr 3
  · omega
  · omega

theorem tb_read3 (v : ℕ → ℕ) (i : ℕ) (hi : 3 * i + 3 ≤ 2 ^ 25) :
    (tbStream v).read (3 * i) 3 = le 3 (tbWord v (i / 2) / 2 ^ (24 * (i % 2))) := by
  unfold Stream.read le
  refine List.map_congr_left fun b hb => ?_
  have hb3 := List.mem_range.1 hb
  rw [tb_nth v _ (by omega)]
  have e1 : (3 * i + b) / 6 = i / 2 := by omega
  have e2 : (3 * i + b) % 6 = 3 * (i % 2) + b := by omega
  rw [e1, e2, Nat.div_div_eq_div_mul, show (2 : ℕ) ^ (24 * (i % 2)) = 256 ^ (3 * (i % 2)) by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf, ← pow_add]

theorem tb_log_pm : Nat.log2 Moulin.P = 43 := by rw [Nat.log2_eq_iff (by norm_num)]; norm_num [Moulin.P]
theorem tb_log_q : Nat.log2 q = 22 := by rw [Nat.log2_eq_iff (by norm_num)]; norm_num [q]
theorem tb_pad_big : Moulin.P ≤ tbPad := by norm_num [Moulin.P, tbPad]
theorem tb_pad_lt : tbPad < 2 ^ 44 := by norm_num [tbPad]

theorem tb_val_pm (v : ℕ → ℕ) (i : ℕ) (hi : i < 2 ^ 22 + 1024) :
    integer ((tbStream v).read (0 + (Nat.log2 Moulin.P + 1 + 7) / 8 * i) ((Nat.log2 Moulin.P + 1 + 7) / 8)) % 2 ^ (Nat.log2 Moulin.P + 1) =
      tbWord v i % 2 ^ 44 := by
  rw [tb_log_pm, show (43 + 1 + 7) / 8 = 6 from rfl, Nat.zero_add, tb_read6 v i (by omega), Byte.integer_le,
    show (256 : ℕ) ^ 6 = 2 ^ 44 * 2 ^ 4 by norm_num, Nat.mod_mul_right_mod]

theorem tb_kept_pm (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) : (tbStream v).kept Moulin.P 0 =
    (List.range (2 ^ 21)).map (fun k => (v k, 2 * k + 1)) ++ (List.range 1024).map fun j => (0, 2 ^ 22 + j) := by
  unfold Stream.kept
  dsimp only
  have e : ∀ i ∈ List.range (2 ^ 22 + 1024), (integer ((tbStream v).read (0 + (Nat.log2 Moulin.P + 1 + 7) / 8 * i)
      ((Nat.log2 Moulin.P + 1 + 7) / 8)) % 2 ^ (Nat.log2 Moulin.P + 1), i) = (tbWord v i % 2 ^ 44, i) := fun i hi =>
    by rw [tb_val_pm v i (List.mem_range.1 hi)]
  rw [List.map_congr_left e, List.range_add, List.map_append, List.filter_append, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · have h : ∀ n ≤ 2 ^ 21, ((List.range (2 * n)).map fun i => (tbWord v i % 2 ^ 44, i)).filter (fun x => decide (x.1 < Moulin.P)) =
        (List.range n).map (fun k => (v k, 2 * k + 1)) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.map_append, List.map_append,
          List.filter_append, List.filter_append, ih (by omega), List.range_succ, List.map_append]
        have w0 : tbWord v (2 * n) = tbPad := by
          unfold tbWord; rw [if_pos (by omega), if_pos (by omega)]
        have w1 : tbWord v (2 * n + 1) = v n := by
          unfold tbWord; rw [if_pos (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
        have vlt : v n < 2 ^ 44 := (hv n).trans (by norm_num [Moulin.P])
        have p0 : decide (tbPad < Moulin.P) = false := decide_eq_false (not_lt.2 tb_pad_big)
        have p1 : decide (v n < Moulin.P) = true := decide_eq_true (hv n)
        rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil, w0, w1, Nat.mod_eq_of_lt tb_pad_lt,
          Nat.mod_eq_of_lt vlt]
        simp only [List.filter_cons, p0, p1, List.filter_nil, List.append_nil, List.map_cons, List.map_nil, Bool.false_eq_true,
          if_false, if_true]
    have h' := h (2 ^ 21) le_rfl
    rwa [show 2 * 2 ^ 21 = 2 ^ 22 by norm_num] at h'
  · have h : ∀ n, ((List.range n).map ((fun a => (tbWord v a % 2 ^ 44, a)) ∘ fun x => 2 ^ 22 + x)).filter
        (fun x => decide (x.1 < Moulin.P)) = (List.range n).map (fun j => (0, 2 ^ 22 + j)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have w : tbWord v (2 ^ 22 + n) = 0 := by unfold tbWord; rw [if_neg (by omega)]
        have p : decide (0 < Moulin.P) = true := decide_eq_true (by norm_num [Moulin.P])
        rw [List.range_succ, List.map_append, List.map_append, List.filter_append, ih, List.map_cons, List.map_nil,
          List.map_cons, List.map_nil, Function.comp_apply, w, Nat.zero_mod]
        simp only [List.filter, p]
    exact h 1024

theorem tb_draw (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) (k : ℕ) (hk : k < 2 ^ 21) : (tbStream v).draw Moulin.P k = v k := by
  have hl : k < ((List.range (2 ^ 21)).map (fun k => (v k, 2 * k + 1))).length := by
    rw [List.length_map, List.length_range]; exact hk
  have h3 : ∀ d : ℕ × ℕ, ((tbStream v).kept Moulin.P 0).getD k d = (v k, 2 * k + 1) := fun d => by
    rw [tb_kept_pm v hv, List.getD_append _ _ _ _ hl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  exact (congrFun (congrFun (congrFun Linking.Defer.draw_fun (tbStream v)) Moulin.P) k).trans (congrArg Prod.fst (h3 _))

theorem tb_len_append (p : ℕ × ℕ → Bool) (l l' : List (ℕ × ℕ)) : (l.filter p).length ≤ ((l ++ l').filter p).length := by
  rw [List.filter_append, List.length_append]; omega

theorem tb_count_pm (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) (c : ℕ) (hc : c ≤ 2 ^ 21) :
    c ≤ (((tbStream v).kept Moulin.P 0).filter fun x => decide (x.2 < 2 * c + 1024)).length := by
  rw [tb_kept_pm v hv]
  refine le_trans ?_ (tb_len_append _ _ _)
  rw [List.filter_map, List.length_map]
  have e : ((List.range (2 ^ 21)).filter ((fun x : ℕ × ℕ => decide (x.2 < 2 * c + 1024)) ∘ fun k => (v k, 2 * k + 1))) =
      (List.range (2 ^ 21)).filter fun k => decide (k < c + 512) := by
    refine List.filter_congr fun k _ => ?_
    simp only [Function.comp_apply, decide_eq_decide]
    omega
  rw [e, range_lt]
  omega

theorem tb_odd_q (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) (i : ℕ) (hi : i < 2 ^ 22 + 1024) (odd : i % 2 = 1) :
    integer ((tbStream v).read (0 + (Nat.log2 q + 1 + 7) / 8 * i) ((Nat.log2 q + 1 + 7) / 8)) % 2 ^ (Nat.log2 q + 1) < q := by
  rw [tb_log_q, show (22 + 1 + 7) / 8 = 3 from rfl, Nat.zero_add, tb_read3 v i (by omega), Byte.integer_le, odd]
  have hw : tbWord v (i / 2) / 2 ^ (24 * 1) < q := by
    unfold tbWord
    split_ifs
    · norm_num [tbPad, q]
    · have := hv (i / 2 / 2)
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      exact this.trans (by norm_num [Moulin.P, q])
    · norm_num [q]
  exact lt_of_le_of_lt ((Nat.mod_le _ _).trans (Nat.mod_le _ _)) hw

theorem tb_odds (n : ℕ) : ((List.range (2 * n)).filter fun i => decide (i % 2 = 1)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, ih]
    simp [List.filter, show (2 * n) % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem tb_count_q (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) (c : ℕ) (hc : c ≤ 2 ^ 21) :
    c ≤ (((tbStream v).kept q 0).filter fun x => decide (x.2 < 2 * c + 1024)).length := by
  unfold Stream.kept
  dsimp only
  rw [List.filter_filter, List.filter_map, List.length_map]
  have sub : ((List.range (2 * (c + 512))).filter fun i => decide (i % 2 = 1)).length ≤
      ((List.range (2 ^ 22 + 1024)).filter fun i => decide (i % 2 = 1 ∧ i < 2 * c + 1024)).length := by
    have e : List.range (2 ^ 22 + 1024) = List.range (2 * (c + 512)) ++ (List.range (2 ^ 22 + 1024 - 2 * (c + 512))).map
        (2 * (c + 512) + ·) := by
      rw [← List.range_add, show 2 * (c + 512) + (2 ^ 22 + 1024 - 2 * (c + 512)) = 2 ^ 22 + 1024 by omega]
    rw [e, List.filter_append, List.length_append]
    have : ((List.range (2 * (c + 512))).filter fun i => decide (i % 2 = 1)) =
        (List.range (2 * (c + 512))).filter fun i => decide (i % 2 = 1 ∧ i < 2 * c + 1024) := by
      refine List.filter_congr fun i hi => ?_
      have := List.mem_range.1 hi
      simp only [decide_eq_decide]
      omega
    rw [this]; omega
  refine le_trans ?_ (le_trans sub (List.Sublist.length_le (List.monotone_filter_right _ ?_)))
  · rw [tb_odds]; omega
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hi.2, tb_odd_q v hv i (by omega) hi.1⟩

theorem tb_zero_byte (v : ℕ → ℕ) (p : ℕ) (hp : p < 2 ^ 16 + 1026) (h12 : p % 12 = 0) : nth (tbStream v) p = 0 := by
  rw [tb_nth v p (by omega)]
  have w : tbWord v (p / 6) = tbPad := by
    unfold tbWord; rw [if_pos (by omega), if_pos (by omega)]
  rw [w, show p % 6 = 0 by omega, pow_zero, Nat.div_one]
  ext; simp [tbPad]

theorem tb_audit (v : ℕ → ℕ) (m : ℕ) (hm : m ∈ Icc 1 64) (start : ℕ) (hs : start < 2 ^ 16) :
    1 ≤ (((tbStream v).kept m start).filter fun x => decide (x.2 < 2 * 1 + 1024)).length := by
  obtain ⟨h1, h64⟩ := mem_Icc.1 hm
  have hlog : Nat.log2 m < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  have hw : (Nat.log2 m + 1 + 7) / 8 = 1 := by omega
  unfold Stream.kept
  dsimp only
  rw [hw]
  let i₀ := (12 - start % 12) % 12
  have hi₀ : i₀ < 12 := Nat.mod_lt _ (by norm_num)
  have hp : (start + 1 * i₀) % 12 = 0 := by omega
  have hread : (tbStream v).read (start + 1 * i₀) 1 = [0] := by
    unfold Stream.read
    rw [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, tb_zero_byte v _ (by omega) hp]
  refine List.length_pos_of_mem (a := (integer ((tbStream v).read (start + 1 * i₀) 1) % 2 ^ (Nat.log2 m + 1), i₀)) ?_
  rw [List.mem_filter, List.mem_filter, List.mem_map]
  refine ⟨⟨⟨i₀, List.mem_range.2 (by omega), rfl⟩, ?_⟩, ?_⟩
  · rw [hread]; simp [integer]; omega
  · simp only [decide_eq_true_eq]; omega

theorem tb_not_spent (v : ℕ → ℕ) (hv : ∀ k, v k < Moulin.P) : ¬ Spent (tbStream v) := by
  intro h
  simp only [Spent] at h
  rcases h with ⟨c, hc, b, hlt⟩ | ⟨m, hm, start, hs, hlt⟩
  · cases b
    · have := tb_count_pm v hv c hc
      simp only [modulus, Bool.false_eq_true, if_false] at hlt
      omega
    · have := tb_count_q v hv c hc
      simp only [modulus, if_true] at hlt
      omega
  · have := tb_audit v m hm start hs
    omega
end MoulinMajority.OnBytes.Witness
