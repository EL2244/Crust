import MoulinMajority.Proof.LinkDeferBase
import MoulinMajority.Witness.Bytes.Rare
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority

theorem tb_parity (b n : ℕ) (hb : b < 2) : ((List.range (2 * n)).filter fun i => decide (i % 2 = b)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, ih]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      simp [List.filter, show (2 * n) % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem tb_count_par (s : Stream) (m b : ℕ) (hb : b < 2)
    (hk : ∀ i < 2 ^ 22 + 1024, i % 2 = b →
      integer (s.read (0 + (Nat.log2 m + 1 + 7) / 8 * i) ((Nat.log2 m + 1 + 7) / 8)) % 2 ^ (Nat.log2 m + 1) < m)
    (c : ℕ) (hc : c ≤ 2 ^ 21) : c ≤ ((s.kept m 0).filter fun x => decide (x.2 < 2 * c + 1024)).length := by
  unfold Stream.kept
  dsimp only
  rw [List.filter_filter, List.filter_map, List.length_map]
  have sub : ((List.range (2 * (c + 512))).filter fun i => decide (i % 2 = b)).length ≤
      ((List.range (2 ^ 22 + 1024)).filter fun i => decide (i % 2 = b ∧ i < 2 * c + 1024)).length := by
    have e : List.range (2 ^ 22 + 1024) = List.range (2 * (c + 512)) ++ (List.range (2 ^ 22 + 1024 - 2 * (c + 512))).map
        (2 * (c + 512) + ·) := by
      rw [← List.range_add, show 2 * (c + 512) + (2 ^ 22 + 1024 - 2 * (c + 512)) = 2 ^ 22 + 1024 by omega]
    rw [e, List.filter_append, List.length_append]
    have : ((List.range (2 * (c + 512))).filter fun i => decide (i % 2 = b)) =
        (List.range (2 * (c + 512))).filter fun i => decide (i % 2 = b ∧ i < 2 * c + 1024) := by
      refine List.filter_congr fun i hi => ?_
      have := List.mem_range.1 hi
      simp only [decide_eq_decide]
      omega
    rw [this]; omega
  refine le_trans ?_ (le_trans sub (List.Sublist.length_le (List.monotone_filter_right _ ?_)))
  · rw [tb_parity b _ hb]; omega
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hi.2, hk i (by omega) hi.1⟩

theorem tb_zero_draw (m k : ℕ) (hm : 0 < m) : Stream.draw (fun _ => 0) m k = 0 := by
  have h : ∀ d : ℕ × ℕ, d.1 = 0 → ((Stream.kept (fun _ => 0) m 0).getD k d).1 = 0 := fun d hd => by
    rw [kept_zero m 0 hm, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases (List.range (2 ^ 22 + 1024))[k]? with _ | i
    · exact hd
    · rfl
  exact (congrFun (congrFun (congrFun Linking.Defer.draw_fun _) m) k).trans (h _ rfl)

theorem tb_audit_gen (s : Stream) (m : ℕ) (hm : m ∈ Icc 1 64) (start i₀ : ℕ) (hi₀ : i₀ < 1026)
    (hz : nth s (start + i₀) = 0) : 1 ≤ ((s.kept m start).filter fun x => decide (x.2 < 2 * 1 + 1024)).length := by
  obtain ⟨h1, h64⟩ := mem_Icc.1 hm
  have hlog : Nat.log2 m < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  have hw : (Nat.log2 m + 1 + 7) / 8 = 1 := by omega
  unfold Stream.kept
  dsimp only
  rw [hw]
  have hread : s.read (start + 1 * i₀) 1 = [0] := by
    unfold Stream.read
    rw [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, Nat.one_mul, hz]
  refine List.length_pos_of_mem (a := (integer (s.read (start + 1 * i₀) 1) % 2 ^ (Nat.log2 m + 1), i₀)) ?_
  rw [List.mem_filter, List.mem_filter, List.mem_map]
  refine ⟨⟨⟨i₀, List.mem_range.2 (by omega), rfl⟩, ?_⟩, ?_⟩
  · rw [hread]; simp [integer]; omega
  · simp only [decide_eq_true_eq]; omega

theorem tb_not_spent_gen (s : Stream) (bq bp : ℕ) (hbq : bq < 2) (hbp : bp < 2)
    (hq : ∀ i < 2 ^ 22 + 1024, i % 2 = bq →
      integer (s.read (0 + (Nat.log2 q + 1 + 7) / 8 * i) ((Nat.log2 q + 1 + 7) / 8)) % 2 ^ (Nat.log2 q + 1) < q)
    (hp : ∀ i < 2 ^ 22 + 1024, i % 2 = bp →
      integer (s.read (0 + (Nat.log2 Moulin.P + 1 + 7) / 8 * i) ((Nat.log2 Moulin.P + 1 + 7) / 8)) % 2 ^ (Nat.log2 Moulin.P + 1) < Moulin.P)
    (hz : ∀ start < 2 ^ 16, ∃ i₀ < 1026, nth s (start + i₀) = 0) : ¬ Spent s := by
  intro h
  simp only [Spent] at h
  rcases h with ⟨c, hc, b, hlt⟩ | ⟨m, hm, start, hs, hlt⟩
  · cases b
    · have := tb_count_par s Moulin.P bp hbp hp c hc
      simp only [modulus, Bool.false_eq_true, if_false] at hlt
      omega
    · have := tb_count_par s q bq hbq hq c hc
      simp only [modulus, if_true] at hlt
      omega
  · obtain ⟨i₀, hi₀, hz⟩ := hz start hs
    have := tb_audit_gen s m hm start i₀ hi₀ hz
    omega

end MoulinMajority.OnBytes.Witness
