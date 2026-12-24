import Refine.PingoHelped.Proof.Plans.Bits
/-! # The ranges of valid plans -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

def allLines : List Line := online ++ aheadLines ++ dealtLines
theorem mem_all {l : Line} : l ∈ allLines ↔ l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines := by simp [allLines]
/-- What all rows of the three tables meet. -/
def Line.Fine (l : Line) : Prop := let r := l.base
  (5 ≤ r.T ∧ r.T ≤ r.N ∧ r.N ≤ 25 ∧ r.T = 2 * r.f + 1 ∧ r.f + 1 ≤ r.active ∧ r.active ≤ r.T) ∧ l.kind ≤ 2 ∧
  (l.kind = 2 → r.N = r.T ∧ r.active = r.f + 1) ∧ (l.dealt = true → l.kind = 0 ∧ r.f = 12) ∧ l.cell ≤ 11 ∧ l.lcm ≤ 420 ∧
  (l.kind = 0 → min (r.N + 1 - r.active) r.active ≤ 7) ∧ l.estimates.length ≤ 3 ∧ r.nE < 64 ∧ ∀ v ∈ l.numbers, v < 2 ^ 63
instance (l : Line) : Decidable l.Fine := by unfold Line.Fine; infer_instance
theorem fine_all : ∀ l ∈ allLines, l.Fine := by decide +kernel
theorem dealt_iff : (∀ l ∈ online, l.dealt = false) ∧ (∀ l ∈ aheadLines, l.dealt = false) ∧ ∀ l ∈ dealtLines, l.dealt = true := by decide +kernel
theorem online_row {l : Line} (h : l ∈ online) : l.base ∈ rows ∧ l.cell = 10 ∧ l.dealt = false ∧ Scale l.scale := by
  have : ∀ l ∈ online, l.base ∈ rows ∧ l.cell = 10 ∧ l.dealt = false ∧ 2 ≤ l.scale ∧ l.scale ≤ 2 ^ 16 := by decide +kernel
  obtain ⟨a, b, c, d, e⟩ := this l h
  exact ⟨a, b, c, by exact_mod_cast d, by exact_mod_cast e⟩

theorem or_bit (l : List ℕ) (a p : ℕ) : (l.foldl (· ||| ·) a).testBit p ↔ a.testBit p ∨ ∃ G ∈ l, G.testBit p := by
  induction l generalizing a with
  | nil => simp
  | cons G l ih => simp [ih, or_assoc]
theorem setOf_bit (l : List ℕ) (p : ℕ) : (setOf l).testBit p ↔ p ∈ l := by
  have (a : ℕ) : (l.foldl (fun G p => G ||| 2 ^ p) a).testBit p ↔ a.testBit p ∨ p ∈ l := by
    induction l generalizing a with
    | nil => simp
    | cons q l ih => simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc, @eq_comm _ q]
  simpa [setOf] using this 0
theorem max_le (l : List ℕ) (a n : ℕ) : l.foldl max a ≤ n ↔ a ≤ n ∧ ∀ v ∈ l, v ≤ n := by
  induction l generalizing a with
  | nil => simp
  | cons G l ih => simp [ih, and_assoc]
theorem apart {G H : ℕ} (h : G &&& H = 0) {p} (a : G.testBit p) : H.testBit p = false := by
  have := congrArg (·.testBit p) h
  simpa [a] using this

namespace Plan
variable {x : Plan}
theorem Valid.line (h : x.Valid) : x.line ∈ allLines := mem_all.2 (h.imp And.left (Or.imp And.left And.left))
theorem Valid.fine (h : x.Valid) : x.line.Fine := fine_all _ h.line
theorem Valid.rowed (h : x.Valid) : 5 ≤ x.row.T ∧ x.row.T ≤ x.row.N ∧ x.row.N ≤ 25 ∧ x.row.T = 2 * x.row.f + 1 ∧ x.row.f + 1 ≤ x.row.active ∧
    x.row.active ≤ x.row.T := h.fine.1
theorem Valid.parted (h : x.Valid) : x.Parted := by
  rcases h with h | h | h
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · have k := ((fine_all _ (mem_all.2 (.inr (.inr h.1)))).2.2.2.1 (dealt_iff.2.2 _ h.1)).1
    simp [Parted, h.2.2.2.2.2.2.1, Line.count, k]
theorem Parted.lt (h : x.Parted) {G} (hG : G ∈ x.lists) : G < 2 ^ x.row.N := Nat.lt_pow_two_of_testBit _ fun p hp => by
  have := (or_bit x.lists 0 p).2
  rw [h.2.2.2.1 (List.ne_nil_of_mem hG), all] at this
  rw [Bool.eq_false_iff]
  intro t
  have := this (.inr ⟨G, hG, t⟩)
  simp at this; omega
theorem Parted.cover (h : x.Parted) (ne : x.lists ≠ []) {p} (hp : p < x.row.N) : ∃ G ∈ x.lists, G.testBit p := by
  have := (or_bit x.lists 0 p).1
  rw [h.2.2.2.1 ne, all] at this
  simpa using this (by simpa using hp)
theorem Parted.nodup (h : x.Parted) : x.lists.Nodup :=
  h.2.2.1.imp_of_mem fun {a b} ha _ e q => h.2.1 a ha (by rw [← e, ← q, Nat.and_self])
theorem Valid.lt64 (h : x.Valid) {G} (hG : G < 2 ^ x.row.N) : G < 2 ^ 64 := hG.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := h.rowed; omega))
theorem Valid.ne (h : x.Valid) (k : x.line.kind ≠ 0) : x.lists ≠ [] := by
  have := h.parted.1; have := h.fine.1
  intro e
  simp only [e, List.length_nil, Line.count, if_neg k] at *
  split at * <;> omega
/-- The lists of pairs and a triangle. -/
theorem Valid.triangle (h : x.Valid) (k : x.line.kind = 2) : ∃ l t a b c, x.lists = l ++ [t] ∧ members t = [a, b, c] ∧ a < b ∧ b < c ∧ c < x.row.N ∧
    ∀ G ∈ l, size G = 2 ∧ G &&& t = 0 := by
  obtain ⟨l, t, e⟩ := (List.eq_nil_or_concat' x.lists).resolve_left (h.ne (by omega))
  have s := h.parted.2.2.2.2 k
  have pw := h.parted.2.2.1
  rw [e, List.map_append] at s
  obtain ⟨s1, s2⟩ := List.append_inj' s rfl
  obtain ⟨a, b, c, m⟩ := List.length_eq_three.1 (show (members t).length = 3 from List.singleton_inj.1 s2)
  have so := members_sorted t
  rw [m] at so
  rw [e, List.pairwise_append] at pw
  refine ⟨l, t, a, b, c, e, m, by simp_all, by simp_all, lt_of_bit (h.parted.lt (G := t) (by simp [e])) (mem_members.1 (by simp [m])).2,
    fun G hG => ⟨List.eq_of_mem_replicate (s1 ▸ List.mem_map_of_mem hG), pw.2.2 G hG t (by simp)⟩⟩
theorem holders_triangle {l t a b c} (k : x.line.kind = 2) (e : x.lists = l ++ [t]) (m : members t = [a, b, c]) :
    x.holders = l ++ [2 ^ a + 2 ^ b, 2 ^ a + 2 ^ c, 2 ^ b + 2 ^ c] := by
  simp [holders, k, e, m, lex]

/-- The ranges of a valid plan. -/
structure Small (x : Plan) : Prop where
  row : 5 ≤ x.row.T ∧ x.row.T ≤ x.row.N ∧ x.row.N ≤ 25 ∧ x.row.T = 2 * x.row.f + 1 ∧ x.row.f + 1 ≤ x.row.active ∧ x.row.active ≤ x.row.T
  level : 1 ≤ x.widest ∧ x.widest ≤ x.level ∧ 2 ≤ x.level ∧ x.level ≤ x.row.N
  line : x.line ∈ online ∨ x.line ∈ aheadLines ∨ x.line ∈ dealtLines
  lists : x.lists.length = x.line.count ∧ ∀ G ∈ x.lists, G &&& x.all = G
  seeded : x.seeded.Nodup ∧ x.seeded.length ≤ 2 ^ 25 ∧ ∀ H ∈ x.seeded, H &&& x.all = H ∧ size H = x.level
  holders : x.holders.Nodup ∧ x.holders.length ≤ 2 ^ 25 ∧ ∀ G ∈ x.holders, G &&& x.all = G ∧ 0 < size G ∧ size G ≤ x.widest
theorem size_pair {a b : ℕ} (h : a < b) (hb : b < 64) : members (2 ^ a + 2 ^ b) = [a, b] :=
  List.Pairwise.eq_of_mem_iff (members_sorted _) (by simpa) fun p => by
    simp only [mem_members, pair_bit h.ne, List.mem_cons, List.not_mem_nil, or_false]; omega
theorem pair_lt {a b n : ℕ} (h : a < b) (hb : b < n) : 2 ^ a + 2 ^ b < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun p hp => by
  rw [Bool.eq_false_iff, Ne, pair_bit h.ne]; omega
theorem Valid.small (h : x.Valid) : x.Small := by
  obtain ⟨-, k2, -, kd, -⟩ := h.fine
  have r := h.rowed
  have P := h.parted
  have each : x.holders.Nodup ∧ ∀ G ∈ x.holders, G < 2 ^ x.row.N ∧ 0 < size G ∧ size G ≤ x.widest := by
    rcases (by omega : x.line.kind = 0 ∨ x.line.kind = 1 ∨ x.line.kind = 2) with k | k | k
    · simp only [holders, if_pos k]
      refine ⟨lex_nodup .., fun G hG => ?_⟩
      obtain ⟨a, b⟩ := (mem_lex_iff (by omega) ..).1 hG
      exact ⟨a, by rw [b, widest, if_pos k]; omega, b.le⟩
    · simp only [holders, widest, k, if_true, one_ne_zero, if_false]
      exact ⟨P.nodup, fun G hG => ⟨P.lt hG, size_pos (h.lt64 (P.lt hG)) (P.2.1 G hG), ((max_le ..).1 le_rfl).2 _ (List.mem_map_of_mem hG)⟩⟩
    · obtain ⟨l, t, a, b, c, e, m, ab, bc, cN, hl⟩ := h.triangle k
      have w : x.widest = 2 := by simp [widest, k]
      have tb (p) (hp : p ∈ [a, b, c]) : t.testBit p := (mem_members.1 (m ▸ hp)).2
      have nd := P.nodup
      rw [e] at nd
      constructor
      · have n3 := Rp.nodup' _ (m ▸ members_nodup t) 2
        rw [holders, if_neg (by omega), if_neg (by omega), e, List.dropLast_concat, List.getLast!_eq_getLast?_getD, List.getLast?_concat,
          Option.getD_some, m]
        refine (List.nodup_append.1 nd).1.append n3 fun G h1 h2 => ?_
        have no (u v) (hu : u ∈ [a, b, c]) (l : u ≠ v) : G ≠ 2 ^ u + 2 ^ v := fun q => by
          have := apart (hl G h1).2 (p := u) (q ▸ (pair_bit l u).2 (.inl rfl))
          rw [tb u hu] at this; cases this
        simp only [lex, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, add_zero, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with q | q | q
        exacts [no a b (by simp) ab.ne q, no a c (by simp) (ab.trans bc).ne q, no b c (by simp) bc.ne q]
      · rw [holders_triangle k e m, w]
        intro G hG
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
        rcases hG with q | rfl | rfl | rfl
        · exact ⟨P.lt (by simp [e, q]), by have := (hl G q).1; omega⟩
        · exact ⟨pair_lt ab (by omega), by rw [size, size_pair ab (by omega)]; simp⟩
        · exact ⟨pair_lt (ab.trans bc) cN, by rw [size, size_pair (ab.trans bc) (by omega)]; simp⟩
        · exact ⟨pair_lt bc cN, by rw [size, size_pair bc (by omega)]; simp⟩
  have wide : 1 ≤ x.widest ∧ x.widest ≤ x.row.N := by
    rcases (by omega : x.line.kind = 0 ∨ x.line.kind = 1 ∨ x.line.kind = 2) with k | k | k
    · simp only [widest, if_pos k]; omega
    · obtain ⟨G, hG⟩ := List.exists_mem_of_ne_nil _ (h.ne (by omega))
      have := each.2 G (by simpa [holders, k] using hG)
      refine ⟨by omega, ?_⟩
      simp only [widest, k, if_true, one_ne_zero, if_false]
      refine (max_le ..).2 ⟨by simp, fun v hv => ?_⟩
      obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hv
      exact size_le_of_lt (P.lt hH)
    · rw [widest, if_neg (by omega), if_neg (by omega)]; omega
  have sign : 2 ≤ (if x.line.dealt then x.receivers + 1 else x.row.T - x.row.f) ∧ (if x.line.dealt then x.receivers + 1 else x.row.T - x.row.f) ≤ x.row.N := by
    split
    · rename_i d
      have : x.row.f = 12 := (kd d).2
      rcases h with h | h | h
      · rw [dealt_iff.1 _ h.1] at d; cases d
      · rw [dealt_iff.2.1 _ h.1] at d; cases d
      · obtain ⟨-, -, _, _, -⟩ := h; omega
    · omega
  have p25 : 2 ^ x.row.N ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) r.2.2.1
  have sd (H) (hH : H ∈ x.seeded) := (mem_lex_iff (n := x.row.N) (by omega) ..).1 hH
  exact ⟨r, ⟨wide.1, le_max_left .., sign.1.trans (le_max_right ..), max_le_iff.2 ⟨wide.2, sign.2⟩⟩, mem_all.1 h.line,
    ⟨P.1, fun G hG => within_lt.2 (P.lt hG)⟩,
    ⟨lex_nodup .., (length_le_pow (lex_nodup ..) fun H hH => (sd H hH).1).trans p25, fun H hH => ⟨within_lt.2 (sd H hH).1, (sd H hH).2⟩⟩,
    each.1, (length_le_pow each.1 fun G hG => (each.2 G hG).1).trans p25, fun G hG => ⟨within_lt.2 (each.2 G hG).1, (each.2 G hG).2⟩⟩
end Plan

end Refine.PingoHelped
