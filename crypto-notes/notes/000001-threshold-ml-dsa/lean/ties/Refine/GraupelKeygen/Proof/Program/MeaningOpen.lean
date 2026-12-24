import Refine.GraupelKeygen.Statement.Meaning
import Refine.GraupelKeygen.Proof.Program.Lines
/-! # True openings exist for any values of the places -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Mean
open Classical _root_.Moulin Finset Refine.MoulinUnaided Layout
open _root_.MoulinUnaided.Box (root unity cubeRoot)

/-- V and W agree on the squares of sources and on the lines ls. -/
structure Same (ls : List Line) (V W : ℕ → Fp) : Prop where
  sq : ∀ a, Source a → sq V a = sq W a
  told : ∀ l ∈ ls, ∀ i < l.len, told V l i = told W l i

section Maps
variable {x y : ℕ → Val} {i N : ℕ}
theorem ntt_same (e : ∀ n < 256 * N, x n = y n) (hi : i < 256 * N) : ntt x i = ntt y i :=
  sum_congr rfl fun j hj => by rw [e _ (by have := mem_range.1 hj; omega)]
theorem intt_same (e : ∀ n, x n = y n) : intt x = intt y := by rw [funext e]
theorem small_same (e : ∀ n < 256 * 60, x n = y n) (i) : smallPoints x i = smallPoints y i :=
  sum_congr rfl fun j hj => by rw [ntt_same e (by have := mem_range.1 hj; omega)]
theorem main_same (e : ∀ n < 256 * 240, x n = y n) (i) : mainPoints x i = mainPoints y i :=
  sum_congr rfl fun j hj => congrArg _ (sum_congr rfl fun a ha => by
    rw [ntt_same e (by have := mem_range.1 hj; have := mem_range.1 ha; omega)])
theorem fromSmall_same (e : ∀ n < 30464, x n = y n) : fromSmall x = fromSmall y :=
  intt_same fun n => sum_congr rfl fun k hk => by rw [e _ (by have := mem_range.1 hk; omega)]
theorem fromMain_same (e : ∀ n < 121856, x n = y n) : fromMain x = fromMain y :=
  intt_same fun n => sum_congr rfl fun r hr => congrArg _ (sum_congr rfl fun k hk => by
    rw [e _ (by have := mem_range.1 hk; have := mem_range.1 hr; omega)])
end Maps

variable {ls : List Line} {V W : ℕ → Fp} (h : Same ls V W) {l : Line} {i j k c : ℕ}
include h
theorem Same.bit {a : ℕ} (s : Source a) : bit V a = bit W a := by rw [Program.bit, Program.bit, h.sq a s]
theorem Same.square (m : l ∈ ls) (hi : i < l.len) : square V l i = square W l i := by
  simp only [Program.square, h.told l m i hi]
theorem Same.times {t : ℕ} (m : l ∈ ls) (hi : 2 * i + 1 < l.len) : times V l t i = times W l t i := by
  simp only [Program.times, h.told l m _ hi, h.told l m (2 * i) (by omega)]
theorem Same.half {f n : ℕ} (hk : f + n + k < 163464) : half V f n k = half W f n k := by
  rw [Program.half, Program.half, h.bit (.inr ⟨f + k, by omega, rfl⟩), h.bit (.inr ⟨f + n + k, hk, rfl⟩)]
theorem Same.sk (hk : k < 61440) : ∀ s ≤ 3, (∀ j < s, .thin j ∈ ls) → sk V s k = sk W s k
  | 0, _, _ => h.half (by omega)
  | s + 1, hs, m => by
    simp only [Program.sk, Same.sk hk s (by omega) fun j hj => m j (by omega), h.told _ (m s (by omega)) k hk,
      h.sq _ (.inl ⟨159360 + 61440 * s + k, by omega, by omega, rfl⟩)]
theorem Same.okey (hk : k < 15360) : okey V k = okey W k := h.half (by omega)
theorem Same.lockKey (hk : k < 4800) : lockKey V k = lockKey W k := h.half (by omega)
theorem Same.spread (hj : j < 5) (hi : i < 15360) : spread V j i = spread W j i := by
  unfold Program.spread
  split_ifs
  exacts [h.lockKey (by omega), rfl]
theorem Same.lockOk (m : .lock j ∈ ls) : lockOk V j = lockOk W j :=
  fromSmall_same fun n hn => h.times m (show _ < 60928 by omega)
theorem Same.skSquare (m : .points ∈ ls) : skSquare V = skSquare W := fromMain_same fun n hn => h.square m hn
theorem Same.cube (m : .trits ∈ ls) (hi : i < 5632) : cube V i = cube W i := by simp only [Program.cube, h.told _ m i hi]
theorem Same.trit (m : .cubes ∈ ls) (hi : i < 5632) : trit V i = trit W i := by simp only [Program.trit, h.told _ m i hi]
theorem Same.signing (m : .cubes ∈ ls) (hi : i < 2816) : signing V i = signing W i := by
  rw [Program.signing, Program.signing, h.trit m (by omega), h.trit m (by omega)]
theorem Same.gram (m : .mirror ∈ ls) : gram V = gram W := intt_same fun n => sum_congr rfl fun b hb => by
  have := mem_range.1 hb
  exact congrArg _ (h.times m (show _ < 2816 by split <;> omega))
theorem Same.bitOf (hc : c < 6) (hj : j < 44) : bitOf V c j = bitOf W c j := h.bit (.inr ⟨_, by omega, rfl⟩)
theorem Same.pair (hc : c < 6) (m : .pairs c ∈ ls) (hi : i < 22) : pair V c i = pair W c i := by
  rw [Program.pair, Program.pair, both, both, h.square m hi, h.bitOf hc (by omega), h.bitOf hc (show 2 * i < 44 by omega)]
theorem Same.digits (hc : c < 6) (m : .pairs c ∈ ls) (k) : digits V c k = digits W c k :=
  List.map_congr_left fun i hi => by
    have hi : i < 22 := by simpa using hi
    simp only [h.pair hc m hi, h.bitOf hc (show 2 * i + 1 < 44 by omega), h.bitOf hc (show 2 * i < 44 by omega)]
theorem Same.join (m : l ∈ ls) : ∀ (x : List (Val × Val)) (i : ℕ), i + x.length ≤ l.len + 1 → join V l i x = join W l i x
  | [], _, _ => rfl
  | [_], _, _ => by simp [Program.join]
  | x :: y :: rest, i, hi => by
    simp only [List.length_cons] at hi
    rw [Program.join, Program.join, Same.join m rest (i + 2) (by omega)]
    by_cases e : rest = []
    · simp only [if_pos e, both, h.square m (show i < l.len by omega)]
    · have := List.length_pos_iff.2 e
      simp only [if_neg e, both, h.square m (show i < l.len by omega), h.square m (show i + 1 < l.len by omega)]
omit h in
theorem join_len (V l) : ∀ (x : List (Val × Val)) (i : ℕ), (join V l i x).length = (x.length + 1) / 2
  | [], _ => rfl
  | [_], _ => by simp [join]
  | _ :: _ :: rest, i => by rw [join, List.length_cons, join_len V l rest]; simp only [List.length_cons]; omega
omit h in
theorem segments_len (V L c) {x : List (Val × Val)} (hx : x.length = 22) : ∀ r ≤ 5, (segments V L c x r).length = joins r + 1
  | 0, _ => hx
  | r + 1, hr => by
    rw [segments, join_len, segments_len V L c hx r (by omega)]
    obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    all_goals rfl
theorem Same.segments {L : ℕ → Line} {n : ℕ} (hc : c < n) (len : ∀ r, (L r).len = n * joins r) {x : List (Val × Val)}
    (hx : x.length = 22) : ∀ r ≤ 5, (∀ j < r, L j ∈ ls) → segments V L c x r = segments W L c x r
  | 0, _, _ => rfl
  | r + 1, hr, m => by
    have : joins r * (c + 1) ≤ joins r * n := Nat.mul_le_mul_left _ hc
    rw [Nat.mul_succ, Nat.mul_comm _ n] at this
    rw [Program.segments, Program.segments, Same.segments hc len hx r (by omega) fun j hj => m j (by omega),
      h.join (m r (by omega)) _ _ (by rw [segments_len W L c hx r (by omega), len]; omega)]
theorem Same.ranges (hc : c < 6) (p : .pairs c ∈ ls) {r : ℕ} (hr : r ≤ 5) (m : ∀ j < r, .range j ∈ ls) : ranges V c r = ranges W c r := by
  rw [Program.ranges, Program.ranges, h.digits hc p]
  exact h.segments hc (fun _ => rfl) (by simp [Program.digits]) r hr m
theorem Same.chosen (m : .good ∈ ls) (x) : chosen V x = chosen W x := by
  rw [Program.chosen, Program.chosen, goods, goods, List.filter_congr fun c hc => by rw [h.told _ m c (List.mem_range.1 hc)]]
omit h in
theorem chosen_lt (V x) : chosen V x < 6 := by
  rw [chosen, List.getD_eq_getElem?_getD]
  rcases e : (goods V)[x]? with _ | c
  · decide
  · exact List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? e))
theorem Same.tested (a : .mirror ∈ ls) (b : .norm ∈ ls) (d : .squares ∈ ls) (x) : tested V x = tested W x := by
  rw [Program.tested, Program.tested, h.gram a, sum_congr (s₁ := range 61440) rfl fun i hi => h.square b (mem_range.1 hi),
    sum_congr (s₁ := range 127) rfl fun i hi => h.square d (mem_range.1 hi)]
theorem Same.ends {e : ℕ} (he : e < 4) (p : ∀ c < 6, .pairs c ∈ ls) (g : .good ∈ ls) (o : .masked ∈ ls) {r : ℕ} (hr : r ≤ 5)
    (m : ∀ j < r, .ends j ∈ ls) : ends V e r = ends W e r := by
  simp only [Program.ends, h.chosen g, h.told _ o (e / 2) (show _ < 2 by omega), h.digits (chosen_lt W _) (p _ (chosen_lt W _))]
  exact h.segments he (fun _ => rfl) (by simp [Program.digits]) r hr m
theorem Same.passes {x : ℕ} (hx : x < 2) (p : ∀ c < 6, .pairs c ∈ ls) (g : .good ∈ ls) (o : .masked ∈ ls) (m : ∀ j < 5, .ends j ∈ ls) :
    passes V x = passes W x := by
  rw [Program.passes, Program.passes, h.ends (by omega) p g o le_rfl m, h.ends (by omega) p g o le_rfl m, h.told _ o x hx]

/-- The lines that the values of a line read. -/
def Reads (ls : List Line) : Line → Prop
  | .links | .trits => True
  | .thin r => r ≤ 3 ∧ ∀ j < r, .thin j ∈ ls
  | .tie f c => f + c ≤ 61440 ∧ (∀ j < 3, .thin j ∈ ls) ∨ 61440 ≤ f ∧ f + c ≤ 122880 ∧ .points ∈ ls ∨ 122880 ≤ f ∧ f + c ≤ 143040 ∨
      143040 ≤ f ∧ f + c ≤ 219840 ∧ (∀ j < 5, .lock j ∈ ls) ∨ 219840 ≤ f ∧ f + c ≤ 222656 ∧ .cubes ∈ ls ∨
      222656 ≤ f ∧ f + c ≤ 222784 ∧ .mirror ∈ ls ∨
      222784 ≤ f ∧ f + c ≤ 222786 ∧ (∀ c < 6, .pairs c ∈ ls) ∧ .good ∈ ls ∧ .masked ∈ ls ∧ ∀ j < 5, .ends j ∈ ls
  | .lock j => j < 5
  | .pairs c => c < 6
  | .cubes => .trits ∈ ls
  | .range r => r < 5 ∧ (∀ c < 6, .pairs c ∈ ls) ∧ ∀ j < r, .range j ∈ ls
  | .mirror => .cubes ∈ ls
  | .points => ∀ j < 3, .thin j ∈ ls
  | .squares => .mirror ∈ ls
  | .norm => .points ∈ ls
  | .good => (∀ c < 6, .pairs c ∈ ls) ∧ ∀ j < 5, .range j ∈ ls
  | .masked => .mirror ∈ ls ∧ .norm ∈ ls ∧ .squares ∈ ls ∧ .good ∈ ls
  | .ends r => r < 5 ∧ (∀ c < 6, .pairs c ∈ ls) ∧ .good ∈ ls ∧ .masked ∈ ls ∧ ∀ j < r, .ends j ∈ ls
omit h in
instance (ls : List Line) (l : Line) : Decidable (Reads ls l) := by cases l <;> unfold Reads <;> infer_instance
omit h in
theorem reads : ∀ n < 18, ∀ l ∈ rounds n, Reads (before n) l := by decide +kernel
omit h in
theorem div_joins {r n : ℕ} (hi : i < n * joins r) : i / joins r < n := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)
theorem Same.value (r : Reads ls l) (hi : i < l.len) : value V l i = value W l i := by
  cases l <;> simp only [Program.value, Line.len, Reads] at r hi ⊢
  case thin => exact h.sk hi _ r.1 r.2
  case tie f c =>
    unfold secret
    rcases r with r | r | r | r | r | r | r <;> split_ifs <;> first | omega | skip
    · exact h.sk ‹_› 3 le_rfl r.2
    · rw [h.skSquare r.2.2]
    · exact h.okey (by omega)
    · exact h.lockKey (by omega)
    · rw [h.lockOk (r.2.2 _ (by omega))]
    · exact h.signing r.2.2 (by omega)
    · rw [h.gram r.2.2]
    · exact h.passes (by omega) r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
  case lock =>
    refine small_same (fun n hn => ?_) _
    split_ifs
    exacts [h.spread r hn, h.okey hn]
  case pairs => rw [h.bitOf r (by omega), h.bitOf r (show 2 * i < 44 by omega)]
  case cubes => exact h.cube r hi
  case range => rw [h.ranges (div_joins hi) (r.2.1 _ (div_joins hi)) r.1.le r.2.2]
  case mirror => exact ntt_same (N := 11) (fun n hn => h.signing r hn) (by split <;> omega)
  case points => exact main_same (fun n hn => h.sk hn 3 le_rfl r) _
  case squares => rw [h.gram r]
  case norm => rw [h.skSquare r]
  case good => rw [h.ranges hi (r.1 _ hi) le_rfl r.2]
  case masked =>
    rw [h.tested r.1 r.2.1 r.2.2.1, h.chosen r.2.2.2, sum_congr rfl fun j hj => by rw [h.bitOf (chosen_lt W _) (mem_range.1 hj)]]
  case ends => rw [h.ends (div_joins hi) r.2.1 r.2.2.1 r.2.2.2.1 r.1.le r.2.2.2.2]
omit h

/-- The true values that have come before round n + 4. -/
def came (τ : ℕ → Fp) : ℕ → List Fp
  | 0 => Layout.shown.map τ
  | n + 1 => came τ n ++ (forms ((came τ n).getD · 0) (rounds (n + 4))).map (· τ)
theorem came_prefix (τ) {m n : ℕ} (h : m ≤ n) : came τ m <+: came τ n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)
theorem came_length (τ) : ∀ n, (came τ n).length = Layout.shown.length + total (before (n + 4))
  | 0 => by simp [came, before, total]
  | n + 1 => by
    rw [came, List.length_append, List.length_map, forms_length, came_length τ n, show n + 1 + 4 = n + 4 + 1 by omega,
      before_succ (n := n + 4) (by omega)]
    simp only [total, List.map_append, List.sum_append, Nat.add_assoc]
theorem came_same (τ) {n : ℕ} (hn : n ≤ 14) : Same (before (n + 4)) ((came τ n).getD · 0) ((came τ 14).getD · 0) := by
  have e (i) (hi : i < Layout.shown.length + total (before (n + 4))) : (came τ n).getD i 0 = (came τ 14).getD i 0 := by
    obtain ⟨t, ht⟩ := came_prefix τ hn
    rw [← ht, List.getD_append _ _ _ _ (by rwa [came_length])]
  refine ⟨fun a s => e _ ?_, fun l hl i hi => e _ ?_⟩
  · have := (List.getElem?_eq_some_iff.1 (source_shown s)).1; omega
  · have := start_le (before_prefix (n := n + 4) (by omega)) hl; omega
theorem came_eq (τ) : ∀ n ≤ 14, came τ n = (Layout.shown.map cell ++ forms ((came τ 14).getD · 0) (before (n + 4))).map (· τ)
  | 0, _ => by simp [came, before, forms, cell]
  | n + 1, hn => by
    have e : forms ((came τ n).getD · 0) (rounds (n + 4)) = forms ((came τ 14).getD · 0) (rounds (n + 4)) :=
      List.flatMap_congr fun l hl => List.map_congr_left fun i hi => by
        rw [(came_same τ (by omega)).value (reads _ (by omega) l hl) (List.mem_range.1 hi)]
    rw [came, e, show n + 1 + 4 = n + 4 + 1 by omega, before_succ (n := n + 4) (by omega)]
    conv_lhs => rw [came_eq τ n (by omega)]
    simp only [forms, List.flatMap_append, List.map_append, List.append_assoc]
theorem exists_openings (τ : ℕ → Fp) :
    ∃ V : ℕ → Fp, ∀ i f, (Layout.shown.map cell ++ forms V order)[i]? = some f → V i = f τ := by
  refine ⟨((came τ 14).getD · 0), fun i f e => ?_⟩
  have a := congrArg (·[i]?) (came_eq τ 14 le_rfl)
  rw [show before (14 + 4) = order from before_last] at a
  simp only [List.getElem?_map, e, Option.map_some] at a
  simp only [List.getD_eq_getElem?_getD, a, Option.getD_some]
end Refine.GraupelKeygen.Program.Mean
