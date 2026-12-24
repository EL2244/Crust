import Refine.GlazeLasting.Statement.Complete
import Refine.GlazeJoined.Witness.Verdicts
/-! # Both verifiers of the merged block accept some proof -/
noncomputable section
namespace Refine.GlazeLasting.Witness
open Rust Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (F Flow Hash)
open Glaze.Argument (Reads many bits many_of sample_of matrix_zero)
open GlazeJoined (Soft Sent softs readF readB readN Ended Works counted narrow withMask matrixRow short zeros)
open GlazeJoined.Witness (Blank softs_of soft_of step_le pointFlow placeFlow distinct_of short_zero fold_some blank_zeros word word_lt)
open Argue Merged

abbrev chosen : Hash := GlazeJoined.Witness.plain
variable {W L : ℕ} {S : Sizes W L} {B : Bytes} {a b : ℕ}
theorem front_blank (hp : S.points = 5) (h : Blank B a b) (n : ℕ) (hn : n = 44 * S.degree * S.mixes + 32 + 44 * (S.points * (S.columns - S.mixes)) +
    44 * (S.points * S.layers * S.positions)) (hb : a + n ≤ b) (pairs off laws T) :
    ∃ e v m T', checkFront chosen S pairs off laws label T B (some a) = some (some (e, v, m, T', some (a + n))) := by
  obtain ⟨e, he⟩ : ∃ e, points S pointFlow = some e := by
    have := GlazeJoined.Witness.points_drawn narrow.block (by decide)
    unfold points; rw [hp]; exact this
  have r1 := softs_of (readF B S.degree) (44 * S.degree) _ S.mixes a fun i hi => h.elements _ _ (by omega) (by have := step_le (w := 44 * S.degree) hi; omega)
  obtain ⟨u, hu⟩ : ∃ u, u = 44 * S.degree * S.mixes := ⟨_, rfl⟩
  rw [← hu] at r1 hn
  have r2 := h.number 32 (a + u) (by omega) (by omega)
  have r3 := h.elements (S.points * (S.columns - S.mixes)) (a + u + 32) (by omega) (by omega)
  have r4 := h.elements (S.points * S.layers * S.positions) (a + u + 32 + 44 * (S.points * (S.columns - S.mixes))) (by omega) (by omega)
  have w1 : Works pointFlow 8 := by unfold Works; decide
  have c1 : ∀ T n, counted chosen label T "glaze-joined/points" n = pointFlow := fun _ _ => by rw [counted, chosen, GlazeJoined.Witness.plain, if_pos rfl]
  rw [show a + u + 32 + 44 * (S.points * (S.columns - S.mixes)) + 44 * (S.points * S.layers * S.positions) = a + n by omega] at r4
  exact ⟨_, _, _, _, by simp only [checkFront, r1, r2, r3, r4, c1, w1, he, not_true, if_false, Option.map_some]; rfl⟩
theorem back_blank (h : Blank B a b) (P : List ℕ) (k : ℕ) (hk : (wanted L P).length = k) (n : ℕ) (hn : n = 44 * (S.positions * (S.layers * W)) + 8 * S.hash * k)
    (hb : a + n ≤ b) (leads : ∀ Z : Bytes, (List.range L).foldlM (fun s _ => Glaze.Argument.climb (fun _ _ => Z) s.1 s.2)
      (P.zipIdx.map (fun x => (x.1, Z)), .replicate k Z) = some ([(0, Z)], [])) (ctx test γ e v m) :
    checkBack chosen S ctx (zeros S.hash) test γ e v m P B (some a) = some (k, some (a + n)) := by
  have r6 := h.elements (S.positions * (S.layers * W)) a le_rfl (by omega)
  have r7 := softs_of (readB B S.hash) (8 * S.hash) _ k (a + 44 * (S.positions * (S.layers * W))) fun i hi =>
    h.octets _ _ (by omega) (by have := step_le (w := 8 * S.hash) hi; omega)
  have lf : ∀ p x, treeLeaf chosen S ctx p x = zeros S.hash := fun _ _ => short_zero _ _ (by decide) (by decide) _
  have nd : treeNode chosen S = fun _ _ => zeros S.hash := by funext _ _; exact short_zero _ _ (by decide) (by decide) _
  simp only [checkBack, hk, r6, r7, lf, nd, leads, if_true, List.length_replicate, hn, add_assoc]
theorem mixes_zero (s G m) : ∃ γ, Merged.combined chosen S s G m = some γ := by
  rw [Merged.combined, combinations, Glaze.Argument.challenges, chosen, GlazeJoined.Witness.plain, if_neg (by decide), if_neg (by decide), matrix_zero]
  exact ⟨_, rfl⟩
theorem test_zero (T) : ∃ G, testMatrix chosen T = some G := by
  have row : ∀ a, ∃ x, matrixRow 0 a = some (x, a + 1028) := fun a => by
    have z : ∀ i, number (read 0 i 4) = 0 := fun _ => by simp [Mldsa.read, number, Nat.ofDigits]
    simp only [matrixRow, z, Nat.zero_div, Nat.ofNat_pos, if_true, Option.elim_some, Option.map_some]
    exact fold_some _ _ _ _
  choose x hx using row
  rw [testMatrix, Glaze.Argument.challenges, chosen, GlazeJoined.Witness.plain, if_neg (by decide), if_neg (by decide),
    many_of _ 1028 (fun i => x (0 + 1028 * i)) _ 0 fun i _ => by rw [hx, mul_add, mul_one, add_assoc]]
  exact ⟨_, rfl⟩
/-- The entries from bit k on, where z begins at bit a, and the zeros around them. -/
theorem entries_read (k e : ℕ) (ha : a = k + 44 * 264 + 8 * 32 + 44 * 70) (hB : number B = word a 70) (l0 : k + 22839 ≤ e) (l1 : e ≤ 8 * B.length) (root test) :
    Blank B 0 a ∧ Blank B (a + 26 * 70) e ∧ number B / 2 ^ e = 0 ∧
      ∃ m : Sent, readEntries B root test (some k) = (m, some (k + 22839)) ∧ m.root = root ∧ m.z = .replicate 70 0 := by
  have top : ∀ j, a + 26 * 70 ≤ j → number B / 2 ^ j = 0 := fun j hj =>
    Nat.div_eq_of_lt (hB ▸ (word_lt a _).trans_le (Nat.pow_le_pow_right (by norm_num) hj))
  have h0 : Blank B 0 a := fun k w _ h => by
    rw [bits, if_pos (by omega), hB, word, show a = a - k - w + w + k by omega, pow_add, pow_add, ← mul_assoc, ← mul_assoc,
      Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left]
  have h1 : Blank B (a + 26 * 70) e := fun k w h h' => by rw [bits, if_pos (by omega), top k h]; rfl
  have z := softs_of ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26 : Soft ℤ) 26 0 70 a fun i hi => by
    have : bits B 26 (a + 26 * i) = some (2 ^ 25, a + 26 * i + 26) := by
      rw [bits, if_pos (by omega), hB, word, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), pow_mul,
        Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by norm_num) _ (by simp), List.drop_replicate, show 70 - i = 70 - i - 1 + 1 by omega,
        List.replicate_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by norm_num)]
    show StateT.map _ _ _ = _
    simp only [StateT.map, readN, soft_of this, bind, pure]; norm_num
  have r3 := h0.elements 264 k (by omega) (by omega)
  have r4 := h0.octets 32 (k + 44 * 264) (by omega) (by omega)
  have r5 := h0.elements 70 (k + 44 * 264 + 8 * 32) (by omega) (by omega)
  rw [← ha] at r5
  have r6 := h1.elements 133 (a + 26 * 70) le_rfl (by omega)
  have r7 := softs_of (readN B 1) 1 0 215 (a + 26 * 70 + 44 * 133) fun i hi => h1.number _ _ (by omega) (by omega)
  rw [show a + 26 * 70 + 44 * 133 + 1 * 215 = k + 22839 by omega] at r7
  exact ⟨h0, h1, top e (by omega), _, by simp only [readEntries, bind, StateT.bind, pure, StateT.pure, r3, r4, r5, z, r6, r7]; rfl, rfl, rfl⟩
theorem word_bytes (a n : ℕ) (h : a + 26 * 70 ≤ 8 * n) : number (le n (word a 70)) = word a 70 ∧ number (le n (word a 70) ++ [0]) = word a 70 := by
  have v : number (le n (word a 70)) = word a 70 := by
    rw [number_le, Nat.mod_eq_of_lt]
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
    exact (word_lt ..).trans_le (Nat.pow_le_pow_right (by norm_num) h)
  exact ⟨v, Eq.trans (by simp [number, Nat.ofDigits_append]) v⟩
theorem soft_bind {α β : Type} {x : Soft α} {f : α → Soft β} {s a s'} (h : x s = (a, s')) : (x >>= f) s = f a s' := by
  simp only [bind, StateT.bind, h]

attribute [local irreducible] readEntries checkFront checkBack Merged.combined testMatrix opening closing word
theorem plain_verdict (s : Input) (hs : s.Formed) (hB : number B = word 57224 70) (l1 : 192983 ≤ 8 * B.length) (l2 : B.length ≤ 33147) :
    ∃ y, verify chosen s B = some (if 24123 = B.length then some y else none) := by
  obtain ⟨h0, h1, top, m, hm, m1, m2⟩ := entries_read (a := 57224) 42272 192983 rfl hB (by omega) l1 (zeros 48) (.replicate 952 0)
  have r1 := h0.octets 48 0 le_rfl (by omega)
  have r2 := h0.elements 952 (0 + 8 * 48) (by omega) (by omega)
  obtain ⟨G, hG⟩ := test_zero (withMask (opening chosen plain s m) m.masked)
  obtain ⟨γ, hγ⟩ := mixes_zero (S := plain) s G m
  have sub (k : ℕ) (hk : 57224 + 26 * 70 ≤ k) : Blank B k 192983 := fun j w h => h1 j w (by omega)
  obtain ⟨e, v, x, T, r3⟩ := front_blank (S := plain) rfl (sub 65111 (by omega)) 53932 (by decide +kernel) (by omega) (pairs 84) (offsets 25 m) γ (closing chosen plain s m)
  have r4 := (sub _ (by omega)).number 32 (65111 + 53932) le_rfl (by omega)
  obtain ⟨δ, t⟩ : ∃ δ, testChallenge chosen plain s.context (zeros 48) = some δ := by
    rw [testChallenge, chosen, GlazeJoined.Witness.plain, if_neg (by decide), if_neg (by decide), matrix_zero]; exact ⟨_, rfl⟩
  have r5 := back_blank (S := plain) (sub (65111 + 53932 + 32) (by omega)) (List.range 21) 12 (by decide +kernel) 73908 (by decide +kernel) (by omega)
    (fun _ => rfl) s.context m.test δ e v x
  have w2 : Works placeFlow 14 := by unfold Works; decide
  have c2 : ∀ T n, counted chosen label T "glaze-joined/positions" n = placeFlow := fun _ _ => by
    rw [counted, chosen, GlazeJoined.Witness.plain, if_neg (by decide), if_pos rfl]
  have pl : positions plain placeFlow = some (List.range 21) := GlazeJoined.Witness.places_drawn narrow.block (by decide)
  replace r5 : checkBack chosen plain s.context (zeros 48) m.test δ e v x (List.range 21) B (some (65111 + 53932 + 32)) = some (12, some 192983) := r5
  rw [verify, if_neg (by simp [hs]; omega)]
  rw [soft_bind r1, soft_bind r2, show 0 + 8 * 48 + 44 * 952 = 42272 from rfl, hm]
  dsimp only
  rw [if_neg (by rw [m2]; decide), hG]
  simp only [Option.bind_some, hγ, check, bind, m1, show 42272 + 22839 = 65111 from rfl, r3, r4, c2, w2, pl, t, r5, not_true, if_false, Option.map_some, pure,
    Option.mem_def, Option.some.injEq, exists_eq_left', Ended, top]
  exact ⟨_, if_congr (by simp [top]) rfl rfl⟩
theorem tossed_of (s : Input) (hs : s.Formed) (n : ℕ) (hn : 8217 ≤ n) (δ) {A : Bytes} (lA : A.length = 8772) (hA : number A = word 14952 70) :
    ∃ y, verifyTossed chosen s (zeros 48) δ (List.range 11) (A ++ zeros n) = some (if 8217 = n then some y else none) := by
  obtain ⟨z1, z2⟩ := blank_zeros n
  obtain ⟨-, h1, top, m, hm, -, m2⟩ := entries_read (a := 14952) 0 70171 rfl hA (by omega) (by omega) (zeros 48) (.replicate 540 0)
  have r2 := z1.elements 540 0 le_rfl (by omega)
  obtain ⟨G, hG⟩ := test_zero (withMask (opening chosen tossed s m) m.masked)
  obtain ⟨γ, hγ⟩ := mixes_zero (S := tossed) s G m
  obtain ⟨e, v, x, T, r3⟩ := front_blank (S := tossed) (a := 0 + 22839) rfl (fun j w h => h1 j w (by omega)) 47332 (by decide +kernel) (by omega) (pairs 81)
    (offsets 26 m) γ (closing chosen tossed s m)
  have r5 := back_blank (S := tossed) (a := 0 + 44 * 540) (fun j w _ => z1 j w (by omega)) (List.range 11) 11 (by decide +kernel) 41976 (by decide +kernel) (by omega)
    (fun _ => rfl) s.context (.replicate 540 0) δ e v x
  replace r5 : checkBack chosen tossed s.context (zeros 48) (.replicate 540 0) δ e v x (List.range 11) (zeros n) (some (0 + 44 * 540)) = some (11, some 65736) := r5
  rw [verifyTossed, if_neg (by simp [hs, lA]), List.take_left' lA, List.drop_left' lA]
  simp only [r2, hm]
  rw [if_neg (by rw [m2]; decide), hG]
  simp only [bind, Option.bind_some, hγ, r3, r5, pure, Option.mem_def, Option.some.injEq, exists_eq_left', Ended, show 0 + 22839 + 47332 = 70171 from rfl, top, z2]
  exact ⟨_, if_congr (by simp [zeros, lA]) rfl rfl⟩
theorem tossed_verdict (s : Input) (hs : s.Formed) (n : ℕ) (hn : 8217 ≤ n) (δ) :
    ∃ y, verifyTossed chosen s (zeros 48) δ (List.range 11) (le 8772 (word 14952 70) ++ zeros n) = some (if 8217 = n then some y else none) :=
  tossed_of s hs n hn δ (by simp) (word_bytes 14952 8772 (by omega)).1

theorem accepts : Relation.Accepts := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 257 * 257 := ⟨_, rfl⟩
  let s : Input := ⟨[], [], 0, ⟨1, 0, 1, 0, 1, 1⟩, Vector.replicate _ 0, .replicate n 0, (0, 0), 0, 0, 0⟩
  have hs : s.Formed := ⟨List.length_replicate.trans hn, by simp [s]⟩
  obtain ⟨v1, v2⟩ := word_bytes 57224 24123 (by omega)
  obtain ⟨y, hy⟩ := plain_verdict s hs v1 (by simp) (by simp)
  obtain ⟨_, hy'⟩ := plain_verdict s hs v2 (by simp) (by simp)
  obtain ⟨u, hu⟩ := tossed_verdict s hs 8217 le_rfl (.replicate 12 (.replicate 93 0))
  obtain ⟨_, hu'⟩ := tossed_verdict s hs (8217 + 1) (by omega) (.replicate 12 (.replicate 93 0))
  refine ⟨chosen, ⟨s, _, y, by rw [hy, if_pos (by simp)], by rw [hy', if_neg (by simp)]⟩, s, zeros 48, .replicate 12 (.replicate 93 0), List.range 11,
    le 8772 (word 14952 70) ++ zeros 8217, u, ⟨List.length_replicate, fun _ m => by rw [List.eq_of_mem_replicate m, List.length_replicate]⟩, by unfold Relation.Rising; decide +kernel,
    by rw [hu, if_pos rfl], ?_⟩
  rw [List.append_assoc, show zeros 8217 ++ [0] = zeros (8217 + 1) from List.replicate_succ'.symm, hu', if_neg (by omega)]

end Refine.GlazeLasting.Witness
