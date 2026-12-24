import MoulinMajority.Counted.Kept.Proof.ShelfValueMid
open Cost Cost.Circuit MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Ans
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Kept.Gen
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Cost.Kept (Table value)
open Cost.Kept.Sound
open MoulinMajority.Counted.Programs.Ans (bit tail look)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN
open MoulinMajority.Counted.Forgery.Ans (four lowK highK heldK okP tieP headP hitP nameN restN dead)
variable {E : Library} {w : Kept.Table} {N S q k : Val} {a c m n s t y z : ℕ} {Λ : ℕ → ℕ}

theorem past_zero' : pastN y n = 0 ↔ y.size ≤ n := by rw [pastN, Nat.size_le, Nat.div_eq_zero_iff_lt (by positivity)]
theorem short_iff (ha : a.size = n) (hn : n ≤ 1088) : (y.size = n ∧ top y = a) ↔ y = a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h.2, top_short (by unfold blocks; omega)]
  · subst h; exact ⟨ha, top_short (by unfold blocks; omega)⟩
theorem grown_four {l r : ℕ} (hc : c.size ≤ 1088) (hs : s ≠ 0) (h : l + 2 ^ (1088 * n) * s = r) :
    grown 0 y l n (four t c (top y) s) = some (four t c y r) := by
  simp only [four, grown, headed_short hc, headed_top, stacked_num hs, h, Option.bind_eq_bind, Option.bind_some]
theorem lane_zero (hz : z ≠ 0) (h : Λ 0 + 2 ^ (1088 * m) * top z = z) :
    through S 0 y 0 m Λ w (.inr (18, pair (num 0) (pair (four t 0 (top y) (top z)) q))) = w (.inr (1, pair (four t 0 y z) q)) := by
  change (grown 0 y (Λ 0 / 2 ^ 0) m (four t 0 (top y) (top z))).bind _ = _
  rw [pow_zero, Nat.div_one, grown_four (Nat.zero_le _) (top_ne hz) h]; rfl
theorem lane_one {r : ℕ} (hc : c.size ≤ 1088) (hs : s ≠ 0) (h : Λ 1 / 2 ^ 1088 + 2 ^ (1088 * (m - 1)) * s = r) :
    through S 0 y 0 m Λ w (.inr (18, pair (num 1) (pair (four t c (top y) s) q))) = w (.inr (1, pair (four t c y r) q)) := by
  change (grown 0 y (Λ 1 / 2 ^ 1088) (m - 1) (four t c (top y) s)).bind _ = _
  rw [grown_four hc hs h]; rfl
theorem lane_read {r : ℕ} (hc : c.size ≤ 300) (hy : y.size ≤ 193) (hr : r.size ≤ 24801) (hs : s ≠ 0)
    (h : Λ 1 / 2 ^ 1088 + 2 ^ (1088 * (m - 1)) * s = r) : through S 0 y 0 m Λ w (.inr (17, pair (num 1) (pair (num c) (pair (num (top y)) (num s))))) =
      some (S.get (pair (num c) (pair (num y) (num r))).path) := by
  have b : blocks y = 0 := by unfold blocks; omega
  change ((if blocks 0 + blocks y = 0 then stacked (Λ 1 / 2 ^ 1088) (m - 1) _ else none).filter _).map _ = _
  rw [if_pos (by rw [b]; rfl), top_short b, stacked, stacked, stacked_num hs, h]
  have : (pair (num c) (pair (num y) (num r))).size ≤ keyBits := by simp only [Val.size, keyBits]; omega
  simp only [Option.map_some, Option.filter, this, decide_true, if_true]
theorem rest_size (h : z.size ≤ 25337) : (Forgery.Ans.restN z).size ≤ 24801 := by
  have := Ans.size_past z 536; unfold Forgery.Ans.restN Ans.pick; split_ifs; exacts [by decide, by omega]
theorem size_past_le (h : (pastN z m).size ≤ n) : z.size ≤ n + m := by
  have := Nat.size_le.1 h
  rw [pastN, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add] at this; exact Nat.size_le.2 this
theorem size_rest (h : (Forgery.Ans.restN z).size ≤ 24801) : z.size ≤ 25337 := by
  unfold Forgery.Ans.restN Ans.pick at h; split_ifs at h with e
  · have := past_zero'.1 e; omega
  · exact size_past_le h
theorem value_read {c : Code} {u X Y r : Val} (h : w (.inr (17, Y)) = some r) :
    value E w (.comp (.comp c (.pair .fst (.comp (.keep 17) .snd))) .snd) (pair u (pair X Y)) = value E w c (pair X r) := by
  simp only [value_comp, value_pair, value_fst, value_snd, value_keep, Option.bind_some, Option.map_some, fst_pair, snd_pair, h]
theorem value_end (hN : Ans.cells 300 N N) (hz : z ≠ 0) (h0 : Λ 0 + 2 ^ (1088 * m) * top z = z) (hs : s ≠ 0)
    (h1 : Λ 1 / 2 ^ 1088 + 2 ^ (1088 * (m - 1)) * s = Forgery.Ans.restN z) (ht : z.size = 1121 → s = pastN z 536) (hk : look N k = nameN N z (audits y)) :
    value E (through S 0 y 0 m Λ w) (.comp ending (.pair far mid)) (parts y.size z.size (top y) (top z) k (Forgery.Ans.headP z) s N) =
      answer 1 10241 10240 (¬ tieP y z (Forgery.Ans.headP z) ∧ okP N y z (audits y)) (okP N y z (audits y)) (S.get (heldK N y z (audits y)).path)
        (w (.inr (1, pair (lowK N y z (audits y)) (num 10240)))) (w (.inr (1, pair (highK N y z (audits y)) (num 268425216)))) := by
  have hc : (nameN N z (audits y) - 1).size ≤ 300 := (Nat.size_le_size (Nat.sub_le ..)).trans (Ans.look_eq hN _).2
  have hI : hitP N z (audits y) ↔ look N k ≠ 0 ∧ ¬ (y.size = 129 ∧ audits (top y)) ∧ Forgery.Ans.headP z := by
    rw [hk, short_iff (n := 129) (by decide +kernel) (by decide), hitP, Ans.live]; exact and_left_comm
  have hT : tieP y z (Forgery.Ans.headP z) ↔ y.size = 113 ∧ z.size = 1121 ∧ top y = 7249175142880567716409634230464365 ∧ Forgery.Ans.headP z ∧ tail (s % 2 ^ 584) Moulin.P := by
    have b : pastN z 1120 = 1 ↔ z.size = 1121 := by
      have h1 := @Nat.size_le z 1121; have h2 := @Nat.lt_size 1120 z
      unfold pastN; omega
    rw [tieP, b, ← short_iff (n := 113) (by decide +kernel) (by decide)]
    refine ⟨fun ⟨⟨p, p'⟩, h, e, r⟩ => ⟨p, e, p', h, ht e ▸ r⟩, fun ⟨p, e, p', h, r⟩ => ⟨⟨p, p'⟩, h, e, by rw [← ht e]; exact r⟩⟩
  have hi (q : Val) : through S 0 y 0 m Λ w (.inr (18, pair (Ans.bit (hitP N z (audits y)))
      (pair (if hitP N z (audits y) then four 8 (look N k - 1) (top y) s else four 4 0 (top y) (top z)) q))) =
      w (.inr (1, pair (highK N y z (audits y)) q)) := by
    unfold highK; rw [hk]; split_ifs with e
    · rw [bit_yes e, lane_one (by omega) hs h1]
    · rw [bit_no e, lane_zero hz h0]
  have lo (q : Val) : through S 0 y 0 m Λ w (.inr (18, pair (Ans.bit (¬ tieP y z (Forgery.Ans.headP z) ∧ hitP N z (audits y))) (pair (if tieP y z (Forgery.Ans.headP z) then
      four 2 0 (top y) (top z) else if hitP N z (audits y) then four 8 (look N k - 1) (top y) s else four 4 0 (top y) (top z)) q))) =
      w (.inr (1, pair (lowK N y z (audits y)) q)) := by
    unfold lowK; by_cases e : tieP y z (Forgery.Ans.headP z)
    · rw [if_pos e, if_pos e, bit_no fun p => p.1 e, lane_zero hz h0]
    · rw [if_neg e, if_neg e, ← hi, propext (and_iff_right e)]
  have ok : okP N y z (audits y) ↔ hitP N z (audits y) ∧ y.size ≤ 193 ∧ z.size ≤ 25337 := by
    rw [okP, dead, dead, past_zero', past_zero', and_true]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨size_rest, rest_size⟩
  rw [value_comp, value_pair, value_far, value_mid hN hI hT rfl, Option.bind_some, Option.map_some, Option.bind_some, value_ite, value_fst,
    Option.bind_some, fst_pair]
  have rd := fun ey ez => lane_read (S := S) (w := w) (y := y) hc ey (rest_size ez) hs h1
  rw [← hk] at rd
  generalize (if hitP N z (audits y) then four 8 (look N k - 1) (top y) s else four 4 0 (top y) (top z)) = K at *
  generalize (if tieP y z (Forgery.Ans.headP z) then four 2 0 (top y) (top z) else K) = K' at *
  by_cases e : y.size ≤ 193 ∧ z.size ≤ 25337
  · rw [show y.size - 193 + (z.size - 25337) = 0 by omega, if_pos rfl]
    rw [value_read (rd e.1 e.2), value_parts (by rfl) (by rfl)]
    simp only [value_comp, value_fst, value_snd, value_keep, Option.bind_some, fst_pair, snd_pair, lo, hi]
    rw [propext ok, and_iff_left e, heldK, cutN, cutN, Nat.mod_eq_of_lt (Nat.size_le.1 e.1), Nat.mod_eq_of_lt (Nat.size_le.1 (rest_size e.2)), hk]
  · have no : ¬ okP N y z (audits y) := fun p => e (ok.1 p).2
    rw [if_neg fun p => e (by have := num.inj p; omega), value_comp, value_snd, Option.bind_some, snd_pair, value_join, answer,
      if_neg fun p => no p.1.2, if_neg fun p => no p.1]
    simp only [value_comp, value_fst, value_snd, value_keep, Option.bind_some, fst_pair, snd_pair, lo, hi]
end MoulinMajority.Counted.Kept.Gen
