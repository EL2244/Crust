import Sponge.ShortGraphA
import Sponge.FiveShortDef
import Sponge.FivePath
/-! SHAKE128 on one block: kinds of paths, and facts that hold for any rule. -/
namespace Threshold.Sponge.Five
open Threshold.Sponge.Sh
open Skel Classical
open E2E (Y)

theorem not128 : ∀ {p : List Bytes}, (∀ b ∈ p, Flat b) → is128 p = false
  | [], _ => rfl
  | b :: _, h => by
    show (b.getD 167 0 != 0) = false
    rw [(h b List.mem_cons_self).at (by decide)]; rfl
theorem meets_iff {n : St × List Bytes} {x : St} :
    (if is128 n.2 = true then decide (n.1 = x) else decide (wide n.1 = wide x)) = true ↔ meets n x := by
  unfold meets
  split <;> exact decide_eq_true_iff
theorem is128_nil : is128 [] = false := not128 nofun
theorem path_succ (d M i) : path (d, M, i) ++ [.replicate 168 0] = path (d, M, i + 1) := by
  show (_ ++ _) ++ _ = _ ++ _
  rw [List.append_assoc, ← List.replicate_succ']
theorem is128_more : ∀ {p : List Bytes}, is128 p = true → ∀ q, is128 (p ++ q) = true
  | [], h, _ => by rw [is128_nil] at h; cases h
  | _ :: _, h, _ => h
theorem blocks_flat5 {r : Nat} (hr : r ≤ 136) (n : Nat) (P : Bytes) (h : P.length = n * r) : ∀ b ∈ blocks r n P, Flat b := by
  induction n generalizing P with
  | zero => exact nofun
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have l : (P.take r).length = r := by rw [List.length_take]; omega
    refine List.forall_mem_cons.2 ⟨?_, ih _ (by rw [List.length_drop]; omega)⟩
    show (P.take r ++ List.replicate (168 - r) 0).drop 136 = _
    rw [List.drop_append, List.drop_eq_nil_of_le (show (P.take r).length ≤ 136 by omega), l, List.drop_replicate, List.nil_append,
      show 168 - r - (136 - r) = 32 by omega]
theorem path_flat {d : Dom} {M : Bytes} (hd : rate d M ≠ 168) (i) : ∀ b ∈ path (d, M, i), Flat b := fun b hb => by
  have r : rate d M ≤ 136 := by have := rate_cases d M; omega
  rcases List.mem_append.1 hb with k | k
  · exact blocks_flat5 r _ _ (padded_length d M) b k
  · rw [(List.mem_replicate.1 k).2]; decide +kernel
theorem path_short {M : Bytes} (h : M.length < 168) :
    ∃ B : Bytes, B.getD 167 0 ≠ 0 ∧ ∀ i, path (.shake128, M, i) = B :: .replicate i (.replicate 168 0) := by
  have r : rate .shake128 M = 168 := rate_168.2 ⟨rfl, h⟩
  have pd : padded .shake128 M = Keccak.pad 168 0x1F M := by rw [padded, if_neg fun k => Nat.not_le.2 h k.2]; rfl
  have e : (Keccak.pad 168 0x1F M).length / 168 = 1 := by rw [length_pad (s := 0x1F) (by decide) (by decide), Nat.div_eq_of_lt h]
  have b := (Sponge.guess_pad (r := 168) (.inr rfl) (s := 0x1F) (by decide) M 0).2.1
  rw [e] at b
  refine ⟨(Keccak.pad 168 0x1F M).take 168 ++ .replicate (168 - 168) 0, fun z => ?_, fun i => by simp only [path, r, pd, e, blocks]; rfl⟩
  generalize Keccak.pad 168 0x1F M = P at b z
  rw [if_pos (show ((blocks 168 1 P).getLastD []).getD 167 0 = 0 from z)] at b
  cases b
theorem is128_path {M : Bytes} (h : M.length < 168) (i : Nat) : is128 (path (.shake128, M, i)) = true := by
  obtain ⟨B, a, b⟩ := path_short h
  rw [b]
  exact bne_iff_ne.2 a
theorem parse_tall {q : List Bytes} {d M i} (h : is128 q = true) (e : parse q = some (d, M, i)) : d = .shake128 ∧ M.length < 168 :=
  rate_168.1 (Decidable.byContradiction fun k => by rw [← path_parse e, not128 (path_flat k i)] at h; cases h)
theorem meets_wide {n : St × List Bytes} {x : St} (h : meets n x) : wide n.1 = wide x := by
  unfold meets at h
  split at h
  · rw [h]
  · exact h

variable {next : Rule} {New : Test} {T : List (St × St)} {O : XQ → Y} {h : His}
theorem rate_pos (d : Dom) (M : Bytes) : 0 < rate d M := by have := rate_cases d M; omega
theorem mem_shows {n : St × List Bytes} {c} (hc : c ∈ shows n) : ∃ d M i k, parse n.2 = some (d, M, i) ∧ k < rate d M ∧
    c = ((d, M, rate d M * i + k), n.1 (.ofNat 200 k)) := by
  unfold shows at hc
  split at hc
  · rename_i d M i e
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact ⟨d, M, i, k, e, List.mem_range.1 hk, rfl⟩
  · cases hc
theorem asked_nodup {s : Sim} (hs : (s.nodes.map (·.2)).Nodup) : (s.asked5.map (·.1)).Nodup := by
  unfold Sim.asked5
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, (List.pairwise_map.1 hs).imp fun {n m} ne x hx y hy e => ne ?_⟩
  · unfold shows
    split
    · rw [List.pairwise_map]
      exact List.nodup_range.imp fun ne e => ne (by simpa using e)
    · exact .nil
  · obtain ⟨d, M, i, k, a, b, rfl⟩ := mem_shows hx
    obtain ⟨d', M', i', k', a', b', rfl⟩ := mem_shows hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have r := rate_pos d M
    have e1 : (rate d M * i + k) / rate d M = i := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b]; rfl
    have e2 : (rate d M * i' + k') / rate d M = i' := by rw [Nat.mul_add_div r, Nat.div_eq_of_lt b']; rfl
    obtain rfl : i = i' := by rw [← e1, e, e2]
    rw [← path_parse a, ← path_parse a']
theorem fits_agrees (h0 : (Sim.start T).asked5 = []) (hf : Fits next New T O h) : ∀ c ∈ (replay next T h).asked5, byteAt O c.1 = c.2 := by
  induction h with
  | nil => exact fun c hc => by rw [show replay next T [] = .start T from rfl, h0] at hc; cases hc
  | cons e h ih =>
    obtain ⟨p | p, a | a⟩ := e
    · exact ih hf.2
    · exact hf.elim
    · exact hf.elim
    · exact hf.2.2.1
theorem fits_left (hf : Fits next New T O h) {p a} (m : (.inl p, a) ∈ h) : a = .inl (O p) := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · rcases List.mem_cons.1 m with k | m
      · cases k; exact congrArg _ hf.1.symm
      · exact ih hf.2 m
    · exact hf.elim
    · exact hf.elim
    · exact ih hf.2.2.2 ((List.mem_cons.1 m).resolve_left nofun)
theorem fits_pair (hf : Fits next New T O h) {p a} (m : (.inr p, a) ∈ h) : ∃ b, a = .inr b ∧ pairOf p b ∈ (replay next T h).pairs := by
  induction h with
  | nil => cases m
  | cons e h ih =>
    obtain ⟨q | q, b | b⟩ := e
    · exact ih hf.2 ((List.mem_cons.1 m).resolve_left nofun)
    · exact hf.elim
    · exact hf.elim
    · rcases List.mem_cons.1 m with k | m
      · cases k
        refine ⟨b, rfl, ?_⟩
        cases e : (replay next T h).known p with
        | none => exact add_new b e
        | some c => exact add_pairs _ _ _ _ (hf.1 c e ▸ known_mem e)
      · obtain ⟨c, k1, k2⟩ := ih hf.2.2.2 m
        exact ⟨c, k1, add_pairs _ _ _ _ k2⟩
end Threshold.Sponge.Five
