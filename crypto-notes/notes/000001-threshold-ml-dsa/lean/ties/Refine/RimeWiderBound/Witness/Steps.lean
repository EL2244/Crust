import Refine.RimeWider.Witness.Runs
import Refine.RimeWiderBound.Proof.Facts
/-! # In the specification, a bound session runs to a signature -/
noncomputable section
namespace Refine.RimeWider.Bound.Witness
open Classical RimeWider.Witness
open Common hiding part
open Rust (le)
open Fips204 (part)
open Rime (xorBytes)

theorem xorOver_zeros (S : Parties) (i n : ℕ) {f : ℕ → Bytes} (h : ∀ j ∈ (members S).erase i, f j = zeros n) :
    xorOver S i (zeros n) f = zeros n := by
  unfold xorOver
  generalize (members S).erase i = l at h
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, h a List.mem_cons_self, xor_zeros]; exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)
theorem value_same {S : Parties} {T j : ℕ} (hT : S.card = T) (h : j ∈ members S) (b : Bytes) : valueOf S (List.replicate T b) j = b :=
  AllLive.Tie.replicate_get _ _ _ (hT ▸ idx_lt (mem_members.1 h))
theorem word_back {S : Parties} (s : S ⊆ Finset.Icc 1 64) (x y : Bytes) : setOf (num (x ++ (le 8 (bitset S) ++ y)) x.length 8) = S := by
  rw [num, part, List.drop_left, List.take_left' (Rust.le_length ..), Rust.number_le,
    Nat.mod_eq_of_lt (show _ < 256 ^ 8 from bitset_lt s), setOf_bitset s]
variable {ρ : Row} (h : Calm ρ) {S : Parties} (hS : ρ.Quorum S)
def offered₀ (ρ : Row) (i : ℕ) : Offered := ⟨owner₀ ρ i, zeros 64, zeros 48⟩
def listed₀ (ρ : Row) (S : Parties) (i : ℕ) : Listed := ⟨committed₀ ρ i, S, zeros (48 * ρ.T)⟩
def lead₀ (ρ : Row) (S : Parties) (d : Option Desk) : Lead := ⟨zeros 64, ρ, S, zeros 16, zeros (48 * ρ.T), d, zeros 64⟩
theorem stands₀ {i n : ℕ} (hS : ρ.Quorum S) (hi : i ∈ S) (x y : Bytes) : Stands (signer₀ ρ i) (x ++ (zeros (n * ρ.T) ++ y)) x.length S (zeros n) := by
  have m : (members S).idxOf i < ρ.T := hS.1 ▸ idx_lt hi
  have : n * (members S).idxOf i + n ≤ n * ρ.T := Nat.mul_le_mul_left n m
  refine ⟨by simp [signer₀, group₀], hi, m, ?_⟩
  show part _ (x.length + (zeros n).length * (members S).idxOf i) (zeros n).length = _
  rw [List.length_replicate, part, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
    List.take_append_of_le_length (by simp; omega), List.take_replicate,
    Nat.min_eq_left (by omega)]
include h hS
theorem flag₁ (i : ℕ) : flag (toy ρ) (signer₀ ρ i) ((signer₀ ρ i).flag (toy ρ) (revealed₀ ρ S i)) (revealed₀ ρ S i)
    (zeros (48 * ρ.T) ++ zeros 32) = .ok (flagged₀ ρ S i, bitBytes ρ.K fun _ => true) := by
  have a : (zeros (48 * ρ.T) ++ zeros 32).take (48 * ρ.T) = zeros (48 * ρ.T) := List.take_left' List.length_replicate
  have b : (zeros (48 * ρ.T) ++ zeros 32).drop (48 * ρ.T) = zeros 32 := List.drop_left' List.length_replicate
  refine need_then (owns₀ i) (need_then (by simp; rfl) (need_then (b.trans (xorOver_zeros S _ 32 fun _ _ => H_mute ..).symm) ?_))
  show Signer.flag _ _ _ (List.take (48 * ρ.T) _) = _
  rw [a, flag₀ h hS]
theorem decides_at (h1 : 1 ∈ S) : Decides := by
  refine ⟨_, _, _, _, _, List.replicate 32 1, _, h.listed, hS, h1, List.length_replicate, flag₁ h hS 1, need_then (owns₀ 1) (need_then (by simp) ?_)⟩
  rw [Keys.need_neg fun k => ?_]
  · rfl
  · have b : (zeros (48 * ρ.T) ++ List.replicate 32 1).drop (48 * ρ.T) = List.replicate 32 1 := List.drop_left' List.length_replicate
    exact absurd ((b.symm.trans k).trans (xorOver_zeros S _ 32 fun _ _ => H_mute ..)) (by decide)
/-- With heads, at the toy functions: each member of S takes the five requests, and the coordinator makes them and a signature. -/
theorem headed (f₀ f₁ : Bytes) : ∃ (r : ℕ → ℕ → Bytes) (q₁ q₂ q₃ q₄ σ : Bytes) (d₁ d₂ d₃ d₄ d₅ : Desk),
    (∀ k < 5, ∀ j, (r k j).length ≤ 2 ^ 32 - 1) ∧
    Lead.offered (toy ρ) (group₀ ρ) S (zeros 16) ((members S).map (r 0)) = .ok (lead₀ ρ S none, q₁) ∧
    (lead₀ ρ S none).committed (toy ρ) (group₀ ρ) ((members S).map (r 1)) = .ok ((), lead₀ ρ S d₁) ∧
    (lead₀ ρ S d₁).reveal (toy ρ) (group₀ ρ) [] [] = .ok (q₂, lead₀ ρ S d₂) ∧
    (lead₀ ρ S d₂).revealed (toy ρ) (group₀ ρ) ((members S).map (r 2)) = .ok (List.replicate ρ.T q₃, lead₀ ρ S d₃) ∧
    (lead₀ ρ S d₃).flagged (toy ρ) (group₀ ρ) ((members S).map (r 3)) = .ok (some q₄, lead₀ ρ S d₄) ∧
    (lead₀ ρ S d₄).responded (toy ρ) (group₀ ρ) ((members S).map (r 4)) = .ok (some σ, lead₀ ρ S d₅) ∧
    ∀ i ∈ S, let a := signer₀ ρ i
      onOffer (toy ρ) a (Front.ask (toy ρ) a.g (zeros 16)) f₀ = .ok ((offered₀ ρ i, zeros 16), r 0 i) ∧
      onCommit (toy ρ) a (fun _ => True) (offered₀ ρ i, zeros 16) q₁ f₁ = .ok (.done ((listed₀ ρ S i, zeros 16), r 1 i)) ∧
      onReveal (toy ρ) a (listed₀ ρ S i, zeros 16) q₂ [] [] = .ok (.done (revealed₀ ρ S i, r 2 i)) ∧
      a.onFlag (toy ρ) (flag (toy ρ) a (a.flag (toy ρ) (revealed₀ ρ S i)) (revealed₀ ρ S i)) (revealed₀ ρ S i) q₃ =
        .ok (.done ((flagged₀ ρ S i, zeros 64), r 3 i)) ∧
      a.onRespond (toy ρ) (fun _ => True) (flagged₀ ρ S i, zeros 64) q₄ = .ok (.done (r 4 i)) := by
  obtain ⟨σ, d, last⟩ := responded₁ h hS
  have ⟨t3, tn, n64, _⟩ := (tame h.listed).sizes
  have s64 : S ⊆ Finset.Icc 1 64 := hS.2.trans (Finset.Icc_subset_Icc_right n64)
  have cT := hS.1
  have h16 (s j) : (head s j (zeros 16)).length = 19 := by rw [Heads.head_len, List.length_replicate]
  have h64 (s j) : (head s j (zeros 64)).length = 67 := by rw [Heads.head_len, List.length_replicate]
  have len {f : ℕ → Bytes} : ((members S).map f).length = S.card := by rw [List.length_map, members_length]
  have k := h.sizes.2.2.2
  have nb : (bitBytes ρ.K fun _ => true) ≠ [] := fun e => by
    have := congrArg List.length e
    rw [bitBytes, AllLive.Tie.bitsBytes_length, List.length_nil] at this; omega
  have same {x : Bytes} {f : ℕ → Bytes} (e : ∀ j ∈ members S, f j = x) : (members S).map f = List.replicate ρ.T x :=
    List.eq_replicate_iff.2 ⟨len.trans cT, fun y hy => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; exact e j hj⟩
  have gate' {l j} (hl : l ∈ (members S).erase j) (hj : j ∈ members S) :
      gateIn S (List.replicate ρ.T (zeros (48 + 32 * (ρ.T - 1)))) l j = zeros 32 := by
    have ⟨ne, hl⟩ := (Sets.members_nodup S).mem_erase_iff.1 hl
    have := List.idxOf_lt_length_of_mem ((Sets.members_nodup S).mem_erase_iff.2 ⟨ne.symm, hj⟩)
    rw [others_length (mem_members.1 hl)] at this
    rw [gateIn, value_same cT hl]; exact part_zeros (by omega)
  refine ⟨fun k j => [head 0 j (zeros 16) ++ zeros 48, head 1 j (zeros 16) ++ zeros (64 + (group₀ ρ).sumLen),
      head 2 j (zeros 64) ++ zeros (48 + 32 * (ρ.T - 1)), head 3 j (zeros 64) ++ bitBytes ρ.K fun _ => true,
      head 4 j (zeros 64) ++ zeros (3680 * 2)][k]!,
    head 1 0 (zeros 16) ++ (le 8 (bitset S) ++ zeros (48 * ρ.T)), head 2 0 (zeros 16) ++ (zeros (64 * ρ.T) ++ zeros (group₀ ρ).sumLen),
    head 3 0 (zeros 64) ++ zeros (48 * ρ.T) ++ zeros 32, head 4 0 (zeros 64) ++ ask₂, σ, desk₀ ρ S 1 (zeros 64) [] [] 0,
    desk₀ ρ S 2 mu₀ [] [] 0, desk₀ ρ S 3 mu₀ (zeros (48 * ρ.T)) [] 0, desk₀ ρ S 4 mu₀ (zeros (48 * ρ.T)) [pick₀ ρ, pick₀ ρ] ρ.K, d,
    fun k hk j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have k210 := (tame h.listed).session.2.2.2.2.2.2
    have sl : (group₀ ρ).sumLen ≤ 2 ^ 20 := by show 192 * ρ.bits * ρ.K ≤ _; rw [h.sizes.2.2.1]; omega
    interval_cases k
    · show (head 0 j _ ++ zeros _).length ≤ _; rw [List.length_append, h16 0 j, List.length_replicate]; omega
    · show (head 1 j _ ++ zeros _).length ≤ _; rw [List.length_append, h16 1 j, List.length_replicate]; omega
    · show (head 2 j _ ++ zeros _).length ≤ _; rw [List.length_append, h64 2 j, List.length_replicate]; omega
    · show (head 3 j _ ++ bitBytes _ _).length ≤ _; rw [List.length_append, h64 3 j, bitBytes, AllLive.Tie.bitsBytes_length]; omega
    · show (head 4 j _ ++ zeros _).length ≤ _; rw [List.length_append, h64 4 j, List.length_replicate]; omega
  · refine need_then ⟨hS, len.trans cT⟩ (ok_then (bodies_taken 0 S cT (zeros_ne (by omega)))
      (ok_then (RimeWider.Witness.blame_ok fun j hj => by rw [value_same cT hj]; rfl) ?_))
    rw [flatten_zeros, gid₀]; rfl
  · exact need_then ⟨rfl, gid₀ _, len⟩ (ok_then (bodies_taken 1 S cT (zeros_ne (by omega))) (ok_then (committed₁ hS) rfl))
  · refine must_then rfl (ok_then reveal₁ ?_)
    dsimp only
    rw [ssidOf, H_mute "bound-session"]; rfl
  · refine must_then rfl (need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 2 S cT (zeros_ne (by omega)))
      (ok_then (RimeWider.Witness.blame_ok fun j hj => by
        show (valueOf S _ j).length = 48 + 32 * (S.card - 1)
        rw [value_same cT hj, List.length_replicate, cT])
        (ok_then (a := (zeros (48 * ρ.T), desk₀ ρ S 3 mu₀ (zeros (48 * ρ.T)) [] 0)) ?_ ?_))))
    · show Except.mapError _ (Desk.revealed _ _ _ ((members S).map _)) = _
      rw [same (x := zeros 48) fun j hj => ?_, revealed₁ hS]
      · rfl
      · show xorOver S j (List.take 48 (valueOf S _ j)) _ = _
        rw [value_same cT hj, List.take_replicate, Nat.min_eq_left (by omega)]
        exact xorOver_zeros S j 48 fun _ _ => H_mute ..
    · show Except.ok ((members S).map _, _) = _
      rw [same fun j hj => congrArg (_ ++ ·) (xorOver_zeros S j 32 fun l hl => gate' hl hj)]; rfl
  · exact must_then rfl (need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 3 S cT nb) (ok_then (flagged₁ h hS) rfl)))
  · exact must_then rfl (need_then ⟨gid₀ _, rfl, len⟩ (ok_then (bodies_taken 4 S cT (zeros_ne (by omega))) (ok_then last rfl)))
  · have g : (((signer₀ ρ i).g.gid (toy ρ)).take 16).length = 16 := by rw [gid₀]; rfl
    refine need_then (by rw [Front.ask, List.length_append, g]; rfl) (need_then (List.take_left' g) ?_)
    rw [Front.ask, List.drop_left' g]
    simp only [offer, H_mute "offer", gid₀]; rfl
  · have s8 : setOf (num (le 8 (bitset S) ++ zeros (48 * ρ.T)) 0 8) = S := word_back s64 [] _
    have st := stands₀ (n := 48) hS hi (head 1 0 (zeros 16) ++ le 8 (bitset S)) []
    have s19 := word_back s64 (head 1 0 (zeros 16)) (zeros (48 * ρ.T))
    rw [List.append_nil, List.append_assoc, List.length_append, h16 1 0, Rust.le_length] at st
    rw [h16 1 0] at s19
    refine takes ⟨owns₀ i, s19.symm ▸ st⟩ (ok_then (a := (listed₀ ρ S i, zeros (64 + (group₀ ρ).sumLen))) ?_ rfl)
    have c := commit₀ h (i := i) []
    rw [show (signer₀ ρ i).commit (toy ρ) [] = commitOn (toy ρ) _ ⟨Group.gid (toy ρ) _, _, _⟩ ((toy ρ).H "token" _) from rfl,
      H_mute "token", gid₀] at c
    have dr : (le 8 (bitset S) ++ zeros (48 * ρ.T)).drop 8 = zeros (48 * ρ.T) := List.drop_left' (Rust.le_length ..)
    refine need_then (owns₀ i) (need_then (by simp) (need_then (s8.symm ▸ ⟨hS, hi, trivial⟩) (need_then (by simp; rfl) (need_then ?_ ?_))))
    · rw [s8, dr]; exact part_zeros (by have := idx_lt hi; show 48 * (members S).idxOf i + 48 ≤ _; omega)
    · rw [H_mute "bound-token", s8, dr]; exact ok_then c rfl
  · have st := stands₀ (n := 64) hS hi (head 2 0 (zeros 16)) (zeros (group₀ ρ).sumLen)
    rw [h16 2 0] at st
    refine takes ⟨owns₀ i, st⟩ (ok_then (a := (revealed₀ ρ S i, zeros (48 + 32 * (ρ.T - 1)))) ?_ rfl)
    have a : (zeros (64 * ρ.T) ++ zeros (group₀ ρ).sumLen).take (64 * ρ.T) = zeros (64 * ρ.T) := List.take_left' List.length_replicate
    have b : (zeros (64 * ρ.T) ++ zeros (group₀ ρ).sumLen).drop (64 * ρ.T) = zeros (group₀ ρ).sumLen := List.drop_left' List.length_replicate
    refine need_then (owns₀ i) (need_then (by simp; rfl) (need_then ?_ (ok_then (mu_empty _) ?_)))
    · show Group.digestOf S (List.take (64 * ρ.T) _) i = _
      rw [a, ← cT, digestOf_zeros hi]; rfl
    · show Except.ok (Revealed.mk _ _ _ (ssidOf ..) (List.take (64 * ρ.T) _) (List.drop (64 * ρ.T) _), covered _ _ (zeros 48) S (ssidOf ..)) = _
      rw [a, b, ssidOf, H_mute "bound-session", covered, xorOver_zeros S _ 48 fun _ _ => by rw [cover, H_mute "cover"]]
      simp only [gate, H_mute "gate", flatMap_const]
      rw [others_length (show (signer₀ ρ i).i ∈ S from hi), cT, ← List.replicate_add]; rfl
  · rw [List.append_assoc]
    exact takes (owns₀ i) (ok_then (flag₁ h hS i) rfl)
  · exact respond_taken _ _ _ _ _ _ (respond₀ h)
end Refine.RimeWider.Bound.Witness
