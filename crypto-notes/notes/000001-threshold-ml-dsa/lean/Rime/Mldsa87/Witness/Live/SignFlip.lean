import Rime.Mldsa87.Model.StampedSigning
import Rime.Witness.Live.SignFlip
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero)
open Rime.Live.Sign (flip_bit conj_neg take_const msgOf byte)
def turnOf (o : Out) (x : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if x.2 < 256 ∧ j.val ≤ x.2 then (update (update x.1 x.2 (x.1 j)) j
    (if (o (.ofNat _ ((x.2 - 196) / 8))).val.testBit ((x.2 - 196) % 8) then -1 else 1), x.2 + 1) else (x.1, x.2)
theorem turn_flip (o : Out) (c : ℕ → ℤ) (i : ℕ) (j : Fin 256) (hi : 196 ≤ i) :
    turnOf (Rime.Live.Sign.flip o) (-c, i) j = (-(turnOf o (c, i) j).1, (turnOf o (c, i) j).2) ∧ 196 ≤ (turnOf o (c, i) j).2 := by
  unfold turnOf
  by_cases t : i < 256 ∧ j.val ≤ i
  · rw [if_pos t, if_pos t]
    refine ⟨Prod.ext (funext fun n => ?_) rfl, Nat.le_succ_of_le hi⟩
    have e : (Fin.ofNat 256 ((i - 196) / 8)).val < 8 := by simp only [Fin.val_ofNat]; omega
    simp only [Rime.Live.Sign.flip, e, if_true, flip_bit _ _ (Nat.mod_lt _ (by decide : 0 < 8)), update_apply, Pi.neg_apply]
    split_ifs <;> simp_all
  · rw [if_neg t, if_neg t]; exact ⟨rfl, hi⟩
theorem fold_flip (o : Out) (l : List (Fin 256)) : ∀ (c : ℕ → ℤ) (i : ℕ), 196 ≤ i →
    (l.foldl (turnOf (Rime.Live.Sign.flip o)) (-c, i)).1 = -(l.foldl (turnOf o) (c, i)).1 := by
  induction l with
  | nil => intros; rfl
  | cons j l ih => intro c i hi; obtain ⟨e, b⟩ := turn_flip o c i j hi; simp only [List.foldl_cons, e]; exact ih _ _ b
theorem ball_flip (o : Out) : sampleInBall (Rime.Live.Sign.flip o) = -sampleInBall o := by
  have d : (List.ofFn (Rime.Live.Sign.flip o)).drop 8 = (List.ofFn o).drop 8 := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun i _ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn, Rime.Live.Sign.flip]; rw [if_neg (by omega)]
  funext k
  have := fold_flip o ((List.ofFn o).drop 8) (fun _ => 0) 196 le_rfl
  rw [show (-fun _ : ℕ => (0 : ℤ)) = fun _ => 0 from funext fun _ => neg_zero] at this
  have e (o' : Out) : sampleInBall o' k = (((List.ofFn o').drop 8).foldl (turnOf o') (fun _ => 0, 196)).1 k := by
    unfold sampleInBall; generalize (List.ofFn o').drop 8 = l; rfl
  rw [Pi.neg_apply, e, e, d, this]; rfl
theorem admissible_neg (filt : ℕ) (c : Challenge) : admissible filt (-c) = admissible filt c := by
  have this (m : Fin 256) : times (-c) (conj (-c)) m = times c (conj c) m := by
    simp only [times, conj_neg, Pi.neg_apply]; refine sum_congr rfl fun e _ => ?_; split <;> ring
  simp only [admissible, this, Pi.neg_apply, ne_eq, neg_eq_zero, abs_neg]
variable (o : Out) {filt : ℕ}
def ballOf (b : Fin 256) : Out := if b = 2 then Rime.Live.Sign.flip o else o
def chal (b : Fin 256) : Challenge := sampleInBall (ballOf o b)
theorem chal_admissible (h : admissible filt (sampleInBall o)) (b) : admissible filt (chal o b) = true := by
  unfold chal ballOf; split
  · rw [ball_flip, admissible_neg, h]
  · exact h
theorem chal_ne (a : admissible filt (sampleInBall o)) : chal o 1 ≠ chal o 2 := fun h => by
  simp only [chal, ballOf, if_true, ball_flip, show (1 : Fin 256) ≠ 2 by decide, if_false] at h
  have z : sampleInBall o = 0 := funext fun k => by have := congrFun h k; simp only [Pi.neg_apply] at this; simp; omega
  simp [admissible, z] at a
def hash (y : Bytes) : Out := if y.length = 64 then ballOf o (y.headD 0) else if y.length = 133 then fun _ => 2
  else if y.length = 1088 then fun _ => y.headD 0 else fun _ => 1
theorem w1_length (w) : (w1Encode w).length = 1024 := by rw [w1Encode_form, bitPack_length]
theorem key_length (k : PK) : k.encode.length = 2592 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
def const (b : Fin 256) : Dig := fun _ => b
theorem const_bytes (b) : (const b).bytes = List.replicate 64 b := List.ofFn_const ..
theorem hash_point (b : Fin 256) (w) : hash o ((const b).bytes ++ w1Encode w) = fun _ => b := by
  simp only [hash, const_bytes, List.length_append, List.length_replicate, w1_length]; rfl
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, ev g (H y) = hash o y)
include hf
theorem ev_mu (k : PK) (msg : Bytes) (h : 0 < msg.length) (h' : msg.length ≠ 1024) :
    ev g (muOf H k msg) = const (if msg.length = 69 then 2 else 1) := by
  have e : hash o k.encode = fun _ => 1 := by simp [hash, key_length]
  simp only [muOf, ev_bind, ev_pure, hf, e, take_const 64 (by decide)]
  unfold hash
  simp only [List.length_append, List.length_replicate]
  rw [if_neg (by omega)]
  split_ifs <;> first | omega | (funext i; simp [B.take, B.slice, const]; omega)
theorem ev_pick (a : admissible filt (sampleInBall o)) (b : Fin 256) (w) :
    ev g (pick H filt ((const b).bytes ++ w1Encode w)) = some ⟨(const b).bytes ++ w1Encode w, List.replicate 64 b, chal o b⟩ := by
  have e : hash o (List.replicate 64 b) = ballOf o b := rfl
  have c := chal_admissible o a b
  simp only [pick, ev_bind, ev_map, ev_pure, hf, hash_point, take_const 64 (by decide), e, challenge]
  rw [show sampleInBall (ballOf o b) = chal o b from rfl, if_pos c]; rfl
end Rime.Mldsa87.Live.Sign
