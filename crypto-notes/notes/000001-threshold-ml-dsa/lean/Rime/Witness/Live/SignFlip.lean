import Rime.Witness.Live.SignBase
import Shared.Games.Ring.CodeRime
noncomputable section
namespace Rime.Live.Sign
open Classical Function Common Shared.Games.Lifted Finset
open Shared.Games Shared.GamesRime
def flip (o : Out) : Out := fun i => if i.val < 8 then ⟨255 - (o i).val, by omega⟩ else o i
theorem flip_bit (x : Fin 256) (b : ℕ) (hb : b < 8) : (255 - x.val).testBit b = !x.val.testBit b := by
  have : ∀ x : Fin 256, ∀ b : Fin 8, (255 - x.val).testBit b = !x.val.testBit b := by decide +kernel
  exact this x ⟨b, hb⟩
def turnOf (o : Out) (x : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if x.2 < 256 ∧ j.val ≤ x.2 then (update (update x.1 x.2 (x.1 j)) j
    (if (o (.ofNat _ ((x.2 - 207) / 8))).val.testBit ((x.2 - 207) % 8) then -1 else 1), x.2 + 1) else (x.1, x.2)
theorem turn_flip (o : Out) (c : ℕ → ℤ) (i : ℕ) (j : Fin 256) (hi : 207 ≤ i) :
    turnOf (flip o) (-c, i) j = (-(turnOf o (c, i) j).1, (turnOf o (c, i) j).2) ∧ 207 ≤ (turnOf o (c, i) j).2 := by
  unfold turnOf
  by_cases t : i < 256 ∧ j.val ≤ i
  · rw [if_pos t, if_pos t]
    refine ⟨Prod.ext (funext fun n => ?_) rfl, Nat.le_succ_of_le hi⟩
    have e : (Fin.ofNat 256 ((i - 207) / 8)).val < 8 := by simp only [Fin.val_ofNat]; omega
    simp only [flip, e, if_true, flip_bit _ _ (Nat.mod_lt _ (by decide : 0 < 8)), update_apply, Pi.neg_apply]
    split_ifs <;> simp_all
  · rw [if_neg t, if_neg t]; exact ⟨rfl, hi⟩
theorem fold_flip (o : Out) (l : List (Fin 256)) : ∀ (c : ℕ → ℤ) (i : ℕ), 207 ≤ i →
    (l.foldl (turnOf (flip o)) (-c, i)).1 = -(l.foldl (turnOf o) (c, i)).1 := by
  induction l with
  | nil => intros; rfl
  | cons j l ih => intro c i hi; obtain ⟨e, b⟩ := turn_flip o c i j hi; simp only [List.foldl_cons, e]; exact ih _ _ b
theorem ball_flip (o : Out) : sampleInBall (flip o) = -sampleInBall o := by
  have d : (List.ofFn (flip o)).drop 8 = (List.ofFn o).drop 8 := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun i _ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn, flip]; rw [if_neg (by omega)]
  funext k
  have := fold_flip o ((List.ofFn o).drop 8) (fun _ => 0) 207 le_rfl
  rw [show (-fun _ : ℕ => (0 : ℤ)) = fun _ => 0 from funext fun _ => neg_zero] at this
  have e (o' : Out) : sampleInBall o' k = (((List.ofFn o').drop 8).foldl (turnOf o') (fun _ => 0, 207)).1 k := by
    unfold sampleInBall; generalize (List.ofFn o').drop 8 = l; rfl
  rw [Pi.neg_apply, e, e, d, this]; rfl
theorem conj_neg (c : Challenge) : conj (-c) = -conj c := by funext m; simp only [conj, Pi.neg_apply]; split <;> rfl
theorem admissible_neg (c : Challenge) : admissible (-c) = admissible c := by
  have this (m : Fin 256) : times (-c) (conj (-c)) m = times c (conj c) m := by
    simp only [times, conj_neg, Pi.neg_apply]; refine sum_congr rfl fun e _ => ?_; split <;> ring
  simp only [admissible, this, Pi.neg_apply, ne_eq, neg_eq_zero, abs_neg]
theorem choose_some (hidden t C) {c : Challenge} (h : admissible c = true) : ∃ j, choose hidden t C (fun _ => c) = some j := by
  simp only [choose, h, List.filter_true]; exact ⟨_, rfl⟩
def ballOf (b : Fin 256) : Out := if b = 2 then flip fine else fine
def chal (b : Fin 256) : Challenge := sampleInBall (ballOf b)
theorem chal_admissible (b) : admissible (chal b) = true := by
  unfold chal ballOf; split
  · rw [ball_flip, admissible_neg, fine_admissible]
  · exact fine_admissible
theorem chal_ne : chal 1 ≠ chal 2 := fun h => by
  have a := fine_admissible
  simp only [chal, ballOf, if_true, ball_flip, show (1 : Fin 256) ≠ 2 by decide, if_false] at h
  have z : sampleInBall fine = 0 := funext fun k => by have := congrFun h k; simp only [Pi.neg_apply] at this; simp; omega
  simp [admissible, z] at a
def hash (y : Bytes) : Out := if y.length = 48 then ballOf (y.headD 0) else if y.length = 67 then fun _ => 2
  else if y.length = 832 then fun _ => y.headD 0 else fun _ => 1
theorem take_const (m : ℕ) (h : m ≤ 256) (b : Fin 256) : take m (fun _ => b) = List.replicate m b := by
  rw [take, List.ofFn_const, List.take_replicate, min_eq_left h]
def msgOf (b : Bool) : Bytes := if b then [0] else []
def byte (b : Bool) : Fin 256 := if b then 2 else 1
theorem hash_point (b : Fin 256) (w) : hash (List.replicate 64 b ++ w1Encode w) = fun _ => b := by
  have l : (w1Encode w).length = 768 := encodings.1 w
  simp only [hash, List.length_append, List.length_replicate, l]; rfl
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, ev g (H y) = hash y)
include hf
theorem ev_mu (k : PK) (b) : ev g (digest H k (format [] (msgOf b))) = List.replicate 64 (byte b) := by
  have l : k.encode.length = 1952 := encodings.2.2.1 k
  have e : hash k.encode = fun _ => 1 := by simp [hash, l]
  simp only [digest, ev_bind, ev_pure, hf, e, take_const 64 (by decide)]
  cases b <;> simp [hash, format, msgOf, byte, take_const, -List.reduceReplicate]
theorem ev_pick (A t hidden W) (b : Fin 256) : ∃ w, ev g (steer H A t hidden (List.replicate 64 b) W) =
    some ⟨List.replicate 64 b ++ w1Encode w, List.replicate 48 b, chal b⟩ := by
  obtain ⟨j, hj⟩ := choose_some hidden t (cells A hidden W) (chal_admissible b)
  have e : sampleInBall (hash (List.replicate 48 b)) = chal b := rfl
  exact ⟨_, by simp only [steer, ev_bind, ev_each, ev_map, ev_pure, hf, hash_point, take_const 48 (by decide), e, hj,
    Option.map_some]; rfl⟩
end Rime.Live.Sign
