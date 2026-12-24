import Caller.Hashes
import Caller.Base
import Lang.Logic
import Lang.ArraysMore
import Lang.Words
/-! From contracts of entries to Answers, and lemmas on strings. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller

/-- The strings of a call on arrays. -/
abbrev args (pub inp msg priv coins : Vec) : Args := ⟨pub.toList, inp.toList, msg.toList, priv.toList, coins.toList⟩
/-- The events tr are those that Answers asks for, where may can turn public and r is the reply. -/
def Said (pub : Vec) (may : List Bytes) (r : Option (Bytes × Bytes)) (tr : Events) : Prop :=
  ∃ shown out sec, shown <+: may ∧ tr = shown.map .reveal ++ [.commit (pub.toList, []), .reply out sec] ∧
    match r with
    | some r => (out, sec) = r
    | none => sec = [] ∧ ∃ c ≥ 16, out = [c]
/-- Arrays of bytes, shorter than 2^32. -/
structure Fine (pub inp msg priv coins : Vec) : Prop where
  (bp : Bnd pub 256) (bi : Bnd inp 256) (bm : Bnd msg 256) (bs : Bnd priv 256) (bc : Bnd coins 256)
  (lp : pub.size < 2 ^ 32) (li : inp.size < 2 ^ 32) (lm : msg.size < 2 ^ 32) (ls : priv.size < 2 ^ 32) (lc : coins.size < 2 ^ 32)

theorem answers_of {p : Proc} {may : Args → List Bytes} {f : Args → Option (Bytes × Bytes)}
    (hf : ∀ a b c d e g : Nat, p.head.fits 0 [a, b, c, d, e, g] = true)
    (h : ∀ O pub inp msg priv coins, Fine pub inp msg priv coins → p.Gives O [pub, #[], inp, msg, priv, coins]
      (Said pub (may (args pub inp msg priv coins)) (f (args pub inp msg priv coins)))) : Answers p may f := by
  intro O ⟨a, b, c, d, e⟩ ok
  have k : ∀ l ∈ [a, b, c, d, e], Bnd l.toArray 256 ∧ l.toArray.size < 2 ^ 32 := fun l hl =>
    ⟨Bnd.toArray (by decide) (ok l hl).2, by simpa using (ok l hl).1⟩
  simp only [List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := k
  obtain ⟨s, o, t, h1, h2, h3⟩ := Proc.Gives.marks (ins := [a, [], b, c, d, e]) (hf ..)
    (h O a.toArray b.toArray c.toArray d.toArray e.toArray ⟨k1.1, k2.1, k3.1, k4.1, k5.1, k1.2, k2.2, k3.2, k4.2, k5.2⟩)
  refine ⟨s, o, t, h1, h2, ?_⟩
  rw [show args a.toArray b.toArray c.toArray d.toArray e.toArray = ⟨a, b, c, d, e⟩ from rfl] at h3
  revert h3; cases f ⟨a, b, c, d, e⟩ <;> exact id
theorem Said.yes {pub : Vec} {may shown : List Bytes} {r : Option (Bytes × Bytes)} {out sec : Bytes} {tr : Events} (hs : shown <+: may)
    (hr : r = some (out, sec)) (ht : tr = shown.map .reveal ++ [.commit (pub.toList, []), .reply out sec]) : Said pub may r tr :=
  ⟨shown, out, sec, hs, ht, by subst hr; rfl⟩
theorem Said.no {pub : Vec} {may shown : List Bytes} {r : Option (Bytes × Bytes)} {out : Bytes} {c : Nat} {tr : Events} (hs : shown <+: may)
    (hr : r = none) (hc : 16 ≤ c) (ho : out = [c]) (ht : tr = shown.map .reveal ++ [.commit (pub.toList, []), .reply out []]) : Said pub may r tr :=
  ⟨shown, out, [], hs, ht, by subst hr; exact ⟨rfl, c, hc, ho⟩⟩

variable {a b : Vec} {o n i v : Nat} {l m : Bytes}
theorem cut_toList : cut a.toList o n = (slice a o n).toList := toList_slice.symm
theorem take_toList : a.toList.take n = (slice a 0 n).toList := toList_slice_zero.symm
theorem drop_toList : a.toList.drop o = (slice a o (a.size - o)).toList := by
  rw [toList_slice, List.take_of_length_le (by simp)]
theorem vec_eq : a = b ↔ a.toList = b.toList := Array.toList_inj.symm
theorem length_cut (h : o + n ≤ l.length) : (cut l o n).length = n := by simp [cut]; omega
theorem cut_cut {p k : Nat} (h : p + k ≤ n) : cut (cut l o n) p k = cut l (o + p) k := by
  simp only [cut, List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
theorem getD_cut (h : i < n) : (cut l o n).getD i 0 = l.getD (o + i) 0 := by
  simp [cut, List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem cut_drop : cut (l.drop o) i n = cut l (o + i) n := by simp [cut]
theorem cut_take {k : Nat} (h : o + n ≤ k) : cut (l.take k) o n = cut l o n := by
  simp only [cut, List.drop_take, List.take_take]; congr 1; omega
theorem cut_zero : cut l 0 n = l.take n := rfl
/-- The first byte of an array. -/
theorem slice_one (h : o < a.size) : (slice a o 1).toList = [rd a o] := by rw [toList_slice_map (by omega)]; rfl
theorem slice_wr_one (h : o < a.size) : (slice (wr a o v) o 1).toList = [v] := by rw [slice_one (by simpa), rd_wr_same h]
/-- An array is its first byte and the rest. -/
theorem toList_cons (h : a.size = n + 1) : a.toList = rd a 0 :: (slice a 1 n).toList := by
  rw [toList_split (n := 1) (m := n) (by omega), slice_one (by omega)]; rfl
theorem slice_cons (h : o < a.size) : (slice a o (n + 1)).toList = rd a o :: (slice a (o + 1) n).toList := by
  rw [Nat.add_comm n, toList_slice_add, slice_one h]; rfl
theorem bnd_of_mem (h : ∀ x ∈ a.toList, x < 256) : Bnd a 256 := by simpa using Bnd.toArray (l := a.toList) (by decide) h

theorem num_append : num (l ++ m) = num l + 256 ^ l.length * num m := by
  induction l with
  | nil => simp [num]
  | cons x l ih =>
    have : num (x :: l ++ m) = x + 256 * num (l ++ m) := rfl
    rw [this, ih, show num (x :: l) = x + 256 * num l from rfl, List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_comm _ 256, Nat.mul_assoc, Nat.add_assoc]
theorem num_lt (h : ∀ x ∈ l, x < 256) : num l < 256 ^ l.length := by
  induction l with
  | nil => simp [num]
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    rw [show num (x :: l) = x + 256 * num l from rfl, List.length_cons, Nat.pow_succ]; omega
theorem length_le {x : Nat} : (le n x).length = n := by simp [le]
theorem le_succ {x : Nat} : le (n + 1) x = x % 256 :: le n (x / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
  congr 1; refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.pow_succ]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem le_num (h : ∀ x ∈ l, x < 256) : le l.length (num l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := h x List.mem_cons_self
    rw [List.length_cons, le_succ, show num (x :: l) = x + 256 * num l from rfl, show (x + 256 * num l) / 256 = num l by omega,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), show (x + 256 * num l) % 256 = x by omega]
theorem num_le {x : Nat} (h : x < 256 ^ n) : num (le n x) = x := by
  induction n generalizing x with
  | zero => simp at h; subst h; rfl
  | succ n ih =>
    rw [le_succ, show ∀ y t, num (y :: t) = y + 256 * num t from fun _ _ => rfl, ih (by rw [Nat.pow_succ] at h; omega)]; omega
theorem length_sha3 : (sha3 l).length = 64 := by simp [sha3]
theorem length_digest : (digest l).length = 64 := by simp [digest]
theorem length_hmac : (hmac l m).length = 64 := by unfold hmac; exact (OnLists.length_nats _).trans Vector.length_toList
theorem length_closing {k : Option Bytes} : (closing k l).length = 64 := by cases k <;> exact length_sha3
theorem length_hex : (hex l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [hex, List.flatMap_cons, List.length_append, List.length_map, List.length_cons, List.length_nil] at ih ⊢; omega
theorem length_keys : (keys l n).length = n := by simp [keys]
theorem guard_pos {p : Prop} [Decidable p] (h : p) : (guard p : Option Unit) = some () := if_pos h
theorem guard_neg {p : Prop} [Decidable p] (h : ¬ p) : (guard p : Option Unit) = none := if_neg h
end Threshold.CCode
