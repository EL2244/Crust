import Mathlib.Data.ZMod.Basic
import Standards.Fips202.Lemmas
/-! The sponge of FIPS 202 on strings over the field of two elements. -/
namespace Fips202
open Standards Standards.Fips202
abbrev Str := List (ZMod 2)
def str (X : Bits) : Str := X.map fun b => if b then 1 else 0
/-- Algorithm 9, pad10*1. -/
def pad101 (x m : ℕ) : Str := if h : x = 0 then [1, 1] else str (@pad10s1 x ⟨h⟩ m)
/-- The padded input, cut into blocks of r bits. -/
def blocks (r : ℕ) (N : Str) : List Str :=
  let P := N ++ pad101 r N.length
  (List.range (P.length / r)).map fun i => (P.drop (i * r)).take r
/-- A function on strings of b bits, on a state of w ≥ b bits whose further bits become zero. -/
def onState (b w : ℕ) (f : Str → Str) (S : Vector Bool w) : Vector Bool w :=
  .ofFn fun i => ((f (str (S.toList.take b))).take b).getD i 0 = 1
/-- Algorithm 8, SPONGE[f, pad10*1, r](N, d), for f on strings of b bits.
The algorithm needs r < b.  At r = b it runs on a state with one more bit, which stays zero. -/
def sponge (b r : ℕ) (f : Str → Str) (N : Str) (d : ℕ) : Str :=
  if h : 0 < r ∧ r ≤ b then
    str (SPONGE (onState b (max b (r + 1)) f) pad10s1 r (N.map (· = 1)) d ⟨h.1, by omega⟩).toList
  else []

/-- The same as a loop over lists. -/
def Fast.sponge (b r : ℕ) (f : Str → Str) (N : Str) (d : ℕ) : Str :=
  let S := (blocks r N).foldl (fun S P => f (List.zipWith (· + ·) S (P ++ List.replicate (b - r) 0))) (List.replicate b 0)
  ((List.range ((d + r - 1) / r)).flatMap fun i => (f^[i] S).take r).take d

theorem pad101_eq (x m : ℕ) : pad101 x m = 1 :: List.replicate ((-(m : ℤ) - 2) % x).toNat 0 ++ [1] := by
  unfold pad101; split
  · simp [*]
  · simp [str, pad10s1]
theorem str_bits (N : Str) : str (N.map (· = 1)) = N := by
  have : ∀ a : ZMod 2, (if decide (a = 1) then 1 else 0) = a := by decide
  simp only [str, List.map_map, Function.comp_def, this, List.map_id']

theorem sponge_eq_fast {b r : ℕ} (r0 : 0 < r) (h : r ≤ b) {f : Str → Str} (hf : ∀ S, (f S).length = b) (N : Str) (d : ℕ) :
    sponge b r f N d = Fast.sponge b r f N d := by
  have : NeZero r := ⟨by omega⟩
  rw [sponge, dif_pos ⟨r0, h⟩]; conv_rhs => rw [← str_bits N]
  generalize N.map (· = 1 : _ → Bool) = N
  suffices ∀ w (hr : 0 < r ∧ r < w), b ≤ w →
      str (SPONGE (onState b w f) pad10s1 r N d hr).toList = Fast.sponge b r f (str N) d from this _ _ (le_max_left ..)
  intro w hr bw
  let v (S : Vector Bool w) : Str := str (S.toList.take b)
  have hF (S) : f (v S) = v (onState b w f S) := by
    rw [← str_bits (f _)]
    refine congrArg str (List.ext_getElem (by simp [hf, bw]) fun i a _ => ?_)
    have : i < b := by simpa [hf] using a
    simp [onState, v, this, hf]
  have p : str N ++ pad101 r (str N).length = str (N ++ pad10s1 r N.length) := by simp [str, pad101, r0.ne']
  have ab : (blocks r (str N)).foldl (fun S P => f (List.zipWith (· + ·) S (P ++ .replicate (b - r) 0)))
      (.replicate b 0) = v (absorb (onState b w f) r hr.2 (N ++ pad10s1 r N.length)) := by
    simp only [blocks, p]
    generalize N ++ pad10s1 r N.length = P
    have e : List.range (P.length / r) = (List.finRange (P.length / r)).map Fin.val :=
      List.ext_getElem (by simp) (by simp)
    rw [absorb, show (str P).length = P.length by simp [str], e, List.map_map, List.foldl_map,
      show List.replicate b 0 = v (zeros w) by simp [v, str, bw]]
    refine List.foldl_hom v fun S i => ?_
    rw [← hF]; congr 1
    have x : ∀ a b : Bool, (if (a ^^ b) = true then 1 else 0 : ZMod 2) =
      (if a then 1 else 0) + if b then 1 else 0 := by decide
    have e : List.take r (List.drop (i * r) (str P)) ++ List.replicate (b - r) 0 =
        str (((block r P i).toList ++ (zeros (w - r)).toList).take b) := by
      rw [List.take_append, List.take_of_length_le (l := (block r P i).toList) (by rwa [Vector.length_toList]), Vector.length_toList]
      simp [str, Nat.mul_comm, show b - r ≤ w - r by omega]
    simp only [Function.comp, e]
    simp only [v, str, List.zipWith_map, HXor.hXor, XorOp.xor, Vector.toList_zipWith, Vector.toList_cast,
      Vector.toList_append, List.map_zipWith, x, List.take_zipWith]
  have it (k : ℕ) (S) : f^[k] (v S) = v (Nat.repeat (onState b w f) k S) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hF]; rfl
  have get (g : ℕ → Str) (hg : ∀ i, (g i).length = r) (k : ℕ) : ((List.range k).flatMap g).length = r * k ∧
      ∀ i < r * k, ((List.range k).flatMap g)[i]? = (g (i / r))[i % r]? := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.mul_succ]
      refine ⟨by rw [List.length_append, ih.1, hg], fun i hi => ?_⟩
      rw [List.getElem?_append, ih.1]
      split
      · exact ih.2 i ‹_›
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + r * k := ⟨i - r * k, by omega⟩
        rw [Nat.add_mul_div_left _ _ r0, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.zero_add, Nat.add_sub_cancel]
  have le : d ≤ r * ((d + r - 1) / r) := by
    have := Nat.lt_mul_div_succ (d + r - 1) r0; rw [Nat.mul_succ] at this; omega
  simp only [Fast.sponge, ab, it]
  obtain ⟨h1, h2⟩ := get (fun i => (v (Nat.repeat (onState b w f) i (absorb (onState b w f) r hr.2 (N ++ pad10s1 r N.length)))).take r)
    (fun _ => by simp [v, str]; omega) ((d + r - 1) / r)
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < d
  · have := Nat.mod_lt i r0
    rw [List.getElem?_take_of_lt hi, h2 i (by omega), List.getElem?_take_of_lt this]
    simp [v, str, hi, show i % r < b by omega, show i % r < w by omega, getElem_SPONGE]
  · rw [List.getElem?_eq_none (by simp [str]; omega), List.getElem?_eq_none (by simp; omega)]
end Fips202
