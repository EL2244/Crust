import Proof.Kem.Gives
import Proof.Keccak.Share
import Proof.Routine.Sound
/-! # Several claims on one routine -/
namespace PQ.Kem
open Isa Isa.Core Isa.X86 Lanes PQ.Keccak PQ.Top
open Math.Dsa hiding at_poly poly_ext
open Spec.Keccak (little lanes)

variable {T : Target} {s : Nat} {Js : List Job} {f : Fn}

def Fit (T : Target) (Js : List Job) : Bool := Js.all fun J => J.ok T &&
  (J.meaning T 0).sig.inSizes == (jobs T 0 Js).sig.inSizes && (J.meaning T 0).sig.outSizes == (jobs T 0 Js).sig.outSizes

theorem jobs_post (fit : Fit T Js = true) (met : ∀ J ∈ Js, (J.claim T).Met f) (F x) :
    (jobs T s Js).post (cut (jobs T s Js).sig.inSizes x) (cut (jobs T s Js).sig.outSizes (f.eval F x)) := fun J hJ g h => by
  have := List.all_eq_true.1 fit J hJ
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [show (jobs T s Js).sig.inSizes = (J.meaning T s).sig.inSizes from this.1.2.symm] at h ⊢
  rw [show (jobs T s Js).sig.outSizes = (J.meaning T s).sig.outSizes from this.2.symm]
  exact (Job.gives this.1.1 x ⟨g, h⟩).2 _ (fun ν p => (met J hJ F ν x p).2) g h

theorem cut_words (g : Sig) (h : start g.inSizes g.inSizes.length ≤ g.size) (x : List W) : cut g.inSizes (g.words x) = cut g.inSizes x :=
  cut_congr _ _ _ fun k hk => by
    have : k < g.size := by omega
    simp [Sig.words, this]

theorem jobs_use (fit : Fit T Js = true) (met : ∀ J ∈ Js, (J.claim T).Met f) (pl : plain f.body = true)
    (h : start (jobs T s Js).sig.inSizes (jobs T s Js).sig.inSizes.length ≤ (jobs T s Js).sig.size) (F x) (_ : True) :
    f.Pre F x ∧ (jobs T s Js).post (cut (jobs T s Js).sig.inSizes ((jobs T s Js).sig.words x)) (cut (jobs T s Js).sig.outSizes (f.eval F x)) :=
  ⟨pre_of_plain pl F x, by rw [cut_words _ h]; exact jobs_post fit met F x⟩

theorem cut_append : ∀ (a b : List Nat) (x : List W), cut (a ++ b) x = cut a x ++ cut b (x.drop (start a a.length))
  | [], _, _ => rfl
  | n :: a, b, x => by
    rw [List.cons_append, cut, cut, cut_append a, List.drop_drop]; simp [start]

theorem lanes_bytesOf (x : List W) (w n : Nat) : lanes (bytesOf (x.drop w) (8 * n)) = (List.range 25).map fun k => (section_ x w n).getD k 0 := by
  refine List.map_congr_left fun k _ => BitVec.eq_of_toNat_eq ?_
  have lt : ∀ b : Bytes, ∀ v ∈ b.map (·.toNat), v < 2 ^ 8 := fun b v hv => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hv; exact y.isLt
  by_cases c : k < n
  · rw [little_eq, List.map_take, (join_take_drop (lt _) 8).1, List.map_drop, (join_take_drop (lt _) _).2, ← little_eq,
      show 8 * (8 * k) = 64 * k by omega, BitVec.toNat_ofNat, Nat.mod_mod, ← digit, digit_bytes x w _ 64 k (by omega) (by omega)]
    simp [section_, c, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · rw [List.drop_of_length_le (l := bytesOf _ _) (by simp; omega)]; simp [section_, c, little]

theorem state_bytes (y : List W) (c : Nat) (a : List W) (h : section_ y c 25 = a.take 25) : bytesOf (y.drop c) 200 = stateBytes a := by
  have e : ∀ i < 25, a.getD i 0 = y.getD (c + i) 0 := fun i hi => by
    have := congrArg (·.getD i 0) h
    simpa [section_, hi, List.getD_eq_getElem?_getD, List.getElem?_take] using this.symm
  have : ∀ (g : Nat → Nat → Spec.Byte) n, ((List.range n).map fun i => (List.range 8).map (g i)).flatten =
      (List.range (8 * n)).map fun j => g (j / 8) (j % 8) := fun g n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ (n := n), List.map_append, List.flatten_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      congr 1
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.map_congr_left fun j hj => by
        have := List.mem_range.1 hj
        simp only [Function.comp]; congr 1 <;> omega
  rw [stateBytes, this]
  exact List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    rw [byteOf, getD_drop, e _ (by omega)]

def share (g : Sig) (r r' : Nat) : Share :=
  let a := start g.inSizes g.inSizes.length
  ⟨a, a + 25, if r = 0 then 17 else 0, r, r', start g.outSizes g.outSizes.length, 25⟩

theorem riding_use {r r'} (fit : Fit T Js = true) (met : ∀ J ∈ Js, (J.claim T).Met f) (pl : plain f.body = true)
    (k : ∀ F x, (share (jobs T s Js).sig r r').Holds x (f.eval F x))
    (h : let g := (Meaning.riding (jobs T s Js) r r').sig
      start g.inSizes g.inSizes.length ≤ g.size ∧ g.inSizes = (jobs T s Js).sig.inSizes ++ 200 :: (if r = 0 then [136] else []) ∧
      g.outSizes = (jobs T s Js).sig.outSizes ++ [200]) (F x) (_ : True) :
    let μ := Meaning.riding (jobs T s Js) r r'
    f.Pre F x ∧ μ.post (cut μ.sig.inSizes (μ.sig.words x)) (cut μ.sig.outSizes (f.eval F x)) := by
  refine ⟨pre_of_plain pl F x, ?_⟩
  rw [cut_words _ h.1, h.2.1, h.2.2, cut_append, cut_append]
  have p := jobs_post (s := s) fit met F x
  have k := k F x
  simp only [Meaning.riding]
  generalize jobs T s Js = μ at *
  refine ⟨by rw [List.take_left' (length_cut ..), List.take_left' (length_cut ..)]; exact p, ?_⟩
  have g : ∀ (l : List Bytes) j, (cut μ.sig.inSizes x ++ l).getD (μ.sig.inSizes.length + j) [] = l.getD j [] := fun l j => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [List.drop_left' (length_cut ..), cut, cut, state_bytes _ (start _ _) _ k, g, ← Nat.add_zero μ.sig.inSizes.length, g, Nat.add_zero]
  refine congrArg (fun a => [stateBytes (rounds r r' a)]) ?_
  simp only [cut, List.getD_cons_zero, List.getD_cons_succ, share]
  rw [lanes_bytesOf x _ 25]
  split
  · simp only [cut, List.getD_cons_zero, List.drop_drop]
    rw [lanes_bytesOf x _ 17, List.zipWith_map, List.zipWith_self]; rfl
  · rw [lanes, List.zipWith_map, List.zipWith_self]; rfl

end PQ.Kem
