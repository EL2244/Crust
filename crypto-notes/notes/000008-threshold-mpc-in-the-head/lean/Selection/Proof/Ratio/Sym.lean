import Selection.Spec.Cipher
import Faest.Proof.ProbBasic
/-! The ideal cipher is a family of permutations, invariant under relabelling the values of one key. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {α : Type}

/-- All ways to insert an element. -/
def ins (a : α) : List α → List (List α)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (ins a xs).map (x :: ·)

theorem lsum_ins (a : α) (r : List α) (g : List α → Rat) :
    lsum (List.finRange (r.length + 1)) (fun i => g (r.insertIdx i a)) = lsum (ins a r) g := by
  induction r generalizing g with
  | nil => simp [ins, lsum, List.finRange_succ]
  | cons x xs ih =>
    rw [List.length_cons, List.finRange_succ]
    simp only [ins, lsum, lsum_map]
    rw [← ih]
    simp

theorem ins_swap (a b : α) (r : List α) (g : List α → Rat) :
    lsum (ins a r) (fun u => lsum (ins b u) g) = lsum (ins b r) fun u => lsum (ins a u) g := by
  induction r generalizing g with
  | nil => simp only [ins, lsum, List.map]; grind
  | cons x xs ih =>
    simp only [ins, lsum, lsum_map, lsum_add]
    rw [ih]; grind

theorem all_shuffle (l : List α) : All (·.Perm l) (shuffle l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    refine ih.bind fun r hr i => ?_
    exact (List.perm_insertIdx a r (by have := hr.length_eq; have := i.isLt; omega)).trans (hr.cons a)

theorem expect_cons (a : α) (l : List α) (g : List α → Rat) :
    (shuffle (a :: l)).expect g = (shuffle l).expect fun r => lsum (ins a r) g / ((l.length + 1 : Nat) : Rat) := by
  rw [shuffle, bind_eq, expect_bind]
  refine expect_congr_on (all_shuffle l) fun r hr => ?_
  rw [← hr.length_eq, ← lsum_ins, expect, sumFin_eq]
  rfl

theorem shuffle_perm {l l' : List α} (h : l.Perm l') (g : List α → Rat) :
    (shuffle l).expect g = (shuffle l').expect g := by
  induction h generalizing g with
  | nil => rfl
  | cons a h ih => rw [expect_cons, expect_cons, ih, h.length_eq]
  | swap a b l =>
    simp only [expect_cons, lsum_div, List.length_cons]
    congr 1; funext r; rw [ins_swap]
  | trans _ _ h1 h2 => rw [h1, h2]

theorem ins_map (σ : α → α) (a : α) (r : List α) : ins (σ a) (r.map σ) = (ins a r).map (·.map σ) := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [ins, ih, Function.comp_def]

theorem shuffle_map (σ : α → α) (l : List α) (g : List α → Rat) :
    (shuffle (l.map σ)).expect g = (shuffle l).expect fun r => g (r.map σ) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, expect_cons, expect_cons, ih, List.length_map]
    simp only [ins_map, lsum_map]

theorem getD_push {m : Nat} (v : Vector α m) (a d : α) (i : Nat) :
    (v.push a).getD i d = if i = m then a else v.getD i d := by
  simp only [Vector.getD, Vector.toArray_push, Array.getD_eq_getD_getElem?, Array.getElem?_push, Vector.size_toArray]
  split <;> rfl

theorem vec_modify {p : Prog Sig.empty α} {φ : α → α} (h : ∀ g, p.expect (fun a => g (φ a)) = p.expect g) (d : α)
    {k m : Nat} (hk : k < m) (G : (Nat → α) → Rat) :
    (vec p m).expect (fun T => G fun i => if i = k then φ (T.getD i d) else T.getD i d) =
      (vec p m).expect fun T => G fun i => T.getD i d := by
  induction m generalizing G with
  | zero => omega
  | succ m ih =>
    simp only [vec, expect_bind, expect, getD_push]
    by_cases hm : k = m
    · subst hm
      congr 1; funext v
      rw [← h fun a => G fun i => if i = k then a else v.getD i d]
      congr 1; funext a; congr 1; funext i
      split <;> rfl
    · rw [← ih (by omega) fun F => p.expect fun a => G fun i => if i = m then a else F i]
      congr 1; funext v; congr 1; funext a; congr 1; funext i
      by_cases h1 : i = k <;> by_cases h2 : i = m <;> simp_all

theorem all_vec {S : Sig} {P : α → Prop} {p : Prog S α} (h : All P p) (d : α) (m : Nat) :
    All (fun T => ∀ i < m, P (T.getD i d)) (vec p m) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    refine ih.bind fun v hv => h.bind fun a ha i hi => ?_
    rw [getD_push]; split
    · exact ha
    · exact hv i (by omega)

abbrev blocks (n : Nat) := (List.range (2 ^ n)).map (BitVec.ofNat n)

theorem nodup_blocks (n : Nat) : (blocks n).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h ?_) List.nodup_range
  have := congrArg BitVec.toNat e
  rw [List.mem_range] at ha hb
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem mem_blocks {n : Nat} (a : BitVec n) : a ∈ blocks n :=
  List.mem_map.2 ⟨a.toNat, List.mem_range.2 a.isLt, by simp⟩

theorem table {n : Nat} {r : List (BitVec n)} (h : r.Perm (blocks n)) (x : BitVec n) :
    BitVec.ofNat n (r.idxOf (r.getD x.toNat 0)) = x ∧ r.getD (BitVec.ofNat n (r.idxOf x)).toNat 0 = x := by
  have hl : r.length = 2 ^ n := by simpa using h.length_eq
  have hn : r.Nodup := h.nodup_iff.2 (nodup_blocks n)
  constructor
  · have hx : x.toNat < r.length := hl ▸ x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some, hn.idxOf_getElem]
    simp
  · have hx := List.idxOf_lt_length_of_mem (h.mem_iff.2 (mem_blocks x))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl ▸ hx), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
    simp

theorem all_valid (κ n : Nat) : All Cipher.Valid (idealCipher κ n) :=
  (all_vec (all_shuffle _) [] _).bind fun _ hT k x => table (hT _ k.isLt) x

theorem icm_relabel {κ n : Nat} (k : BitVec κ) {σ σ' : BitVec n → BitVec n} (hσ : ∀ a, σ' (σ a) = a) (hσ' : ∀ a, σ (σ' a) = a)
    (F : (BitVec κ → BitVec n → BitVec n) → Rat) :
    icm (fun E => F fun k' x => if k' = k then σ (E.enc k' x) else E.enc k' x) = icm fun E => F E.enc := by
  have hp : ((blocks n).map σ).Perm (blocks n) :=
    (List.perm_ext_iff_of_nodup (nodup_map_of_inj (nodup_blocks n) fun a b h => by rw [← hσ a, h, hσ])
      (nodup_blocks n)).2 fun a => ⟨fun _ => mem_blocks a, fun _ => List.mem_map.2 ⟨σ' a, mem_blocks _, hσ' a⟩⟩
  have h := vec_modify (p := shuffle (blocks n)) (φ := List.map σ) (fun g => by rw [← shuffle_map, shuffle_perm hp]) []
    k.isLt fun T => F fun k' x => (T k'.toNat).getD x.toNat 0
  simp only [icm, idealCipher, bind_eq, pure_eq, expect_bind, expect]
  rw [← h]
  refine expect_congr_on (all_vec (all_shuffle _) [] _) fun T hT => ?_
  congr 1; funext k' x
  by_cases e : k' = k
  · subst e
    have hl : x.toNat < (T.getD k'.toNat []).length := by
      rw [(hT _ k'.isLt).length_eq]; simpa using x.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  · dsimp only
    rw [ite_eq_right e, ite_eq_right fun h => e (BitVec.eq_of_toNat_eq h)]

end Selection.Ratio
