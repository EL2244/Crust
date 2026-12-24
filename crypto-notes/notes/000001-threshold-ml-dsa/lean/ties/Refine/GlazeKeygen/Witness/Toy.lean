import Refine.GlazeKeygen.Proof.Store
import Refine.GlazeKeygen.Proof.Early
import Refine.GlazeKeygen.Proof.Begin
/-! # Toy schemes, and descriptions that pass -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take done need orElse within num run_bind run_need run_take run_pure run_map run_done run_within)
open Refine.Pingo.Witness (Eats)
open List (replicate)
namespace Wit

def padded {N : Usize} (s : Std.Array U8 N) (n : ℕ) (h : N.val + n ≤ 2 ^ 16) : Vec U8 :=
  .from (s.val ++ replicate n 0#u8) (by have := usize_big; simp; omega)
def zeros (n : ℕ) (h : n ≤ 2 ^ 16 := by norm_num) : Vec U8 := .from (replicate n 0#u8) (by have := usize_big; simp; omega)
theorem zero_bytes (n) : bytes (replicate n 0#u8) = replicate n 0 := by simp [bytes]; exact .inr rfl
def secret : Z (Std.Array U8 32#usize) := ⟨.repeat _ 0#u8⟩
theorem secret_bytes : bytes secret.val.val = replicate 32 0 := by rw [secret, Std.Array.repeat_val]; exact zero_bytes _
/-- A key is its seed and zeros. All other values are zeros, and all tests pass. -/
@[reducible] def calls (X : glaze.Ext) : pingo.Keys where
  toGlaze := X
  latent_rotation_propose _ _ := div
  latent_Twist_matrix _ := div
  kem_public s := ok (padded s 1504 (by simp))
  kem_valid _ := ok true
  encaps _ _ := ok (some (zeros 1568, secret))
  decaps _ _ := ok (some secret)
  identity s := ok (padded s 2560 (by simp))
  sign _ _ _ _ := ok (some (zeros 4627))
  verify _ _ _ _ := ok true
def toy : Crypto := ⟨(· ++ replicate 1504 0), (· ++ replicate 2560 0), fun _ => true, fun _ _ => some (replicate 1568 0, replicate 32 0),
  fun _ _ => some (replicate 32 0), fun _ _ _ _ => some (replicate 4627 0), fun _ _ _ _ => true⟩
theorem obeys (X) : @Obeys (calls X) toy := by
  have pad {N : Usize} (s : Std.Array U8 N) (n h) (b : N.val + n < 2 ^ 16) :
      bytes (padded s n h).val = bytes s.val ++ replicate n 0 ∧ (padded s n h).length < 2 ^ 16 := by
    rw [alloc.vec.Vec.length, padded, alloc.vec.Vec.from_val, bytes_append, zero_bytes]; exact ⟨rfl, by simpa using b⟩
  have z (n h) : (zeros n h).val = replicate n 0#u8 := alloc.vec.Vec.from_val ..
  refine @Obeys.mk (calls X) toy (fun _ => ?_) (fun _ => ?_) (fun _ => rfl) (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ _ _ => ?_) fun _ _ _ _ => rfl
  · exact (spec_ok _).2 (pad _ 1504 _ (by simp))
  · exact (spec_ok _).2 (pad _ 2560 _ (by simp))
  · refine (spec_ok _).2 ⟨?_, ?_⟩
    · show some (bytes (zeros 1568).val, bytes secret.val.val) = some _
      rw [z, zero_bytes, secret_bytes]
    · rintro _ ⟨⟩
      show (zeros 1568).val.length < _
      rw [z, List.length_replicate]; norm_num
  · exact (spec_ok _).2 (congrArg some secret_bytes)
  · refine (spec_ok _).2 (congrArg some ?_)
    show bytes (zeros 4627).val = _
    rw [z, zero_bytes]
theorem slice_of (b : Bytes) (h : b.length < 2 ^ 31) : ∃ s : Slice U8, bytes s.val = b :=
  ⟨.from (unbytes b) (by have := usize_big; simp; omega), by simp⟩
theorem digest_of (b : Bytes) (h : b.length = 64) : ∃ s : Digest, bytes s.val = b := ⟨arr _ (fix 64 b), (bytes_arr ..).trans (ofFn_fix 64 b h)⟩
theorem gives {α β : Type} {x : Result (core.result.Result α Abort)} {p : P β} {b R y} (h : Does x p b R) (e : (p b).run = some (.ok y)) :
    ∃ a, x = ok (.Ok a) ∧ R a y.1 := by
  unfold Does at h
  rw [e] at h
  obtain ⟨_ | _, e, h⟩ := spec_imp_exists h
  exacts [⟨_, e, h⟩, h.elim]
/-- A list that passes CheckList, on rows with N > T, has a class. -/
theorem class_of {c rows sets} (h : Glaze.Listed.CheckList c rows sets) (lt : c.t.val < c.n.val) : ∃ x, classOf rows sets = some x := by
  have all (l : List ℕ) (hl : ∀ n ∈ l, n ∈ rows) : ∃ xs, l.mapM rowOf = some xs := by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons n l ih =>
      obtain ⟨r, a, rfl, -⟩ := h.2.2.1 n (hl n (by simp))
      obtain ⟨d, e, -⟩ := Cl.derived a
      obtain ⟨ys, f⟩ := ih fun m hm => hl m (by simp [hm])
      exact ⟨(r, d) :: ys, by rw [List.mapM_cons, Cl.rowOf_listed a e, f]; rfl⟩
  obtain ⟨xs, e⟩ := all rows fun _ => id
  cases rows with
  | nil => obtain ⟨_, -, m, -⟩ := h.2.2.2.1; cases m
  | cons n l =>
    obtain ⟨x, ys, rfl, a, -⟩ := Cl.mapM_head e
    obtain ⟨r, b, en, e1, e2, e3, e4⟩ := h.2.2.1 n (by simp)
    obtain rfl : r = x.1 := listed_inj b (Cl.rowOf_some a).1 (en.trans (Cl.rowOf_some a).2.symm)
    rw [Cl.classOf_cons e, if_pos ⟨by unfold Glaze.Listed.CheckList at h ⊢; rw [e1, e2, e3, e4]; exact h, by rw [e3, e4]; exact lt⟩]
    exact ⟨_, rfl⟩
theorem bytes_back (l : List ℕ) (h : ∀ n ∈ l, n < 256) : (l.flatMap (le 1)).map (·.val) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, ih fun n hn => h n (by simp [hn])]
    simp [le, Nat.mod_eq_of_lt (h a (by simp))]
theorem head_length (c : Class) (n) : (c.head n).length = 71 + c.rows.length + 4 * c.sets.length := by
  simp only [Class.head, List.length_append, Pingo.Rl.flat_length (le 1) 1 _ fun _ _ => le_length .., Pingo.Rl.flat_length (le 4) 4 _ fun _ _ => le_length ..,
    le_length, Class.digest, Pingo.Rl.hashed_length, Class.numbers, List.length_map, List.length_cons, List.length_nil]
  omega
/-- The head of a class and keys that differ pass (G0). -/
theorem set_up {rows sets c} (h : classOf rows sets = some c) (C) (keys : Bytes) (lk : keys.length = 4160 * c.N)
    (v : Valid C ⟨c, 192, c.head 192 ++ keys, keys⟩) : Eats (setup C (c.head 192 ++ keys)) [] ⟨c, 192, c.head 192 ++ keys, keys⟩ := by
  have F := facts h
  obtain ⟨e1, e2⟩ := classOf_eq h
  have small (n) (hn : n ∈ c.numbers) : n < 256 := by obtain ⟨r, -, rfl⟩ := List.mem_map.1 hn; scalar_tac
  have three := bytes_back [1, 192, c.rows.length] (by simp [F.counts.2.1])
  have count : number (le 4 c.sets.length) = c.sets.length := by rw [number_le]; exact Nat.mod_eq_of_lt (by have := F.counts.2.2.1; omega)
  have back : (range c.sets.length).map (fun x => number (slice (c.sets.flatMap (le 4)) 4 x)) = c.sets := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, Pingo.Rl.slice_flat (le 4) 4 _ i h2 fun _ _ => le_length .., number_le]
    exact Nat.mod_eq_of_lt ((F.listed.2.2.2.2 _ (List.getElem_mem h2)).1.trans_le
      ((Nat.pow_le_pow_right (by norm_num) F.sizes.2.2.1).trans (by norm_num)))
  generalize ed : c.head 192 ++ keys = desc at v ⊢
  have p : Eats (parse desc) desc ⟨c, 192, desc, keys⟩ := by
    conv => arg 2; rw [← ed, Class.head, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    unfold parse
    refine (Eats.take (by simp)).bind ?_
    simp only [three, List.getElem!_cons_succ, List.getElem!_cons_zero]
    refine (Eats.take (by simp [Pingo.Rl.flat_length (le 1) 1 _ fun _ _ => le_length .., Class.numbers])).bind ((Eats.take (le_length ..)).bind ?_)
    simp only [count, bytes_back _ small]
    refine (Eats.take (Pingo.Rl.flat_length (le 4) 4 _ fun _ _ => le_length ..)).bind ((Eats.orElse (by rw [back, e1, e2]; exact h)).bind0
      ((Eats.need (by simp)).bind0 ((Eats.take (Pingo.Rl.hashed_length ..)).bind (Eats.last (Eats.take lk)))))
  intro m
  have := p []
  rw [List.append_nil] at this
  rw [setup_run, this]
  simp only [Option.bind_eq_bind, Option.bind_some, if_true, List.nil_append]
  rw [if_pos ⟨ed.symm, v⟩]

end Wit

end Refine.GlazeKeygen
