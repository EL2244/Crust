-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Oracle
import Refine.FlatRegistered.Proof.Same.Fp
import Refine.Flat.Proof.Scalars
import Refine.Flat.Statement.Object
import Rust.FlatVerifyRegistered.Funs.Matrix
/-! # The pair of polynomials at an address -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)
open Aggregate.Flat (Addr half)
open Aggregate.Flat.Ring (Stream)

/-- The value holds the pair of the stream x, if it has one. -/
def PairIs (o : Option matrix.Matrix) (x : Stream) : Prop :=
  match o, Aggregate.Flat.Ring.read x with
  | none, none => True
  | some s, some M => s.a.length = 4096 ∧ s.b.length = 4096 ∧
    ∀ t : Fin 4096, s.a.val[t.val]!.val = (M (half 0) 0 t).val ∧ s.b.val[t.val]!.val = (M (half 1) 0 t).val
  | _, _ => False

/-- Draw i from the words f. -/
def drawAt (f : ℕ → ℕ) (i : ℕ) : ℕ := (f (2 * (i / 3)) + 2 ^ 64 * f (2 * (i / 3) + 1)) / 2 ^ (41 * (i % 3)) % 2 ^ 41
/-- The values kept among the first n draws. -/
def keptTo (f : ℕ → ℕ) (n : ℕ) : List ℕ := ((List.range n).map (drawAt f)).filter (· < Aggregate.Flat.p)

theorem keptTo_succ (f : ℕ → ℕ) (n : ℕ) :
    keptTo f (n + 1) = keptTo f n ++ if drawAt f n < Aggregate.Flat.p then [drawAt f n] else [] := by
  rw [keptTo, List.range_succ, List.map_append, List.filter_append]
  congr 1
  split <;> simp [*]
theorem keptTo_length (f : ℕ → ℕ) (n : ℕ) : (keptTo f n).length ≤ n :=
  (List.length_filter_le ..).trans (by simp)

theorem keep_spec (f : ℕ → ℕ) (j : ℕ) (v : alloc.vec.Vec U64) (pair : U128) (i : U32) (hi : i.val < 3) (hj : j < 2 ^ 20)
    (hp : pair.val = f (2 * j) + 2 ^ 64 * f (2 * j + 1)) (hv : v.val.map (·.val) = keptTo f (3 * j + i.val)) :
    matrix.keep v pair i ⦃ r => r.val.map (·.val) = keptTo f (3 * j + i.val + 1) ⦄ := by
  have := Rust.usize_big
  have hb := BITS_val
  have lv : v.val.length ≤ 3 * j + i.val := by simpa [← hv] using keptTo_length f (3 * j + i.val)
  unfold matrix.keep
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  simp only [lift, bind_tc_ok]
  step with one_shl_BITS as ⟨i4, h4⟩
  step as ⟨d, hd⟩
  step with P_spec as ⟨q, hq⟩
  have e : d.val = drawAt f (3 * j + i.val) := by
    rw [hd, h4, UScalar.cast_val_eq, h2, h1, hb, hp, drawAt, show (3 * j + i.val) / 3 = j by omega,
      show (3 * j + i.val) % 3 = i.val by omega, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_mod_of_dvd _ (by decide)
  rw [keptTo_succ, ← e, ← hq]
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨r, hr⟩
    rw [hr, List.map_append, hv]
    rfl
  · rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 (by simpa using hv)

theorem kept_spec (w : Slice U64) (hl : w.val.length = 5474) :
    matrix.kept w ⦃ r => r.val.map (·.val) = keptTo (fun i => w.val[i]!.val) 8211 ⦄ := by
  have hd : matrix.DEGREE.val = 4096 := by simp [matrix.DEGREE]
  unfold matrix.kept matrix.kept_loop
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨n, hn⟩
  refine Rust.range_loop _ 2737 (fun j s => s.val.map (·.val) = keptTo (fun i => w.val[i]!.val) (3 * j)) _ _ _
    (by simp [hn, hl]) (by simp) (by simp [keptTo]) ?_ ?_
  · intro j it it' s hj e hI
    simp only [matrix.kept_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    have cx := cast128_val x
    have cy := cast128_val y
    have bx : x.val < 2 ^ 64 := by scalar_tac
    have by' : y.val < 2 ^ 64 := by scalar_tac
    step as ⟨z, hz⟩
    have ez : z.val = 2 ^ 64 * y.val := by
      rw [hz, cy, size128, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    step as ⟨p, hp⟩
    have ep : p.val = w.val[2 * j.val]!.val + 2 ^ 64 * w.val[2 * j.val + 1]!.val := by
      rw [hp, cx, ez, hx, hy, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simp only [ha, hb, ha']
    step with keep_spec _ j.val s p 0#u32 (by decide) (by omega) ep hI as ⟨k1, e1⟩
    step with keep_spec _ j.val k1 p 1#u32 (by decide) (by omega) ep e1 as ⟨k2, e2⟩
    step with keep_spec _ j.val k2 p 2#u32 (by decide) (by omega) ep e2 as ⟨k3, e3⟩
    exact ⟨_, rfl, e3⟩
  · intro it s e hI
    simp only [matrix.kept_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem keptTo_eq (w : List U64) (x : Stream) (hx : ∀ i : Fin 5474, wd w[i.val]! = x i) :
    keptTo (fun i => w[i]!.val) 8211 = Aggregate.Flat.Ring.kept x := by
  refine congrArg (List.filter _) (List.ext_getElem ?_ fun i h1 h2 => ?_)
  · rw [List.length_map, List.length_range, Aggregate.Flat.Ring.draws, List.length_ofFn]
  · rw [List.getElem_map, List.getElem_range]
    refine Eq.trans ?_ (List.getElem_ofFn h2).symm
    simp only [drawAt, Aggregate.Flat.Ring.pairAt, ← hx, wd_val]

theorem pair_half (v : Fin 8192 → ZMod Aggregate.Flat.Ring.p) (t : Fin 4096) :
    Aggregate.Flat.Ring.pair v (half 0) 0 t = v ⟨t.val, by omega⟩ ∧
      Aggregate.Flat.Ring.pair v (half 1) 0 t = v ⟨4096 + t.val, by omega⟩ := by
  have := t.2
  refine ⟨congrArg v (Fin.ext ?_), congrArg v (Fin.ext ?_)⟩
  · show (0 + t.val) % 8192 = t.val
    omega
  · show (4096 + t.val) % 8192 = 4096 + t.val
    omega

theorem from_words_spec (w : Slice U64) (x : Stream) (hl : w.length = 5474) (hx : ∀ i : Fin 5474, wd w.val[i.val]! = x i) :
    matrix.Matrix.from_words w ⦃ o => PairIs o x ⦄ := by
  have hd : matrix.DEGREE.val = 4096 := by simp [matrix.DEGREE]
  unfold matrix.Matrix.from_words
  step with kept_spec w hl as ⟨k, hk⟩
  rw [keptTo_eq _ x hx] at hk
  have lk : k.val.length = (Aggregate.Flat.Ring.kept x).length := by simp [← hk]
  have val (i : ℕ) (hi : i < k.val.length) :
      k.val[i].val = (((Aggregate.Flat.Ring.kept x).getD i 0 : ℕ) : ZMod Aggregate.Flat.Ring.p).val := by
    have e : (Aggregate.Flat.Ring.kept x).getD i 0 = k.val[i].val := by simp [← hk, hi]
    have m : k.val[i].val ∈ Aggregate.Flat.Ring.kept x := hk ▸ List.mem_map_of_mem (List.getElem_mem hi)
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using (List.mem_filter.1 m).2)]
  step as ⟨n, hn⟩
  split
  · have small : k.val.length < 8192 := by scalar_tac
    have er : Aggregate.Flat.Ring.read x = none := if_pos (by omega)
    refine (spec_ok _).2 ?_
    unfold PairIs
    rw [er]
    trivial
  · have big : 8192 ≤ k.val.length := by scalar_tac
    step as ⟨s, hs⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU64 s (fun _ _ => rfl) as ⟨v, hv⟩
    step as ⟨n', hn'⟩
    step as ⟨s1, hs1⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU64 s1 (fun _ _ => rfl) as ⟨v1, hv1⟩
    have er : Aggregate.Flat.Ring.read x = some (Aggregate.Flat.Ring.pair fun i =>
      ((Aggregate.Flat.Ring.kept x).getD i 0 : ℕ)) := if_neg (by omega)
    unfold PairIs
    rw [er]
    clear er
    have ev : v.val = k.val.take 4096 := by
      rw [show v.val = s.val by rw [hv]; rfl, hs, hd]
      simp [List.slice]
    have ev1 : v1.val = (k.val.drop 4096).take 4096 := by
      rw [show v1.val = s1.val by rw [hv1]; rfl, hs1, hn', hd]
      simp [List.slice]
    have lv : v.val.length = 4096 := by rw [ev, List.length_take]; exact Nat.min_eq_left (le_trans (by decide) big)
    have lv1 : v1.val.length = 4096 := by
      rw [ev1, List.length_take, List.length_drop]
      exact Nat.min_eq_left (Nat.le_sub_of_add_le big)
    refine ⟨lv, lv1, fun t => ?_⟩
    have := t.2
    rw [(pair_half _ t).1, (pair_half _ t).2]
    dsimp only
    rw [← val _ (by omega), ← val _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
    simp only [ev, ev1, List.getElem_take, List.getElem_drop, and_self]

variable [X : Ext]
/-- The hash gives the streams T. -/
def Streamed (T : Addr → Stream) : Prop := ∀ α (w : Fin 5474), T α w = wordAt (X.sha512 (slice
  (begun "aggregate/flat-pair" 0 ++ le 4 (w.val / 8) ++ le 4 1 ++ List.ofFn α))) (w.val % 8)

theorem matrix_of_spec {T : Addr → Stream} (h : Streamed T) (a : U64) (α : Addr) (ha : le 8 a.val = List.ofFn α) :
    matrix.Matrix.of a ⦃ o => PairIs o (T α) ⦄ := by
  unfold matrix.Matrix.of
  step with pair_stream_spec a as ⟨v, lv, hv⟩
  refine from_words_spec _ _ (by simpa using lv) fun i => ?_
  rw [Rust.deref_val, hv i i.2, h α i, pairFrame, ha]

end Refine.FlatRegistered.Code
