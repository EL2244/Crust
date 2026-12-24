import Refine.Pingo.Statement.BoundKeys
import Refine.Pingo.Proof.Keys
/-! # Veils, gates and their sum -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace BoundKeys
open Kg
variable [Keys]
theorem view_spec (did : Digest) (l : Slice U8) : keygen.bound.view did l ⦃ r => bytes r.val = hashed "pingo/key-view" (bytes did.val ++ bytes l.val) 64 ⦄ := by
  unfold keygen.bound.view
  simp only [lift, bind_tc_ok]
  refine spec_bind (hash_spec "pingo/key-view" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa using digest64_spec hy
theorem parcels_spec (sid : Digest) (i : Usize) (l : Slice U8) :
    keygen.bound.parcels sid i l ⦃ r => bytes r.val = hashed "pingo/key-parcels" (bytes sid.val ++ two i.val ++ bytes l.val) 64 ⦄ := by
  unfold keygen.bound.parcels
  simp only [lift, bind_tc_ok]
  step with Kg.number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "pingo/key-parcels" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa [ha] using digest64_spec hy
theorem gate_spec (lst : Digest) (a b : Usize) (root : Digest) : keygen.bound.gate lst a b root ⦃ r =>
    bytes r.val.val = hashed "pingo/key-gate" (bytes lst.val ++ two a.val ++ two b.val ++ bytes root.val) 32 ⦄ := by
  unfold keygen.bound.gate
  simp only [lift, bind_tc_ok]
  step with Kg.number_spec a as ⟨u, hu⟩
  step with Kg.number_spec b as ⟨v, hv⟩
  refine spec_bind (hash_spec "pingo/key-gate" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  simpa [hu, hv] using secret_spec hy 32#usize
omit [Keys] in
theorem xor_ext {a b c : Bytes} {n : ℕ} (ha : a.length = n) (hb : b.length = n) (hc : c.length = n) (h : ∀ i < n, getElem! c i = getElem! a i ^^^ getElem! b i) : c = xor a b :=
  List.ext_getElem (by simp [Pingo.xor, ha, hb, hc]) fun i h1 _ => by
    have := h i (by omega)
    rw [getElem!_pos c i h1, getElem!_pos a i (by omega), getElem!_pos b i (by omega)] at this
    simpa [Pingo.xor] using this
omit [Keys] in
theorem bytes_bang (l : List U8) (i : ℕ) (h : i < l.length) : (bytes l)[i]! = Rust.byte l[i]! := by
  rw [getElem!_pos _ i (by simpa using h), getElem!_pos l i h]; simp [bytes]
theorem veil_spec (w : U8) (nm : Digest) (i : Usize) (more toward x : Slice U8) (lx : x.val.length = 64) : keygen.bound.veil w nm i more toward x ⦃ y =>
    y.val.length = 64 ∧ bytes y.val = xor (bytes x.val) (veil (Rust.byte w) (bytes nm.val) i.val (bytes more.val) (bytes toward.val)) ⦄ := by
  unfold keygen.bound.veil keygen.bound.veil_loop
  simp only [lift, bind_tc_ok]
  step with Kg.number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "pingo/key-veil" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_
  step with secret_spec hy 64#usize as ⟨v, hv⟩
  have ev : bytes v.val.val = veil (Rust.byte w) (bytes nm.val) i.val (bytes more.val) (bytes toward.val) := by rw [hv, veil, ← ha]; simp [bytes]
  refine index_loop _ (fun n (y : Slice U8) => y.val.length = 64 ∧ ∀ b < 64, Rust.byte y.val[b]! =
    if b < n then Rust.byte x.val[b]! ^^^ Rust.byte v.val.val[b]! else Rust.byte x.val[b]!) _ _ _ _ (by simp) ⟨lx, by simp⟩ ?_ ?_
  · rintro b it it' y hb e ⟨q1, q2⟩
    have hb : b.val < 64 := hb
    simp only [keygen.bound.veil_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Sto.aget v.val b (by simpa using hb) as ⟨c, ec⟩
    step with Sto.sget y b (by omega) as ⟨u, eu⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by simpa [ez] using q1, fun d hd => ?_⟩
    have := q2 d hd
    rw [ez, Slice.set_val_eq, Sto.bang_set _ _ _ _ (by omega)]
    split
    · rename_i h
      subst h
      rw [if_neg (lt_irrefl _)] at this
      rw [if_pos (Nat.lt_succ_self _), ← this, ← eu, ← ec, byte_xor]
    · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' y e ⟨q1, q2⟩
    simp only [keygen.bound.veil_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q1, ev ▸ xor_ext (n := 64) (by simp [lx]) (by simp) (by simp [q1]) fun d hd => ?_⟩
    rw [bytes_bang _ _ (by omega), bytes_bang _ _ (by omega), bytes_bang _ _ (by simpa using hd), q2 d hd, if_pos (by exact hd)]
omit [Keys] in
theorem xor_length {a b : Bytes} {n} (ha : a.length = n) (hb : b.length = n) : (xor a b).length = n := by simp [Pingo.xor, ha, hb]
omit [Keys] in
theorem fold_length (l : List Bytes) (hl : ∀ b ∈ l, b.length = 32) (a : Bytes) (ha : a.length = 32) : (l.foldl xor a).length = 32 := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => exact ih (fun c m => hl c (by simp [m])) _ (xor_length ha (hl b (by simp)))
theorem sum_spec (l : List Bytes) (hl : ∀ b ∈ l, b.length = 32) (v : Slice U8) (hv : bytes v.val = l.flatten) (out : Std.Array U8 32#usize) :
    keygen.bound.sum v out ⦃ r => bytes r.val = l.foldl xor (bytes out.val) ⦄ := by
  have lv : v.val.length = 32 * l.length := by
    rw [← bytes_length, hv, List.length_flatten, List.map_congr_left hl]; simp [mul_comm]
  let A (q : ℕ) := (l.take q).foldl xor (bytes out.val)
  have lA (q) : (A q).length = 32 := fold_length _ (fun b m => hl b (List.mem_of_mem_take m)) _ (by simp)
  have nx (q) (hq : q < l.length) (i) (hi : i < 32) : (A (q + 1))[i]! = (A q)[i]! ^^^ (bytes v.val)[32 * q + i]! := by
    have e : A (q + 1) = xor (A q) l[q] := by simp only [A]; rw [List.take_succ_eq_append_getElem hq, List.foldl_append]; rfl
    have lq := hl _ (List.getElem_mem hq)
    have g : (bytes v.val)[32 * q + i]? = l[q][i]? := by
      have := Kg.flat_get (range l.length) (l[·]!) (fun a m => by rw [getElem!_pos l a (by simpa using m)]; exact hl _ (List.getElem_mem _)) q i (by simpa) hi
      rw [hv, show l.flatten = (range l.length).flatMap (l[·]!) by
        rw [List.flatMap]; congr 1; exact List.ext_getElem (by simp) fun j h _ => by simp [h], this]
      simp [hq]
    rw [e, getElem!_pos _ i (by rw [xor_length (lA q) lq]; exact hi), getElem!_pos (A q) i (by rw [lA]; exact hi), getElem!_def (bytes v.val), g,
      List.getElem?_eq_getElem (by omega)]
    simp [Pingo.xor]
  unfold keygen.bound.sum keygen.bound.sum_loop
  refine index_loop _ (fun n (y : Std.Array U8 32#usize) => ∀ i < 32, Rust.byte y.val[i]! = if i < n % 32 then (A (n / 32 + 1))[i]! else (A (n / 32))[i]!)
    _ _ _ _ (by simp) (fun i hi => by simp only [A]; rw [← bytes_bang _ _ (by simpa using hi)]; simp) ?_ ?_
  · rintro b it it' y hb e q
    have hb : b.val < 32 * l.length := by simpa [lv] using hb
    simp only [keygen.bound.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with Sto.sget v b (by omega) as ⟨c, ec⟩
    step as ⟨j, ej⟩
    step with Sto.aget y j (by simp; omega) as ⟨u, eu⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, fun d hd => ?_⟩
    have := q d hd
    have top : Rust.byte (u ^^^ c) = (A (b.val / 32 + 1))[j.val]! := by
      rw [byte_xor, eu, q j (by omega), if_neg (by omega), nx _ (by omega) _ (by omega), ec, ← bytes_bang _ _ (by omega)]; congr 2; omega
    rw [ez, Array.set_val_eq, Sto.bang_set _ _ _ _ (by simp; omega)]
    by_cases w : b.val % 32 = 31
    · rw [if_neg (show ¬ d < (b.val + 1) % 32 by omega), show (b.val + 1) / 32 = b.val / 32 + 1 by omega]
      split
      · rename_i h; rw [h]; exact top
      · rw [this, if_pos (by omega)]
    · rw [show (b.val + 1) / 32 = b.val / 32 by omega]
      split
      · rename_i h; rw [h, if_pos (by omega)]; exact top
      · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' y e q
    simp only [keygen.bound.sum_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have e2 : A (v.len.val / 32) = l.foldl xor (bytes out.val) := by simp only [A]; rw [List.take_of_length_le (by simp [lv])]
    refine List.ext_getElem (by rw [← e2, lA]; simp) fun d d1 d2 => ?_
    have hd : d < 32 := by simpa using d1
    have := q d hd
    rw [if_neg (by simp [lv]), e2, ← bytes_bang _ _ (by simpa using hd), getElem!_pos _ d d1, getElem!_pos _ d d2] at this
    exact this

end BoundKeys
end Refine.Pingo
