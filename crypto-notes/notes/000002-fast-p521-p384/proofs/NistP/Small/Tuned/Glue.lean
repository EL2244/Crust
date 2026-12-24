import NistP.Small.Check.Routine
import NistP.Small.Tuned.GlueArith
import NistP.Small.X86.Lanes
import NistP.Small.Early
import NistP.Small.Words.Refs
import NistP.Cert.Shell.P521.Defs
import NistP.Cert.Shell.Facts
import NistP.Kernel.All
/-! # What the handler of TIMES computes around the routine -/
namespace NistP.Small.X86.Tuned
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv NistP.Shell NistP.Shell.P521
set_option exponentiation.threshold 700

def none' : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

theorem seg_words {σ x n} (e : words x (List.range n) = Inv.seg σ 0 n) {s k} (h : s + k ≤ n) : Inv.seg σ s k = words x (List.range' s k) := by
  refine List.ext_getElem (by simp [words]) fun i a b => ?_
  have i' : i < k := by simpa using a
  have := congrArg (·.getD (s + i) 0) e
  rw [Inv.seg_getD (by omega)] at this
  simpa [Inv.seg, words, show s + i < n by omega] using this.symm

theorem val_wsum (k : ℕ) : ∀ (l : List W) (s : ℕ), wsum ((List.range' s l.length).map (k * ·)) l = 2 ^ (k * s) * val k l
  | [], _ => by simp [wsum, val]
  | w :: l, s => by
    have := val_wsum k l (s + 1)
    simp only [wsum, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.sum_cons, val] at this ⊢
    rw [this]; ring
theorem val_number : ∀ l : List W, wv l = number l
  | [] => rfl
  | w :: l => by rw [number, ← val_number l]; rfl
theorem words_all {l : List W} {n} (h : l.length = n) : words l (List.range n) = l := Cert.Inv.range_map_getD h
theorem below_zip : ∀ {b : List ℕ} {l : List W}, Below b l ↔ ∀ e ∈ l.zip b, e.1.toNat ≤ e.2
  | [], _ => by simp [Below]
  | _ :: _, [] => by simp [Below]
  | _ :: _, _ :: _ => by simp [Below, below_zip]

def at58 : List ℕ := (List.range' 0 9).map (58 * ·)

theorem limbs_ok {x : List W} (l : x.length = 9) (h : number x < P521.p) : Can (parts.limbs.eval none' x) ∧ lv (parts.limbs.eval none' x) = number x := by
  obtain ⟨n, t, e⟩ := through1 (GlueArith.limbs.refines none') (gs := [.number (List.range 9) params521.p]) (o := .limbs (List.range 9) at58 (bound (2 ^ 58 - 1) (2 ^ 57 - 1)) (some params521.p)) (k := 9) (c := 1)
    (by decide +kernel) (by decide +kernel) (x := x) (.cons (number_holds (by rwa [words_all l])) .nil)
  have m : (parts.limbs.eval none' x).length = 9 := rfl
  rw [Cert.Inv.range_map_getD m] at t
  simp only [Group.Holds, words_all m, words_all l] at t e
  obtain ⟨_, a, b⟩ := GlueArith.limbs.steps ((number x : ℕ) : ZMod params521.p)
  have v : lv (parts.limbs.eval none' x) = number x := by
    have := val_wsum 58 (parts.limbs.eval none' x) 0
    rw [m, show List.map _ _ = at58 from rfl, t.2] at this
    have q : ((n : ℕ) : ZMod params521.p) = (number x : ℕ) := by simpa [b, a] using e
    have lt : n < params521.p := t.2 ▸ t.1.2.2 _ rfl
    have r := (ZMod.natCast_eq_natCast_iff' _ _ _).1 q
    rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (show _ < params521.p from h)] at r
    rw [Nat.mul_zero, pow_zero, one_mul] at this
    exact this.symm.trans r
  exact ⟨⟨below_zip.2 t.1.2.1, v ▸ h⟩, v⟩

theorem words_ok {r : List W} (l : r.length = 9) (h : Cls 8 r) : number (parts.words.eval none' r) < 2 * P521.p ∧ (number (parts.words.eval none' r) : P521.F) = fe r := by
  have w : wsum at58 r = lv r := by simpa [l, at58] using val_wsum 58 r 0
  obtain ⟨n, t, e⟩ := through1 (GlueArith.words.refines none') (gs := [.limbs (List.range 9) at58 (bound (8 * (2 ^ 58 + 2 ^ 16)) (8 * (2 ^ 57 + 2 ^ 16))) none]) (o := .result (List.range 9) (some (2 * params521.p))) (k := 9) (c := 1)
    (by decide +kernel) (by decide +kernel) (x := r) (ns := [lv r]) (.cons ⟨by rw [words_all l]; exact ⟨l, below_zip.1 h, nofun⟩, by rw [words_all l, w]⟩ .nil)
  have m : (parts.words.eval none' r).length = 9 := rfl
  rw [Cert.Inv.range_map_getD m] at t
  have t := result_holds t
  rw [words_all m] at t
  obtain ⟨_, a, b⟩ := GlueArith.words.steps ((lv r : ℕ) : ZMod params521.p)
  refine ⟨t.1 ▸ t.2 _ rfl, ?_⟩
  rw [t.1]
  show ((n : ℕ) : ZMod params521.p) = (lv r : ℕ)
  simpa [b, a] using e

theorem sub_words (x : List W) : ∀ k o, sub x o k = words x (List.range' o k)
  | 0, _ => rfl
  | k + 1, o => by rw [List.range'_succ, words, List.map_cons, ← words, ← sub_words x k]; rfl

end NistP.Small.X86.Tuned
