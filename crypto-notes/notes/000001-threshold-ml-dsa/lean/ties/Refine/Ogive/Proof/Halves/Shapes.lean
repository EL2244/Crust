import Refine.Ogive.Proof.Halves.Words
/-! # Lengths and ranges of halves, pads and responses -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}
omit X

theorem digit_value {L a d : ℕ} (ha : a < 2 ^ 4) (hd : d < L) : L * a + d < 16 * L := by nlinarith
theorem group_bits (h : ρ.L = 22 ∨ ρ.L = 24) :
    ((List.range ρ.groups).map fun n => ρ.span (ρ.digits n)).sum = ρ.digitBits := by
  rcases h with k | k
  · obtain ⟨a, b, -, -, c, -⟩ := Row.sizes_22 k
    simp only [Row.digits, Row.span, a, b, c, k]; decide +kernel
  · obtain ⟨a, b, -, -, c, -⟩ := Row.sizes_24 k
    simp only [Row.digits, Row.span, a, b, c, k]; decide +kernel
theorem enc_length (h : ρ ∈ rows) {v : List ℕ} (hv : v.length = 768) : (ρ.enc v).length = ρ.h := by
  unfold Row.enc Row.h
  split
  · rw [pack_length, hv]; omega
  · rename_i he
    simp [pack_length, hv, List.length_flatMap, group_bits (Row.odd h he)]
theorem dec_shape (h : ρ ∈ rows) {b : Bytes} {v : List ℕ} (e : ρ.dec b = some v) :
    b.length = ρ.h ∧ v.length = 768 ∧ ∀ y ∈ v, y < ρ.m := by
  simp only [Row.dec] at e
  split_ifs at e with h1 h2 h3 <;> obtain rfl := Option.some.inj e <;> refine ⟨by simpa using h1, by simp, fun y hy => ?_⟩ <;>
    obtain ⟨p, -, rfl⟩ := mem_upTo.1 hy
  · rw [(Row.even_sizes h2).2.1]; exact field_lt ..
  · have := Row.odd h h2
    rw [Row.m, if_neg (by omega)]
    exact digit_value (field_lt ..) (Nat.mod_lt _ (by omega))
theorem pad_shape (h : ρ ∈ rows) {b : Bytes} {v : List ℕ} (e : ρ.pad b = some v) : v.length = 768 ∧ ∀ y ∈ v, y < ρ.m := by
  simp only [Row.pad] at e
  split_ifs at e with h2 h3 <;> obtain rfl := Option.some.inj e <;> refine ⟨by simp, fun y hy => ?_⟩ <;>
    obtain ⟨p, hp, rfl⟩ := mem_upTo.1 hy
  · rw [(Row.even_sizes h2).2.1]; exact field_lt ..
  · have := Row.odd h h2
    rw [Row.m, if_neg (by omega)]
    refine digit_value (field_lt ..) ?_
    rw [getElem!_pos _ p (by omega), List.getElem_map]
    exact Nat.mod_lt _ (by omega)
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, e => by simp at e; subst e; exact .nil
  | a :: l, r, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, s, hs, rfl⟩ := e
    exact .cons hb (mapM_some hs)
theorem pads_shape (h : ρ ∈ rows) {s : Stream} {a K : ℕ} {l : List (List ℕ)} (e : ρ.pads s a K = some l) :
    l.length = K ∧ ∀ v ∈ l, v.length = 768 ∧ ∀ y ∈ v, y < ρ.m := by
  have := mapM_some e
  refine ⟨by simpa using this.length_eq.symm, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact pad_shape h (List.forall₂_iff_get.1 this |>.2 i (by rw [this.length_eq]; exact hi) hi)
theorem respond_shape (y W : Pair) (u : ℤ) : (respond y W u).length = 1280 ∧ ∀ v ∈ respond y W u, v < P := by
  refine ⟨List.length_ofFn, fun v hv => ?_⟩
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hv
  have := Int.emod_lt_of_pos (y.1 p + u * W.1 p) (b := (P : ℕ)) (by decide)
  have : (0 : ℤ) < (P : ℕ) := by decide
  omega
theorem mask_shape (s : Stream) : (mask s).length = 640 ∧ ∀ v ∈ mask s, v < P := by
  refine ⟨by simp [mask], fun v hv => ?_⟩
  obtain ⟨p, -, rfl⟩ := mem_upTo.1 hv
  exact Nat.mod_lt _ (by decide)
theorem unpack20_shape {b : Bytes} {v : List ℕ} (e : unpack20 b = some v) : v.length = 640 ∧ ∀ y ∈ v, y < P := by
  simp only [unpack20] at e
  split_ifs at e with h
  obtain rfl := Option.some.inj e
  exact ⟨by simp, h⟩
theorem pack20_length {v : List ℕ} (h : v.length = 640) : (pack 20 v).length = 1600 := by rw [pack_length, h]
end Refine.Ogive
