import Refine.Rime87.Statement.Calls
import Refine.Rime87.Proof.Params
/-! # Strings of equal parts, and what a description is as bytes -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Common Rust Rime.Mldsa87.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The first k parts of m bytes. -/
def slices (x : Bytes) (m k : ℕ) : List Bytes := (List.range k).map fun j => (x.drop (m * j)).take m
theorem slices_succ (x : Bytes) (m k : ℕ) : slices x m (k + 1) = slices x m k ++ [(x.drop (m * k)).take m] := by
  simp [slices, List.range_succ]
@[simp] theorem slices_length (x : Bytes) (m k : ℕ) : (slices x m k).length = k := by simp [slices]
theorem slices_nodup {x : Bytes} {m k n : ℕ} (h : k ≤ n) (hn : (slices x m n).Nodup) : (slices x m k).Nodup :=
  hn.sublist ((List.range_sublist.2 h).map _)
theorem slices_flatMap {m : ℕ} (l : List (B m)) (y : Bytes) : slices (l.flatMap B.bytes ++ y) m l.length = l.map B.bytes := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < l.length := by simpa using h1
  have : m * k ≤ (l.flatMap B.bytes).length := by rw [flatMap_bytes_length]; exact Nat.mul_le_mul_left _ hk.le
  simp only [slices, List.getElem_map, List.getElem_range]
  rw [List.drop_append_of_le_length this, drop_flatMap, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.append_assoc,
    List.take_left' (length_B _)]
theorem flatten_slices (x : Bytes) (m : ℕ) : ∀ k, (slices x m k).flatten = x.take (m * k)
  | 0 => by simp [slices]
  | k + 1 => by rw [slices_succ, List.flatten_append, flatten_slices x m k, Nat.mul_succ, List.take_add]; simp

/-- The head has five bytes, the version 1, no count of attempts, and a name that fits. -/
def Headed (b : Bytes) : Prop := 5 ≤ b.length ∧ b[0]! = 1 ∧ (b[1]!).val % 64 < 32 ∧ 5 + (b[4]!).val ≤ b.length
/-- n distinct keys follow the name, and nothing else. -/
def Parsed (b : Bytes) (n : ℕ) : Prop :=
  b.length = 5 + (b[4]!).val + 2592 * n ∧ (slices (b.drop (5 + (b[4]!).val)) 2592 n).Nodup
/-- The place of the name's first byte, after the count of attempts if there is one. -/
def nameAt : ℕ := if Form.fewer then 7 else 5
/-- The head has five bytes, the version 1, the count of attempts that the form has, and a name that fits. -/
def Heads (b : Bytes) : Prop := 5 ≤ b.length ∧ b[0]! = 1 ∧ (32 ≤ (b[1]!).val % 64 ↔ Form.fewer) ∧ nameAt + (b[4]!).val ≤ b.length
/-- The head names the row. -/
def Named (ρ : Row) (b : Bytes) : Prop := b[1]! = suite ρ ∧ (b[2]!).val = ρ.t ∧ (b[3]!).val = ρ.n ∧
  (Form.fewer → Rust.number ((b.drop 5).take 2) = ρ.K)
def Rests (b : Bytes) (n : ℕ) : Prop :=
  b.length = nameAt + (b[4]!).val + 2592 * n ∧ (slices (b.drop (nameAt + (b[4]!).val)) 2592 n).Nodup
theorem suite_fewer (ρ : Row) : 32 ≤ (suite ρ).val % 64 ↔ Form.fewer := by unfold suite; split_ifs <;> simp [*] <;> decide
theorem count_length (ρ : Row) : 5 + ((attempts ρ).elim [] le16).length = nameAt := by rw [attempt_length, nameAt]; split <;> rfl
theorem described (hρ : ρ ∈ served) (label : Bytes) (keys : List (B 2592)) (hl : label.length < 256) (hk : keys.length = ρ.n) :
    let b := [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 label.length] ++ (attempts ρ).elim [] le16 ++ label ++ keys.flatMap B.bytes
    Heads b ∧ Named ρ b ∧ b.length = nameAt + (b[4]!).val + 2592 * ρ.n ∧
      slices (b.drop (nameAt + (b[4]!).val)) 2592 ρ.n = keys.map B.bytes := by
  obtain ⟨-, h1, h2⟩ := masked_bounds ρ hρ
  have K := (masked_facts ρ hρ).1
  have cl := count_length ρ
  intro b
  have e4 : (b[4]!).val = label.length := Nat.mod_eq_of_lt hl
  have len : b.length = nameAt + label.length + 2592 * ρ.n := by
    simp only [b, List.length_append, flatMap_bytes_length, hk, ← cl]; rfl
  refine ⟨⟨by omega, rfl, suite_fewer ρ, by omega⟩, ⟨rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), fun f => ?_⟩, by omega, ?_⟩
  · simp only [b, attempts, f, if_true, Option.elim_some, List.append_assoc]
    rw [List.drop_left' (i := 5) (by rfl), List.take_left' (i := 2) (by rfl), le16_eq, Rust.number_le]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [e4, List.drop_left' (by simp only [List.length_append, ← cl]; rfl), ← hk, ← slices_flatMap keys [], List.append_nil]
theorem Describes.parts {b : Bytes} (h : Describes b) : Heads b ∧ ∃ ρ ∈ served, Named ρ b ∧ Rests b ρ.n := by
  obtain ⟨ρ, hρ, label, keys, hl, hi, rfl⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := described hρ label (List.ofFn keys) hl (by simp)
  exact ⟨h1, ρ, hρ, h2, h3, h4 ▸ (List.nodup_ofFn.2 hi).map fun _ _ => inj_B.1⟩
theorem two_bytes (x y : Fin 256) : [x, y] = le16 (Rust.number [x, y]) := by
  have := x.isLt; have := y.isLt
  have e : Rust.number [x, y] = x.val + 256 * y.val := by simp [Rust.number, Nat.ofDigits]
  simp only [le16, e, List.cons.injEq, and_true]
  exact ⟨Fin.ext (by simp only [Fin.val_ofNat]; omega), Fin.ext (by simp only [Fin.val_ofNat]; omega)⟩
theorem describes_of {b : Bytes} (hρ : ρ ∈ served) (h : Heads b) (hn : Named ρ b) (hp : Rests b ρ.n) : Describes b := by
  obtain ⟨-, h1, h2⟩ := masked_bounds ρ hρ
  have cl := count_length ρ
  match b, h, hn, hp with
  | a0 :: a1 :: a2 :: a3 :: a4 :: tl₀, ⟨_, e0, _, hl⟩, ⟨e1, e2, e3, e5⟩, ⟨hlen, hnd⟩ =>
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_cons, List.drop_succ_cons, List.drop_zero] at e0 e1 e2 e3 e5 hl hlen hnd
    obtain ⟨tl, rfl⟩ : ∃ tl, tl₀ = (attempts ρ).elim [] le16 ++ tl := by
      unfold attempts nameAt at *
      split
      · rename_i f
        rw [if_pos f] at hl
        refine ⟨tl₀.drop 2, ?_⟩
        match tl₀, hl, e5 with
        | x :: y :: r, _, e5 => rw [Option.elim_some, ← e5 f]; exact congrArg (· ++ r) (two_bytes x y)
        | [], hl, _ | [_], hl, _ => simp at hl; omega
      · exact ⟨tl₀, rfl⟩
    rw [← cl, show 5 + ((attempts ρ).elim [] le16).length + a4.val = ((attempts ρ).elim [] le16).length + a4.val + 1 + 1 + 1 + 1 + 1 by omega] at hnd
    simp only [List.drop_succ_cons, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.nil_append] at hnd
    rw [List.length_append] at hl hlen
    have part (j : Fin ρ.n) : B.bytes (fix 2592 ((tl.drop a4.val).drop (2592 * j))) = ((tl.drop a4.val).drop (2592 * j)).take 2592 :=
      bytes_fix _ (by have := j.isLt; simp only [List.length_drop]; omega)
    have e : (List.ofFn fun j : Fin ρ.n => fix 2592 ((tl.drop a4.val).drop (2592 * j))).map B.bytes = slices (tl.drop a4.val) 2592 ρ.n :=
      List.ext_getElem (by simp) fun k k1 k2 => by
        simp only [List.getElem_map, List.getElem_ofFn, slices, List.getElem_range]; exact part ⟨k, by simpa using k2⟩
    have ll : (tl.take a4.val).length = a4.val := by simp; omega
    refine ⟨ρ, hρ, tl.take a4.val, fun j => fix 2592 ((tl.drop a4.val).drop (2592 * j)), by rw [ll]; exact a4.isLt,
      List.nodup_ofFn.1 (List.Nodup.of_map _ (e ▸ hnd)), ?_⟩
    rw [List.flatMap_def, e, flatten_slices, List.take_of_length_le (l := tl.drop a4.val) (by rw [List.length_drop]; omega), List.append_assoc, List.take_append_drop, ll, e0, e1,
      ← e2, ← e3]
    simp
theorem params_eq (p : Description (G φ κ)) : paramsBytes (wire φ κ) p = [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n,
    .ofNat 256 p.name.length] ++ (attempts ρ).elim [] le16 ++ p.name ++ ((parties _).map p.keys).flatMap (B.bytes (n := 2592)) := by
  simp [paramsBytes, Wire.attemptBytes, List.flatMap_map]
theorem keys_map (p : Description (G φ κ)) : ((parties (G φ κ)).map p.keys).map (B.bytes (n := 2592)) =
    (parties _).map fun j => B.bytes (n := 2592) (p.keys j) := by
  generalize B.bytes (n := 2592) = f; exact List.map_map ..
theorem params_length (p : Description (G φ κ)) : (paramsBytes (wire φ κ) p).length ≤ 7 + p.name.length + 2592 * ρ.n := by
  have : nameAt ≤ 7 := by unfold nameAt; split <;> omega
  have := count_length ρ
  rw [params_eq]; simp only [List.length_append, flatMap_bytes_length, List.length_map, parties_length, List.length_cons, List.length_nil]; omega
theorem params_describes (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) : Describes (paramsBytes (wire φ κ) p) :=
  ⟨ρ, hρ, p.name, p.keys, hp.1, hp.2, by rw [params_eq, parties, ← List.ofFn_eq_map]⟩
end Rime.Mldsa87.MaskedForm.Tie
