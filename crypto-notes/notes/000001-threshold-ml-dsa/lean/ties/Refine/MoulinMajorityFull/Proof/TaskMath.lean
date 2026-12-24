import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.KeyShareForm
open Common MoulinMajority
open Rust
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Shared.Games Refine.MoulinMajorityFull.Code

theorem le_one (x : ℕ) : MoulinMajority.le 1 x = [.ofNat 256 x] := by simp [MoulinMajority.le]
theorem le_two {x : ℕ} (h : x < 256) : MoulinMajority.le 2 x = [.ofNat 256 x, 0] := by
  simp [MoulinMajority.le, List.range_succ, Nat.div_eq_of_lt h]
theorem ofNat_byte (x : U8) : Fin.ofNat 256 x.val = byte x := Fin.ext (Nat.mod_eq_of_lt (byte x).isLt)
theorem le_byte (x : U8) : MoulinMajority.le 1 x.val = [byte x] := by rw [le_one, ofNat_byte]
theorem version_length : version.length = 10 := by decide

theorem flatMap_le (l : List ℕ) : l.flatMap (MoulinMajority.le 1) = l.map (Fin.ofNat 256) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, le_one, ih]
theorem counted_cons (l : List ℕ) : counted l = .ofNat 256 l.length :: l.map (Fin.ofNat 256) := by
  rw [counted, le_one, flatMap_le]; rfl
theorem counted_nats (l : List U8) : counted (nats l) = .ofNat 256 l.length :: bytes l := by
  simp only [counted_cons, nats, bytes, List.map_map, List.length_map, Function.comp_def, ofNat_byte]
theorem counted_length (l : List ℕ) : (counted l).length = l.length + 1 := by simp [counted_cons]
theorem nats_lt (l : List U8) : ∀ x ∈ nats l, x < 256 := by
  simp only [nats, List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  exact (byte x).isLt
theorem map_val_ofNat {l : List ℕ} (hl : ∀ x ∈ l, x < 256) : (l.map (Fin.ofNat 256)).map (·.val) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hl x hx)
theorem counted_tail {l : List ℕ} (hl : ∀ x ∈ l, x < 256) : (counted l).tail.map (·.val) = l := by
  rw [counted_cons, List.tail_cons, map_val_ofNat hl]
theorem counted_inj {a b : List ℕ} (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) (h : counted a = counted b) : a = b := by
  rw [← counted_tail ha, h, counted_tail hb]
theorem pairwise_take_succ {l : List ℕ} {k : ℕ} (hk : k + 1 < l.length) (h : (l.take (k + 1)).Pairwise (· < ·))
    (e : l[k] < l[k + 1]) : (l.take (k + 2)).Pairwise (· < ·) := by
  rw [List.take_succ_eq_append_getElem hk, List.pairwise_append]
  refine ⟨h, by simp, fun a ha b hb => ?_⟩
  obtain rfl : b = l[k + 1] := by simpa using hb
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 ha
  rcases (show i < k ∨ i = k by omega) with hh | rfl
  · have := List.pairwise_iff_getElem.1 h i k (by simp; omega) (by simp; omega) hh
    simp only [List.getElem_take] at this
    omega
  · exact e

def spaced (l : Bytes) : Bytes := l.flatMap fun x => [x, 0]
theorem spaced_length (l : Bytes) : (spaced l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [spaced, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
theorem spaced_snoc (l : Bytes) (x : Fin 256) : spaced (l ++ [x]) = spaced l ++ [x, 0] := by simp [spaced]
theorem spaced_inj : ∀ {a b : Bytes}, spaced a = spaced b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [spaced] at h
  | x :: a, y :: b, h => by
    simp only [spaced, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    rw [h.1, spaced_inj h.2]
theorem spaced_odd : ∀ (l : Bytes) (i : ℕ), (spaced l).getD (2 * i + 1) 0 = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => spaced_odd l i
theorem widened_eq {l : List ℕ} (hl : ∀ x ∈ l, x < 256) : widened l = .ofNat 256 l.length :: spaced (l.map (Fin.ofNat 256)) := by
  rw [widened, le_one, spaced, List.flatMap_map]
  exact congrArg _ (List.flatMap_congr fun x hx => le_two (hl x hx))
theorem widened_nats (l : List U8) : widened (nats l) = .ofNat 256 l.length :: spaced (bytes l) := by
  rw [widened_eq (nats_lt l)]
  simp only [nats, bytes, List.map_map, List.length_map, Function.comp_def, ofNat_byte]
theorem widened_inj {a b : List ℕ} (ha : ∀ x ∈ a, x < 256) (hb : ∀ x ∈ b, x < 256) (h : widened a = widened b) : a = b := by
  rw [widened_eq ha, widened_eq hb, List.cons.injEq] at h
  rw [← map_val_ofNat ha, spaced_inj h.2, map_val_ofNat hb]

theorem total_le {m : ℕ} (hm : m < 2 ^ 61) : ∀ {l : List ℕ}, (∀ n ∈ l, n ≤ m) → Code.total l ≤ l.length * (m + 9)
  | [], _ => by simp
  | n :: l, h => by
    have := h n (by simp)
    have := digits_le (x := 8 * n) (by omega)
    have := total_le hm (l := l) fun x hx => h x (by simp [hx])
    rw [total_cons, List.length_cons, add_one_mul]; omega
theorem widened_length (l : List ℕ) : (widened l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [widened, List.flatMap_cons, List.length_append, little_length, List.length_cons] at ih ⊢; omega
theorem Asked.parts_le {a : Asked} (h : a.Fits) : a.parts.length ≤ 8 ∧ ∀ p ∈ a.parts, p.length ≤ 511 := by
  obtain ⟨k, t, r, s, x, y, z, p⟩ := a
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := h2.1
  have : (if k = 3 then widened s else counted s).length ≤ 511 := by
    split <;> simp only [widened_length, counted_length] at * <;> omega
  cases x <;> cases y <;> cases z <;> cases p <;> simp_all [Asked.parts, version_length]
theorem Asked.short {a : Asked} (h : a.Fits) : (encode a.parts).length < 2 ^ 20 := by
  have := total_le (m := 511) (by decide) (l := a.parts.map List.length) (by simpa using (Asked.parts_le h).2)
  have := (Asked.parts_le h).1
  rw [encode_length]
  simp only [List.length_map] at *
  omega
theorem Asked.decode {a : Asked} (h : a.Fits) : decodeParts (encode a.parts) = some a.parts :=
  decodeParts_encode ((Asked.short h).trans (by decide))
theorem Asked.parts_inj {a b : Asked} (ha : a.Fits) (hb : b.Fits) (e : a.parts = b.parts) : a = b := by
  obtain ⟨k, t, r, s, x, y, z, p⟩ := a
  obtain ⟨k', t', r', s', x', y', z', p'⟩ := b
  have sa := ha.parties.2.2
  have sb := hb.parties.2.2
  simp only [Asked.parts, List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and] at e
  obtain ⟨rfl, rfl, rfl, e4, e5, e6⟩ := e
  obtain rfl : s = s' := by
    split at e4
    · exact widened_inj sa sb e4
    · exact counted_inj sa sb e4
  have ka := ha.kind
  have kb := hb.kind
  have pa := ha.pack
  have pb := hb.pack
  clear ha hb
  cases p <;> cases p' <;> cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> simp_all [Prod.ext_iff]
theorem Asked.of_key {roster : Bytes} {s : List ℕ} (hr : roster.length = 64) (hs : Rising s) (K : Fin 256) :
    Asked.Fits ⟨1, K, roster, s, none, none, none, none⟩ ∧
      Asked.parts ⟨1, K, roster, s, none, none, none, none⟩ = [version, [1], [K], roster, counted s, []] :=
  ⟨⟨hr, hs, by simp, by simp, by simp⟩, rfl⟩
theorem Asked.of_batch {roster x y : Bytes} {s : List ℕ} (hr : roster.length = 64) (hs : Rising s) (hx : x.length = 64)
    (hy : y.length = 64) (K : Fin 256) : Asked.Fits ⟨2, K, roster, s, some x, none, some y, none⟩ ∧
      Asked.parts ⟨2, K, roster, s, some x, none, some y, none⟩ = [version, [2], [K], roster, counted s, x, y] :=
  ⟨⟨hr, hs, by simp [hx, hy], by simp, by simp⟩, rfl⟩
theorem Asked.of_reshare {roster x y z : Bytes} {s : List ℕ} (hr : roster.length = 64) (hs : Rising s) (hx : x.length = 64)
    (hy : y.length = 64) (hz : z.length = 64) (K : Fin 256) : Asked.Fits ⟨3, K, roster, s, some x, some y, some z, none⟩ ∧
      Asked.parts ⟨3, K, roster, s, some x, some y, some z, none⟩ =
        [version, [3], [K], roster, MoulinMajority.le 1 s.length ++ s.flatMap (MoulinMajority.le 2), x, y, z] :=
  ⟨⟨hr, hs, by simp [hx, hy, hz], by simp, by simp⟩, rfl⟩
theorem Asked.of_packed {roster x y : Bytes} {s : List ℕ} (hr : roster.length = 64) (hs : Rising s) (hx : x.length = 64)
    (hy : y.length = 64) (K k w : Fin 256) : Asked.Fits ⟨4, K, roster, s, some x, none, some y, some (k, w)⟩ ∧
      Asked.parts ⟨4, K, roster, s, some x, none, some y, some (k, w)⟩ = [version, [4], [K], roster, counted s, x, [k, w], y] :=
  ⟨⟨hr, hs, by simp [hx, hy], by simp, by simp⟩, rfl⟩

theorem sixties_nil : sixties [] = [] := rfl
theorem sixties_cons {y : Bytes} (hy : y ≠ []) : sixties y = y.take 64 :: sixties (y.drop 64) := by
  have hl := List.length_pos_iff.2 hy
  rw [sixties, sixties, show (y.length + 63) / 64 = ((y.drop 64).length + 63) / 64 + 1 by rw [List.length_drop]; omega]
  rfl
theorem sixties_flatten : ∀ {l : List Bytes}, (∀ s ∈ l, s.length = 64) → sixties l.flatten = l
  | [], _ => rfl
  | s :: l, h => by
    have hs : s.length = 64 := h s (by simp)
    rw [List.flatten_cons, sixties_cons (by intro e; simp [List.append_eq_nil_iff.1 e |>.1] at hs),
      List.take_left' hs, List.drop_left' hs, sixties_flatten fun x hx => h x (by simp [hx])]
end Refine.MoulinMajorityFull
