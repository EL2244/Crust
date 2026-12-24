import Rime.Counted.Proof.Bytes.Typed
open Cost Rime.Encoding Shared.Games
noncomputable section
set_option exponentiation.threshold 4000
namespace Rime.Counted.Strings
open Classical Finset
open Rime
open Common (Bytes)
open Rime.Encoding (le16 le64)
variable {p n a b m N : ℕ} {u v w y : Bytes}

theorem slice_mid (u v w : Bytes) : slice (pack (u ++ (v ++ w))) u.length v.length = body v := by rw [slice, pack_div, pack_mod]
theorem slice_low (h : 8 * (a + m) ≤ N) : slice (p % 2 ^ N) a m = slice p a m := by
  obtain ⟨k, rfl⟩ : ∃ k, N = 8 * a + (8 * m + k) := ⟨N - 8 * (a + m), by omega⟩
  rw [slice, slice, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem slice_shift : slice (p / 2 ^ (8 * a)) b m = slice p (a + b) m := by
  rw [slice, slice, Nat.div_div_eq_div_mul, ← pow_add, mul_add]
theorem slice_slice (h : b + m ≤ N) : slice (slice p a N) b m = slice p (a + b) m := by
  rw [← slice_shift, ← slice_low (p := p / 2 ^ (8 * a)) (N := 8 * N) (by omega)]; rfl
theorem slice_lt : slice p a m < 2 ^ (8 * m) := Nat.mod_lt _ (by positivity)
theorem body_inj (l : u.length = v.length) (e : body u = body v) : u = v :=
  Inj.out (α := Bytes) (congrArg Val.num (show pack u = pack v by rw [pack_eq, pack_eq, l, e]))
theorem body_append (u v : Bytes) : body (u ++ v) = body u + body v * 2 ^ (8 * u.length) := by
  simp [body, Nat.ofDigits_append, pow8]; ring
theorem le64_eq (k : ℕ) : le64 k = Groups.le 8 k := by simp [le64, Groups.le, List.range_succ, List.ofFn_succ]
theorem le16_eq (k : ℕ) : le16 k = Groups.le 2 k := by simp [le16, Groups.le, List.ofFn_succ]
theorem body_le64 (h : n < 2 ^ 64) : body (le64 n) = n := by rw [le64_eq, body_le]; exact Nat.mod_eq_of_lt h
theorem body_le16 (h : n < 2 ^ 16) : body (le16 n) = n := by rw [le16_eq, body_le]; exact Nat.mod_eq_of_lt h
theorem two_bytes (h : v.length = 2) : body v < 2 ^ 16 ∧ le16 (body v) = v :=
  have l : body v < 2 ^ 16 := by simpa [h] using body_lt v
  ⟨l, body_inj h.symm (body_le16 l)⟩
theorem of_len (h : v.length = n) : ∃ d : B n, d.bytes = v := by subst h; exact ⟨v.get, List.ofFn_get v⟩

def framed (ps : List Bytes) : Bytes := ps.flatMap fun x => le64 x.length ++ x
def Fills (ps : List Bytes) (fs : List Slot) : Prop := List.Forall₂ (fun v f => v.length = f.1 ∧ f.2 (body v)) ps fs
theorem marks_le : ∀ {fs : List Slot} {a}, laidOut p n a fs → a ≤ n
  | [], _, h => h.ge | _ :: _, _, h => by have := marks_le h.2.2; omega
theorem marks_of : ∀ {ps : List Bytes} {fs : List Slot} (u : Bytes), Fills ps fs → (u ++ framed ps).length < 2 ^ 64 →
    laidOut (pack (u ++ framed ps)) (u ++ framed ps).length u.length fs
  | _, _, u, .nil, _ => by simp [laidOut, framed]
  | _, _, u, .cons (a := v) (b := f) (l₁ := ps) h t, l => by
    have e : u ++ framed (v :: ps) = (u ++ le64 v.length ++ v) ++ framed ps := by simp [framed]
    have k := marks_of (u ++ le64 v.length ++ v) t (e ▸ l)
    have lv : v.length < 2 ^ 64 := by rw [e] at l; simp only [List.length_append] at l; omega
    have a₁ := slice_mid u (le64 v.length) (v ++ framed ps)
    have a₂ := slice_mid (u ++ le64 v.length) v (framed ps)
    rw [← e] at k
    simp only [List.length_append, le64_length, body_le64 lv, List.append_assoc] at a₁ a₂ k
    have e' : u ++ framed (v :: ps) = u ++ (le64 v.length ++ (v ++ framed ps)) := by simp [framed]
    refine ⟨by rw [e', a₁, h.1], by rw [e', ← h.1, a₂]; exact h.2, ?_⟩
    rw [← h.1, add_assoc, List.length_append]; exact k
theorem of_marks : ∀ {fs : List Slot} (u r : Bytes), laidOut (pack (u ++ r)) (u ++ r).length u.length fs → ∃ ps, Fills ps fs ∧ r = framed ps
  | [], u, r, h => ⟨[], .nil, by simpa [laidOut, framed] using h⟩
  | f :: fs, u, r, h => by
    have l := marks_le h.2.2
    rw [List.length_append] at l
    obtain ⟨c, v, t, rfl, lc, lv⟩ : ∃ c v t, r = c ++ (v ++ t) ∧ c.length = 8 ∧ v.length = f.1 :=
      ⟨r.take 8, (r.drop 8).take f.1, (r.drop 8).drop f.1, by simp, by simp; omega, by simp; omega⟩
    have a₁ := slice_mid u c (v ++ t); have a₂ := slice_mid (u ++ c) v t
    rw [List.length_append, List.append_assoc, lc, lv] at a₂
    rw [lc, h.1] at a₁
    have k := h.2.2
    rw [show u ++ (c ++ (v ++ t)) = (u ++ c ++ v) ++ t by simp, show u.length + 8 + f.1 = (u ++ c ++ v).length by simp; omega] at k
    obtain ⟨ps, hp, rfl⟩ := of_marks _ _ k
    have : c = le64 v.length := body_inj (by rw [lc, le64_length]) (by
      rw [lv, body_le64 (by have := body_lt c; rw [lc] at this; omega), a₁])
    exact ⟨v :: ps, .cons ⟨lv, a₂ ▸ h.2.1⟩ hp, by rw [this]; simp [framed]⟩

theorem body_padded (s : String) : body (padded s) = spell s := by
  rw [padded, body_append, show body (List.replicate (64 - s.length) 0) = 0 by simp [body]]; simp [spell]
theorem ascii_len (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
theorem padded_len {s : String} (h : s.length ≤ 26) : (padded s).length = 64 := by simp [padded, ascii_len]; omega
def Heads (y : Bytes) (s : String) : Prop := 64 ≤ y.length ∧ slice (pack y % 2 ^ 2048) 26 38 = 0 ∧ pack y % 2 ^ 208 = spell s
theorem heads_iff {s : String} (h : s.length ≤ 26) : Heads y s ↔ y.take 64 = padded s := by
  have sl : spell s < 2 ^ 208 := (body_lt _).trans_le (Nat.pow_le_pow_right two_pos (by rw [ascii_len]; omega))
  have key (l : 64 ≤ y.length) : slice (pack y % 2 ^ 2048) 26 38 = body (y.take 64) / 2 ^ 208 ∧ pack y % 2 ^ 208 = body (y.take 64) % 2 ^ 208 := by
    have e := pack_mod (y.take 64) (y.drop 64)
    rw [List.take_append_drop, List.length_take_of_le l] at e
    rw [slice_low (by omega), ← e, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), slice,
      show 8 * 64 = 208 + 8 * 38 from rfl, pow_add, Nat.mod_mul_right_div_self]
    exact ⟨rfl, rfl⟩
  refine ⟨fun ⟨l, a, b⟩ => body_inj (by rw [List.length_take_of_le l, padded_len h]) ?_, fun e => ?_⟩
  · rw [(key l).1] at a; rw [(key l).2] at b
    rw [body_padded, ← Nat.div_add_mod (body (y.take 64)) (2 ^ 208), a, b]; simp
  · have l : 64 ≤ y.length := by have := congrArg List.length e; rw [padded_len h, List.length_take] at this; omega
    rw [Heads, (key l).1, (key l).2, e, body_padded]
    exact ⟨l, Nat.div_eq_of_lt sl, Nat.mod_eq_of_lt sl⟩
def Framed (y : Bytes) (s : String) (fs : List Slot) : Prop := ∃ ps, Fills ps fs ∧ y = frame s ps
theorem frame_take {s : String} (h : s.length ≤ 26) (ps) : (frame s ps).take 64 = padded s := by
  rw [frame_eq, ← padded_len h, List.take_left]
theorem framed_iff {s : String} {fs : List Slot} (h : s.length ≤ 26) (l : y.length < 2 ^ 64) :
    Heads y s ∧ laidOut (pack y) y.length 64 fs ↔ Framed y s fs := by
  rw [heads_iff h]
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · have e : y = padded s ++ y.drop 64 := by rw [← a, List.take_append_drop]
    rw [e, ← padded_len h] at b
    obtain ⟨ps, hp, e'⟩ := of_marks _ _ b
    exact ⟨ps, hp, e.trans (by rw [padded_len h] at e'; rw [e']; rfl)⟩
  · rintro ⟨ps, hp, rfl⟩
    exact ⟨frame_take h ps, padded_len h ▸ marks_of (padded s) hp l⟩
end Rime.Counted.Strings
