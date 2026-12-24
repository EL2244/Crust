import Refine.OgiveGame.Proof.Readable.Frames
import Refine.OgiveGame.Proof.Bytes
/-! # Encodings fix their values -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Finset Function Common
open Rust (le number fix le_length)
open _root_.Ogive (Bits Hash Key Word Counts Seats below)
variable {f : Shape} {Y : Setup f}

theorem flat_inj {n : ℕ} (hn : 0 < n) : ∀ {a b : List Bytes}, (∀ x ∈ a, x.length = n) → (∀ x ∈ b, x.length = n) → a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, h, e => by
    have := congrArg List.length e; have := h y (by simp)
    simp only [List.flatten_cons, List.length_append, List.flatten_nil, List.length_nil] at *; omega
  | x :: _, [], h, _, e => by
    have := congrArg List.length e; have := h x (by simp)
    simp only [List.flatten_cons, List.length_append, List.flatten_nil, List.length_nil] at *; omega
  | x :: a, y :: b, h, h', e => by
    obtain ⟨rfl, k⟩ := List.append_inj e ((h x (by simp)).trans (h' y (by simp)).symm)
    rw [flat_inj hn (fun z m => h z (by simp [m])) (fun z m => h' z (by simp [m])) k]
theorem flat_length {n : ℕ} {a : List Bytes} (h : ∀ x ∈ a, x.length = n) : a.flatten.length = n * a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [h x (by simp), ih fun z m => h z (by simp [m]), Nat.mul_add, Nat.add_comm]
theorem two_inj {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) : le 2 a = le 2 b ↔ a = b := ⟨le_inj ha hb, congrArg _⟩
theorem one_inj {a b : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) : le 1 a = le 1 b ↔ a = b := ⟨le_inj ha hb, congrArg _⟩
theorem bool_inj {a b : Bool} : le 1 a.toNat = le 1 b.toNat ↔ a = b := by revert a b; decide
theorem word_inj {a b : Word} : le 8 (wordNat a) = le 8 (wordNat b) ↔ a = b := by rw [le_wordNat, le_wordNat, bits_inj]
theorem pair_inj {x y : Key × Key} : bits x.1 ++ bits x.2 = bits y.1 ++ bits y.2 ↔ x = y := ⟨fun h => by
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  exact Prod.ext (bits_inj.1 a) (bits_inj.1 b), fun h => h ▸ rfl⟩
theorem four_inj {x y x' y' : Key × Key} : bits x.1 ++ bits x.2 ++ bits y.1 ++ bits y.2 = bits x'.1 ++ bits x'.2 ++ bits y'.1 ++ bits y'.2 ↔
    x = x' ∧ y = y' := ⟨fun h => by
  rw [List.append_assoc, List.append_assoc (_ ++ _)] at h
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  exact ⟨pair_inj.1 a, pair_inj.1 b⟩, fun h => h.1 ▸ h.2 ▸ rfl⟩
theorem h_small {ρ : Row} (h : ρ ∈ rows) : ρ.h ≤ 1000 := by
  unfold Row.h
  split
  · unfold Row.w; split <;> omega
  · rcases Row.odd h ‹_› with k | k <;> simp only [Row.digitBits, Row.full, Row.span, k] <;> decide +kernel
theorem party_inj (fit : Y.Fit) {i j : Y.Party} : le 2 (i.val + 1) = le 2 (j.val + 1) ↔ i = j := by
  have := fit.small; have : i.val < Y.N := i.2; have : j.val < Y.N := j.2
  rw [two_inj (by omega) (by omega), Nat.succ_inj, Fin.val_inj]
theorem set_inj (fit : Y.Fit) {G G' : Finset Y.Party} : le 2 (setOf G) = le 2 (setOf G') ↔ G = G' := by
  rw [two_inj (setOf_le fit.small _) (setOf_le fit.small _), setOf_injective.eq_iff]
theorem seat_inj (fit : Y.Fit) {S S' : Seats f Y.Γ} (h : _root_.Ogive.Seated f S) (h' : _root_.Ogive.Seated f S') :
    le 2 (seats S) = le 2 (seats S') ↔ S = S' :=
  ⟨fun e => seats_inj fit h h' ((two_inj (seats_lt fit _) (seats_lt fit _)).1 e), fun e => e ▸ rfl⟩
theorem sumBytes_le (fit : Y.Fit) {K : ℕ} (k : K ≤ 64) (x : Fin 64 → Y.Γ.ρ.Wrap) : (sumBytes K x).length ≤ 128000 := by
  rw [sumBytes_length fit k]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 k) (h_small fit.row)).trans (by norm_num)
/-- Each entry is a field of the bytes, also from s on. -/
theorem told_field {s : ℕ} (k : s ≤ 64) {x : Counts Y.Γ} (hx : x = below s x) (t : Fin 64) :
    field (toldBytes s x) (Y.ρ.bits * t) Y.ρ.bits = (x t).val := by
  by_cases h : t.val < s
  · exact field_toldBytes k x t h
  · rw [hx, below_of_le _ (not_lt.1 h), ZMod.val_zero]
    refine sum_eq_zero fun e _ => if_neg ?_
    have := Nat.mul_le_mul_left Y.ρ.bits (not_lt.1 h)
    rw [(toldBytes_holds k _).2 _ (by rw [Nat.mul_comm s]; omega)]
    simp
theorem told_inj {s s' : ℕ} (k : s ≤ 64) (k' : s' ≤ 64) {x y : Counts Y.Γ} (hx : x = below s x) (hy : y = below s' y)
    (e : toldBytes s x = toldBytes s' y) : x = y :=
  funext fun t => ZMod.val_injective (2 ^ Y.ρ.bits) ((told_field k hx t).symm.trans (e ▸ told_field k' hy t))
theorem asks_le (fit : Y.Fit) {n s : ℕ} (k : s ≤ 64) {r : Ogive.Request Y.Γ} {b} (h : Asks n s r b) : b.length ≤ 100 := by
  rcases r with _ | ⟨_, _, x⟩ | ⟨_, x⟩
  · obtain ⟨-, -, -, rfl⟩ := h; simp
  · obtain ⟨-, -, -, -, rfl⟩ := h; have := toldBytes_length fit k x; simp; omega
  · obtain ⟨-, -, -, rfl⟩ := h; have := toldBytes_length fit k x; simp; omega
theorem asks_inj (fit : Y.Fit) {n s s' : ℕ} (k : s ≤ 64) (k' : s' ≤ 64) {r r' : Ogive.Request Y.Γ} {b} (h : Asks n s r b)
    (h' : Asks n s' r' b) : r = r' := by
  have head {m m' a a' : ℕ} {x y : Bytes} (hm : m < 2 ^ 8) (hm' : m' < 2 ^ 8) (ha : a < 2 ^ 16) (ha' : a' < 2 ^ 16)
      (e : le 1 m ++ le 2 a ++ x = le 1 m' ++ le 2 a' ++ y) : m = m' ∧ a = a' ∧ x = y := by
    obtain ⟨u, v⟩ := List.append_inj e (by simp)
    obtain ⟨u, w⟩ := List.append_inj u (by simp)
    exact ⟨(one_inj hm hm').1 u, (two_inj ha ha').1 w, v⟩
  rcases r with _ | ⟨_, _, x⟩ | ⟨_, x⟩ <;> rcases r' with _ | ⟨_, _, y⟩ | ⟨_, y⟩ <;> simp only [Asks] at h h' <;> try omega
  · obtain ⟨rfl, rfl, e⟩ := head h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.symm.trans h'.2.2.2); rw [joined_inj.1 e]
  · have := congrArg List.length (head h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.symm.trans h'.2.2.2.2)).2.2
    have := toldBytes_length fit k' y; simp only [joined_length] at *; omega
  · have := congrArg List.length (head h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.2.symm.trans h'.2.2.2)).2.2
    have := toldBytes_length fit k x; simp only [joined_length] at *; omega
  · obtain ⟨rfl, rfl, e⟩ := head h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.2.symm.trans h'.2.2.2.2)
    rw [told_inj k k' h.2.2.2.1 h'.2.2.2.1 e]
  · obtain ⟨u, e⟩ := List.append_inj (h.2.2.2.symm.trans h'.2.2.2) (by simp)
    rw [(one_inj h.2.1 h'.2.1).1 u, told_inj k k' h.2.2.1 h'.2.2.1 e]
/-- The values o of a group as bytes. -/
abbrev os (s : ℕ) (x : Counts Y.Γ) : Bytes := (first s x).flatMap (le 1 ·.val)
theorem os_eq (s : ℕ) (x : Counts Y.Γ) : os s x = (first s fun k => le 1 (x k).val).flatten := by rw [os, List.flatMap_def, first_map]
theorem os_parts (s : ℕ) (x : Counts Y.Γ) : ∀ z ∈ first s fun k => le 1 (x k).val, z.length = 1 := fun z h => by
  obtain ⟨i, -, rfl⟩ := mem_first.1 h; simp
theorem os_length {s : ℕ} (k : s ≤ 64) (x : Counts Y.Γ) : (os s x).length = s := by rw [os_eq, flat_length (os_parts s x), first_length _ k, one_mul]
theorem byte_lt (fit : Y.Fit) (x : Y.Γ.ρ.Circle) : x.val < 2 ^ 8 :=
  (circle_lt x).trans_le (Nat.pow_le_pow_right two_pos ((row_bits fit.row).trans (by norm_num)))
theorem os_inj (fit : Y.Fit) {s s' : ℕ} (k : s ≤ 64) (k' : s' ≤ 64) {x y : Counts Y.Γ} (hx : x = below s x) (hy : y = below s' y)
    (e : os s x = os s' y) : x = y := by
  obtain rfl : s = s' := by rw [← os_length k x, e, os_length k']
  rw [os_eq, os_eq] at e
  exact eq_of_first hx hy fun t ht => ZMod.val_injective (2 ^ Y.ρ.bits) ((one_inj (byte_lt fit _) (byte_lt fit _)).1
    (first_ext (flat_inj one_pos (os_parts s x) (os_parts s y) e) t ht))
theorem places_inj : ∀ {a b : List (ℕ × Hash)}, (∀ x ∈ a, x.1 < 2 ^ 16) → (∀ x ∈ b, x.1 < 2 ^ 16) →
    (a.flatMap fun x => [le 2 x.1, bits x.2]) = (b.flatMap fun x => [le 2 x.1, bits x.2]) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e | _ :: _, [], _, _, e => by simp at e
  | x :: a, y :: b, h, h', e => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, bits_inj, two_inj (h x (by simp)) (h' y (by simp))] at e
    rw [show x = y from Prod.ext e.1 e.2.1, places_inj (fun z m => h z (by simp [m])) (fun z m => h' z (by simp [m])) e.2.2]
theorem outside_inj (fit : Y.Fit) {G G' : Finset Y.Party}
    (e : ((Y.τ.parties.filter (¬ has (setOf G) ·)).map fun u => seedName (single u)) =
      (Y.τ.parties.filter (¬ has (setOf G') ·)).map fun u => seedName (single u)) : G = G' := by
  have N := fit.small
  have mem (G : Finset Y.Party) (i : Y.Party) :
      seedName (single (i + 1)) ∈ (Y.τ.parties.filter (¬ has (setOf G) ·)).map (fun u => seedName (single u)) ↔ i ∉ G := by
    have lt : i.val < Y.N := i.2
    simp only [List.mem_map, List.mem_filter, Terms.parties, Setup.τ, List.mem_range'_1, decide_eq_true_eq]
    refine ⟨fun ⟨u, ⟨a, b⟩, c⟩ => ?_, fun h => ⟨i + 1, ⟨by omega, mt (has_setOf N G i).1 h⟩, rfl⟩⟩
    have small (j) (h : j ≤ 16) : single j < 256 ^ 32 := (Nat.pow_le_pow_right two_pos (by omega : j - 1 ≤ 16)).trans_lt (by norm_num)
    obtain rfl : u = i + 1 := by
      have := Nat.pow_right_injective le_rfl (le_inj (small u (by omega)) (small _ (by omega)) c); omega
    exact mt (has_setOf N G i).2 b
  exact Finset.ext fun i => not_iff_not.1 (by rw [← mem, e, mem])
end Refine.Ogive.Play.Reading
