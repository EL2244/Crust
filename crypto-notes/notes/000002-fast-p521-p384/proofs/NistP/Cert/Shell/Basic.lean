import NistP.Cert.Shell.Facts
import NistP.Protocol.Bytes
/-!
# Lists of words as numbers, byte strings and truth values
-/
namespace NistP.Shell
open Isa

/-- The number with the given digits in radix `2^k`, least significant first. -/
def val (k : Nat) : List W → Nat
  | [] => 0
  | a :: r => a.toNat + 2 ^ k * val k r

/-- Little-endian 64-bit words. -/
abbrev wv : List W → Nat := val 64

/-- A byte string held one byte to a word. -/
def bytes (l : List W) : Bytes := l.map fun w => UInt8.ofNat w.toNat

def IsBytes : List W → Prop
  | [] => True
  | a :: r => a.toNat ≤ 255 ∧ IsBytes r

/-- The big-endian number of a byte string. -/
def bn (l : List W) : Nat := l.foldl (fun a b => a * 256 + b.toNat % 256) 0

theorem beNat_bytes (l : List W) : beNat (bytes l) = bn l := by
  simp only [beNat, bytes, bn, List.foldl_map, UInt8.toNat_ofNat']

@[simp] theorem length_bytes (l : List W) : (bytes l).length = l.length := by simp [bytes]

theorem bytes_eq {l : List W} {len v : Nat} (hl : l.length = len) (h : bn l = v % 256 ^ len) :
    bytes l = beBytes len v :=
  beNat_inj (by simp [hl]) (by rw [beNat_bytes, beNat_beBytes_mod, h])

theorem seg_append (σ : Nat → W) (o k l : Nat) : seg σ o (k + l) = seg σ o k ++ seg σ (o + k) l := by
  induction k generalizing o with
  | zero => simp [seg]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega]
    simp only [seg, List.cons_append, ih]
    rw [show o + 1 + k = o + (k + 1) by omega]

theorem isBytes_append {a b : List W} : IsBytes (a ++ b) ↔ IsBytes a ∧ IsBytes b := by
  induction a with
  | nil => simp [IsBytes]
  | cons x a ih => simp [IsBytes, ih, and_assoc]

theorem IsBytes.part {σ : Nat → W} {o k : Nat} (h : IsBytes (seg σ o k)) (o' k' : Nat)
    (h1 : o ≤ o' ∧ o' + k' ≤ o + k) : IsBytes (seg σ o' k') := by
  obtain ⟨d, rfl⟩ : ∃ d, o' = o + d := ⟨o' - o, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, k = d + (k' + e) := ⟨k - d - k', by omega⟩
  rw [seg_append, seg_append, isBytes_append, isBytes_append] at h
  exact h.2.1

theorem bytes_append (a b : List W) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]

theorem bytes_seg_append (σ : Nat → W) (o k l : Nat) :
    bytes (seg σ o (k + l)) = bytes (seg σ o k) ++ bytes (seg σ (o + k) l) := by
  rw [seg_append, bytes_append]

theorem bytes_seg_take (σ : Nat → W) (o k l : Nat) : (bytes (seg σ o (k + l))).take k = bytes (seg σ o k) := by
  rw [bytes_seg_append, List.take_left' (by simp)]

theorem bytes_seg_drop (σ : Nat → W) (o k l : Nat) : (bytes (seg σ o (k + l))).drop k = bytes (seg σ (o + k) l) := by
  rw [bytes_seg_append, List.drop_left' (by simp)]

/-- The word is all ones if `p` holds and zero otherwise. -/
def Mask (m : W) (p : Prop) : Prop :=
  (p → m.toNat = 18446744073709551615) ∧ (¬ p → m.toNat = 0)

/-- `r` is `a` if `p` holds and `b` otherwise. -/
def Sel {α : Type} (p : Prop) (r a b : α) : Prop := (p → r = a) ∧ (¬ p → r = b)

variable {r a b c : W} {p q : Prop}

theorem Mask.top : Mask (BitVec.ofNat 64 18446744073709551615) True := ⟨fun _ => rfl, fun h => (h trivial).elim⟩
theorem Mask.bot : Mask (BitVec.ofNat 64 0) False := ⟨False.elim, fun _ => rfl⟩

theorem Mask.congr (h : Mask a p) (e : p ↔ q) : Mask a q := ⟨fun x => h.1 (e.2 x), fun x => h.2 (mt e.1 x)⟩

theorem Mask.and (e : r = Op.eval .and a b c) (ha : Mask a p) (hb : Mask b q) : Mask r (p ∧ q) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [and_ones_l e (ha.1 h.1)]; exact hb.1 h.2
  · by_cases hp : p
    · rw [and_ones_l e (ha.1 hp)]; exact hb.2 fun x => h ⟨hp, x⟩
    · rw [and_zero_l e (ha.2 hp)]; rfl

theorem Mask.or (e : r = Op.eval .or a b c) (ha : Mask a p) (hb : Mask b q) : Mask r (p ∨ q) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hp : p
    · rw [or_ones_l e (ha.1 hp)]; exact ha.1 hp
    · rw [or_zero_l e (ha.2 hp)]; exact hb.1 (h.resolve_left hp)
  · rw [or_zero_l e (ha.2 fun x => h (.inl x))]; exact hb.2 fun x => h (.inr x)

theorem Mask.not (e : r = Op.eval .xor a (BitVec.ofNat 64 18446744073709551615) c) (ha : Mask a p) : Mask r (¬ p) := by
  have := n_not e rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ha.2 h; omega
  · have := ha.1 (Classical.not_not.1 h); omega

theorem Mask.pick (e : r = Op.eval .and a b c) (ha : Mask a p) : Sel p r b (BitVec.ofNat 64 0) :=
  ⟨fun h => and_ones_l e (ha.1 h), fun h => and_zero_l e (ha.2 h)⟩

theorem Mask.pick' (e : r = Op.eval .and a b c) (hb : Mask b p) : Sel p r a (BitVec.ofNat 64 0) :=
  ⟨fun h => and_ones_r e (hb.1 h), fun h => and_zero_r e (hb.2 h)⟩

theorem Mask.sel (e : r = Op.eval (.tern 202) a b c) (ha : Mask a p) : Sel p r b c :=
  ⟨fun h => sel_ones e (ha.1 h), fun h => sel_zero e (ha.2 h)⟩

theorem Mask.mux (e : r = Op.eval .mux a b c) (ha : Mask a p) : Sel p r b c := by
  rcases n_mux e with h | h
  · exact ⟨fun w => by have := ha.1 w; omega, fun _ => h.2⟩
  · exact ⟨fun _ => h.2, fun w => by have := ha.2 w; omega⟩

theorem mux_sel (e : r = Op.eval .mux a b c) : Sel (0 < a.toNat) r b c := by
  rcases n_mux e with h | h
  · exact ⟨fun w => by omega, fun _ => h.2⟩
  · exact ⟨fun _ => h.2, fun w => by omega⟩

theorem seg_getD {σ : Nat → W} {o k i : Nat} (h : i < k) : (seg σ o k).getD i 0 = σ (o + i) := by
  induction k generalizing o i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [seg, List.getD_cons_succ]; rw [ih (by omega)]; congr 1; omega

theorem Sel.nil : Sel p ([] : List W) [] [] := ⟨fun _ => rfl, fun _ => rfl⟩

theorem Sel.cons {x y z : List W} (h : Sel p r a b) (t : Sel p x y z) : Sel p (r :: x) (a :: y) (b :: z) :=
  ⟨fun w => by rw [h.1 w, t.1 w], fun w => by rw [h.2 w, t.2 w]⟩

theorem Sel.both {α : Type} {x y z : α} (h : Sel p x y z) {Q : α → Prop} (h1 : Q y) (h2 : Q z) : Q x := by
  by_cases w : p
  · rw [h.1 w]; exact h1
  · rw [h.2 w]; exact h2

theorem Mask.eqz {t : W} (e1 : t = Op.eval .eqz a b c) {d : W} (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) :
    Mask r (a.toNat = 0) := by
  have h1 := n_eqz e1; have h2 := n_sub e2
  simp only [BitVec.toNat_ofNat] at h2
  exact ⟨by omega, by omega⟩

theorem Mask.bit {t : W} {k : Nat} (e1 : t = Op.eval (.ext k 1) a b c) {d : W}
    (e2 : r = Op.eval .sub (BitVec.ofNat 64 0) t d) : Mask r (a.toNat / 2 ^ k % 2 = 1) := by
  have h1 := n_ext e1; have h2 := n_sub e2
  simp only [BitVec.toNat_ofNat] at h2
  exact ⟨by omega, by omega⟩

theorem tag_iff {t : W} {d : W} (e1 : t = Op.eval .or a (BitVec.ofNat 64 1) c) (e2 : r = Op.eval .xor t (BitVec.ofNat 64 3) d) :
    r.toNat = 0 ↔ a.toNat = 2 ∨ a.toNat = 3 := by
  rw [n_xor_zero e2, e1]
  simp only [Op.eval, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  generalize a.toNat = n
  constructor
  · intro h
    have : n ≤ 3 := h ▸ Nat.left_le_or
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp at h ⊢
  · rintro (rfl | rfl) <;> rfl

theorem parity_iff (e : r = Op.eval .xor a b c) : r.toNat / 2 ^ 0 % 2 = 1 ↔ a.toNat % 2 ≠ b.toNat % 2 := by
  subst e
  simp only [Op.eval, BitVec.toNat_xor, Nat.pow_zero, Nat.div_one, Nat.xor_mod_two_eq_one]
  omega

theorem byte_cat {σ : Nat → W} {i : Nat} (e : r = catEval σ [⟨.n i, 0, 8⟩]) :
    r.toNat = (UInt8.ofNat (σ i).toNat).toNat := by
  have := n_cat e
  simp only [catNat, Atom.eval, Nat.shiftRight_zero] at this
  rw [UInt8.toNat_ofNat']; omega

theorem wv_parity (σ : Nat → W) (o k : Nat) : wv (seg σ o (k + 1)) % 2 = (σ o).toNat % 2 := by
  simp only [seg, val]; omega

theorem Sel.elim {α : Type} {x y z : α} (h : Sel p x y z) (Q : α → Prop) (h1 : p → Q y) (h2 : ¬ p → Q z) : Q x := by
  by_cases w : p
  · rw [h.1 w]; exact h1 w
  · rw [h.2 w]; exact h2 w

theorem Sel.map {α β : Type} (f : α → β) {x y z : α} (h : Sel p x y z) : Sel p (f x) (f y) (f z) :=
  ⟨fun w => by rw [h.1 w], fun w => by rw [h.2 w]⟩

theorem Sel.congr {α : Type} {x y z y' z' : α} (h : Sel p x y z) (e : p ↔ q) (e1 : y = y') (e2 : z = z') :
    Sel q x y' z' := ⟨fun w => (h.1 (e.2 w)).trans e1, fun w => (h.2 (mt e.1 w)).trans e2⟩

end NistP.Shell
