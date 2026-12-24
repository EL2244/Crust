import Lang.RTo
import Lang.LogicRefl
/-! The reserved words of the map to Rust, in a form that the kernel evaluates. -/
namespace Threshold.Lang.Rust
open String.Pos.Raw

def Ascii (l : List Char) : Prop := ∀ c ∈ l, c.utf8Size = 1
theorem add_one {k : Nat} {c : Char} (h : c.utf8Size = 1) : (⟨k⟩ : String.Pos.Raw) + c = ⟨k + 1⟩ := by
  rw [← h]; rfl
theorem get_at {c : Char} {suf : List Char} : ∀ (pre : List Char) (k : Nat), Ascii pre → utf8GetAux (pre ++ c :: suf) ⟨k⟩ ⟨k + pre.length⟩ = c
  | [], k, _ => by simp [utf8GetAux]
  | a :: pre, k, h => by
    rw [List.cons_append, utf8GetAux, if_neg (by simp), add_one (h a List.mem_cons_self), List.length_cons,
      show k + (pre.length + 1) = k + 1 + pre.length by omega]
    exact get_at pre (k + 1) fun c m => h c (List.mem_cons_of_mem _ m)
theorem go2_at {suf : List Char} : ∀ (w : List Char) (k : Nat), Ascii w → extract.go₂ (w ++ suf) ⟨k⟩ ⟨k + w.length⟩ = w
  | [], k, _ => by cases suf <;> simp [extract.go₂]
  | a :: w, k, h => by
    rw [List.cons_append, extract.go₂, if_neg (by simp), add_one (h a List.mem_cons_self), List.length_cons,
      show k + (w.length + 1) = k + 1 + w.length by omega, go2_at w (k + 1) fun c m => h c (List.mem_cons_of_mem _ m)]
theorem go1_at {w suf : List Char} (hw : Ascii w) : ∀ (pre : List Char) (k : Nat), Ascii pre →
    extract.go₁ (pre ++ (w ++ suf)) ⟨k⟩ ⟨k + pre.length⟩ ⟨k + pre.length + w.length⟩ = w
  | [], k, _ => by
    have := go2_at (suf := suf) w k hw
    cases e : w ++ suf with
    | nil => rw [(List.append_eq_nil_iff.1 e).1]; rfl
    | cons a l => rw [e] at this; rw [List.nil_append, extract.go₁, if_pos (by simp)]; exact this
  | a :: pre, k, h => by
    rw [List.cons_append, extract.go₁, if_neg (by simp), add_one (h a List.mem_cons_self), List.length_cons,
      show k + (pre.length + 1) = k + 1 + pre.length by omega]
    exact go1_at hw pre (k + 1) fun c m => h c (List.mem_cons_of_mem _ m)
theorem cut_at {s : String} {pre w suf : List Char} (e : s.toList = pre ++ (w ++ suf)) (hp : Ascii pre) (hw : Ascii w) :
    extract s ⟨pre.length⟩ ⟨pre.length + w.length⟩ = String.ofList w := by
  rw [extract]; split
  · next c => cases w with
    | nil => rfl
    | cons a w => simp at c; omega
  · have := go1_at (suf := suf) hw pre 0 hp
    rw [Nat.zero_add] at this; rw [e]; exact congrArg _ this
/-- The words of w ++ suf, where w holds no space. -/
def splitL : List Char → List Char → List String
  | w, [] => [String.ofList w]
  | w, c :: suf => if c == ' ' then String.ofList w :: splitL [] suf else splitL (w ++ [c]) suf
theorem split_eq {s : String} (n : s.utf8ByteSize = s.toList.length) (a : Ascii s.toList) : ∀ (suf pre w : List Char) (r : List String),
    s.toList = pre ++ (w ++ suf) → s.splitOnAux " " ⟨pre.length⟩ ⟨pre.length + w.length⟩ 0 r = r.reverse ++ splitL w suf := by
  intro suf
  have g : get " " 0 = ' ' := by decide +kernel
  have x : next " " 0 = ⟨1⟩ := by decide +kernel
  have z : atEnd " " ⟨1⟩ = true := by decide +kernel
  induction suf with
  | nil =>
    intro pre w r e
    have hp : Ascii pre := fun c m => a c (by simp [e, m])
    have hw : Ascii w := fun c m => a c (by simp [e, m])
    rw [String.splitOnAux, if_pos (by simp [atEnd, n, e]), cut_at e hp hw]; simp [splitL]
  | cons c suf ih =>
    intro pre w r e
    have hp : Ascii pre := fun c m => a c (by simp [e, m])
    have hw : Ascii w := fun c m => a c (by simp [e, m])
    have hc : c.utf8Size = 1 := a c (by simp [e])
    have gi : get s ⟨pre.length + w.length⟩ = c := by
      have := get_at (c := c) (suf := suf) (pre ++ w) 0 fun c m => (List.mem_append.1 m).elim (hp c) (hw c)
      rw [Nat.zero_add, List.length_append, List.append_assoc] at this
      show utf8GetAux s.toList 0 _ = c
      rw [e]; exact this
    have ni : next s ⟨pre.length + w.length⟩ = ⟨pre.length + w.length + 1⟩ := by rw [next, gi]; exact add_one hc
    rw [String.splitOnAux, if_neg (by simp [atEnd, n, e]), g, gi, splitL]
    split
    · dsimp only
      rw [x, if_pos z, ni, show String.Pos.Raw.unoffsetBy ⟨pre.length + w.length + 1⟩ ⟨1⟩ = ⟨pre.length + w.length⟩ from rfl, cut_at e hp hw]
      have := ih (pre ++ w ++ [c]) [] (String.ofList w :: r) (by simp [e])
      simp only [List.length_append, List.length_singleton, List.length_nil, Nat.add_zero] at this
      rw [this]; simp
    · rw [show String.Pos.Raw.unoffsetBy ⟨pre.length + w.length⟩ 0 = ⟨pre.length + w.length⟩ from rfl, ni]
      have := ih pre (w ++ [c]) r (by simp [e])
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at this
      exact this
def c0 : List Char := [
  'a', 's', ' ', 'b', 'r', 'e', 'a', 'k', ' ', 'c', 'o', 'n', 's', 't', ' ', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ' ', 'c',
  'r', 'a', 't', 'e', ' ', 'e', 'l', 's', 'e', ' ', 'e', 'n', 'u', 'm', ' ', 'e', 'x', 't', 'e', 'r', 'n', ' ', 'f', 'a', 'l',
  's', 'e', ' ', 'f', 'n', ' ', 'f', 'o', 'r', ' ', 'i', 'f', ' ', 'i', 'm', 'p', 'l', ' ', 'i', 'n', ' ', 'l', 'e', 't', ' ',
  'l', 'o', 'o', 'p', ' ', 'm', 'a', 't', 'c', 'h', ' ', 'm', 'o', 'd', ' ', 'm', 'o', 'v', 'e', ' ', 'm', 'u', 't', ' ']
def c1 : List Char := [
  'p', 'u', 'b', ' ', 'r', 'e', 'f', ' ', 'r', 'e', 't', 'u', 'r', 'n', ' ', 's', 'e', 'l', 'f', ' ', 'S', 'e', 'l', 'f', ' ',
  's', 't', 'a', 't', 'i', 'c', ' ', 's', 't', 'r', 'u', 'c', 't', ' ', 's', 'u', 'p', 'e', 'r', ' ', 't', 'r', 'a', 'i', 't',
  ' ', 't', 'r', 'u', 'e', ' ', 't', 'y', 'p', 'e', ' ', 'u', 'n', 's', 'a', 'f', 'e', ' ', 'u', 's', 'e', ' ', 'w', 'h', 'e',
  'r', 'e', ' ', 'w', 'h', 'i', 'l', 'e', ' ', 'a', 's', 'y', 'n', 'c', ' ', 'a', 'w', 'a', 'i', 't', ' ', 'd', 'y', 'n', ' ',
  'a', 'b', 's', 't', 'r', 'a', 'c', 't', ' ', 'b', 'e', 'c', 'o', 'm', 'e', ' ', 'b', 'o', 'x', ' ', 'd', 'o', ' ']
def c2 : List Char := [
  'f', 'i', 'n', 'a', 'l', ' ', 'm', 'a', 'c', 'r', 'o', ' ', 'o', 'v', 'e', 'r', 'r', 'i', 'd', 'e', ' ', 'p', 'r', 'i', 'v',
  ' ', 't', 'y', 'p', 'e', 'o', 'f', ' ', 'u', 'n', 's', 'i', 'z', 'e', 'd', ' ', 'v', 'i', 'r', 't', 'u', 'a', 'l', ' ', 'y',
  'i', 'e', 'l', 'd', ' ', 't', 'r', 'y', ' ', 'g', 'e', 'n', ' ', 'u', 'n', 'i', 'o', 'n', ' ', 'i', 'o', ' ', 'p', 'a', 'r',
  't', ' ', 'p', 'a', 'r', 't', '_', 'm', 'u', 't', ' ', 'c', 'u', 't', ' ', 'c', 'u', 't', '_', 'm', 'u', 't', ' ', 'r', 'e',
  'v', 'e', 'a', 'l', ' ', 'r', 'e', 'v', 'e', 'a', 'l', '3', '2', ' ', 'r', 'e', 'v', 'e', 'a', 'l', '6', '4', ' ', 'p', 'a',
  't', 'c', 'h', ' ', 't', 'a', 'k', 'e', ' ', 'w', 'o', 'r', 'k', ' ', 'W', 'o', 'r', 'k', ' ', 'p', 'r', 'o', 'c', 's', ' ',
  'w', 'i', 'p', 'e', ' ', 'b', 'u', 'r', 'n', ' ', 'b', 'l', 'a', 'c', 'k', '_', 'b', 'o', 'x', ' ']
def c3 : List Char := [
  'b', 'e', 'l', 'o', 'w', ' ', 'd', 'i', 'f', 'f', 'e', 'r', ' ', 'w', 'o', 'r', 'd', 's', ' ', 'c', 'o', 'r', 'e', ' ', 's',
  't', 'd', ' ', 'I', 'o', ' ', 'D', 'o', 'm', ' ', 'S', 'o', 'm', 'e', ' ', 'N', 'o', 'n', 'e', ' ', 'O', 'k', ' ', 'E', 'r',
  'r', ' ', 'u', '8', ' ', 'u', '1', '6', ' ', 'u', '3', '2', ' ', 'u', '6', '4', ' ', 'u', '1', '2', '8', ' ', 'u', 's', 'i',
  'z', 'e', ' ', 'i', '8', ' ', 'i', '1', '6', ' ', 'i', '3', '2', ' ', 'i', '6', '4', ' ', 'b', 'o', 'o', 'l']
theorem size_ofList (l : List Char) : (String.ofList l).utf8ByteSize = (l.flatMap String.utf8EncodeChar).length := by
  show l.utf8Encode.size = _
  rw [List.utf8Encode, List.size_toByteArray]
def widthNames : List String := ["lt8", "lt16", "lt32", "lt64", "le8", "le16", "le32", "le64", "eq8", "eq16", "eq32", "eq64", "ne8", "ne16",
  "ne32", "ne64", "sel8", "sel16", "sel32", "sel64", "mulhi8", "mulhi16", "mulhi32", "mulhi64", "fit8", "fit16", "fit32", "fit64"]
def lit : List String := splitL [] (c0 ++ c1 ++ c2 ++ c3) ++ widthNames
theorem join_lit {a b c d : String} (ha : a = .ofList c0) (hb : b = .ofList c1) (hc : c = .ofList c2) (hd : d = .ofList c3) :
    a ++ b ++ c ++ d = String.ofList (c0 ++ c1 ++ c2 ++ c3) := by
  rw [String.ofList_append, String.ofList_append, String.ofList_append, ha, hb, hc, hd]
theorem size_lit : ((c0 ++ c1 ++ c2 ++ c3).flatMap String.utf8EncodeChar).length = (c0 ++ c1 ++ c2 ++ c3).length := by decide +kernel
theorem ascii_lit : (c0 ++ c1 ++ c2 ++ c3).all (·.utf8Size == 1) = true := by decide +kernel
theorem parts_eq {s : String} {l : List String} (hs : s = String.ofList (c0 ++ c1 ++ c2 ++ c3)) (hl : l = widthNames) : s.splitOn " " ++ l = lit := by
  have e := split_eq (s := String.ofList (c0 ++ c1 ++ c2 ++ c3)) (by rw [size_ofList, String.toList_ofList, size_lit])
    (by rw [String.toList_ofList]; exact fun c m => eq_of_beq (List.all_eq_true.1 ascii_lit c m)) _ [] [] [] String.toList_ofList
  unfold String.splitOn
  rw [if_neg (by decide +kernel), hs, hl]
  exact congrArg (· ++ _) e
theorem reserved_eq : reserved = lit := by
  unfold reserved
  refine parts_eq (join_lit ?_ ?_ ?_ ?_) (by decide +kernel) <;> kernel_rfl
end Threshold.Lang.Rust
