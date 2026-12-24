import NistP.GoSmall.Trace.Veil
import NistP.GoSmall.Trace.Ideal
import NistP.GoSmall.Trace.Attr
/-! The cases of `gives` and `asks`, one by one -/
namespace NistP.GoSmall.Trace
open Classical
variable {C : Curve} {R : C.S} {Q : C.Point} {s : Sums}
@[gives_eq] theorem g_set (a) : gives C R Q "set" ([a]) = ([a]) := rfl
@[gives_eq] theorem g_table (l) : gives C R Q "table" (l) = ([l.flatten]) := rfl
@[gives_eq] theorem g_len (b) : gives C R Q "len" ([b]) = ([[(unbytes b).length]]) := rfl
@[gives_eq] theorem g_byte (b i) : gives C R Q "byte" [b, [i]] = [[b.getD (2 + i) 0]] := rfl
@[asks_eq] theorem a_byte (b i) : asks C Q s "byte" [b, [i]] = (b.head? = some 2 ∧ i < (unbytes b).length) := rfl
@[gives_eq] theorem g_cut (b i j) : gives C R Q "cut" ([b, [i], [j]]) = ([bytes (((unbytes b).take j).drop i)]) := rfl
@[gives_eq] theorem g_eqeq (a b) : gives C R Q "==" ([[a], [b]]) = ([[if a = b then 1 else 0]]) := rfl
@[gives_eq] theorem g_neq (a b) : gives C R Q "!=" ([[a], [b]]) = ([[if a = b then 0 else 1]]) := rfl
@[gives_eq] theorem g_and (a b) : gives C R Q "&" ([[a], [b]]) = ([[a &&& b]]) := rfl
@[gives_eq] theorem g_or (a b) : gives C R Q "|" ([[a], [b]]) = ([[a ||| b]]) := rfl
@[gives_eq] theorem g_words_setBytes (b) : gives C R Q "words.setBytes" ([b]) = ([[beNat (unbytes b)]]) := rfl
@[gives_eq] theorem g_words_fillBytes (v k) : gives C R Q "words.fillBytes" ([[v], [k]]) = ((beBytes k v).map ([·.toNat])) := rfl
@[gives_eq] theorem g_words_add (a b) : gives C R Q "words.add" ([[a], [b]]) = ([[(a + b) % 2 ^ 576]]) := rfl
@[gives_eq] theorem g_words_sub (a b) : gives C R Q "words.sub" ([[a], [b]]) = ([[(a + 2 ^ 576 - b) % 2 ^ 576], [if a < b then 1 else 0]]) := rfl
@[gives_eq] theorem g_words_halve (a m) : gives C R Q "words.halve" ([[a], [m]]) = ([[(a + if a % 2 = 1 then m else 0) % 2 ^ 576 / 2]]) := rfl
@[gives_eq] theorem g_limbs_setWords (a) : gives C R Q "limbs.setWords" ([[a]]) = ([[Words.veiled a]]) := rfl
@[gives_eq] theorem g_words_setLimbs (l) : gives C R Q "words.setLimbs" ([[l]]) = ([[Function.invFunOn Words.veiled (Set.Iio (2 ^ 540)) l]]) := rfl
@[gives_eq] theorem g_word (a i) : gives C R Q "word" ([[a], [i]]) = ([[a / 2 ^ (64 * i) % 2 ^ 64]]) := rfl
@[gives_eq] theorem g_words_isZero (a) : gives C R Q "words.isZero" ([[a]]) = ([[if a = 0 then 1 else 0]]) := rfl
@[gives_eq] theorem g_modulus_inRange (m a) : gives C R Q "modulus.inRange" ([[m], [a]]) = ([[if 0 < a ∧ a < m then 1 else 0]]) := rfl
@[gives_eq] theorem g_modulus_reduce (m a) : gives C R Q "modulus.reduce" ([[m], [a]]) = ([[a % m]]) := rfl
@[gives_eq] theorem g_modulus_mul (u0 a b) : gives C R Q "modulus.mul" ([u0, [a], [b]]) = ([[((a : C.S) * b / R).val]]) := rfl
@[gives_eq] theorem g_modulus_inverse (m a u0) : gives C R Q "modulus.inverse" ([[m], [a], u0]) = ([[if m = C.n then (R / 2 / (a : C.S)).val else ((a : C.F)⁻¹).val]]) := rfl
@[gives_eq] theorem g_curve_leftmost (b) : gives C R Q "curve.leftmost" ([b]) = ([[Exec.bits2int C.toParams (unbytes b)]]) := rfl
@[gives_eq] theorem g_curve_leftmost' (u0 a l) : gives C R Q "curve.leftmost" (u0 :: a :: l) = ([[Exec.bits2int C.toParams ((a :: l).map fun b => .ofNat (b.headD 0))]]) := rfl
@[gives_eq] theorem g_xor (a b) : gives C R Q "^" ([[a], [b]]) = ([[a ^^^ b]]) := rfl
@[gives_eq] theorem g_hashReset (u0) : gives C R Q "hashReset" (u0) = ([[3, 3]]) := rfl
@[gives_eq] theorem g_hashWrite (z u0 l) : gives C R Q "hashWrite" (z :: u0 :: l) = ([z ++ l.map (·.headD 0)]) := rfl
@[gives_eq] theorem g_hashSave (u0 z) : gives C R Q "hashSave" ([u0, z]) = ((List.range 204).map (savedByte C (z.drop 2))) := rfl
@[gives_eq] theorem g_hashLoad (u0 a u1) : gives C R Q "hashLoad" (u0 :: a :: u1) = ([3 :: 3 :: a.drop 2]) := rfl
@[gives_eq] theorem g_shape_digits (c t k len u m z) : gives C R Q "shape.digits" ([[c], [t], [k], [len], [u], [m], [z]]) = ((List.range len).map fun j => [SmallBase.Shape.mark ⟨c, t, k, 0, 0⟩ u m j + 2 ^ 15 * z]) := rfl
@[gives_eq] theorem g_pick_x (t d) : gives C R Q "pick.x" ([t, [d]]) = ([[t.getD (2 + 2 * (d / 2)) 0]]) := rfl
@[gives_eq] theorem g_scan_x (t d) : gives C R Q "scan.x" ([t, [d]]) = ([[t.getD (2 + 2 * (d % 2 ^ 15 / 2)) 0]]) := rfl
@[gives_eq] theorem g_pick_n (t d) : gives C R Q "pick.n" ([t, [d]]) = ([[((if d % 2 = 1 then -1 else 1) * (t.getD (3 + 2 * (d / 2)) 0 : C.F)).val]]) := rfl
@[gives_eq] theorem g_scan_n (t d) : gives C R Q "scan.n" ([t, [d]]) = ([[((if d % 2 = 1 then -1 else 1) * (t.getD (3 + 2 * (d % 2 ^ 15 / 2)) 0 : C.F)).val]]) := rfl
@[gives_eq] theorem g_three_x (t d) : gives C R Q "three.x" ([t, [d]]) = ([[t.getD (2 + 2 * (d % 2 ^ 15 / 2)) 0]]) := rfl
@[gives_eq] theorem g_three_y (t d) : gives C R Q "three.y" ([t, [d]]) = ([[t.getD (3 + 2 * (d % 2 ^ 15 / 2)) 0]]) := rfl
@[gives_eq] theorem g_at_x (t i) : gives C R Q "at.x" ([t, [i]]) = ([[t.getD (2 + 2 * i) 0]]) := rfl
@[gives_eq] theorem g_at_y (t i) : gives C R Q "at.y" ([t, [i]]) = ([[t.getD (3 + 2 * i) 0]]) := rfl
@[gives_eq] theorem g_sign (mask) : gives C R Q "sign" ([[mask]]) = ([[if mask = 0 then 1 else C.p - 1]]) := rfl
@[gives_eq] theorem g_shrshr (a b) : gives C R Q ">>" ([[a], [b]]) = ([[a >>> b]]) := rfl
@[gives_eq] theorem g_shl (a b) : gives C R Q "<<" ([[a], [b]]) = ([[a <<< b % 2 ^ 64]]) := rfl
@[gives_eq] theorem g_uint64 (a) : gives C R Q "uint64" ([a]) = ([a]) := rfl
@[gives_eq] theorem g_uint8 (a) : gives C R Q "uint8" ([[a]]) = ([[a % 256]]) := rfl
@[gives_eq] theorem g_neguint64 (a) : gives C R Q "-uint64" ([[a]]) = ([[(2 ^ 64 - a) % 2 ^ 64]]) := rfl
@[gives_eq] theorem g_PublicKey_standardVerify (q a b) : gives C R Q "PublicKey.standardVerify" ([q, a, b]) = ([[if Valid C Q (unbytes a) (unbytes b) then 1 else 0]]) := rfl
@[asks_eq] theorem a_set (a) : asks C Q s "set" ([[a]]) = (a < C.p) := rfl
@[asks_eq] theorem a_length (t n) : asks C Q s "length" ([t, [n]]) = (t[1]? = some n) := rfl
@[asks_eq] theorem a_len (b) : asks C Q s "len" ([b]) = (b.head? = some 2) := rfl
@[asks_eq] theorem a_cut (b i j) : asks C Q s "cut" ([b, [i], [j]]) = (b.head? = some 2 ∧ i ≤ j ∧ j ≤ (unbytes b).length) := rfl
@[asks_eq] theorem a_words_setBytes (b) : asks C Q s "words.setBytes" ([b]) = (b.head? = some 2 ∧ (unbytes b).length = C.bytes) := rfl
@[asks_eq] theorem a_words_fillBytes (v k) : asks C Q s "words.fillBytes" ([[v], [k]]) = (v < 256 ^ k) := rfl
@[asks_eq] theorem a_words_setLimbs (l) : asks C Q s "words.setLimbs" ([[l]]) = (∃ a < 2 ^ 540, l = Words.veiled a) := rfl
theorem a_word_bytes (b i) : ¬ asks C Q s "word" [bytes b, [i]] := fun h => by simp [bytes, asks] at h
@[asks_eq] theorem a_word (u0 i) : asks C Q s "word" ([[u0], [i]]) = (i < 9) := rfl
@[asks_eq] theorem a_modulus_reduce (m a) : asks C Q s "modulus.reduce" ([[m], [a]]) = (a < 2 * m) := rfl
@[asks_eq] theorem a_modulus_mul (m a b) : asks C Q s "modulus.mul" ([[m], [a], [b]]) = (m = C.n ∧ a < m ∧ b < m) := rfl
@[asks_eq] theorem a_modulus_inverse (m a u0) : asks C Q s "modulus.inverse" ([[m], [a], u0]) = ((m = C.n ∨ m = C.p) ∧ a < m) := rfl
@[asks_eq] theorem a_pick_x (t d) : asks C Q s "pick.x" ([t, [d]]) = (t.head? = some 0 ∧ 3 + 2 * (d / 2) < t.length) := rfl
@[asks_eq] theorem a_pick_n (t d) : asks C Q s "pick.n" ([t, [d]]) = (t.head? = some 0 ∧ 3 + 2 * (d / 2) < t.length) := rfl
@[asks_eq] theorem a_scan_x (t d) : asks C Q s "scan.x" ([t, [d]]) = (t.head? = some 1 ∧ 3 + 2 * (d % 2 ^ 15 / 2) < t.length) := rfl
@[asks_eq] theorem a_scan_n (t d) : asks C Q s "scan.n" ([t, [d]]) = (t.head? = some 1 ∧ 3 + 2 * (d % 2 ^ 15 / 2) < t.length) := rfl
@[asks_eq] theorem a_three_x (t d) : asks C Q s "three.x" ([t, [d]]) = (t.head? = some 1 ∧ 3 + 2 * (d % 2 ^ 15 / 2) < t.length) := rfl
@[asks_eq] theorem a_three_y (t d) : asks C Q s "three.y" ([t, [d]]) = (t.head? = some 1 ∧ 3 + 2 * (d % 2 ^ 15 / 2) < t.length) := rfl
@[asks_eq] theorem a_at_x (t i) : asks C Q s "at.x" ([t, [i]]) = (t.head? = some 1 ∧ 3 + 2 * i < t.length) := rfl
@[asks_eq] theorem a_at_y (t i) : asks C Q s "at.y" ([t, [i]]) = (t.head? = some 1 ∧ 3 + 2 * i < t.length) := rfl
@[asks_eq] theorem a_sign (mask) : asks C Q s "sign" ([[mask]]) = (mask = 0 ∨ mask = 2 ^ 64 - 1) := rfl
@[asks_eq] theorem a_curve_leftmost (b) : asks C Q s "curve.leftmost" ([b]) = (b.head? = some 2 ∧ 1 ≤ (unbytes b).length ∧ (unbytes b).length ≤ 128) := rfl
@[asks_eq] theorem a_curve_leftmost' (k a l) : asks C Q s "curve.leftmost" (k :: a :: l) = (k = [C.bytes] ∧ (a :: l).length = C.bytes ∧ ∀ b ∈ a :: l, ∃ n < 256, b = [n]) := rfl
@[asks_eq] theorem a_xor (a b) : asks C Q s "^" ([[a], [b]]) = (a < 256 ∧ b < 256) := rfl
@[asks_eq] theorem a_hashWrite (z k l) : asks C Q s "hashWrite" (z :: k :: l) = (z.take 2 = [3, 3] ∧ k = [l.length] ∧ ∀ b ∈ l, ∃ n < 256, b = [n]) := rfl
@[asks_eq] theorem a_hashSave (k z) : asks C Q s "hashSave" ([k, z]) = (z.take 2 = [3, 3] ∧ k = [204]) := rfl
@[asks_eq] theorem a_hashLoad (k l) : asks C Q s "hashLoad" (k :: l) = (k = [204] ∧ ∃ m, l = (List.range 204).map (savedByte C m)) := rfl
@[asks_eq] theorem a_touch (t u0 r) : asks C Q s "touch" (t :: u0 :: r) = (t.head? = some 0 ∧ ∃ e, r.getLast? = some [e] ∧ 0 < e ∧ ∀ d ∈ r.dropLast, ∃ n, d = [n] ∧ e * (n / 2 + 1) ≤ t.getD 1 0) := rfl
@[asks_eq] theorem a_PublicKey_standardVerify (q a b) : asks C Q s "PublicKey.standardVerify" ([q, a, b]) = (q = bytes (C.encodeU Q) ∧ a.head? = some 2 ∧ b.head? = some 2 ∧ unbytes a ≠ [] ∧ (unbytes b).length = 2 * C.bytes ∧ (beNat ((unbytes b).drop C.bytes) : C.S) ≠ 0 ∧ ∃ k₁ k₂ : ℕ, 2 * k₁ * (beNat ((unbytes b).drop C.bytes) : C.S) = (Exec.bits2int C.toParams (unbytes a) : ℕ) ∧ 2 * k₂ * (beNat ((unbytes b).drop C.bytes) : C.S) = (beNat ((unbytes b).take C.bytes) : ℕ) ∧ k₁ < C.n ∧ k₂ < C.n ∧ ∃ x ∈ suspects C s k₁ k₂, Q = x • C.G) := rfl
@[gives_eq] theorem g_words_setBytes' (u0 a l) : gives C R Q "words.setBytes" (u0 :: a :: l) = ([[beNat ((a :: l).map fun b => .ofNat (b.headD 0))]]) := rfl
@[asks_eq] theorem a_words_setBytes' (k a l) : asks C Q s "words.setBytes" (k :: a :: l) = (k = [(a :: l).length] ∧ (a :: l).length ∈ [33, C.bytes] ∧ ∀ b ∈ a :: l, ∃ n < 256, b = [n]) := rfl

end NistP.GoSmall.Trace
