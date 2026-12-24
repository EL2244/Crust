import MoulinMajority.Counted.Proof.Programs.ByteCut
import MoulinMajority.Counted.Proof.Programs.ByteEncode
import MoulinMajority.Counted.Proof.Programs.ByteGauss
import MoulinMajority.Counted.Proof.Programs.BytePack
import MoulinMajority.Counted.Proof.Programs.ByteRead
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v : Val} {c c' c'' : Code} {a b k m m' m'' n B N β π : ℕ} {κ : Kit G}

theorem encode_made : Made 400 fun g => ∀ E B k D (l : List Bytes) w, strings B k l w → 8 * (encode l).length + 2 ≤ D →
    Ev E w (encode l) (sized D) g (k * (16 * D + 128 * B + 2 ^ 12) + 32) := Byte.encode_made
theorem encode_bits {l : List Bytes} {w : Val} (h : strings B k l w) : 8 * (encode l).length + 2 ≤ B + k * (wd B + 16) + 1 := Byte.encode_bits h
theorem encode_bits' {l : List Bytes} {w : Val} (h : sized B l w) : 8 * (encode l).length + 2 ≤ 6 * B := Byte.encode_bits' h
instance (priority := 900) {l : List Bytes} [h : Ev E v l (many (sized b) k) c m] :
    Ev E v (encode l) (sized (k * (b + 1) + 1 + k * (wd (k * (b + 1) + 1) + 16) + 1)) (.comp encode_made.code c)
      (m + (k * (16 * (k * (b + 1) + 1 + k * (wd (k * (b + 1) + 1) + 16) + 1) + 128 * (k * (b + 1) + 1) + 2 ^ 12) + 32) + 1) :=
  h.coded.comp fun w g => encode_made.spec E _ k _ l w ⟨g, h.long⟩ (encode_bits ⟨g, h.long⟩)
theorem Ev.encodeAny {l : List Bytes} (h : Ev E v l (sized B) c m) : Ev E v (encode l) (sized (6 * B))
    (.comp encode_made.code c) (m + (B * (16 * (6 * B) + 128 * B + 2 ^ 12) + 32) + 1) :=
  h.comp fun w g => encode_made.spec E B B _ l w ⟨g, ((many_of_code l (g.1 ▸ g.2)).1).1⟩ (encode_bits' g)
instance [L : Lends E G κ β π] : Fact (β < 2 ^ 300) := ⟨L.large.2.2.trans (Nat.pow_lt_pow_right (by decide) (by decide))⟩
instance {l : List ℕ} {r} [h : Ev E v (le 1 l.length ++ l.flatMap fun x => le 1 x) r c m] : Ev E v (counted l) r c m := h
theorem counted_val (y : Bytes) : counted (y.map (·.val)) = le 1 y.length ++ y := Byte.counted_val y

theorem size_made : Made 150 fun g => ∀ E (f : Form) w, form f w → Ev E w f.size (upto (2 ^ 25)) g (2 ^ 12) := Byte.size_made
instance {f : Form} [h : Ev E v f form c m] : Ev E v f.size (upto (2 ^ 25)) (.comp size_made.code c) (m + 2 ^ 12 + 1) :=
  h.comp fun w => size_made.spec E f w
theorem pack_made : Made 1200 fun g => ∀ E (f : Form) (x : Vals) u w, form f u → table twin x w →
    Ev E (pair u w) (pack f x) (sized (2 ^ 28)) g (2 ^ 41) := Byte.pack_made
theorem pieces_made : Made 300 fun g => ∀ E a b k (l : List ℕ) (d : Bytes) u w, many (sized b) k l u → sized a d w →
    Ev E (pair u w) (pieces l d) (many (sized a) k) g (k * (32 * a + 8 * b + 2 * k + 400) + 64) := Byte.pieces_made
instance {l : List ℕ} {d : Bytes} [h : Ev E v l (many (sized b) k) c m] [h' : Ev E v d (sized a) c' m'] :
    Ev E v (pieces l d) (many (sized a) k) (.comp pieces_made.code (.pair c c'))
      (m + m' + 1 + (k * (32 * a + 8 * b + 2 * k + 400) + 64) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ pieces_made.spec E a b k l d u w g g'

theorem zero_made : Made 700 fun g => ∀ E v, Ev E v (0 : Stream) stream g (2 ^ 30) := Byte.zero_made
instance : Ev E v (0 : Stream) stream zero_made.code (2 ^ 30) := zero_made.spec E v
theorem read_made : Made 400 fun g => ∀ E N (s : Stream) (i n : ℕ) u w x, N ≤ 192 → stream s u → sized 64 i w → upto N n x →
    Ev E (pair u (pair w x)) (s.read i n) (sized (8 * N + 2)) g (2 ^ 16) := Byte.read_made
instance : Fact (32 ≤ 192) := ⟨by decide⟩
instance : Fact (64 ≤ 192) := ⟨by decide⟩
instance : Fact (192 ≤ 192) := ⟨by decide⟩
instance {s : Stream} {i : ℕ} {r} [h : Ev E v s stream c m] [h' : Ev E v i r c' m'] [j : Join r (sized 64) (sized 64)]
    [h'' : Up E v n N c'' m''] [f : Fact (N ≤ 192)] : Ev E v (s.read i n) (sized (8 * N + 2))
      (.comp read_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 16 + 1) :=
  (h.two (h'.two h''.ev)).comp fun _ ⟨u, _, e, g, w, x, e', g', g''⟩ =>
    e ▸ e' ▸ read_made.spec E N s i n u w x f.out g (j.left _ _ g') g''
instance {s : Stream} [h : Ev E v s stream c m] [h'' : Up E v n N c'' m''] [f : Fact (N ≤ 192)] :
    Ev E v (s.read 0 n) (sized (8 * N + 2))
      (.comp read_made.code (.pair c (.pair (.num 0) c''))) (m + (64 + m'' + 1) + 1 + 2 ^ 16 + 1) :=
  (h.two ((ev_num 0 64).two h''.ev)).comp fun _ ⟨u, _, e, g, w, x, e', g', g''⟩ =>
    e ▸ e' ▸ read_made.spec E N s 0 n u w x f.out g g' g''
theorem wideOf_made : Made (2 ^ 16) fun g => ∀ E (s : Fin 4 → Stream) w, table stream s w → Ev E w (wideOf s) vals g (2 ^ 33) := Byte.wideOf_made
instance {s : Fin 4 → Stream} [h : Ev E v s (table stream) c m] :
    Ev E v (wideOf s) vals (.comp wideOf_made.code c) (m + 2 ^ 33 + 1) := h.comp fun w => wideOf_made.spec E s w
theorem audited_made : Made 2000 fun g => ∀ E (s : Stream) (K C : ℕ) u w x, stream s u → upto 32 K w → upto 64 C x →
    Ev E (pair u (pair w x)) (audited s K (List.range C) 0) (_root_.Cost.both picked (upto (2 ^ 28))) g (2 ^ 41) := Byte.audited_made
instance {s : Stream} {K C : ℕ} [h : Ev E v s stream c m] [h' : Ev E v K (upto 32) c' m'] [h'' : Ev E v C (upto 64) c'' m''] :
    Ev E v (audited s K (List.range C) 0) (_root_.Cost.both picked (upto (2 ^ 28))) (.comp audited_made.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + 2 ^ 41 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨u, _, e, g, w, x, e', g', g''⟩ => e ▸ e' ▸ audited_made.spec E s K C u w x g g' g''
theorem rows_made : Made 600 fun g => ∀ E (s : Stream) (i K : ℕ) u w x, stream s u → upto (2 ^ 28) i w → upto 32 K x →
    Ev E (pair u (pair w x)) (rowsOf s i K) rows g (2 ^ 42) := Byte.rows_made
instance {s : Stream} {i K : ℕ} [h : Ev E v s stream c m] [h' : Ev E v i (upto (2 ^ 28)) c' m'] [h'' : Ev E v K (upto 32) c'' m''] :
    Ev E v (rowsOf s i K) rows (.comp rows_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 42 + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨u, _, e, g, w, x, e', g', g''⟩ => e ▸ e' ▸ rows_made.spec E s i K u w x g g' g''
theorem input_made : Made 2000 fun g => ∀ E (x : StreamId) w, w = code x →
    Ev E w x.input (maybe (_root_.Cost.both named (many (sized 98) 4))) g (2 ^ 13) := Byte.input_made
instance {x : StreamId} [h : Ev E v x (sized a) c m] : Ev E v x.input (maybe (_root_.Cost.both named (many (sized 98) 4)))
    (.comp input_made.code c) (m + 2 ^ 13 + 1) := h.comp fun w g => input_made.spec E x w g.1
instance {Q : Type} {R : Q → Type} {J : Port Q R} {δ r} [h : _root_.Cost.Ex E δ J v (List.ofFn <$> sample (unif (Fin n → Fin 256))) r c m] :
    _root_.Cost.Ex E δ J v (fresh n) r c m := h
end MoulinMajority.Counted.Programs
