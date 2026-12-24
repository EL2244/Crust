import Rime.Counted.Proof.Bytes.Parts
import Rime.Counted.Proof.Long.Join
open Cost Rime.Counted.Witness Rime.Encoding Shared.Games
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Long
open Classical Cost.Val Rime.Counted.Strings
open Rime
open Common (Bytes Vec Fq)
open Rime.Encoding (digs wide)
open Cost.Data (code)
variable {α : Type} {x : Caps} {E : Library} {v : Val} {c c' g : Code} {d m m' s t : ℕ} {y z : Bytes}

abbrev catCode : Code := .comp (ap .add (ap .low (.comp .fst .fst) .snd) (ap .shl (.comp .snd .fst) .snd)) (.pair .id (span .fst))
instance : _root_.Cost.Sized catCode 36 := ⟨by decide⟩
theorem cat_ev (h : Ev E v y exact c m) (h' : Ev E v z exact c' m') (hs : 8 * y.length + 1 < 2 ^ s) :
    Ev E v (y ++ z) exact (.comp catCode (.pair c c')) (m + m' + 40 * y.length + 16 * z.length + 3 * s + 37) := by
  obtain ⟨i, hi, e⟩ := ev_exact h; obtain ⟨j, hj, e'⟩ := ev_exact h'
  have p := pack_mod y []
  rw [List.append_nil] at p
  have s₁ := Nat.size_le.2 hs; have s₂ : (8 * y.length).size ≤ s := Nat.size_le.2 (by omega)
  have s₃ := Nat.size_le.2 (body_lt y)
  have s₄ : (pack z * 2 ^ (8 * y.length)).size ≤ 8 * z.length + 1 + 8 * y.length := Nat.size_le.2 (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.1 (size_pack z).le) (by positivity))
  refine ⟨_, _, run_after (run_two e e') rfl, ?_, ?_⟩
  · change num (pack y % 2 ^ ((pack y).size - 1) + pack z * 2 ^ ((pack y).size - 1)) = num (pack _)
    rw [size_pack, Nat.add_sub_cancel, p, pack_append]
  · change i + j + 1 + (1 + (1 + (Nat.size 0 + 1) + 1 + ((pack y).size + Nat.size 0 + 1) + 1 + (Nat.size 1 + 1) + 1 +
      ((pack y).size.size + Nat.size 1 + 1) + 1) + 1 + (3 + 1 + 1 + ((pack y).size + ((pack y).size - 1).size + 1) + 1 +
        (3 + 1 + 1 + ((pack z).size + ((pack y).size - 1).size + 1 + ((pack y).size - 1)) + 1) + 1 +
          ((pack y % 2 ^ ((pack y).size - 1)).size + (pack z * 2 ^ ((pack y).size - 1)).size + 1) + 1) + 1) + 1 ≤ _
    rw [size_pack, size_pack, Nat.add_sub_cancel, p, Nat.size_zero, Nat.size_one]; omega
theorem frame_made (s : String) (hs : s.length ≤ 26) : Made 800 fun g => ∀ E (p y : Bytes), p.length ≤ 96 → 8 * y.length + 2 < 2 ^ 258 →
    Ev E (pair (code p) (code y)) (Encoding.frame s [p ++ y]) exact g (24 * y.length + 18100) := by
  apply Exists.intro; refine ⟨fun E p y hp hy => ?_, ?_⟩
  · have : Has (sized 770) p (code p) := ⟨sized_pack.2 ⟨rfl, by omega⟩⟩
    have : Has (sized (8 * y.length + 2)) y (code y) := ⟨sized_pack.2 ⟨rfl, le_rfl⟩⟩
    have H := Ev.exactly (inferInstance : Ev E (pair (code p) (code y))
      (padded s ++ (Groups.le 8 (p.length + y.length) ++ p)) (sized _) _ _)
    have l : (padded s ++ (Groups.le 8 (p.length + y.length) ++ p)).length ≤ 168 := by
      simp only [List.length_append, padded_len hs, length_le]; omega
    have w : wd (8 * y.length + 2) ≤ 259 := wd_eq _ ▸ size_lt.2 hy
    refine ((cat_ev (s := 11) H (ev_snd rfl) (by omega)).as fun _ u => u.trans (congrArg code ?_)).le ?_
    · simp only [frame_eq, le64_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.length_append]
    · simp +ground only [wd_eq 770, wd_eq 64]; omega
  · exact Sized.out.trans (by simp +ground only; omega)
theorem framed {s : String} {p : Bytes} (hs : s.length ≤ 26) (h : Ev E v p exact c m) (h' : Ev E v y exact c' m') (hp : p.length ≤ 96)
    (hy : 8 * y.length + 2 < 2 ^ 258) : Ev E v (Encoding.frame s [p ++ y]) (sized (8 * (p.length + y.length) + 578))
      (.comp (frame_made s hs).code (.pair c c')) (m + m' + 24 * y.length + 18102) :=
  (((h.two h').comp fun _ g => by obtain ⟨_, _, rfl, rfl, rfl⟩ := g; exact (frame_made s hs).spec E p y hp hy).as fun _ u => sized_pack.2 ⟨u, by
    simp only [frame_eq, le64_eq, List.flatMap_singleton, List.length_append, padded_len hs, length_le]; omega⟩).le (by omega)
abbrev catsBody (g : Code) : Code := .pair (.num 1) (.pair (.comp .snd .fst) (.comp catCode (.pair (.comp g (.comp .fst .fst)) .snd)))
theorem again_cats [Data α] {f : α → Bytes} : ∀ (l : List α) (o : Bytes), l.length ≤ 5 →
    (∀ a ∈ l, Ev E (code a) (f a) exact g (t * (code a).size + d) ∧ 8 * (f a).length + 2 ≤ (code a).size ∧ (code a).size < 2 ^ 257) →
    ∃ j ≤ (t + 5) * (code l).size + l.length * (16 * o.length) + (l.length - 1) * (2 * (code l).size) + l.length * (d + 830) + 1,
      again (run E (catsBody g)) l.length (pair (code l) (code o)) = pure (pair (num 0) (code (l.reverse.flatMap f ++ o)), j)
  | [], _, _, _ => ⟨1, Nat.le_add_left _ _, rfl⟩
  | a :: l, o, hl, H => by
    obtain ⟨A, len, lt⟩ := H a (by simp)
    obtain ⟨j, hj, e'⟩ := again_cats l (f a ++ o) (Nat.le_of_succ_le hl) fun y hy => H y (by simp [hy])
    obtain ⟨i, hi, e⟩ := ev_exact (cat_ev (s := 257) (v := pair (code (a :: l)) (code o)) (evAfter (c' := .comp .fst .fst) A rfl) (ev_snd rfl) (by omega))
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    refine ⟨_, ?_, again_go (run_two rfl (run_two rfl e)) e'⟩
    have : (l.length + 1).size ≤ 3 := Nat.size_le.2 (by simp only [List.length_cons] at hl; omega)
    have h₁ := Nat.mul_le_mul_right (2 * (code l).size) (Nat.sub_le l.length 1)
    have h₂ := Nat.mul_le_mul_left l.length (show 16 * (f a).length ≤ 2 * (code a).size by omega)
    change _ ≤ (t + 5) * ((code a).size + (code l).size + 1) + (l.length + 1) * _ + l.length * (2 * ((code a).size + (code l).size + 1)) + (l.length + 1) * _ + 1
    simp only [List.length_append, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.size_one] at *; omega

theorem heads : "rime/keygen/entry".length ≤ 26 ∧ "rime/keygen/public".length ≤ 26 := by decide +kernel
theorem one_made (x : Caps) : Made 1100 fun g => ∀ E (e : FirstEntry), (code e).size < 2 ^ 257 →
    Ev E (code e) (x.C.code (.h (.entry (.one e)))) (sized ((code e).size + 580)) g (631 * (code e).size) := by
  refine ⟨.comp (frame_made "rime/keygen/entry" heads.1).code (.pair .fst (.comp joinLong .snd)), fun E e h => ?_,
    Sized.out.trans (by decide +kernel)⟩
  obtain ⟨a, b, l⟩ := e
  have size : (code (⟨a, b, l⟩ : FirstEntry)).size = (code a).size + (code (b :: l)).size + 1 := rfl
  have len := digs_len (b :: l)
  rw [b_size, digs_size] at size
  have J : Ev E (pair (code a) (code (b :: l))) (digs (b :: l)) exact _ _ := evAfter (c' := .snd) (join_long (b :: l) (by rw [digs_size]; omega)) rfl
  have A : Ev E (pair (code a) (code (b :: l))) a.bytes exact .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  have e : x.C.code (.h (.entry (.one ⟨a, b, l⟩))) = Encoding.frame "rime/keygen/entry" [a.bytes ++ digs (b :: l)] :=
    congrArg (fun y => Encoding.frame "rime/keygen/entry" [y]) (List.append_assoc ..)
  have F := framed heads.1 A J (by rw [bytes_length]; omega) (by omega)
  rw [bytes_length] at F
  rw [e]
  generalize (code (⟨a, b, l⟩ : FirstEntry)).size = n at *
  exact Ev.mono F (fun _ u => sized_le (by omega) u) (by omega)
abbrev Ids := Dig × List Dig × Option (B 2592)
def idBytes (y : Ids) : Bytes := digs (y.1 :: y.2.1) ++ y.2.2.elim [] B.bytes
abbrev idCode : Code := .comp catCode (.pair (.comp joinLong (.pair .fst (.comp .fst .snd))) (.comp (.ite .id .snd (.num 1)) (.comp .snd .snd)))
theorem id_ev (y : Ids) (h : (code y).size < 2 ^ 257) :
    Ev E (code y) (idBytes y) exact idCode (633 * (code y).size) ∧ 8 * (idBytes y).length + 2 ≤ (code y).size := by
  obtain ⟨a, l, o⟩ := y
  have size : (code ((a, l, o) : Ids)).size = (code (a :: l)).size + (code o).size + 1 := by
    change (code a).size + ((code l).size + (code o).size + 1) + 1 = (code a).size + (code l).size + 1 + _ + 1; omega
  have len := digs_len (a :: l)
  have J : Ev E (code ((a, l, o) : Ids)) (digs (a :: l)) exact _ _ :=
    evAfter (c' := .pair .fst (.comp .fst .snd)) (join_long (a :: l) (by omega)) rfl
  have O : Ev E (code o) (o.elim [] B.bytes : Bytes) exact (.ite .id .snd (.num 1)) 4 ∧ 8 * (o.elim [] B.bytes : Bytes).length + 1 ≤ (code o).size := by
    cases o with
    | none => exact ⟨⟨_, _, run_else rfl rfl, rfl, le_rfl⟩, le_rfl⟩
    | some k => exact ⟨⟨_, _, run_then (x := code (some k)) rfl nofun rfl, rfl, by decide⟩, by
        have := b_size k; change 8 * k.bytes.length + 1 ≤ _ + (code k).size + 1; rw [bytes_length]; omega⟩
  have := O.2
  rw [digs_size] at size
  rw [idBytes, List.length_append]
  simp only [List.length_cons] at *
  exact ⟨(cat_ev (s := 257) J (evAfter (c' := .comp .snd .snd) O.1 rfl) (by omega)).le (by omega), by omega⟩
end Rime.Counted.Long
