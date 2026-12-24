import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRep
/-! # The first bytes of a stream -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
open MoulinMajority.Counted.Programs (lower ev_lower_fits ev_at)
open MoulinMajority.Counted.Programs.Byte (read_length xorBits)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' : Code} {a b j k m m' m'' : ℕ} {y : Bytes}

/-- Block j of the string, filled up with zeros. -/
def cells (y : Bytes) (j : ℕ) : Bytes := (headed 0 y).read (64 * j) 64
theorem head_lower (h : headAt y w) : lower ((y.length + 63) / 64) (sized 514) (cells y) w.snd := fun j l =>
  sized_pack.2 ⟨h.2 j (by omega), by simp [cells, read_length]⟩
theorem cells_eq (h : 64 * j < 2 ^ 25) (l : 64 * j + 64 ≤ y.length + k) : cells y j = ((y ++ List.replicate k 0).drop (64 * j)).take 64 :=
  List.ext_getElem (by simp [cells, read_length]; omega) fun i p _ => by
    have : i < 64 := by simpa [cells, read_length] using p
    have q : 64 * j + i < 2 ^ 25 := by omega
    simp [cells, Stream.read, nth, headed, List.getElem_append, List.getD_eq_getElem?_getD, show 64 * j + i < 33554432 from q]
    split_ifs with e <;> simp [e]
theorem read_headed (u : Stream) : (headed u y).read (64 * j) 64 =
    (cells y j).take (y.length - 64 * j) ++ (u.read (64 * j) 64).drop (y.length - 64 * j) :=
  List.ext_getElem (by simp [cells, read_length]; omega) fun i p _ => by
    have : i < 64 := by simpa [read_length] using p
    simp only [cells, Stream.read, List.getElem_append, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, List.length_take,
      List.length_map, List.length_range, nth, headed, List.getD_eq_getElem?_getD]
    by_cases e : 64 * j + i < y.length
    · rw [dif_pos (show i < min (y.length - 64 * j) 64 by omega)]; simp [e]
    · rw [dif_neg (show ¬ i < min (y.length - 64 * j) 64 by omega)]
      simp [e, show y.length - 64 * j + (i - min (y.length - 64 * j) 64) = i by omega]
theorem headAt_nil : headAt [] (num 0) := ⟨⟨rfl, Nat.zero_le _⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem head_put {x : Bytes} (h : headAt y w) (l : x.length ≤ 64) (l' : (y ++ x).length ≤ 2 ^ 25) {z : Bytes}
    (e : z = y.drop (64 * (y.length / 64)) ++ (x ++ List.replicate 128 0)) : headAt (y ++ x) (pair (num (y ++ x).length)
      ((w.snd.put (num (y.length / 64)).path (code (z.take 64))).put (num (y.length / 64 + 1)).path (code ((z.drop 64).take 64)))) := by
  refine ⟨⟨rfl, by omega⟩, fun j q => ?_⟩
  have p : z = (y ++ x ++ List.replicate 128 0).drop (64 * (y.length / 64)) := by
    rw [e, List.append_assoc, List.drop_append_of_le_length (by omega)]
  rw [List.length_append] at q l'
  change Val.get (Val.put _ _ _) _ = code (cells _ j)
  rw [cells_eq (k := 128) (by omega) (by simp; omega), get_put, get_put, p]
  split_ifs with a a'
  · cases a; rw [List.drop_drop]; rfl
  · cases a'; rfl
  · have : 64 * j + 64 ≤ y.length := by simp only [num.injEq] at a a'; omega
    rw [h.2 j (by omega)]
    change code (cells y j) = _
    rw [cells_eq (k := 0) (by omega) (by omega), List.append_assoc, List.drop_append_of_le_length (l₂ := x ++ _) (by omega),
      List.take_append_of_le_length (by simp; omega)]
    simp
theorem ev_cellPut (h : Ev E v () (fun _ t => t = w) c m) (h' : Ev E v j (sized b) c' m') (h'' : Ev E v y (sized a) c'' m'') :
    Ev E v () (fun _ t => t = w.put (num j).path (code y)) (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * b + 1) :=
  h.op .put (h'.two h'') fun _ _ e ⟨_, _, e', p, q⟩ => by subst e e'; rw [p.1, q.1]; exact ⟨rfl, Nat.mul_le_mul_left 2 (p.1 ▸ p.2)⟩
theorem grow_made : Made 2000 fun g => ∀ E (y x : Bytes) u w, headAt y u → sized 520 x w → (y ++ x).length ≤ 2 ^ 25 →
    Ev E (pair u w) (y ++ x) headAt g (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E y x u w h h' l => ?_, ?_⟩
  · have s := (sized_pack.1 h').2
    have L : Ev E (pair u w) y.length (sized 28) (.comp .fst .fst) 3 :=
      ⟨_, _, rfl, sized_num.2 ⟨h.1.1, size_lt.2 (by have := h.1.2; omega)⟩, le_rfl⟩
    have X := ev_snd (E := E) (v := u) h'
    have J : Ev E (pair u w) (y.length / 64) (sized 28) _ _ := inferInstance
    have A : Ev E (pair u w) (y.drop (64 * (y.length / 64))) (sized 514) _ _ :=
      (inferInstance : Ev E _ (y.length % 64 = 0) _ _ _).branch (p := y.length % 64 = 0) (fun _ => test_zero)
        (fun e => (inferInstance : Ev E _ ([] : Bytes) _ _ _).as fun _ g => by
          rw [List.drop_eq_nil_of_le (by omega)]; exact sized_le (by decide) g)
        fun e => (have := ev_at (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, head_lower h, le_rfl⟩ J (by omega)
          (inferInstance : Ev E _ ((cells y (y.length / 64)).take (y.length % 64)) _ _ _)).as fun _ g => by
          rw [List.length_append] at l
          rwa [cells_eq (k := 64) (by omega) (by omega), List.take_take, List.drop_append_of_le_length (by omega),
            List.take_left' (by simp; omega)] at g
    apply Ev.le
    · apply (Ev.wantCode (e := y.drop (64 * (y.length / 64)) ++ (x ++ List.replicate 128 0))).keep
      intro t q
      generalize e : y.drop _ ++ _ = z at q
      have : Has _ z t := ⟨q⟩
      have L := L.inRound (s := t); have X := X.inRound (s := t); have J := J.inRound (s := t)
      exact ((Ev.wantCode (e := y.length + x.length)).two (ev_cellPut (ev_cellPut (w := u.snd) (c := .comp .snd (.comp .fst .fst)) (m := 5)
        ⟨_, _, rfl, rfl, le_rfl⟩ J (Ev.wantCode (e := z.take 64))) (Ev.wantCode (e := y.length / 64 + 1)) (Ev.wantCode (e := (z.drop 64).take 64)))).as
        fun _ ⟨_, _, e₁, e₂, e₃⟩ => by rw [e₁, e₂.1, e₃, ← List.length_append]; exact head_put h (by omega) l e.symm
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem heads_made : Made 2100 fun g => ∀ E (l : List Bytes) n w, many (sized 520) n l w → n ≤ 2 ^ 20 → l.flatten.length ≤ 2 ^ 25 →
    Ev E w l.flatten headAt g (n * 2 ^ 17 + 2 ^ 8) :=
  ⟨_, fun E l n w h e e' => ((ev_id h).walk (fun d => headAt d.flatten) (x := ()) (s₀ := fun _ s => s = num 0) (c' := .num 0) (m' := 1)
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ p => p ▸ headAt_nil) (fun d x t p u s q g => (evAfter (c' := .pair (.comp .snd .fst) .snd) (k := 5)
      (grow_made.spec E _ x s u g q (by subst p; simp at e' ⊢; omega)) rfl).as fun _ g => by simpa using g) fun _ => id).le (by
      have := Nat.mul_le_mul_left n (show 2 ^ 16 + 5 + 1 + n.size + 23 ≤ 2 ^ 17 by have := Nat.size_le.2 (show n < 2 ^ 21 by omega); omega)
      omega), Sized.out.trans (by decide +kernel)⟩
theorem over_made : Made 700 fun g => ∀ E (u : Stream) (y : Bytes) n a w (i : Held (upto n)), n ≤ 2 ^ 19 → i.a < n →
    lower n (sized 514) (fun j => u.read (64 * j) 64) a → headAt y w →
    Ev E (pair (pair a w) i.w) ((headed u y).read (64 * i.a) 64) (sized 514) g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun E u y n a w i l l' h h' => ?_, ?_⟩
  · have I : Ev E (pair (pair a w) i.w) i.a (sized 21) .snd 1 := ev_snd (sized_num.2 ⟨i.ok.1, size_lt.2 (by omega)⟩)
    have L : Ev E (pair (pair a w) i.w) y.length (sized 28) (.comp .fst (.comp .snd .fst)) 5 :=
      ⟨_, _, rfl, sized_num.2 ⟨h'.1.1, size_lt.2 (by have := h'.1.2; omega)⟩, le_rfl⟩
    have U := ev_at (c := .comp .fst .fst) (m := 3) ⟨_, _, rfl, h, le_rfl⟩ I l'
    apply Ev.le
    · apply (inferInstance : Ev E _ (64 * i.a < y.length) _ _ _).branch (p := 64 * i.a < y.length) fun _ => test_zero
      · intro e
        have := ev_at (c := .comp .snd (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, head_lower h', le_rfl⟩ I (by omega)
        rw [read_headed]
        exact Ev.wantCode.tight (sized_pack.2 ⟨rfl, by simp [cells, read_length]; omega⟩).2
      · exact fun e => U.as fun _ g => by rw [read_headed, show y.length - 64 * i.a = 0 by omega]; exact g
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem lay_made (i : Bool) : Made 1500 fun g => ∀ E (u : Stream) (y : Bytes) a w, flow i u a → headAt y w →
    Ev E (pair a w) (headed u y) (flow i) g (if i then 2 ^ 34 else 2 ^ 17) := by
  have block (u : Stream) (j) : sized 514 (u.read (64 * j) 64) (code (u.read (64 * j) 64)) := sized_pack.2 ⟨rfl, by rw [read_length]⟩
  cases i
  · exact ⟨_, fun E u y a w h h' => ((ev_lower_fits (f := fun j => (headed u y).read (64 * j) 64) (N := 3) (n := 3) evFixedUpto fun i l =>
      over_made.spec E u y 3 a w i (by decide) l (fun j e => (h j e).symm ▸ block u j) h').as fun _ p j l => (p.1 j l).1).le (by decide +kernel),
      Sized.out.trans (by decide +kernel)⟩
  · exact ⟨_, fun E u y a w h h' => ((ev_lower_fits (f := fun j => (headed u y).read (64 * j) 64) (N := 2 ^ 19) (n := 2 ^ 19) evFixedUpto fun i l =>
      over_made.spec E u y _ a w i le_rfl l (fun j e => (h.2 j e).symm ▸ block u j) h').as
      fun _ p => ⟨p.2.trans (by decide), fun j l => (p.1 j l).1⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem xor_eq {x : Bytes} (h : x.length = 64) (h' : y.length = 64) : xorBytes x y = le 64 (xorBits (integer x) (integer y)) := by
  have s (y : Bytes) (h : y.length = 64) : cells y 0 = y := by rw [cells_eq (k := 0) (by decide) (by omega)]; simp [← h]
  have e := MoulinMajority.Counted.Programs.Byte.xor_eq (headed 0 x) (headed 0 y)
  rw [MoulinMajority.Counted.Programs.Byte.blk, MoulinMajority.Counted.Programs.Byte.blk, MoulinMajority.Counted.Programs.Byte.bytesAt,
    MoulinMajority.Counted.Programs.Byte.bytesAt, ← cells, ← cells, s x h, s y h'] at e
  rw [← e]
  exact List.ext_getElem (by simp [xorBytes, xor64, h, h']) fun i p _ => by
    have : i < 64 := by simpa [xorBytes, h, h'] using p
    simp [xorBytes, xor64, nth, headed, h, h', this, show i < 33554432 by omega]
theorem xor_made : Made 500 fun g => ∀ E (x y : Bytes) u w, block x u → block y w → Ev E (pair u w) (xorBytes x y) block g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun E x y u w h h' => ?_, ?_⟩
  · have : Has _ x u := ⟨h.1⟩; have : Has _ y w := ⟨h'.1⟩
    have A := (inferInstance : Ev E (pair u w) (integer x, integer y) _ _ _).once (f := fun z => le 64 (xorBits z.1 z.2))
      fun z => by unfold xorBits; infer_instance
    exact (A.as fun _ g => ⟨xor_eq h.2 h'.2 ▸ g, by simp [xorBytes, h.2, h'.2]⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
