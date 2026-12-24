import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerAim
import MoulinMajority.Counted.Proof.Forgery.AnsRun
/-! # One chunk of a stream, from what the relay keeps or from a private oracle -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Adaptive.OnBytes.Code.Query
open Classical Shared.Games Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Adaptive.OnBytes.Counted (Chunk chunk)
open MoulinMajority.Counted.Forgery (Tolls bytesOf)
open MoulinMajority.Counted.Forgery.Ans (byLength code_digits digits_of)
variable {E : Library} {v : Val} {c c' : Code} {m m' : ℕ} {y : Bytes}

theorem block_eq {j : ℕ} (h : j < 2 ^ 19) : ((headed 0 y).read (64 * j) 64).take (y.length - 64 * j) = (y.drop (64 * j)).take 64 :=
  List.ext_getElem (by simp [Stream.read]; omega) fun i p q => by
    have : i < 64 ∧ 64 * j + i < y.length := by simp at q; omega
    simp [Stream.read, Moulin.Engine.nth, headed, this.2]; omega
theorem ev_both {α β γ : Type} {x : α} {z : β} {e : γ} {r r' s g k} (h : Ev E v x r c m) (h' : Ev E v z r' c' m')
    (H : ∀ u u', r x u → r' z u' → Ev E (pair u u') e s g k) : Ev E v e s (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, a, b⟩ => e ▸ H u u' a b
/-- The 2^k blocks of 64 bytes from block j on. -/
theorem blocks_made : ∀ k ≤ 5, Made (2 ^ k * 200 - 55) fun g => ∀ E (y : Bytes) j, j + 2 ^ k ≤ 2 ^ 19 → ∀ t u, headAt y t → u = num j →
    Ev E (pair t u) ((y.drop (64 * j)).take (64 * 2 ^ k)) (sized (512 * 2 ^ k + 2)) g (2 ^ k * (5000 + 2200 * k))
  | 0, _ => by
    apply Exists.intro; refine ⟨fun E y j e t u h hu => ?_, ?_⟩
    · have L : Ev E (pair t u) y.length (sized 28) (.comp .fst .fst) 3 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized h.1), le_rfl⟩
      have J : Ev E (pair t u) j (sized 20) .snd 1 := ev_snd (sized_num.2 ⟨hu, size_lt.2 e⟩)
      have B (p : 64 * j < y.length) : Ev E (pair t u) (((headed 0 y).read (64 * j) 64).take (y.length - 64 * j)) (sized 514) _ _ :=
        have : Ev E (pair t u) ((headed 0 y).read (64 * j) 64) (sized 514) _ _ :=
          (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ u => u = t.snd) (.comp .snd .fst) 3).op .get J fun _ _ a b =>
            ⟨a ▸ b.1 ▸ sized_pack.2 ⟨h.2 j p, by simp [Stream.read]⟩, Nat.mul_le_mul_left 2 b.2⟩
        inferInstance
      have N (p : ¬ 64 * j < y.length) : Ev E (pair t u) ((y.drop (64 * j)).take 64) (sized 514) (.num 1) 2 :=
        ⟨_, _, rfl, by rw [List.drop_of_length_le (not_lt.1 p)]; exact ⟨rfl, by decide⟩, by decide⟩
      exact (Ev.branch (rt := sized 2) (t := 64 * j < y.length) inferInstance (fun _ => test_zero) (fun p => block_eq e ▸ B p) N).le (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  | k + 1, hk => by
    obtain ⟨g, hg, s⟩ := blocks_made k (by omega)
    apply Exists.intro; refine ⟨fun E y j e t u h hu => ?_, ?_⟩
    · rw [pow_succ] at e
      have A := hg E y j (by omega) t u h hu
      have J : Ev E (pair t u) j (sized 20) .snd 1 := ev_snd (sized_num.2 ⟨hu, size_lt.2 (by have := Nat.two_pow_pos k; omega)⟩)
      have B := ev_both (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair t u) y headAt .fst 1) (inferInstance : Ev E _ (j + lit (2 ^ k)) (sized _) _ _)
        fun a b p q => hg E y (j + 2 ^ k) (by omega) a b p q.1
      rw [pow_succ, ← mul_assoc, mul_two, List.take_add, List.drop_drop, ← mul_add]
      refine Ev.mono inferInstance (fun _ q => sized_pack.2 ⟨q.1, by simp; omega⟩) ?_
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      all_goals decide +kernel
    · have : Sized g _ := ⟨s⟩
      refine Sized.out.trans ?_
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      all_goals decide +kernel
theorem ev_chunk {i : Fin (2 ^ 14)} (h : Ev E v y headAt c m) (h' : Ev E v i (sized 15) c' m') : Ev E v ((y.drop (2048 * i)).take 2048) (sized 16386)
    (.comp (blocks_made 5 le_rfl).code (.pair c (ap .shl c' (.num 5)))) (m + m' + 512100) :=
  (ev_both h (Ev.shl (x := i) (h'.as fun _ => id) (ev_num 5 4) le_rfl) fun a b p q => show 64 * (i * 2 ^ 5) = 2048 * i.val by omega ▸
    (blocks_made 5 le_rfl).spec E y _ (by omega) a b p q.1).le (by omega)
theorem getD_ofFn {n : ℕ} (f : Fin n → Fin 256) (p : Fin n) (d) : (List.ofFn f).getD p d = f p := by simp [List.getD_eq_getElem?_getD]
theorem head_stream {s : Stream} (h : stream s v) : headAt (List.ofFn s) (pair (num (2 ^ 25)) v) := by
  have e : headed 0 (List.ofFn s) = s := funext fun p => getD_ofFn s p _
  rw [headAt, e, List.length_ofFn]
  exact ⟨⟨rfl, by norm_num⟩, fun j l => h.2 j (by omega)⟩
theorem chunk_eq (s : Stream) (i : Fin (2 ^ 14)) : List.ofFn (chunk i s) = ((List.ofFn s).drop (2048 * i)).take 2048 :=
  List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega) fun j p _ => by
    rw [List.length_ofFn] at p
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, chunk, Moulin.Engine.nth]
    exact dif_pos (by omega)
/-- The chunk u with the bytes y at its start. -/
def laid (y : Bytes) (u : Chunk) : Chunk := fun j => y.getD j (u j)
theorem laid_eq {n : ℕ} (u : Fin n → Fin 256) (h : y.length ≤ n) : List.ofFn (fun j : Fin n => y.getD j (u j)) = y ++ (List.ofFn u).drop y.length :=
  List.ext_getElem (by simp; omega) fun j p _ => by by_cases e : j < y.length <;> simp [e, List.getElem_append]; congr; omega
theorem laid_made : Made 200 fun g => ∀ E (y : Bytes) (u : Chunk) a b, sized 16386 y a → sized 16386 u b → Ev E (pair a b) (laid y u) (sized 16386) g 200000 := by
  apply Exists.intro; refine ⟨fun E y u a b h h' => ?_, ?_⟩
  · have : Ev E (pair a b) y (sized 16386) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have := ev_snd (E := E) (v := a) h'
    exact (Ev.ofList inferInstance (laid_eq u (by have := (sized_pack.1 h).2; omega))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Calls of the private oracles -/
section
variable {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {ρ g n : ℕ} {e : Z → ℕ × Val} {d : (z : Z) → Val → V z}
/-- Reads the point at the input, and marks the end of the bytes. -/
abbrev fetch : Code := ap .add (.keep 1) (ap .shl (.num 1) .snd)
theorem ex_fetch [F : Flips E] [T : Tolls E g] {z : Z} {f : V z → Fin n → Fin 256} {u : Val} (he : e z = (1, pair u (num (8 * n))))
    (hf : ∀ w, f (d z w) = bytesOf w) (ℓ : ℕ) (hu : u.size + (8 * n).size + 2 ≤ ℓ + 1088) :
    Ex E 0 (Port.low E R' ρ e d) (pair u (num (8 * n))) (f <$> call (R := Two R' V) (.inr z)) (sized (8 * n + 2)) fetch
      (2 * ℓ + 40 * n + 2200 + ((8 * n / 1088 + 2) * g + byLength g ℓ)) := by
  refine ⟨.ask (congrArg _ he.symm) fun a w hw => .ret ?_⟩
  obtain ⟨rfl, h⟩ := hw
  rw [he, (F.bits _).1] at h
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have t : (Port.low E R' ρ e d).fee (.inr z) ≤ (8 * n / 1088 + 2) * g + byLength g ℓ := by
    change E.toll (.inr (e z)) ≤ _
    rw [he, byLength, mul_comm _ g, ← mul_add]
    exact (T.bits _).trans (Nat.mul_le_mul_left _ (show (u.size + ((8 * n).size + 1) + 1) / 1088 + 8 * n / 1088 + 1 ≤ _ by omega))
  have s : (1 * 2 ^ (8 * n)).size = 8 * n + 1 := by rw [one_mul, Nat.size_pow]
  have := Nat.size_le.2 (show i.val < 2 ^ (8 * n) from i.isLt); have := size_le (8 * n)
  have q : num (i + 1 * 2 ^ (8 * n)) = code (f (d z (num i))) := by rw [hf, code_digits, digits_of i.isLt, one_mul]
  refine ⟨⟨q, q ▸ Small.out _⟩, ?_⟩
  simp only [(F.bits _).2, Val.fst, Val.snd, Val.nat, Val.size, s, Nat.size_one]
  omega
abbrev chunkCode : Code := .comp fetch (.pair (.pair (.num 20) (.pair .fst (ap .add .snd (.num 1)))) (.num 16384))
theorem ex_cell [Flips E] [Tolls E g] {cell} (H : Celled (R' := R') e d cell) (ℓ : ℕ) (c : UniformCell) (i : Fin (2 ^ 14)) (h : (code c).size ≤ ℓ + 1000) :
    Ex E 0 (Port.low E R' ρ e d) (pair (code c) (code i)) (cell (c, .chunk i)) (sized (α := Chunk) 16386) chunkCode
      (2 * ℓ + 84300 + (17 * g + byLength g ℓ)) := by
  obtain ⟨z, f, he, hf, hc⟩ := H (c, .chunk i)
  have : i.val.size ≤ 14 := Nat.size_le.2 i.isLt
  have : (i.val + 1).size ≤ 15 := Nat.size_le.2 (by omega)
  rw [hc]
  refine ((ex_fetch (n := 2048) he hf ℓ ?_).after rfl).mono (fun _ _ => id) ?_
  · change 6 + ((code c).size + ((i.val + 1).size + 1) + 1) + 1 + 15 + 2 ≤ _; omega
  · simp +ground only [Val.fst, Val.snd, Val.nat, code]; omega
end

/-! ## One chunk at a target -/
def seen {β : Type} (f : Place → Option β) : UniformCell → Option β | .own x => f x | .pub _ => none
theorem piece_made : Made 13500 fun g => ∀ (Q : Type) (R : Q → Type) E (J : Port Q R) cell G (s : HiddenStore G) m c (i : Fin (2 ^ 14)) t n,
    Ex E 0 J (pair (code c) (code i)) (cell (c, .chunk i)) (sized (α := Chunk) 16386) chunkCode n → table (maybe (either stream headAt)) (known s m) t →
    Ex E 0 J (pair (pair (code c) (code i)) t) (piece s m cell c i) (sized 16386) g (n + 2 * (code c).size + 712300) := by
  apply Exists.intro; refine ⟨fun Q R E J cell G s m c i t n A h => ?_, ?_⟩
  · have : Var (pair (pair (code c) (code i)) t) i (sized 15) (.comp .snd .fst) 3 := var_at (fun _ => rfl) ⟨rfl, size_lt.2 i.isLt⟩
    have S : Ev E (pair (pair (code c) (code i)) t) (seen (known s m) c) (maybe (either stream headAt))
        (.ite (.comp .fst (.comp .fst .fst)) (ap .get .snd (.comp .snd (.comp .fst .fst))) (.num 0)) (2 * (code c).size + 20) := by
      cases c with
      | pub f => exact ⟨_, _, run_else rfl rfl, rfl, by simp only [Nat.size_zero]; omega⟩
      | own x => exact ⟨_, _, run_then (x := num 1) rfl (by simp) rfl, h x, by
          change _ + (_ + 2 * (code x).size + 1) + 1 ≤ 2 * ((num 1).size + (code x).size + 1) + 20; omega⟩
    have e : piece s m cell c i = (seen (known s m) c).elim (cell (c, .chunk i)) (Sum.elim (fun u => pure (chunk i u))
        fun y => laid ((y.drop (2048 * i)).take 2048) <$> cell (c, .chunk i)) := by
      cases c with
      | pub => rfl
      | own x => simp only [piece, seen]; congr! 4; ext u j; simp [laid, List.getD_eq_getElem?_getD]
    exact e ▸ (Ex.caseOption (·.elim _ _) S (A.after (c' := .fst) rfl) fun z => Ex.caseSum (Sum.elim _ _) (ev_snd z.ok)
      (fun y => Ex.pure (h := Ev.ofList (ev_chunk ((ev_snd y.ok).tag (2 ^ 25) fun _ => head_stream) inferInstance) (chunk_eq ..)))
      fun y => Ex.map (s := fun _ => _) (h := A.after (c' := .comp .fst (.comp .fst .fst)) rfl) (h' := fun u =>
        ev_both (ev_chunk inferInstance inferInstance) (ev_snd u.ok) (laid_made.spec E _ _))).mono (fun _ _ => id) (by simp +ground only []; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Query
