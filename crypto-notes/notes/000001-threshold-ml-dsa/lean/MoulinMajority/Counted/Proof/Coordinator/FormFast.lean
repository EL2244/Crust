import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.WirePay
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {i j : Party G}
open MoulinMajority.Counted.Programs.Byte (dig lo hi ev_dig dig_mul dig_add valAt digit inChunk inChunk_eq ev_inChunk vector size_one)
variable {A : ℕ}

def tops (n : ℕ) : ℕ := hi (n + 16383) 14
theorem tops_le (h : n ≤ 16384 * A) : tops n ≤ A := by simp only [tops, hi]; omega
theorem le_tops (n : ℕ) : n ≤ 16384 * tops n := by simp only [tops, hi]; omega
theorem evTops (h : Ev E v n (upto long) c m) (e : n ≤ 16384 * A) :
    Ev E v (tops n) (upto A) (ap .shr (ap .add c (.num 16383)) (.num 14)) (m + 120) := by
  have := h.as (r' := sized 24) (e' := n) fun _ u => sized_le (show wd long ≤ 24 by decide +kernel) (upto_sized u)
  exact ((((inferInstance : Ev E v (n + lit 16383) (sized _) _ _).shr (ev_num 14 5)).upto (tops_le e)).le (by
    simp only [show wd 16383 = 15 by decide +kernel]; omega))
theorem small (e : A ≤ 256) : A.size ≤ 9 ∧ wd A ≤ 10 ∧ (128 * A).size ≤ 16 ∧ (16384 * A).size ≤ 23 ∧ wd (720896 * A) ≤ 29 := by
  simp only [wd_eq, Nat.add_one_le_add_one_iff, show 10 = 9 + 1 from rfl, show 29 = 28 + 1 from rfl, Nat.size_le]; omega
def widen {N N' : ℕ} (i : Cost.Held (upto N)) (e : N ≤ N') : Cost.Held (upto N') := ⟨i.a, i.w, i.ok.1, i.ok.2.trans e⟩

def chunk (x : Vals) (y : Bool × ℕ) (a : ℕ) : ℕ :=
  dig (width y.1 * 128) 128 fun b => dig (width y.1) 128 fun c => valAt x (0, 0) y (128 * (128 * a + b) + c)
theorem pack_tops (x : Vals) (y : Bool × ℕ) (h : y.2 ≤ long) :
    pack [y] x = le (Form.size [y]) (dig (width y.1 * 128 * 128) (tops y.2) (chunk x y)) := by
  obtain ⟨o, e⟩ := Nat.exists_eq_add_of_le (show y.2 ≤ 128 * (128 * tops y.2) by have := le_tops y.2; omega)
  have z (i : ℕ) (e : y.2 ≤ i) : valAt x (0, 0) y i = 0 := if_neg (not_lt.2 e)
  have : dig (width y.1) o (fun i => valAt x (0, 0) y (y.2 + i)) = 0 := by unfold dig; exact sum_eq_zero fun i _ => by simp [z, Byte.up, lo]
  rw [show x = skip (0, 0) x by funext i; simp [skip], Byte.pack_one _ _ _ h, Byte.dig3_eq h z]
  unfold chunk
  rw [← dig_mul (width y.1 * 128) 128 fun i => dig (width y.1) 128 fun j => valAt _ (0, 0) y (128 * i + j), ← dig_mul, e, dig_add]
  simp only [show skip (0, 0) x = x by funext i; simp [skip], this]; simp [Byte.up]
attribute [local irreducible] dig
theorem chunk_made : Made 500 fun g => ∀ E (z : Cost.Held (Cost.both (Cost.both (table twin) vector) (upto 256))),
    Ev E z.w (chunk z.a.1.1 z.a.1.2 z.a.2) (sized 720897) g 600000000 :=
  ⟨_, fun E z => Ev.le (by unfold chunk valAt; simp only [Nat.zero_add]; exact Ev.within inferInstance (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem packOne_made : Made 900 fun g => ∀ E A (z : Cost.Held (Cost.both (table twin) vector)), A ≤ 256 → z.a.2.2 ≤ 16384 * A →
    Ev E z.w (pack [z.a.2] z.a.1) (sized (720896 * A + 2)) g (A * 1170000000 + 2000) := by
  apply Exists.intro; refine ⟨fun E A z e e' => ?_, ?_⟩
  · have W : Ev E z.w (width z.a.2.1 * 128 * 128) (upto 720896) _ 300 := (inferInstance : Up E z.w _ _ _ _).ev.le (by decide +kernel)
    have D := ev_dig (evTops (E := E) (v := z.w) inferInstance e') W fun i =>
      call2 (f := fun (y : Vals × Bool × ℕ) => chunk y.1 y.2) (chunk_made.spec E) (ev_id z.ok).inRound (ev_snd (widen i e).ok)
    have S : Ev E z.w (Form.size [z.a.2]) (upto (90112 * A)) _ _ := (inferInstance : Ev E z.w (Form.size [z.a.2]) (upto (2 ^ 25)) _ _).as fun _ u => ⟨u.1, by
      have : z.a.2.2 * width z.a.2.1 ≤ 16384 * A * 44 := Nat.mul_le_mul e' (by unfold width; split_ifs <;> omega)
      simp only [size_one, hi]; omega⟩
    rw [pack_tops _ _ z.ok.2.2.2]
    refine (S.via D fun u w => le_made.spec E _ _ _ _ u w).mono (fun _ => sized_le (by omega)) ?_
    have := small e
    have := Nat.mul_le_mul_left A (show 1 + 1 + 1 + 1 + 1 + 600000000 + 1 + 2 * 300 + 720897 + 3 * (720896 * A) + 2 * 720896 + wd 720896 + wd 720896 * wd A +
      wd (720896 * A) + 2 * A.size + 40 ≤ 1160000000 by
        have := Nat.mul_le_mul_left 21 this.2.1
        rw [show wd 720896 = 21 by decide +kernel]; omega)
    omega
  · exact Sized.out.trans (by decide +kernel)

theorem unpack_one (y : Bool × ℕ) (d : Bytes) (i : ℕ) : unpack [y] d i =
    let x : ℕ := digit (integer (d.take (Form.size [y]))) (width y.1) i
    if i < y.2 then if y.1 = true then (0, (x : Fq)) else ((x : Fp), 0) else 0 := by
  obtain ⟨h, n⟩ := y
  cases h <;> simp [cat, unpack, span, digit, lo, hi] <;> split_ifs <;> rfl
theorem cast_made : Made 200 fun g => ∀ E (z : Cost.Held (Cost.both (sized (α := Bool) 2) (sized (α := ℕ) 45))),
    Ev E z.w (if z.a.1 = true then (0, (z.a.2 : Fq)) else ((z.a.2 : Fp), 0) : Twin) twin g 2200 :=
  ⟨_, fun E z => Ev.le ev_into (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem top_made : Made 200 fun g => ∀ E (z : Cost.Held (Cost.both (Cost.both (sized (α := ℕ) 184549410) (upto 44)) (upto 256))),
    Ev E z.w (digit z.a.1.1 (z.a.1.2 * 128 * 128) z.a.2) (sized 720897) g 369200000 :=
  ⟨_, fun E z => Ev.le (by unfold digit; exact Ev.within inferInstance (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem chunks_made : Made 600 fun g => ∀ E A (z : Cost.Held (Cost.both (Cost.both (sized (α := ℕ) 184549410) (upto 44)) (upto A))), A ≤ 256 →
    Ev E z.w (digit z.a.1.1 (z.a.1.2 * 128)) (lower (128 * z.a.2) (sized 5633)) g (A * 555000000 + 300) := by
  apply Exists.intro; refine ⟨fun E A z e => ?_, ?_⟩
  · have N : Ev E z.w z.a.2 (upto A) .snd 1 := ⟨_, _, rfl, z.ok.2, le_rfl⟩
    have T := ev_lower (f := digit z.a.1.1 (z.a.1.2 * 128 * 128)) N fun i _ =>
      call2 (f := fun y : ℕ × ℕ => digit y.1 (y.2 * 128 * 128)) (top_made.spec E)
        (⟨_, _, rfl, z.ok.1, le_rfl⟩ : Ev E (pair z.w i.w) z.a.1 _ (.comp .fst .fst) 3) (ev_snd (widen i e).ok)
    have M (u) : Ev E (pair z.w u) (128 * z.a.2) (upto (128 * A)) _ 200 :=
      have : Ev E (pair z.w u) z.a.2 (upto 256) (.comp .snd .fst) 3 := ⟨_, _, rfl, (widen ⟨_, _, z.ok.2⟩ e).ok, le_rfl⟩
      have : Ev E (pair z.w u) (z.a.2 * 2 ^ 7) _ _ _ := (this.as fun _ => upto_sized).shl (ev_num 7 4) le_rfl
      ((this.upto (N := 128 * A) (by have := z.ok.2.2; omega)).as fun _ q => by rwa [mul_comm 128 z.a.2]).le (by decide +kernel)
    rw [← inChunk_eq]
    refine (T.keep fun u p => ev_lower (M u) fun i l => (ev_inChunk ((ev_snd p).inRound) (inferInstance : Up E _ (z.a.1.2 * 128) _ _ _).ev
      (ev_snd (upto_sized (widen i (N' := 32768) (by omega)).ok)) l).le (n := 1442230) (by decide +kernel)).le ?_
    have := small e
    have := Nat.mul_le_mul_left A (show 3 + 1 + 1 + 369200000 + 1 + 4 * A.size + 28 ≤ 369200100 by omega)
    have := Nat.mul_le_mul_left (128 * A) (show 1442230 + 4 * (128 * A).size + 28 ≤ 1442400 by omega)
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem unpackOne_made : Made 1200 fun g => ∀ E A a (z : Cost.Held (Cost.both vector (sized a : Cost.Rep Bytes))), A ≤ 256 → z.a.1.2 ≤ 16384 * A →
    Ev E z.w (unpack [z.a.1] z.a.2) (short (16384 * A)) g (A * 785000000 + 14 * a + 4000) := by
  apply Exists.intro; refine ⟨fun E A a z e e' => ?_, ?_⟩
  · have l : Form.size [z.a.1] ≤ 23068676 := Form.Ok.size_lt (f := [z.a.1]) ⟨by simp, by simpa using z.ok.1.2.2⟩
    have s : Form.size [z.a.1] ≤ 90112 * A := by
      have : z.a.1.2 * width z.a.1.1 ≤ 16384 * A * 44 := Nat.mul_le_mul e' (by unfold width; split_ifs <;> omega)
      simp only [size_one, hi]; omega
    have X : Ev E z.w (z.a.2.take (Form.size [z.a.1])) (sized (720896 * A + 2)) _ _ :=
      (inferInstance : Ev E z.w (z.a.2.take (Form.size [z.a.1])) (sized _) _ _).as fun _ p =>
        sized_pack.2 ⟨p.1, by have := List.length_take_le (Form.size [z.a.1]) z.a.2; omega⟩
    have X := (inferInstance : Ev E z.w (integer (z.a.2.take (Form.size [z.a.1]))) (sized _) _ _).as (r' := sized 184549410) fun _ => sized_le (by omega)
    have B := (ev_pair (ev_pair X (Ev.want (e := width z.a.1.1) (r := upto 44))) (evTops (E := E) (v := z.w) inferInstance e')).comp
      (e' := digit (integer (z.a.2.take (Form.size [z.a.1]))) (width z.a.1.1 * 128)) (r' := lower (128 * tops z.a.1.2) (sized 5633))
      fun u p => chunks_made.spec E A ⟨_, u, p⟩ e
    have N (u) : Ev E (pair z.w u) z.a.1.2 (upto (16384 * A)) _ _ := (inferInstance : Ev E (pair z.w u) z.a.1.2 (upto long) _ _).as fun _ q => ⟨q.1, e'⟩
    refine' (B.keep fun u p => ev_short (m := 13800) (N u) (by unfold longer; omega) (fun i l => ?_) fun i l => ?_).le ?_
    · rw [unpack_one, ← inChunk_eq]; dsimp only; rw [if_pos l]
      exact (call2 (f := fun (h : Bool) (x : ℕ) => (if h = true then (0, (x : Fq)) else ((x : Fp), 0) : Twin)) (cast_made.spec E)
        (inferInstance : Ev E _ z.a.1.1 (sized _) _ _) (ev_inChunk ((ev_snd p).inRound) (Ev.want (e := width z.a.1.1) (r := upto 44))
          (ev_snd (upto_sized (widen i (N' := long) (by unfold long; omega)).ok)) (by have := le_tops z.a.1.2; exact l.trans_le (this.trans_eq (by ring))))).le (by decide +kernel)
    · rw [unpack_one]; exact if_neg (not_lt.2 l)
    · have := Byte.wd_half a; have := small e
      have : wd (720896 * A + 2) ≤ 29 := by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by omega))
      simp only [show wd (2 ^ 25) = 27 ∧ wd 23 = 6 ∧ wd 44 = 7 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
