-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SeatOk`.
import Moulin.Counted.Linear
import MoulinMajority.Adaptive.Counted.Proof.Code.Port
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatParts
import MoulinMajority.Adaptive.Static.Proof.Findings.Deal
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G}

def slotsOk (x : ℕ × ℕ × ℕ × ℕ) : Prop := x.2.1 = 0 ∧ x.2.2.1 = 0 ∨ 2 ≤ x.2.1 ∧ 2 * ((x.1 - 1) / 2 + x.2.1 - 1) + 1 ≤ x.2.2.2 ∧ x.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2
theorem slotsOk_made : Made (2 ^ 10) fun c => ∀ E (y : Held (_root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (upto 63) (_root_.Cost.both (upto 128) (upto 256))))),
    Ev E y.w (slotsOk y.a) (sized 2) c (2 ^ 22) :=
  ⟨_, fun E y => by unfold slotsOk; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ × ℕ × ℕ × ℕ} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r (_root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (upto 63) (_root_.Cost.both (upto 128) (upto 256))))] :
    Ev E v (slotsOk x) (sized 2) (.comp slotsOk_made.code c) (m + 2 ^ 22 + 1) := call1 (slotsOk_made.spec E) h
theorem ok_iff [Fair G] (t : Task G) : t.Ok ↔ t.parties ⊆ G.members t.committee ∧ ¬ t.parties = ∅ ∧ G.threshold t.committee ≤ #t.parties ∧
    (t.cap.1 = 1 → 4 ≤ t.attempts ∧ t.attempts ≤ 32 ∧ t.attempts % 4 = 0 ∧ slotsOk (G.threshold t.committee, t.slots, signerCount t, #t.parties)) ∧
    (t.cap.1 = 2 → ¬ far t = t.committee ∧ G.params (far t) = G.params t.committee ∧ ¬ t.receivers = ∅) := by
  cases t <;> simp [Task.Ok, slotsOk, Task.cap, Task.attempts, Task.slots, signerCount, Task.f, Setup.f, Task.parties, Task.receivers, far, Task.committee, nonempty_iff_ne_empty,
    Nat.dvd_iff_mod_eq_zero]
variable (G) in
theorem roughOk_made : Grants G (2 ^ 13 + 2 ^ 12) rough (Task.Ok (G := G)) (sized 2) (2 ^ 28) 10 :=
  ⟨_, fun k E β π _ z => (Ev.test inferInstance (ok_iff z.a).symm).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
def namedSeats (t : Task G) : List (Party G) := match t with | .keygen _ => [] | .batch S .. | .reshare S .. => S.sort (· ≤ ·)
def ending (t : Task G) : ℕ × ℕ × ℕ := match t with | .keygen ρ | .reshare _ _ ρ => (ρ, 0, 0) | .batch _ _ K => (K.attempts, K.slots, K.signerCount)
theorem rough_iff [Fair G] (t : Task G) : rough t (code t) ↔ t.committee < 2 ^ 256 ∧ (namedSeats t).length ≤ 128 ∧
    (ending t).1 < (if t.cap.1 = 1 then 33 else 2 ^ 256) ∧ (ending t).2.1 < 64 ∧ (ending t).2.2 < 129 := by
  have := card_on (G := G)
  cases t <;> simp [rough, namedSeats, ending, Task.cap, Task.attempts, Task.slots, signerCount, Task.parties, far, Task.committee, Nat.lt_succ_iff, this] <;> tauto
theorem raw_made : Made 256 fun c => ∀ (G : Setup) E b (z : Held (sized (α := Task G) b)),
    Ev E z.w (z.a.cap.1, z.a.committee, namedSeats z.a, ending z.a) (_root_.Cost.both (upto 2) (_root_.Cost.both (sized b) (_root_.Cost.both (many (sized b) b) (_root_.Cost.both (sized b) (_root_.Cost.both (sized b) (sized b)))))) c 128 :=
  ⟨byKind (.pair (.num 0) (.pair .id (.pair (.num 0) (.pair .id (.pair (.num 0) (.num 0))))))
    (.pair (.num 1) (.pair (.comp (placeCode 2) (placeCode 1)) (.pair .fst (.comp .snd .snd))))
    (.pair (.num 2) (.pair (.comp (placeCode 2) (placeCode 1)) (.pair .fst (.pair (.comp .snd .snd) (.pair (.num 0) (.num 0)))))),
    fun G E b ⟨t, _, rfl, h⟩ => by
    have zero : sized b 0 (num 0) := ⟨rfl, le_trans (by cases t <;> exact Nat.succ_le_succ (Nat.zero_le _)) h⟩
    have key {γ : Type} [Data γ] (S : Finset (Party G)) (key : KeyInfo) (ρ : γ) (i : ℕ) (h : (code (i, S, key, ρ)).size ≤ b) :
        sized b key.committee (code key.committee) ∧ many (sized b) b (S.sort (· ≤ ·)) (code S) ∧ sized b ρ (code ρ) := by
      have h1 := le_pair (le_pair h).2; have h2 := le_pair h1.2
      exact ⟨⟨rfl, (le_pair (le_pair (le_pair h2.1).2).2).1⟩, (many_of_code _ h1.1).1, rfl, h2.2⟩
    refine (evByKind (n := 32) (fun ρ e => ?_) (fun S y K e => ?_) fun S y ρ e => ?_).le (by omega) <;> subst e
    · exact ⟨_, 11, rfl, ⟨⟨rfl, Nat.zero_le _⟩, ⟨rfl, (le_pair h).2⟩, many_nil.2 rfl, ⟨rfl, (le_pair h).2⟩, zero, zero⟩, by omega⟩
    · have u := key S y K 1 h; have u' := le_pair u.2.2.2; have u'' := le_pair u'.2
      exact ⟨_, _, rfl, ⟨⟨rfl, one_le_two⟩, u.1, u.2.1, ⟨rfl, u'.1⟩, ⟨rfl, u''.1⟩, rfl, u''.2⟩, by decide⟩
    · have u := key S y ρ 2 h
      exact ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, u.1, u.2.1, u.2.2, zero, zero⟩, by decide⟩, by decide +kernel⟩
theorem slim_made : Made (2 ^ 10) fun c => ∀ (G : Setup) E b
    (y : Held (_root_.Cost.both (upto 2) (_root_.Cost.both (sized (α := ℕ) b) (_root_.Cost.both (many (sized (α := Party G) b) b)
      (_root_.Cost.both (sized (α := ℕ) b) (_root_.Cost.both (sized (α := ℕ) b) (sized (α := ℕ) b))))))), b < 2 ^ 258 →
    Ev E y.w (y.a.2.1 < lit (2 ^ 256) ∧ y.a.2.2.1.length ≤ 128 ∧ y.a.2.2.2.1 < (if y.a.1 = 1 then 33 else lit (2 ^ 256)) ∧
      y.a.2.2.2.2.1 < 64 ∧ y.a.2.2.2.2.2 < 129) (sized 2) c
      (2 ^ 10 * b + 2 ^ 11) :=
  ⟨_, fun G E b y e => Ev.want.le (by
      have : b.size ≤ 258 := Nat.size_le.2 e
      have := Nat.mul_le_mul_left b (show b.size + 9 + b.size + 23 ≤ 548 by omega)
      simp only [wd_eq, sizes, show Nat.size (2 ^ 256) = 257 by decide +kernel, show Nat.size 33 = 6 by decide +kernel]; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem rough_made : Made (2 ^ 11) fun c => ∀ (G : Setup) [Fair G] E b (z : Held (sized (α := Task G) b)), b < 2 ^ 258 →
    Ev E z.w (rough z.a z.w) (sized 2) c (2 ^ 10 * b + 2 ^ 12) :=
  ⟨_, fun G _ E b z e => ((raw_made.spec G E b z).comp fun u p =>
    (slim_made.spec G E b ⟨_, u, p⟩ e).test (by rw [z.ok.1]; exact (rough_iff z.a).symm)).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable (G) in
theorem ok_made : Made (2 ^ 14) fun c => ∀ (k : Kit G) E β π [Lends E G k β π] (z : Held (draft (G := G) β)), Ev E z.w z.a.Ok (sized 2) c (2 ^ 29 + 2 ^ 11 * π) :=
  ⟨.ite rough_made.code (roughOk_made G).code (.num 0), fun k E β π l z =>
    ((rough_made.spec G E _ ⟨z.a, z.w, z.ok.1⟩ (by have := l.large; omega)).branch (fun _ => test_zero)
      (fun h => (roughOk_made G).spec k E β π ⟨z.a, z.w, h⟩)
      fun h => ev_false fun g => h (Sub.out (r := task) _ _ (z.ok.2 g))).le (by have := l.large; omega), Sized.out.trans (by decide +kernel)⟩
theorem task_of_ok [Fair G] (h : t.Ok) (e : keyed t) : task t (code t) := by
  refine ⟨⟨rfl, ?_⟩, h, e⟩
  have h1 := set_size t.parties; have h2 := card_old h; have h3 := size_le_of_lt (rough_of_ok h).2.2.1
  have h4 := size_le_of_lt (d := 6) ((tries_le h).trans_lt (by decide))
  cases t with
  | keygen ρ => change 1 + (code ρ).size + 1 ≤ _; change (code ρ).size ≤ _ at h3; omega
  | batch S y K =>
    have := e.1.2; change (code K.attempts).size ≤ _ at h4; change (code S).size ≤ #S * _ + _ at h1; change #S ≤ _ at h2
    have h5 : (code K.slots).size ≤ _ := size_le_of_lt (d := 6) ((slots_le h).1.trans_lt (by decide))
    have h6 : (code K.signerCount).size ≤ _ := size_le_of_lt (d := 8) ((slots_le h).2.trans_lt (by decide))
    change Nat.size 1 + 1 + ((code S).size + ((code y).size + ((code K.attempts).size + ((code K.slots).size + (code K.signerCount).size + 1) + 1) + 1) + 1) + 1 ≤ _
    simp only [sizes]; omega
  | reshare S y K =>
    have := e.1.2; change (code K).size ≤ _ at h3; change (code S).size ≤ #S * _ + _ at h1; change #S ≤ _ at h2
    change Nat.size 2 + 1 + ((code S).size + ((code y).size + (code K).size + 1) + 1) + 1 ≤ _; simp only [sizes]; omega

end MoulinMajority.Adaptive.Code
