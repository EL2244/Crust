-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatOk`.
import Moulin.Counted.Linear
import MoulinHelped.Adaptive.Counted.Proof.Code.Port
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatTask
import MoulinHelped.Adaptive.Static.Proof.Soundness.CountBad
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G}

def enough (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := x.1 ≤ x.2.2.2.2 ∧ 2 * x.2.1 + 1 ≤ x.2.2.2.2
def slotsOk (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := x.2.2.1 = 0 ∧ x.2.2.2.1 = 0 ∨
  2 ≤ x.2.2.1 ∧ 2 * (x.2.1 + x.2.2.1 - 1) + 1 ≤ x.2.2.2.2 ∧ (x.1 ≤ x.2.2.2.1 ∧ 2 * x.2.1 + 1 ≤ x.2.2.2.1) ∧ x.2.2.2.1 ≤ x.2.2.2.2
abbrev okNums : _root_.Cost.Rep (ℕ × ℕ × ℕ × ℕ × ℕ) := _root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (sized 9) (_root_.Cost.both (upto 63) (_root_.Cost.both (upto 128) (upto 256))))
def pointed (y : ℕ × List ℕ × List ℕ) : Prop := y.2.1.length = y.1 ∧ ∀ x ∈ y.2.1, x ∈ y.2.2
theorem pointed_made : Made (2 ^ 10) fun c => ∀ E (y : Held (_root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (many (upto 128) 129) (many (upto 128) 128)))),
    Ev E y.w (pointed y.a) (sized 2) c (2 ^ 21) :=
  ⟨_, fun E y => by unfold pointed; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ × List ℕ × List ℕ} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r (_root_.Cost.both (sized (2 ^ 16)) (_root_.Cost.both (many (upto 128) 129) (many (upto 128) 128)))] :
    Ev E v (pointed x) (sized 2) (.comp pointed_made.code c) (m + 2 ^ 21 + 1) := call1 (pointed_made.spec E) h
def counted' (y : ℕ × ℕ × Prop × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := (y.1 = 2 → y.2.2.2.1 ≤ y.2.2.2.2.2.2.2) ∧ (¬ y.1 = 2 → enough y.2.2.2) ∧
  (y.1 = 1 → y.2.2.1 ∧ 4 ≤ y.2.1 ∧ y.2.1 ≤ 32 ∧ y.2.1 % 4 = 0 ∧ slotsOk y.2.2.2)
theorem counted_made : Made (2 ^ 12) fun c => ∀ E (y : Held (_root_.Cost.both (upto 2) (_root_.Cost.both (upto 32) (_root_.Cost.both (sized 2) okNums)))),
    Ev E y.w (counted' y.a) (sized 2) c (2 ^ 22) :=
  ⟨_, fun E y => by unfold counted' enough slotsOk; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : ℕ × ℕ × Prop × ℕ × ℕ × ℕ × ℕ × ℕ} {r} [h : Ev E v x r c m] [_root_.Cost.Sub r (_root_.Cost.both (upto 2) (_root_.Cost.both (upto 32) (_root_.Cost.both (sized 2) okNums)))] :
    Ev E v (counted' x) (sized 2) (.comp counted_made.code c) (m + 2 ^ 22 + 1) := call1 (counted_made.spec E) h
theorem ok_iff [Fair G] (t : Task G) : t.Ok ↔ t.parties ⊆ G.members t.committee ∧ ¬ t.parties = ∅ ∧
    counted' (t.cap.1, t.attempts, pointed (G.threshold t.committee, (signerPoints t).sort (· ≤ ·), t.partyList.map G.point), G.threshold t.committee, G.f t.committee % 256, t.slots,
      signerCount t, #t.parties) ∧ (t.cap.1 = 2 → ¬ far t = t.committee ∧ G.params (far t) = G.params t.committee ∧ ¬ t.receivers = ∅) := by
  by_cases a : t.parties ⊆ G.members t.committee ∧ t.parties.Nonempty
  swap
  · exact ⟨fun h => absurd ⟨h.1, h.2.1⟩ a, fun h => absurd ⟨h.1, nonempty_iff_ne_empty.2 h.2.1⟩ a⟩
  have e : G.f t.committee % 256 = G.f t.committee := Nat.mod_eq_of_lt ((f_le (a.2.mono a.1)).trans_lt (by decide))
  rw [e]
  cases t <;> simp [Task.Ok, counted', enough, slotsOk, pointed, Task.Enough, Setup.minBatch, Task.cap, Task.attempts, Task.slots, signerCount, signerPoints, Task.f, Task.parties,
    Task.partyList, Task.receivers, far, Task.committee, nonempty_iff_ne_empty, Nat.dvd_iff_mod_eq_zero, subset_iff, and_assoc]
variable (G) in
theorem roughOk_made : Grants G (2 ^ 14) rough (Task.Ok (G := G)) (sized 2) (2 ^ 28) 140 :=
  ⟨_, fun k E β π _ z => (Ev.test inferInstance (ok_iff z.a).symm).le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
def namedSeats (t : Task G) : List (Party G) := match t with | .keygen _ => [] | .batch S .. | .reshare S .. => S.sort (· ≤ ·)
def ending (t : Task G) : ℕ × ℕ × ℕ × List ℕ := match t with
  | .keygen ρ | .reshare _ _ ρ => (ρ, 0, 0, []) | .batch _ _ K => (K.attempts, K.slots, K.holderCount, K.signers.sort (· ≤ ·))
def lowly (l : List ℕ) : Prop := l.length ≤ 129 ∧ ∀ x ∈ l, x < 129
theorem lows_made : Made 256 fun c => ∀ E b (y : Held (many (sized (α := ℕ) b) 129)), b < 2 ^ 258 →
    Ev E y.w (∀ x ∈ y.a, x < lit 129) (sized 2) c (2 ^ 9 * b + 2 ^ 14) :=
  ⟨_, fun E b y e => Ev.want.le (by rw [show wd 129 = 9 by decide +kernel, show Nat.size 129 = 8 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem lowly_made : Made 512 fun c => ∀ E b (y : Held (many (sized (α := ℕ) b) b)), b < 2 ^ 258 → Ev E y.w (lowly y.a) (sized 2) c (2 ^ 11 * b + 2 ^ 15) :=
  ⟨_, fun E b y e => ((Ev.want (e := y.a.length ≤ 129) (r := sized 2)).branch (fun _ => test_zero)
      (fun g => ((ev_id (r := many (sized b) 129) (y.ok.le g)).comp fun u p => lows_made.spec E b ⟨y.a, u, p⟩ e).test (show (∀ x ∈ y.a, x < lit 129) ↔ lowly y.a by simp [lowly, lit, g]))
      fun g => ev_false fun u => g u.1).le (by
      have : b.size ≤ 258 := Nat.size_le.2 e
      have := Nat.mul_le_mul_left b (show b.size + 9 + b.size + 23 ≤ 548 by omega)
      simp only [wd_eq, show Nat.size 129 = 8 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem rough_iff [Fair G] (t : Task G) : rough t (code t) ↔ (t.committee < 2 ^ 256 ∧ (namedSeats t).length ≤ 128 ∧
    (ending t).1 < (if t.cap.1 = 1 then 33 else 2 ^ 256) ∧ (ending t).2.1 < 64 ∧ (ending t).2.2.1 < 129) ∧ lowly (ending t).2.2.2 := by
  have := card_on (G := G)
  have low (s : Finset ℕ) : lowly (s.sort (· ≤ ·)) ↔ ∀ x ∈ s, x ≤ 128 :=
    ⟨fun u x g => Nat.le_of_lt_succ (u.2 x (by simpa using g)), fun u => ⟨(spots_sort ⟨rfl, u⟩).1, fun x g => Nat.lt_succ_of_le (u x (by simpa using g))⟩⟩
  have nil : lowly [] := ⟨by simp, by simp⟩
  cases t <;> simp [rough, namedSeats, ending, Task.cap, Task.attempts, Task.slots, signerCount, signerPoints, Task.parties, far, Task.committee, Nat.lt_succ_iff, this, low, nil] <;> tauto
abbrev rawRep (G : Setup) (b : ℕ) : _root_.Cost.Rep (ℕ × ℕ × List (Party G) × ℕ × ℕ × ℕ × List ℕ) :=
  _root_.Cost.both (upto 2) (_root_.Cost.both (sized b) (_root_.Cost.both (many (sized b) b) (_root_.Cost.both (sized b) (_root_.Cost.both (sized b) (_root_.Cost.both (sized b) (many (sized b) b))))))
theorem raw_made : Made 256 fun c => ∀ (G : Setup) E b (z : Held (sized (α := Task G) b)),
    Ev E z.w (z.a.cap.1, z.a.committee, namedSeats z.a, ending z.a) (rawRep G b) c 128 :=
  ⟨byKind (.pair (.num 0) (.pair .id (.pair (.num 0) (.pair .id (.pair (.num 0) (.pair (.num 0) (.num 0)))))))
    (.pair (.num 1) (.pair (.comp (placeCode 2) (placeCode 1)) (.pair .fst (.comp .snd .snd))))
    (.pair (.num 2) (.pair (.comp (placeCode 2) (placeCode 1)) (.pair .fst (.pair (.comp .snd .snd) (.pair (.num 0) (.pair (.num 0) (.num 0))))))),
    fun G E b ⟨t, _, rfl, h⟩ => by
    have zero : sized b 0 (num 0) := ⟨rfl, le_trans (by cases t <;> exact Nat.succ_le_succ (Nat.zero_le _)) h⟩
    have key {γ : Type} [Data γ] (S : Finset (Party G)) (key : KeyInfo) (ρ : γ) (i : ℕ) (h : (code (i, S, key, ρ)).size ≤ b) :
        sized b key.committee (code key.committee) ∧ many (sized b) b (S.sort (· ≤ ·)) (code S) ∧ sized b ρ (code ρ) := by
      have h1 := le_pair (le_pair h).2; have h2 := le_pair h1.2
      exact ⟨⟨rfl, (le_pair (le_pair (le_pair h2.1).2).2).1⟩, (many_of_code _ h1.1).1, rfl, h2.2⟩
    refine (evByKind (n := 32) (fun ρ e => ?_) (fun S y K e => ?_) fun S y ρ e => ?_).le (by omega) <;> subst e
    · exact ⟨_, 13, rfl, ⟨⟨rfl, Nat.zero_le _⟩, ⟨rfl, (le_pair h).2⟩, many_nil.2 rfl, ⟨rfl, (le_pair h).2⟩, zero, zero, many_nil.2 rfl⟩, by omega⟩
    · have u := key S y K 1 h; have u' := le_pair u.2.2.2; have u'' := le_pair u'.2; have u₃ := le_pair u''.2
      exact ⟨_, _, rfl, ⟨⟨rfl, one_le_two⟩, u.1, u.2.1, ⟨rfl, u'.1⟩, ⟨rfl, u''.1⟩, ⟨rfl, u₃.1⟩, (many_of_code _ u₃.2).1⟩, by decide⟩
    · have u := key S y ρ 2 h
      exact ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, u.1, u.2.1, u.2.2, zero, zero, many_nil.2 rfl⟩, by decide⟩, by decide +kernel⟩
theorem slim_made : Made (2 ^ 11) fun c => ∀ (G : Setup) E b (y : Held (rawRep G b)), b < 2 ^ 258 →
    Ev E y.w ((y.a.2.1 < lit (2 ^ 256) ∧ y.a.2.2.1.length ≤ 128 ∧ y.a.2.2.2.1 < (if y.a.1 = 1 then 33 else lit (2 ^ 256)) ∧
      y.a.2.2.2.2.1 < 64 ∧ y.a.2.2.2.2.2.1 < 129) ∧ lowly y.a.2.2.2.2.2.2) (sized 2) c (2 ^ 12 * b + 2 ^ 16) :=
  ⟨_, fun G E b y e => by
    have L := call1 (f := lowly) (fun z => lowly_made.spec E b z e) (Ev.want (E := E) (v := y.w) (e := y.a.2.2.2.2.2.2) (r := many (sized b) b))
    exact Ev.want.le (by
      have : b.size ≤ 258 := Nat.size_le.2 e
      have := Nat.mul_le_mul_left b (show b.size + 9 + b.size + 23 ≤ 548 by omega)
      simp only [wd_eq, sizes, show Nat.size (2 ^ 256) = 257 by decide +kernel, show Nat.size 33 = 6 by decide +kernel]; omega),
    Sized.out.trans (by decide +kernel)⟩
theorem rough_made : Made (2 ^ 12) fun c => ∀ (G : Setup) [Fair G] E b (z : Held (sized (α := Task G) b)), b < 2 ^ 258 →
    Ev E z.w (rough z.a z.w) (sized 2) c (2 ^ 12 * b + 2 ^ 17) :=
  ⟨_, fun G _ E b z e => ((raw_made.spec G E b z).comp fun u p =>
    (slim_made.spec G E b ⟨_, u, p⟩ e).test (by rw [z.ok.1]; exact (rough_iff z.a).symm)).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable (G) in
theorem ok_made : Made (2 ^ 15) fun c => ∀ (k : Kit G) E β π [Lends E G k β π] (z : Held (draft (G := G) β)), Ev E z.w z.a.Ok (sized 2) c (2 ^ 30 + 2 ^ 13 * π) :=
  ⟨.ite rough_made.code (roughOk_made G).code (.num 0), fun k E β π l z =>
    ((rough_made.spec G E _ ⟨z.a, z.w, z.ok.1⟩ (by have := l.large; omega)).branch (fun _ => test_zero)
      (fun h => (roughOk_made G).spec k E β π ⟨z.a, z.w, h⟩)
      fun h => ev_false fun g => h (Sub.out (r := task) _ _ (z.ok.2 g))).le (by have := l.large; omega), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Cost.Ev.passed (h : Ev E v t (draft β) c m) (e : t.Ok) : Ev E v t task c m := h.as fun _ u => u.2 e
theorem task_of_ok [Fair G] (h : t.Ok) (e : keyed t) : task t (code t) := by
  refine ⟨⟨rfl, ?_⟩, h, e⟩
  have h1 := set_size t.parties; have h2 := card_old h; have h3 := size_le_of_lt (rough_of_ok h).2.2.1
  have h4 := size_le_of_lt (d := 6) ((tries_le h).trans_lt (by decide))
  cases t with
  | keygen ρ => change 1 + (code ρ).size + 1 ≤ _; change (code ρ).size ≤ _ at h3; omega
  | batch S y K =>
    have := e.1.2; change (code K.attempts).size ≤ _ at h4; change (code S).size ≤ #S * _ + _ at h1; change #S ≤ _ at h2
    have h5 : (code K.slots).size ≤ _ := size_le_of_lt (d := 6) ((slots_le h).1.trans_lt (by decide))
    have h6 : (code K.holderCount).size ≤ _ := size_le_of_lt (d := 8) ((slots_le h).2.trans_lt (by decide))
    have h7 : (code K.signers).size ≤ _ := list_size (b := 9) (l := K.signers.sort (· ≤ ·)) fun x u =>
      size_le_of_lt (d := 8) ((points_le h x (by simpa [signerPoints] using u)).trans_lt (by decide))
    have h8 : (K.signers.sort (· ≤ ·)).length ≤ 129 := (spots_sort ⟨rfl, points_le h⟩).1
    change Nat.size 1 + 1 + ((code S).size + ((code y).size + ((code K.attempts).size + ((code K.slots).size + ((code K.holderCount).size + (code K.signers).size + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
    simp only [sizes]; omega
  | reshare S y K =>
    have := e.1.2; change (code K).size ≤ _ at h3; change (code S).size ≤ #S * _ + _ at h1; change #S ≤ _ at h2
    change Nat.size 2 + 1 + ((code S).size + ((code y).size + (code K).size + 1) + 1) + 1 ≤ _; simp only [sizes]; omega

end MoulinHelped.Adaptive.Code
