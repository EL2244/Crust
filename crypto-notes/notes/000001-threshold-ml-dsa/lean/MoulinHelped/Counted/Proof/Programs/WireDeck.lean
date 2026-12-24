import MoulinHelped.Counted.Proof.Programs.SeatPack
import MoulinHelped.Counted.Proof.Programs.SeatPackSize
import MoulinHelped.Counted.Proof.Programs.WirePack
import MoulinHelped.Counted.Proof.Programs.WireRep
open Cost MoulinMajority.Check MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ} {t : Task G} {i j : Party G}

theorem evWider (h : Ev E v n (upto a) c m) (e : a ≤ b) : Ev E v n (upto b) c m := h.as fun _ u => ⟨u.1, u.2.trans e⟩

def deck : _root_.Cost.Rep (Task G) := fun t w => dims t w.fst ∧ sides (many seat 128) (dealtTo t) w.snd
instance [h : Ev E v t deck c m] : Dimmed E v t (.comp .fst c) (m + 1 + 1) := ⟨h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩⟩
theorem evSeats {d : Bool} (h : Ev E v t deck c m) (h' : Ev E v d (sized 2) c' m') : Ev E v (dealtTo t d) (many seat 128)
    (.ite c' (.comp (.comp .snd .snd) c) (.comp (.comp .fst .snd) c)) (m' + (m + 4) + 1) :=
  (h'.branch (p := d = true) (m' := m + 4) (m'' := m + 4) (fun _ => test_bool) (fun e => h.comp fun _ u => ⟨_, _, rfl, e ▸ u.2.2.1, le_rfl⟩)
    fun e => h.comp fun _ u => ⟨_, _, rfl, Bool.eq_false_iff.2 e ▸ u.2.1, le_rfl⟩).le (by simp)
theorem deck_made (G : Setup) : Grants G (2 ^ 15) task (fun t : Task G => t) deck (2 ^ 28 + 2 ^ 24) 135 :=
  ⟨_, fun k E β π _ z => ((((dims_made G).spec k E β π z).two ((inferInstance : Ev E z.w z.a.partyList _ _ _).two
    (inferInstance : Ev E z.w (dealtTo z.a true) _ _ _))).as fun _ ⟨_, _, e, p, _, _, e', q, q'⟩ => e ▸ e' ▸ ⟨p, q, q', rfl⟩).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
abbrev vector : _root_.Cost.Rep (Bool × Bool × ℕ) := _root_.Cost.both (sized 2) (_root_.Cost.both (sized 2) (upto 2006912))
theorem vectors_made : Made (2 ^ 16 + 2 ^ 11) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (deck (G := G)) (upto long))),
    Ev E z.w (vectors z.a.1 z.a.2) (many vector 3) g (2 ^ 17) :=
  ⟨_, fun G E z => by unfold vectors; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Want E v (t, n) (_root_.Cost.both deck (upto long)) c m] : Ev E v (vectors t n) (many vector 3) (.comp vectors_made.code c) (m + 2 ^ 17 + 1) :=
  call1 (f := fun y : _ × _ => vectors y.1 y.2) (vectors_made.spec G E) h.out
def opens (t : Task G) (d : Bool) : ℕ := (dealtTo t d).length - degree t d - 1
theorem turn_made : Made (2 ^ 11) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (deck (G := G)) (sized 2))),
    Ev E z.w (dealtTo z.a.1 z.a.2, opens z.a.1 z.a.2) turn g (2 ^ 14) := ⟨_, fun G E z => by
  have A := evSeats (E := E) (v := z.w) (t := z.a.1) (d := z.a.2) inferInstance inferInstance
  have B := (evLength A).as (r' := sized (wd 128)) fun _ => upto_sized
  exact (ev_pair A ((Ev.wantCode (e := (dealtTo z.a.1 z.a.2).length - degree z.a.1 z.a.2 - 1)).upto
    (by have := A.long; omega))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evTurn {d : Bool} (h : Ev E v t deck c m) (h' : Ev E v d (sized 2) c' m') : Ev E v (dealtTo t d, opens t d) turn
    (.comp turn_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := fun t d => (dealtTo t d, opens t d)) (turn_made.spec G E) h h'

def Slight (t : Task G) (x : Bool × Bool × ℕ) : Prop := t.cap.1 = 2 → x.2.2 ≤ 64944
theorem slight_vectors [Fair G] (ok : t.Ok) : ∀ x ∈ vectors t 2, Slight t x := fun x m c => by
  have := Pk.hand_zero c; have := Pk.lengths_le ok
  have : t.attempts = 0 ∧ t.slots = 0 := by cases t <;> simp [Task.cap, Task.attempts, Task.slots] at c ⊢
  simp only [vectors, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> simp [gives, count, rest, Pk.start_eq, roots, Task.macCount, Task.candidates, Task.audits, *]; omega
section
variable [Fair G] (ok : t.Ok) (x : Bool × Bool × ℕ)
include ok
theorem toldAt_eq : toldAt t i x = toldIn (dealtTo t x.1) (opens t x.1) i (ceilDiv x.2.2 (Packed.width t)) := by
  unfold toldAt toldIn; congr 1; funext j; congr 1
  rw [← sieve_marks (d := fun _ => propDecidable _) (length_packSeats ok _) (by simp [tells])]
  refine List.filter_congr fun g _ => ?_
  have nd := opened_nodup t x.1 g
  have sub : i ∈ openParties t x.1 g → i ∈ dealtTo t x.1 := opened_sub
  rw [decide_eq_decide, Nat.div_one, tells, List.mem_rotate, List.drop_one]
  change j ∈ toldParties t x.1 i g ↔ (i ∈ openParties t x.1 g ∧ j ∈ openParties t x.1 g ∧ _) ∨ (¬ i ∈ openParties t x.1 g ∧ _ ∧
    j ∈ (openParties t x.1 g).tail) ∨ (_ ∧ j ∈ openParties t x.1 g)
  unfold toldParties; dsimp only
  split_ifs with e e'
  · simp [e', e, nd.mem_erase_iff, and_comm]
  · simp [e', e]
  · simp [e, mt sub e]
theorem gotAt_eq : gotAt t j n x = gotIn (dealtTo t x.1) (opens t x.1) (Packed.width t) t.f j (n = 2) x.2.2 := by
  unfold gotAt gotIn
  rw [← sieve_marks (d := fun _ => propDecidable _) (length_packSeats ok _) (by simp)]
  refine List.filter_congr fun g _ => ?_
  rw [decide_eq_decide]; split_ifs with e <;> simp [e, openParties, opens]
theorem toldAt_le (e : x.2.2 ≤ 2006912) (c : Slight t x) : (toldAt t i x).length ≤ long ∧ ceilDiv x.2.2 (Packed.width t) ≤ long := by
  have a : (dealtTo t x.1).length ≤ #t.parties := by
    have := card_le_card (Programs.holders_sub t)
    unfold dealtTo; rw [length_sort]; split_ifs <;> omega
  have w : 1 ≤ Packed.width t ∧ #t.parties ≤ 64 * Packed.width t ∧ (t.cap.1 ≠ 2 → #t.parties ≤ 2 * Packed.width t) := by
    have := task_f ok; unfold Packed.width; omega
  have b := Linking.Count.flat_le (L := dealtTo t x.1) (n := ceilDiv x.2.2 (Packed.width t))
    (f := fun j => ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (j ∈ toldParties t x.1 i ·)).map (j, ·))
    fun j _ => by rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  have := mul_per x.2.2 (Packed.width t); have := Pk.width_most ok; have := Nat.mul_le_mul_right (ceilDiv x.2.2 (Packed.width t)) w.1
  by_cases q : t.cap.1 = 2
  · have := Nat.mul_le_mul_right (ceilDiv x.2.2 (Packed.width t)) (a.trans w.2.1); have := c q
    rw [Nat.mul_assoc] at *; unfold toldAt long; omega
  · have := Nat.mul_le_mul_right (ceilDiv x.2.2 (Packed.width t)) (a.trans (w.2.2 q))
    rw [Nat.mul_assoc] at *; unfold toldAt long; omega
end
theorem gotAt_facts (x : Bool × Bool × ℕ) : (gotAt t j n x).Nodup ∧ (∀ g ∈ gotAt t j n x, g < x.2.2) ∧ (gotAt t j n x).length ≤ x.2.2 :=
  ⟨List.nodup_range.filter _, fun _ e => List.mem_range.1 (List.mem_of_mem_filter e), (List.length_filter_le ..).trans (by simp)⟩
theorem toldAt_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (deck (G := G)) (_root_.Cost.both seat vector))), Slight z.a.1 z.a.2.2 →
    Ev E z.w (toldAt z.a.1 z.a.2.1 z.a.2.2) (many (_root_.Cost.both seat (upto long)) long) g (2 ^ 40 + 2 ^ 15) := ⟨_, fun G E z s => by
  have := z.ok.1.1.1; have ok := z.ok.1.1.2.1; have e := z.ok.2.2.2.2.2
  have D : Ev E z.w (ceilDiv z.a.2.2.2.2 (Packed.width z.a.1)) (upto long) _ _ :=
    (Ev.wantCode (e := (z.a.2.2.2.2 + Packed.width z.a.1 - 1) / Packed.width z.a.1)).upto (toldAt_le (i := z.a.2.1) ok _ e s).2
  have A := call2 (f := fun (x : _ × _) (y : _ × _) => toldIn x.1 x.2 y.1 y.2) (toldIn_made.spec G E)
    (evTurn (t := z.a.1) (d := z.a.2.2.1) inferInstance inferInstance) (ev_pair (inferInstance : Ev E z.w z.a.2.1 _ _ _) D)
  dsimp only at A
  rw [← toldAt_eq ok] at A
  exact (A.fewer (toldAt_le ok _ e s).1).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gotAt_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (deck (G := G)) (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector))),
    Ev E z.w (gotAt z.a.1 z.a.2.1.1 z.a.2.1.2 z.a.2.2) (many (upto long) long) g (2 ^ 32 + 2 ^ 27) := ⟨_, fun G E z => by
  have := z.ok.1.1.1
  have T := evTurn (E := E) (v := z.w) (t := z.a.1) (d := z.a.2.2.1) inferInstance inferInstance
  have W : Ev E z.w (Packed.width z.a.1) (upto 128) _ _ := (inferInstance : Ev E z.w (Packed.width z.a.1) (upto 127) _ _).as
    fun _ u => ⟨u.1, u.2.trans (by decide)⟩
  have D := (inferInstance : Dimmed E z.w z.a.1 _ _).ev
  have F : Ev E z.w z.a.1.f (upto 128) _ _ := (inferInstance : Ev E z.w z.a.1.f (upto 63) _ _).as fun _ u => ⟨u.1, u.2.trans (by decide)⟩
  have N : Ev E z.w z.a.2.2.2.2 (upto long) _ _ := evWider (inferInstance : Ev E z.w z.a.2.2.2.2 (upto 2006912) _ _) (by decide)
  rw [gotAt_eq z.ok.1.1.2.1]
  exact (call2 (f := fun (x : _ × _) (y : (_ × _) × _ × _ × _) => gotIn x.1 x.2 y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) (gotIn_made.spec G E)
    T (ev_pair (ev_pair W F) (ev_pair (Ev.want (e := z.a.2.1.1) (r := seat)) (ev_pair (Ev.want (e := z.a.2.1.2 = 2) (r := sized 2)) N)))).le
      (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
section
variable {x : Bool × Bool × ℕ}
theorem evToldAt (s : Slight t x) [h : Want E v (t, i, x) (_root_.Cost.both deck (_root_.Cost.both seat vector)) c m] :
    Ev E v (toldAt t i x) (many (_root_.Cost.both seat (upto long)) long) (.comp toldAt_made.code c) (m + (2 ^ 40 + 2 ^ 15) + 1) :=
  h.out.comp fun u p => toldAt_made.spec G E ⟨_, u, p⟩ s
instance [h : Want E v (t, (j, n), x) (_root_.Cost.both deck (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector)) c m] : Ev E v (gotAt t j n x) (many (upto long) long)
    (.comp gotAt_made.code c) (m + (2 ^ 32 + 2 ^ 27) + 1) :=
  call1 (f := fun y : _ × (_ × _) × _ => gotAt y.1 y.2.1.1 y.2.1.2 y.2.2) (gotAt_made.spec G E) h.out
end
end MoulinHelped.Counted.Programs.Wire
