-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireDeck`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatPack
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePack
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireRep
import MoulinMajority.Counted.Proof.Programs.ByteLeanCut
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (Dimmed dims dims_made length_packSeats mul_per opened_nodup opened_sub task_f)
export MoulinMajority.Adaptive.Code.Seats (Grants)
export MoulinMajority.Counted.Programs (call1 call2 ev_pair long sides)
namespace Pk
export MoulinMajority.Adaptive.Code.Pk (per_half width_le)
end Pk
end MoulinMajority.Adaptive.OnBytes.Code
open Cost MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ} {t : Task G} {i j : Party G}

theorem evWider (h : Ev E v n (upto a) c m) (e : a ≤ b) : Ev E v n (upto b) c m := h.as fun _ u => ⟨u.1, u.2.trans e⟩

def deck : Cost.Rep (Task G) := fun t w => dims t w.fst ∧ sides (many seat 128) (holders t) w.snd
instance [h : Ev E v t deck c m] : Dimmed E v t (.comp .fst c) (m + 1 + 1) := ⟨h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩⟩
theorem evSeats {d : Bool} (h : Ev E v t deck c m) (h' : Ev E v d (sized 2) c' m') : Ev E v (holders t d) (many seat 128)
    (.ite c' (.comp (.comp .snd .snd) c) (.comp (.comp .fst .snd) c)) (m' + (m + 4) + 1) :=
  (h'.branch (p := d = true) (m' := m + 4) (m'' := m + 4) (fun _ => test_bool) (fun e => h.comp fun _ u => ⟨_, _, rfl, e ▸ u.2.2.1, le_rfl⟩)
    fun e => h.comp fun _ u => ⟨_, _, rfl, Bool.eq_false_iff.2 e ▸ u.2.1, le_rfl⟩).le (by simp)
theorem deck_made (G : Setup) : Grants G (2 ^ 15) task (fun t : Task G => t) deck (2 ^ 17) 4 :=
  ⟨_, fun k E β π _ z => ((((dims_made G).spec k E β π z).two ((inferInstance : Ev E z.w (holders z.a false) _ _ _).two
    (inferInstance : Ev E z.w (holders z.a true) _ _ _))).as fun _ ⟨_, _, e, p, _, _, e', q, q'⟩ => e ▸ e' ▸ ⟨p, q, q', rfl⟩).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
abbrev vector : Cost.Rep (Bool × Bool × ℕ) := Cost.both (sized 2) (Cost.both (sized 2) (upto 2006912))
theorem vectors_made : Made (2 ^ 16 + 2 ^ 11) fun g => ∀ (G : Setup) E (z : Held (Cost.both (deck (G := G)) (upto long))),
    Ev E z.w (vectors z.a.1 z.a.2) (many vector 3) g (2 ^ 17) :=
  ⟨_, fun G E z => by unfold vectors; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Want E v (t, n) (Cost.both deck (upto long)) c m] : Ev E v (vectors t n) (many vector 3) (.comp vectors_made.code c) (m + 2 ^ 17 + 1) :=
  call1 (f := fun y : _ × _ => vectors y.1 y.2) (vectors_made.spec G E) h.out
def opens (t : Task G) (d : Bool) : ℕ := (holders t d).length - degree t d - 1
theorem turn_made : Made (2 ^ 11) fun g => ∀ (G : Setup) E (z : Held (Cost.both (deck (G := G)) (sized 2))),
    Ev E z.w (holders z.a.1 z.a.2, opens z.a.1 z.a.2) turn g (2 ^ 14) := ⟨_, fun G E z => by
  have A := evSeats (E := E) (v := z.w) (t := z.a.1) (d := z.a.2) inferInstance inferInstance
  have B := (evLength A).as (r' := sized (wd 128)) fun _ => upto_sized
  exact (ev_pair A ((Ev.wantCode (e := (holders z.a.1 z.a.2).length - degree z.a.1 z.a.2 - 1)).upto
    (by have := A.long; omega))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evTurn {d : Bool} (h : Ev E v t deck c m) (h' : Ev E v d (sized 2) c' m') : Ev E v (holders t d, opens t d) turn
    (.comp turn_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := fun t d => (holders t d, opens t d)) (turn_made.spec G E) h h'

section
variable [Fair G] (ok : t.Ok) (x : Bool × Bool × ℕ)
include ok
theorem toldAt_eq : toldAt t i x = toldIn (holders t x.1) (opens t x.1) i (ceilDiv x.2.2 (Packed.width t)) := by
  unfold toldAt toldIn; congr 1; funext j; congr 1
  rw [← sieve_marks (d := fun _ => propDecidable _) (length_packSeats ok _) (by simp [tells])]
  refine List.filter_congr fun g _ => ?_
  have nd := opened_nodup t x.1 g
  have sub : i ∈ openParties t x.1 g → i ∈ holders t x.1 := opened_sub
  rw [decide_eq_decide, Nat.div_one, tells, List.mem_rotate, List.drop_one]
  change j ∈ toldParties t x.1 i g ↔ (i ∈ openParties t x.1 g ∧ j ∈ openParties t x.1 g ∧ _) ∨ (¬ i ∈ openParties t x.1 g ∧ _ ∧
    j ∈ (openParties t x.1 g).tail) ∨ (_ ∧ j ∈ openParties t x.1 g)
  unfold toldParties; dsimp only
  split_ifs with e e'
  · simp [e', e, nd.mem_erase_iff, and_comm]
  · simp [e', e]
  · simp [e, mt sub e]
theorem gotAt_eq : gotAt t j n x = gotIn (holders t x.1) (opens t x.1) (Packed.width t) t.f j (n = 2) x.2.2 := by
  unfold gotAt gotIn
  rw [← sieve_marks (d := fun _ => propDecidable _) (length_packSeats ok _) (by simp)]
  refine List.filter_congr fun g _ => ?_
  rw [decide_eq_decide]; split_ifs with e <;> simp [e, openParties, opens]
theorem toldAt_le (e : x.2.2 ≤ 2006912) : (toldAt t i x).length ≤ long := by
  have a : (holders t x.1).length ≤ 2 * Packed.width t := by
    have := task_f ok; have := card_le_card (Adaptive.Code.signers_sub t)
    unfold holders Packed.width; rw [length_sort]; split_ifs <;> omega
  have b := Linking.Count.flat_le (L := holders t x.1) (n := ceilDiv x.2.2 (Packed.width t))
    (f := fun j => ((List.range (ceilDiv x.2.2 (Packed.width t))).filter (j ∈ toldParties t x.1 i ·)).map (j, ·))
    fun j _ => by rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  have := Nat.mul_le_mul_right (ceilDiv x.2.2 (Packed.width t)) a; have := mul_per x.2.2 (Packed.width t); have := Pk.width_le ok
  rw [Nat.mul_assoc] at *; unfold toldAt long; omega
end
theorem gotAt_facts (x : Bool × Bool × ℕ) : (gotAt t j n x).Nodup ∧ (∀ g ∈ gotAt t j n x, g < x.2.2) ∧ (gotAt t j n x).length ≤ x.2.2 :=
  ⟨List.nodup_range.filter _, fun _ e => List.mem_range.1 (List.mem_of_mem_filter e), (List.length_filter_le ..).trans (by simp)⟩
theorem toldAt_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (z : Held (Cost.both (deck (G := G)) (Cost.both seat vector))),
    Ev E z.w (toldAt z.a.1 z.a.2.1 z.a.2.2) (many (Cost.both seat (upto long)) long) g (2 ^ 40 + 2 ^ 15) := ⟨_, fun G E z => by
  have := z.ok.1.1.1; have ok := z.ok.1.1.2.1; have e := z.ok.2.2.2.2.2
  have D : Ev E z.w (ceilDiv z.a.2.2.2.2 (Packed.width z.a.1)) (upto long) _ _ :=
    (Ev.wantCode (e := (z.a.2.2.2.2 + Packed.width z.a.1 - 1) / Packed.width z.a.1)).upto (by
      have := Pk.per_half (x := z.a.2.2.2.2) (.inr (Pk.width_le ok).1); unfold ceilDiv at this; unfold long; omega)
  have A := call2 (f := fun (x : _ × _) (y : _ × _) => toldIn x.1 x.2 y.1 y.2) (toldIn_made.spec G E)
    (evTurn (t := z.a.1) (d := z.a.2.2.1) inferInstance inferInstance) (ev_pair (inferInstance : Ev E z.w z.a.2.1 _ _ _) D)
  dsimp only at A
  rw [← toldAt_eq ok] at A
  exact (A.fewer (toldAt_le ok _ e)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gotAt_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (z : Held (Cost.both (deck (G := G)) (Cost.both (Cost.both seat (upto long)) vector))),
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
instance [h : Want E v (t, i, x) (Cost.both deck (Cost.both seat vector)) c m] : Ev E v (toldAt t i x) (many (Cost.both seat (upto long)) long)
    (.comp toldAt_made.code c) (m + (2 ^ 40 + 2 ^ 15) + 1) := call1 (f := fun y : _ × _ × _ => toldAt y.1 y.2.1 y.2.2) (toldAt_made.spec G E) h.out
instance [h : Want E v (t, (j, n), x) (Cost.both deck (Cost.both (Cost.both seat (upto long)) vector)) c m] : Ev E v (gotAt t j n x) (many (upto long) long)
    (.comp gotAt_made.code c) (m + (2 ^ 32 + 2 ^ 27) + 1) :=
  call1 (f := fun y : _ × (_ × _) × _ => gotAt y.1 y.2.1.1 y.2.1.2 y.2.2) (gotAt_made.spec G E) h.out
end
end MoulinMajority.Adaptive.OnBytes.Code.Wire
