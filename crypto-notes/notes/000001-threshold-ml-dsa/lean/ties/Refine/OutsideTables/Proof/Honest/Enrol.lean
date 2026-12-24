import Refine.OutsideTables.Proof.Fitting.Rows
import Refine.OutsideTables.Proof.Shares.Base
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.SeedEngine.Proof.Relay.Codes
/-! # An honest enrolment -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open Common (Bytes)
open Refine.Frazil (residues)

theorem parts_three (A B C : Bytes) : partOf [A.length, B.length, C.length] (A ++ B ++ C) 0 = A ∧
    partOf [A.length, B.length, C.length] (A ++ B ++ C) 1 = B ∧ partOf [A.length, B.length, C.length] (A ++ B ++ C) 2 = C := by
  refine ⟨by simp [partOf, piece], by simp [partOf, piece], ?_⟩
  rw [partOf, piece, show ([A.length, B.length, C.length].take 2).sum = (A ++ B).length by simp, List.drop_left]; simp
theorem packed_length (x : ℕ → Fq) : (pack 23 (residues 1280 x)).length = 3680 := by
  rw [pack, le_length, residues, List.length_map, List.length_range]
theorem packed_read (x : ℕ → Fq) : unpackQ 1280 (pack 23 (residues 1280 x)) = some (residues 1280 x) := by
  have := Batch.Proof.Codes.unpackQ_pack (l := residues 1280 x) fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact ZMod.val_lt _
  rwa [residues, List.length_map, List.length_range, ← residues] at this
theorem enrolment_eq (sh layer S) : enrolment sh layer S = let p := pro sh; let O' := numbers p S; let z := Home.enrol (kidOf sh) S
    (if sh.me.val ∈ (enrollers p S).take (keepers p) then (hidden sh layer O' z).bind fun h => (row sh layer O' z (0, 1) (132, 1) (keyWires sh)).bind fun w =>
      some (pack 23 (residues 1280 (cast (nats sh.s1.val) - h)) ++ w) else some []).bind fun F =>
    (if sh.me.val ∈ enrollers p S then row sh layer O' z (2, 3) (512, 0) (keyProducts sh) else some []).bind fun C => some (F ++ C) := by
  unfold enrolment
  dsimp only
  split <;> split <;> simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_assoc, Option.bind_some]
/-- The three parts of an enrolment. -/
theorem enrol_parts {sh layer S m} (e : enrolment sh layer S = some m) : let p := pro sh; let a := sh.me.val; let z := Home.enrol (kidOf sh) S
    let masks (v : ℕ × ℕ) (n : ℕ) := total (numbers p S) fun j => pairOf layer[j]! z v a j n
    m.length = (enrolLens p S a).sum ∧
    (a ∈ (enrollers p S).take (keepers p) → ∃ h r, hidden sh layer (numbers p S) z = some h ∧ masks (0, 1) 132 = some r ∧
      partOf (enrolLens p S a) m 0 = pack 23 (residues 1280 (cast (nats sh.s1.val) - h)) ∧ partOf (enrolLens p S a) m 1 = valBytes (132, 1) (keyWires sh - r)) ∧
    (a ∈ enrollers p S → ∃ r, masks (2, 3) 512 = some r ∧ partOf (enrolLens p S a) m 2 = valBytes (512, 0) (keyProducts sh - r)) := by
  intro p a z masks
  rw [enrolment_eq] at e
  obtain ⟨F, hF, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨C, hC, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨A, B, rfl, lA, lB, k⟩ : ∃ A B, F = A ++ B ∧ A.length = ifIn a ((enrollers p S).take (keepers p)) 3680 ∧
      B.length = ifIn a ((enrollers p S).take (keepers p)) (valLen (132, 1)) ∧ (a ∈ (enrollers p S).take (keepers p) → ∃ h r,
        hidden sh layer (numbers p S) z = some h ∧ masks (0, 1) 132 = some r ∧ A = pack 23 (residues 1280 (cast (nats sh.s1.val) - h)) ∧
        B = valBytes (132, 1) (keyWires sh - r)) := by
    by_cases c : a ∈ (enrollers p S).take (keepers p)
    · rw [if_pos c] at hF
      obtain ⟨h, eh, hF⟩ := Option.bind_eq_some_iff.1 hF
      obtain ⟨B, eB, hF⟩ := Option.bind_eq_some_iff.1 hF
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 eB
      exact ⟨_, _, (Option.some.inj hF).symm, by rw [packed_length, ifIn, if_pos c], by rw [valBytes_len, ifIn, if_pos c], fun _ => ⟨h, r, eh, er, rfl, rfl⟩⟩
    · rw [if_neg c] at hF
      exact ⟨[], [], (Option.some.inj hF).symm, by rw [ifIn, if_neg c]; rfl, by rw [ifIn, if_neg c]; rfl, fun x => absurd x c⟩
  obtain ⟨lC, k'⟩ : C.length = ifIn a (enrollers p S) (valLen (512, 0)) ∧
      (a ∈ enrollers p S → ∃ r, masks (2, 3) 512 = some r ∧ C = valBytes (512, 0) (keyProducts sh - r)) := by
    by_cases c : a ∈ enrollers p S
    · rw [if_pos c] at hC
      obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 hC
      exact ⟨by rw [valBytes_len, ifIn, if_pos c], fun _ => ⟨r, er, rfl⟩⟩
    · rw [if_neg c] at hC
      cases hC
      exact ⟨by rw [ifIn, if_neg c]; rfl, fun x => absurd x c⟩
  have el : enrolLens p S a = [A.length, B.length, C.length] := by rw [lA, lB, lC]; rfl
  obtain ⟨p0, p1, p2⟩ := parts_three A B C
  rw [el, p0, p1, p2]
  exact ⟨by simp [add_assoc], k, k'⟩
/-- Rows that are read back add up, on their places, as the rows that were written. -/
theorem read_rows (l : Lens) (O : List ℕ) (b : ℕ → Bytes) (x w : ℕ → Vals) (h : ∀ a ∈ O, b a = valBytes l (x a)) :
    ∃ y, total O (fun a => (readVals l (b a)).map (· * w a)) = some y ∧ ∀ t, upTo l (y + t) = upTo l ((O.map fun a => x a * w a).sum + t) := by
  choose v hv h1 h2 using fun a => read_written l (x a)
  refine ⟨_, total_of (g := fun a => v a * w a) fun a ha => by rw [h a ha, hv a]; rfl, fun t => ?_⟩
  have s1 : ∀ i < l.1, (O.map fun a => v a * w a).sum.1 i = (O.map fun a => x a * w a).sum.1 i := fun i hi => by
    induction O with
    | nil => rfl
    | cons a O ih => simp [ih fun a ha => h a (List.mem_cons_of_mem _ ha), h1 a i hi]
  have s2 : ∀ i < l.2, (O.map fun a => v a * w a).sum.2 i = (O.map fun a => x a * w a).sum.2 i := fun i hi => by
    induction O with
    | nil => rfl
    | cons a O ih => simp [ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) fun i hi => by simpa [h1 a i hi] using s1 i hi, h2 a i hi]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [upTo] <;> split <;> simp [*]
theorem sum_apply_nat {R : Type} [AddCommMonoid R] (O : List ℕ) (g : ℕ → ℕ → R) (i : ℕ) : (O.map g).sum i = (O.map (g · i)).sum := by
  induction O with
  | nil => rfl
  | cons a O ih => simp [ih]

theorem enrolFit_all : EnrolFit := by
  intro p sh layer S m σ crew hm hσ first all
  have z := sizes crew.row
  have lt : ∀ a ∈ enrollers p S, a < p.m.val := fun a ha => arc_lt (by omega) ha
  have lt' : ∀ a ∈ first, a < p.m.val := fun a ha => lt a (List.mem_of_mem_take ha)
  have at' : ∀ a < p.m.val, ((everyone p).map m)[a]! = m a := fun a ha => by simp [everyone, ha]
  have parts := fun a (ha : a < p.m.val) => enrol_parts (hm a ha)
  have keys : ∀ O : List ℕ, (∀ a ∈ O, a < p.m.val) → Paired2 layer O (numbers p S) := fun O h a ha => crew.keys a (List.mem_range.2 (h a ha))
  have one : ∀ a, a < p.m.val → (m a).length = (enrolLens p S a).sum ∧
      (a ∈ first → ∃ h r, total (numbers p S) (fun j => longOf (layer a)[j]! (.enrol (kidOf (sh 0)) S) a j) = some h ∧
        total (numbers p S) (fun j => pairOf (layer a)[j]! (.enrol (kidOf (sh 0)) S) (0, 1) a j 132) = some r ∧
        partOf (enrolLens p S a) (m a) 0 = pack 23 (residues 1280 (cast (nats (sh a).s1.val) - h)) ∧
        partOf (enrolLens p S a) (m a) 1 = valBytes (132, 1) (keyWires (sh a) - r)) ∧
      (a ∈ enrollers p S → ∃ r, total (numbers p S) (fun j => pairOf (layer a)[j]! (.enrol (kidOf (sh 0)) S) (2, 3) a j 512) = some r ∧
        partOf (enrolLens p S a) (m a) 2 = valBytes (512, 0) (keyProducts (sh a) - r)) := fun a ha => by
    obtain ⟨-, e1, e2, e3⟩ := crew.shares a ha
    have := parts a ha
    simp only [hidden, e1, e2, e3] at this
    exact this
  choose! len k1 k2 using one
  choose! h r eh er e0 e1 using k1
  choose! r' er' e2 using k2
  have each : ∀ j ∈ numbers p S, share p (layer j) j (.enrol (kidOf (sh 0)) S) (0, 1) first 0 132 = some (σ j).wires ∧
      share p (layer j) j (.enrol (kidOf (sh 0)) S) (2, 3) (enrollers p S) 0 512 = some (σ j).products ∧
      total first (fun a => (longOf (layer j)[a]! (.enrol (kidOf (sh 0)) S) a j).map (· * fun _ => weight pointQ (-1) (setOf first) a)) = some (σ j).s₁ :=
    fun j hj => by
      obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 (hσ j hj)
      obtain ⟨v, ev, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
      rw [← Option.some.inj e]
      exact ⟨eu, ev, ew⟩
  obtain ⟨y1, t1, s1⟩ := read_rows (132, 1) first (fun a => partOf (enrolLens p S a) ((everyone p).map m)[a]! 1) (fun a => keyWires (sh a) - r a)
    (fun a => weightAt p first a 0) fun a ha => by rw [at' a (lt' a ha)]; exact e1 a (lt' a ha) ha
  obtain ⟨y2, t2, s2⟩ := read_rows (512, 0) (enrollers p S) (fun a => partOf (enrolLens p S a) ((everyone p).map m)[a]! 2)
    (fun a => keyProducts (sh a) - r' a) (fun a => weightAt p (enrollers p S) a 0) fun a ha => by rw [at' a (lt a ha)]; exact e2 a (lt a ha) ha
  have t0 := total_of (l := first) (f := fun a => (unpackQ 1280 (partOf (enrolLens p S a) ((everyone p).map m)[a]! 0)).map
      fun y => cast y * fun _ => weight pointQ (-1) (setOf first) a)
    (g := fun a => cast (residues 1280 (cast (nats (sh a).s1.val) - h a)) * fun _ => weight pointQ (-1) (setOf first) a) fun a ha => by
      rw [at' a (lt' a ha), e0 a (lt' a ha) ha, packed_read]; rfl
  refine ⟨⟨(first.map fun a => cast (residues 1280 (cast (nats (sh a).s1.val) - h a)) * fun _ => weight pointQ (-1) (setOf first) a).sum, y1, y2⟩,
    ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [enrolSums, if_neg (by simp [everyone])]
    have g : ∀ a < p.m.val, ((everyone p).map m)[a]!.length = (enrolLens p S a).sum := fun a ha => by rw [at' a ha]; exact len a ha
    simp only [guard, if_pos g, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    rw [t0, Option.bind_some, t1, Option.bind_some, t2, Option.bind_some]
    rfl
  · have c := masks_cancel (O := first) (O' := numbers p S) (f := fun a j => longOf (layer a)[j]! (.enrol (kidOf (sh 0)) S) a j)
      (fun a => AddMonoidHom.mulRight fun _ : ℕ => weight pointQ (-1) (setOf first) a) (r := h) (σ := fun j => (σ j).s₁)
      (fun a ha => eh a (lt' a ha) ha) fun j hj => (total_congr fun a ha => by rw [keys first lt' a ha j hj]; rfl).trans (each j hj).2.2
    dsimp only
    rw [← sum_apply_nat (numbers p S) (fun j => (σ j).s₁), c, sum_apply_nat, sum_apply_nat, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun a _ => ?_)
    simp only [Pi.mul_apply, cast_residues _ hi, Pi.sub_apply, AddMonoidHom.mulRight_apply]
    ring
  · rw [s1, rows_shares (keys first lt') (fun a ha => er a (lt' a ha) ha) fun j hj => (each j hj).1]
  · rw [s2, rows_shares (keys _ lt) (fun a ha => er' a (lt a ha) ha) fun j hj => (each j hj).2.1]

end Refine.OutsideTables.Proof
