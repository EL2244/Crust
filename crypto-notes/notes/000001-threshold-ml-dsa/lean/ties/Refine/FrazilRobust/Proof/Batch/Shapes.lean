import Refine.FrazilRobust.Proof.Batch.Base
import Refine.Frazil.Proof.Batch.Lifts
import Refine.Frazil.Proof.Tables.Laws
/-! # The lifts and verdict bits that the builder gives -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof
open Refine.Frazil.Tables Refine.Frazil.Tables.Proof
variable {C α β ι : Type} {p : Profile}

/-- P holds of what the calls give. -/
structure Yields (m : StateT C Result α) (P : α → Prop) : Prop where
  out : ∀ c s, m c = ok s → P s.1
namespace Yields
variable {P : α → Prop} {Q : β → Prop}
theorem any (m : StateT C Result α) : Yields m fun _ => True := ⟨fun _ _ _ => trivial⟩
theorem pure {a : α} (h : P a) : Yields (pure a : StateT C Result α) P := ⟨fun c s e => by
  obtain rfl : (a, c) = s := by simpa [Tables.Proof.run_pure] using e
  exact h⟩
theorem bind {m : StateT C Result α} {f : α → StateT C Result β} (h : Yields m P) (k : ∀ a, P a → Yields (f a) Q) : Yields (m >>= f) Q :=
  ⟨fun c s e => let ⟨r, e1, e2⟩ := bind_inv (x := m c) e; (k r.1 (h.out c r e1)).out r.2 s e2⟩
theorem skip {m : StateT C Result α} {f : α → StateT C Result β} (k : ∀ a, Yields (f a) Q) : Yields (m >>= f) Q := (any m).bind fun a _ => k a
theorem mono {m : StateT C Result α} {P' : α → Prop} (h : Yields m P) (k : ∀ a, P a → P' a) : Yields m P' := ⟨fun c s e => k _ (h.out c s e)⟩
theorem mapM (l : List ι) {f : ι → StateT C Result α} (h : ∀ i ∈ l, Yields (f i) P) : Yields (l.mapM f) fun r => r.length = l.length ∧ ∀ a ∈ r, P a := by
  induction l with
  | nil => exact pure (by simp)
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i (by simp)).bind fun a ha => (ih fun j hj => h j (by simp [hj])).bind fun r hr => pure (by simpa [hr.1, ha] using hr.2)
theorem length (l : List ι) (f : ι → StateT C Result α) : Yields (l.mapM f) (·.length = l.length) := (mapM l fun _ _ => any _).mono fun _ h => h.1
end Yields
theorem gives {x : Result α} {y : Result β} {R : α → β → Prop} (h : Sim x y R) {P : α → Prop} {Q : β → Prop} (link : ∀ a s, R a s → (P a ↔ Q s))
    (hy : ∀ s, y = ok s → Q s) {a} (e : x = ok a) : P a := (h.also P Q link hy).of_ok (fun a s r => (link a s r.1).2 r.2) e

/-- A lift with a square that keeps no place. -/
def Fresh (l : Lift) : Prop := l.square.isSome ∧ l.kept = none
theorem newLift_fresh {n lanes : ℕ} (h : 1 < n) : Yields (Batch.newLift n lanes) Fresh := ⟨fun b s e => by
  simp only [Batch.newLift, if_pos h, Batch.call_bind, Batch.call_map] at e
  obtain ⟨x, -, e⟩ := bind_inv e
  obtain ⟨y, -, e⟩ := bind_inv e
  obtain rfl := ok_inj e
  exact ⟨rfl, rfl⟩⟩
theorem newLifts_fresh {n w lanes : ℕ} (h : w < n) : Yields (Batch.newLifts n w lanes) fun r => r.length = w ∧ ∀ a ∈ r, Fresh a := by
  simpa [Batch.newLifts] using Yields.mapM (List.range w) (f := fun i => Batch.newLift (n - i) lanes) fun i hi =>
    newLift_fresh (by have := List.mem_range.1 hi; omega)
theorem under_marks (further) : ∀ forms lifts, Yields (Batch.under further forms lifts) fun r =>
    r.1.map (fun l => (l.square, l.kept.isSome)) = lifts.mapIdx fun i l => (l.square, decide (i < forms.length) || l.kept.isSome)
  | _ :: forms, _ :: lifts => .skip fun _ => .skip fun _ => .skip fun _ => (under_marks further forms lifts).bind fun _ h => .pure (by simp [h])
  | [], l => by
    rw [show Batch.under further [] l = pure (l, 0) by cases l <;> rfl]
    exact .pure (List.ext_getElem (by simp) fun _ _ _ => by simp)
  | _ :: _, [] => .pure rfl
theorem under_length (further forms lifts) : Yields (Batch.under further forms lifts) (·.1.length = lifts.length) :=
  (under_marks further forms lifts).mono fun _ h => by simpa using congrArg List.length h
theorem digits_length (lanes) : ∀ l lifts, Yields (Batch.digits lanes l lifts) (·.1.length = lifts.length)
  | (_, w) :: more, lifts => .skip fun _ => .skip fun _ => (under_length ..).bind fun _ h => (digits_length lanes more _).bind fun _ h' =>
      .pure (by simp only [List.length_append, h, h', List.length_take, List.length_drop]; omega)
  | [], _ => .pure rfl
/-- All lifts of part a have a square, and all but the last keep a place. -/
def Marked (a : ℕ) (l : List Lift) : Prop := l.length = 5 + a ∧ ∀ x ∈ l.zipIdx, x.1.square.isSome ∧ (x.1.kept.isSome ↔ x.2 < 4 + a)
theorem part_marked (k o) {a : ℕ} (ha : a < 2) (lanes) : Yields (Batch.part p k o a lanes) fun r => Marked a r.1 := by
  have rb := ringBits_le p
  have ra : 16 ≤ ringBits p a := by unfold ringBits at *; omega
  refine (Yields.length ..).bind fun bits hb => (newLifts_fresh (by omega)).bind fun lifts ⟨l1, l2⟩ => (newLift_fresh (by omega)).bind fun sign hs =>
    .bind (P := (·.length = 4 + a)) ?_ fun forms hf => .skip fun _ => (under_marks ..).mono fun r h => ?_
  · split
    · exact .skip fun _ => .skip fun _ => (Yields.length ..).mono fun _ h => by simpa using h
    · exact .skip fun _ => .skip fun _ => (Yields.length ..).mono fun _ h => by simp at h hb; omega
  · have n : r.1.length = 5 + a := by have := congrArg List.length h; simp [l1] at this; omega
    refine ⟨n, fun x hx => ?_⟩
    obtain ⟨-, lt, e⟩ := List.mem_zipIdx hx
    have lt' : x.2 < (lifts ++ [sign]).length := by simp; omega
    have := congrArg (·[x.2]?) h
    have fr : Fresh (lifts ++ [sign])[x.2] := (List.mem_append.1 (List.getElem_mem lt')).elim (l2 _) fun c => by rw [List.mem_singleton.1 c]; exact hs
    simp only [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem lt', List.getElem?_eq_getElem (show x.2 < r.1.length by omega),
      Option.map_some, Option.some.injEq, Prod.mk.injEq, fr.2, hf] at this
    simp only [Nat.sub_zero] at e
    rw [e, this.1, this.2]
    simp [fr.1]
theorem constants_ok (p : Profile) : ∃ k, frazil.tables.constants p.row = ok k := (spec_imp_exists (laws_holds p.row)).imp fun _ h => h.1
/-- The builder follows the scripts of Refine.Frazil. -/
structure Follow : Prop where
  part : ∀ {p k o}, frazil.tables.constants p.row = ok k → ∀ (b : Builder) (a lanes : Usize), a.val < 2 →
    Sim (Builder.part b p o.short a lanes 0#usize) (Batch.part p k o a.val lanes.val b) fun x s =>
      x.1.1.val = s.1.1 ∧ x.1.2.val = s.1.2 ∧ x.2 = s.2 ∧ s.1.1.length = 5 + a.val
  kits : ∀ {p k}, frazil.tables.constants p.row = ok k → ¬ Fixed p → ∀ (b : Builder), Batch.Bare b → ∀ (lanes : Usize) (panel : U32),
    Sim (Builder.kits b p lanes panel) (Batch.kits p k lanes.val panel.val b) fun x s =>
      x = s ∧ x.1.circle.val.length = 22 ∧ x.1.low.val.length ≤ 22 ∧ x.1.verdicts.val.length = cells p
variable (F : Follow)
include F
theorem part_ok {b : Builder} (hb : Batch.Bare b) {short} {a lanes : Usize} (ha : a.val < 2) {x} (e : Builder.part b p short a lanes 0#usize = ok x) :
    Marked a.val x.1.1.val ∧ Batch.Bare x.2 := by
  obtain ⟨k, hk⟩ := constants_ok p
  let o : frazil.items.Order := ⟨0#usize, 0#usize, 0#usize, short, 0#usize⟩
  exact gives (F.part (o := o) hk b a lanes ha) (P := fun x => Marked a.val x.1.1.val ∧ Batch.Bare x.2)
    (Q := fun s => Marked a.val s.1.1 ∧ Batch.Bare s.2) (fun x s r => by rw [r.1, r.2.2.1])
    (fun s e => ⟨(part_marked k o ha _).out _ _ e, (Batch.part_keeps ..).out b hb s e⟩) e
theorem lifted_ok {b : Builder} (hb : Batch.Bare b) {short count x} (e : Builder.lifted b p short count = ok x) :
    (∀ a < 2, Marked a (x.1.val[a]!).val) ∧ Batch.Bare x.2 := by
  unfold Builder.lifted at e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨⟨⟨u, _⟩, b1⟩, e1, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨_, -, e⟩ := bind_inv e
  obtain ⟨⟨⟨v, _⟩, b2⟩, e2, e⟩ := bind_inv e
  obtain rfl := ok_inj e
  obtain ⟨m1, h1⟩ := part_ok F hb (by simp) e1
  obtain ⟨m2, h2⟩ := part_ok F h1 (by simp) e2
  refine ⟨fun a ha => ?_, h2⟩
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · simpa [Array.make] using m1
  · simpa [Array.make] using m2
theorem kits_ok (hp : Robust p) {b : Builder} (hb : Batch.Bare b) {lanes panel x} (e : Builder.kits b p lanes panel = ok x) :
    (x.1.circle.val.length = 22 ∧ x.1.low.val.length = 15 ∧ x.1.verdicts.val.length = 128) ∧ Batch.Bare x.2 := by
  obtain ⟨k, hk⟩ := constants_ok p
  have c : cells p = 128 := by simp only [cells, rowOf, hp.kind.2.1]; rfl
  have S := F.kits hk (by simp [Fixed, hp.kind.2.2.2.2.1]) b hb lanes panel
  have one := S.of_ok (P := fun x => x.1.circle.val.length = 22 ∧ x.1.verdicts.val.length = 128) (fun a s r => ⟨r.2.1, c ▸ r.2.2.2⟩) e
  have low : Yields (Batch.kits p k lanes.val panel.val) (·.low.val.length = 15) :=
    .skip fun _ => (Yields.length ..).bind fun lifts h => (digits_length ..).bind fun y hy => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ =>
      .skip fun _ => .skip fun _ => .pure (by
        have : (lifts.take 1 ++ y.1).length = 15 := by
          rw [c, show Nat.log 2 128 = 7 by norm_num] at h
          simp at h; simp [hy, h]
        have := usize_big
        simp only [vector, alloc.vec.Vec.from_val, List.length_take (l := _ ++ _)]; omega)
  have two := gives S (P := fun x => x.1.low.val.length = 15 ∧ Batch.Bare x.2) (Q := fun s => s.1.low.val.length = 15 ∧ Batch.Bare s.2)
    (fun x s r => by rw [r.1]) (fun s e => ⟨low.out _ _ e, (Batch.kits_keeps ..).out b hb s e⟩) e
  exact ⟨⟨one.1, two.1, one.2⟩, two.2⟩

end Refine.FrazilRobust.Proof.Parts
