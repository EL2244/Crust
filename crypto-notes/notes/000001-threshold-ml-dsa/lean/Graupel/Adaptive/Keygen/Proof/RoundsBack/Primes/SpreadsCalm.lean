import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.SpreadsSolo
/-! # The calls of the layer, and what its answers keep -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names honest)
open Graupel.Keygen.Links (Tools Order)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open Wire (Spare Vault note reading guarded)
open Wire.Hide (calm_serve calm_via calm_map calm_ite leaves_map)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {y : Tapes}

/-- The calls that the layer makes. -/
def Good (x : Call Λ T N F) : Prop := Plain x ∧ ∀ z, x = .inl z → Safe z
theorem good_note {x : Wire.Note Λ} (p : Plain (T := T) (N := N) (F := F) (.inr x)) : Calm Good (note x : Wire.Under T N F Λ _) :=
  Near.call ⟨p, nofun⟩
theorem good_solo {x : Solo.Call T N F} (s : Safe (.inl x)) : Calm Good (Wire.solo' (Λ := Λ) T N F x) :=
  Near.call ⟨trivial, fun _ q => Sum.inl.inj q ▸ s⟩
theorem good_real (C) (w : Vault Λ) (x) : Calm Good (w.real N (toSolo T N F) C x) := by
  have r (z : Wire.Cell Λ) : Calm Good (reading (toSolo T N F) z) := by
    rcases z with (z | z) | z
    exacts [good_solo (x := .move (.oracle z)) trivial, good_solo (x := .stream z) trivial, good_note trivial]
  refine calm_map _ (calm_serve (fun y s => ?_) _ _)
  rcases y with (y | y) | y
  exacts [calm_map _ (r _), calm_map _ (r _), calm_map _ (calm_via (fun z => by rcases z with ((z | z) | z) | z | z <;> exact r _) _)]
theorem good_guarded (C P x) (w : Vault Λ) : Calm Good (guarded N h (toSolo T N F) C e P x w) := by
  rcases x with x | x
  · exact good_real ..
  cases x <;> simp only [guarded]
  case stored i j s =>
    refine calm_ite (calm_map _ (good_note ?_)) trivial
    show ¬ Pointed (.inr (.inl (w.cell i j s)))
    unfold Wire.Vault.cell Wire.turned
    split_ifs <;> exact id
  all_goals repeat' first
    | exact good_real .. | trivial | exact Near.sample _
    | refine calm_ite ?_ ?_ | refine calm_map _ ?_ | refine Near.seq ?_ fun _ => ?_
theorem good_own (k : Wire.Desk Λ) (s b o early x) : Calm Good (Wire.own T N h F k s b o early x) := by
  unfold Wire.own
  extract_lets jp
  have jp' (x) : Calm Good (jp x) := Near.seq (by cases early; exacts [good_solo trivial, trivial]) fun m => by
    cases m; exacts [trivial, calm_ite (Near.seq (good_note trivial) fun _ => trivial) trivial]
  exact calm_ite (Near.seq (Near.each fun _ => calm_ite (calm_map _ (good_note trivial)) trivial) jp') (jp' _)
theorem good_ordered (k : Wire.Desk Λ) (i o) : Calm Good (Wire.ordered T N h loads F k e i o) := by
  unfold Wire.ordered
  extract_lets s jp
  have jp' (early) : Calm Good (jp early) := by
    refine calm_ite trivial ?_
    extract_lets rest
    have rest' (y) : Calm Good (rest y) := by
      refine Near.seq (calm_map _ (calm_serve (good_guarded _ _) _ _)) ?_
      rintro ⟨_ | m, _ | p, k'⟩
      · trivial
      · trivial
      · exact calm_ite trivial (good_own ..)
      · exact calm_ite trivial (Near.seq (calm_map _ (Near.each fun _ => Near.each fun _ => calm_ite (calm_map _ (good_guarded ..)) trivial))
          fun _ => Near.seq (good_solo trivial) fun _ => trivial)
    exact calm_ite (Near.seq (calm_map _ (good_solo trivial)) rest') (rest' 0)
  split
  · exact calm_ite (Near.seq (calm_map _ (good_solo trivial)) jp') (jp' none)
  · exact jp' none
theorem good_shows (k : Wire.Desk Λ) (j x a K) : Calm Good (k.shows T N h e j x a K : Wire.Under T N F Λ _) := by
  unfold Wire.Desk.shows
  extract_lets d n u last middle
  have last' (x) : Calm Good (last x) := calm_ite (good_note trivial) trivial
  have middle' (x) : Calm Good (middle x) :=
    calm_ite (Near.seq (Near.each fun _ => calm_ite (good_note trivial) trivial) fun _ => last' ()) (last' ())
  refine calm_ite (Near.seq ?_ middle') (middle' ())
  split_ifs <;> exact good_note trivial
/-- Parties outside the committee wait. -/
def Waits (N : ℕ) (k : Wire.Desk Λ) : Prop := ∀ j : Party, N ≤ j.val → (k.seats j).round = 21
theorem good_serving (x) {k : Wire.Desk Λ} (w : Waits N k) : Calm Good (Wire.serving Λ T N h loads F e false x k) := by
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ
  · refine calm_map _ (Near.ite (fun op => good_solo ?_) fun _ => trivial)
    rcases x with _ | ⟨i, _⟩ | _ | _
    exacts [trivial, not_le.1 fun q => by have := (w i q).symm.trans op; omega, op.elim, trivial]
  · exact calm_map _ (good_solo trivial)
  · exact calm_map _ (good_note trivial)
  · exact calm_ite trivial (good_ordered ..)
  · refine Near.ite (fun _ => trivial) fun q => Near.seq (good_solo (not_le.1 q)) fun u => ?_
    cases u; exacts [trivial, Near.seq (good_solo trivial) fun _ => Near.seq (good_shows ..) fun _ => trivial]
  · exact calm_ite (calm_map _ (good_note trivial)) trivial
  · trivial
  · exact calm_ite trivial (calm_ite (calm_map _ (Near.call ⟨trivial, fun _ q => Sum.inl.inj q ▸ trivial⟩))
      (Near.seq (Near.sample _) fun _ => Near.seq (Near.call ⟨trivial, fun _ q => Sum.inl.inj q ▸ trivial⟩) fun _ => trivial))
theorem good_primed (k : Wire.Desk Λ) (i o) : Calm Good (primed y k i o : Wire.Under T N F Λ _) := by
  unfold primed
  split
  exacts [calm_ite (good_note trivial) trivial, calm_ite (good_note trivial) trivial, trivial]

/-- The desk k' has the fallen parties of k and changes no seat outside the committee. -/
def Kept (N : ℕ) (k k' : Wire.Desk Λ) : Prop := k'.fallen = k.fallen ∧ ∀ j : Party, N ≤ j.val → k'.seats j = k.seats j
theorem kept_update {k k' : Wire.Desk Λ} {i : Party} (lt : i.val < N) (a : Kept N k k') (s) {k'' : Wire.Desk Λ} (f : k''.fallen = k'.fallen)
    (u : k''.seats = update k'.seats i s) : Kept N k k'' :=
  ⟨f.trans a.1, fun j q => (congrFun u j).trans ((update_of_ne (by rintro rfl; omega) ..).trans (a.2 j q))⟩
theorem leaves_ite {Q α : Type} {R : Q → Type} {A : α → Prop} {a : Prop} {_ : Decidable a} {p q : Prog Q R α} (hp : a → Leaves A p)
    (hq : ¬ a → Leaves A q) : Leaves A (ite a p q) := by split_ifs with u; exacts [hp u, hq u]
theorem kept_ordered (lh : h.val < N) (k : Wire.Desk Λ) {i : Party} (lt : i.val < N) (o) :
    Leaves (fun r => Kept N k r.2) (Wire.ordered T N h loads F k e i o) := by
  have self : Kept N k k := ⟨rfl, fun _ _ => rfl⟩
  have own {k' : Wire.Desk Λ} (a : Kept N k k') (s b o early x) : Leaves (fun r => Kept N k r.2) (Wire.own T N h F k' s b o early x) := by
    unfold Wire.own
    extract_lets jp
    have jp' (x) : Leaves (fun r => Kept N k r.2) (jp x) := leaves_seq (leaves_all _) fun m _ => by
      cases m
      · exact kept_update lh a _ rfl rfl
      · exact leaves_ite (fun _ => leaves_seq (leaves_all _) fun _ _ => kept_update lh a _ rfl rfl) fun _ => kept_update lh a _ rfl rfl
    exact leaves_ite (fun _ => leaves_seq (leaves_all _) fun x _ => jp' x) fun _ => jp' _
  unfold Wire.ordered
  extract_lets s jp
  have jp' (early) : Leaves (fun r => Kept N k r.2) (jp early) := by
    refine leaves_ite (fun _ => kept_update lh self _ rfl rfl) fun _ => ?_
    extract_lets rest
    have rest' (y) : Leaves (fun r => Kept N k r.2) (rest y) := by
      refine leaves_seq (P := fun r => Kept N k r.2.2) (leaves_map (leaves_all _) fun _ _ => by
        dsimp only; split_ifs <;> exact kept_update lt self _ rfl rfl) ?_
      rintro ⟨_ | m, _ | p, k'⟩ a
      · exact a
      · exact a
      · exact leaves_ite (fun _ => a) fun _ => own (by exact a) ..
      · exact leaves_ite (fun _ => a) fun _ => leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => a
    exact leaves_ite (fun _ => leaves_seq (leaves_all _) fun y _ => rest' y) fun _ => rest' 0
  split
  · exact leaves_ite (fun _ => leaves_seq (leaves_all _) fun y _ => jp' y) fun _ => jp' none
  · exact jp' none
theorem kept_serving (lh : h.val < N) {x} (ne : ∀ j, x ≠ .inl (.fall j)) (k : Wire.Desk Λ) :
    Leaves (fun r => Kept N k r.2) (Wire.serving Λ T N h loads F e false x k) := by
  have self : Kept N k k := ⟨rfl, fun _ _ => rfl⟩
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | ⟨j, x⟩) | σ
  · exact leaves_map (leaves_all _) fun _ _ => self
  · exact leaves_map (leaves_all _) fun _ _ => self
  · exact leaves_map (leaves_all _) fun _ _ => self
  · exact leaves_ite (fun _ => self) fun q => kept_ordered lh k (mem_honest.1 (not_not.1 q)).1 o
  · exact (ne j rfl).elim
  · exact leaves_ite (fun _ => leaves_map (leaves_all _) fun _ _ => self) fun _ => self
  · show Kept N k { k with seats := Wire.seated N h false k.fallen k.seats j x }
    unfold Wire.seated
    refine ⟨rfl, fun i m => ?_⟩
    dsimp only
    split
    · rename_i q; exact update_of_ne (by rintro rfl; exact absurd (mem_honest.1 q.2.1).1 (not_lt.2 m)) ..
    · rfl
  · exact leaves_ite (fun _ => self) fun _ => leaves_ite (fun _ => leaves_map (leaves_all _) fun _ _ => kept_update lh self _ rfl rfl)
      fun q => absurd Bool.false_ne_true q
end Graupel.Adaptive.Keygen.RoundsBack.Prime.Spreading
