import RobustTables.Statement.Batches.Translator
import MoulinCores.Proof.Counts

/-! # The calls of the translator -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (Costs costs_iff)
open RobustTools (Extra)
open Firm

namespace Leaves
section General
variable {Q Q' Z α β : Type} {A : Q → Type} {A' : Q' → Type} {V : Z → Type} {c : Q → ℕ}
theorem costs_each {n k : ℕ} {f : Fin n → Prog Q A β} (h : ∀ i, Costs c (f i) k) : Costs c (each n f) (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind (fun _ => (ih fun i => h i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
theorem costs_forM {g : α → Prog Q A Unit} {k} (h : ∀ i, Costs c (g i) k) (l : List α) : Costs c (l.forM g) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (h i).bind (fun _ => ih) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_mapM {g : α → Prog Q A β} (h : ∀ i, Costs c (g i) 0) (l : List α) : Costs c (l.mapM g) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (fun _ => ih.bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
theorem costs_aside (ν : (z : Z) → PMF (V z)) {x : Prog (Q ⊕ Z) (Two A V) β} {n} (h : Costs (Sum.elim c fun _ => 0) x n) : Costs c (aside ν x) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
theorem costs_own (z : Z) (n) : Costs (Sum.elim c fun _ => 0) (own (A := A) (V := V) z) n := Costs.call (Nat.zero_le n)
theorem free_bind {x : Prog Q A α} {f : α → Prog Q A β} {n} (a : Costs c x 0) (b : ∀ y, Costs c (f y) n) : Costs c (x >>= f) n := a.bind b (by omega)
theorem bind_free {x : Prog Q A α} {f : α → Prog Q A β} {n} (a : Costs c x n) (b : ∀ y, Costs c (f y) 0) : Costs c (x >>= f) n := a.bind b (by omega)
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C')
  {α : Type} (u v w : ℕ)
/-- The weights `u`, `v` and `w` for calls of the hash, calls of the other oracles and moves. -/
def onMove : Bytes ⊕ Y.firm.Move → ℕ | .inl _ => u | .inr x => if x.Tries then v else w
/-- The price of a move of the adversary on batches. -/
def onTurn : Bytes ⊕ Turn Y E → ℕ
  | .inl _ => u | .inr (.hash _) => 0 | .inr (.move (.audit ..)) => 2 * w + (p.N + 1) * v | .inr (.move x) => if x.Tries then v else 2 * w
  | .inr (.read ..) | .inr (.start ..) | .inr (.collect ..) => 2 * w + 3 * F.most * w | _ => 2 * w
/-- The weights on the calls of the translator's code. -/
abbrev inRelay : (Bytes ⊕ Y.firm.Move) ⊕ Own Y E → ℕ := Sum.elim (onMove u v w) fun _ => 0
theorem costs_relay (x : Y.firm.Move) : Costs (inRelay u v w) (relay (E := E) x) (if x.Tries then v else w) := Costs.call le_rfl
theorem costs_step {x : Y.firm.Move} (h : x.Tries = false) : Costs (inRelay u v w) (relay (E := E) x) w := by simpa [h] using costs_relay u v w x
theorem costs_ideal (x) : Costs (inRelay u v w) (ideal' (Y := Y) (E := E) x) w := (costs_step u v w rfl).map
theorem costs_inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) (n) : Costs (inRelay u v w) (inner (Y := Y) (E := E) x) n :=
  Costs.via (c := fun _ => 0) (fun _ => costs_own _ 0) (Costs.zero x n)
theorem costs_engine (s : Copy Y E) (c) (n) : Costs (inRelay u v w) (s.engine X c) n := by
  refine Costs.map (Costs.serve (c := fun _ => 0) ?_ (Costs.zero _ n) _)
  rintro ((z | z) | z) f
  exacts [costs_inner .., costs_inner .., (costs_own ..).map]
theorem costs_touch (s : Copy Y E) (rid S) : Costs (inRelay u v w) (s.touch rid S) (3 * F.most * w) := by
  unfold Copy.touch
  refine Costs.ite trivial ((costs_each fun _ => (costs_ideal ..).map).bind (b := F.most * w + F.most * w) (fun _ => ?_) (by rw [Nat.mul_assoc]; omega))
  refine (costs_each fun _ => (costs_ideal ..).map).bind (b := F.most * w) (fun _ => ?_) le_rfl
  exact bind_free (costs_each (k := w) fun a => costs_ideal u v w (.coin (Y.name rid S a))) fun _ => free_bind (Costs.sample _ 0) fun _ => trivial
theorem costs_names (s : Copy Y E) (rid o) : Costs (inRelay u v w) (s.names X rid o) (3 * F.most * w) :=
  (costs_forM (k := 3 * w) (fun _ => (costs_step u v w rfl).bind (b := w + w) (fun _ => (costs_step u v w rfl).bind (fun _ => costs_step u v w rfl) le_rfl)
    (by omega)) _).le (by rw [List.length_finRange, Nat.mul_left_comm, Nat.mul_assoc])
theorem costs_remake (A a j y) : Costs (inRelay u v w) (remake (fun z => relay (Y := Y) (E := E) (.ask z)) A a j y) ((p.N + 1) * v) :=
  (costs_relay u v w (.ask _)).bind (b := p.N * v)
    (fun _ => bind_free (costs_each fun _ => Costs.ite (costs_relay u v w (.ask _)) trivial) fun _ => trivial)
    (by simp only [Move.Tries, if_true]; rw [Nat.succ_mul]; omega)
theorem costs_moved (s : Copy Y E) (x) : Costs (inRelay u v w) (s.moved x) (onTurn (E := E) u v w (.inr (.move x))) := by
  have plain (x : Y.firm.Move) : Costs (inRelay u v w) (relay (E := E) x) (if x.Tries then v else 2 * w) :=
    (costs_relay u v w x).le (by split <;> omega)
  cases x
  case ask z =>
    cases z
    case leaf a j t m => exact Costs.map (by cases s.home.set (.leaf a j t m); exacts [costs_own .., trivial])
    case root => exact (costs_own ..).map
    all_goals exact (plain _).map
  case pass => exact Costs.ite (plain _).map trivial
  case hold => exact Costs.ite (plain _).map trivial
  case audit =>
    refine (costs_step u v w rfl).bind (b := (p.N + 1) * v) (fun r => ?_) (by simp only [onTurn]; omega)
    cases r
    exacts [trivial, (costs_remake ..).map]
  all_goals exact (plain _).map
theorem costs_move (s : Copy Y E) (x) : Costs (inRelay u v w) (s.move X x) (onTurn (E := E) u v w (.inr x)) := by
  cases x <;> simp only [Copy.move]
  case hash => exact costs_engine ..
  case key => exact Costs.ite trivial ((costs_ideal ..).bind (b := w) (fun _ => bind_free (costs_step u v w rfl) fun _ => trivial) (by simp only [onTurn]; omega))
  case fix => exact Costs.ite trivial (costs_engine ..).map
  case read => exact Costs.ite ((costs_touch ..).map.le (Nat.le_add_left ..)) trivial
  case draw => exact Costs.ite trivial (costs_engine ..).map
  case start j t =>
    refine Costs.ite ?_ trivial
    cases X.request t with
    | none => trivial
    | some o =>
      refine free_bind (costs_inner ..) fun rid => bind_free ((costs_touch ..).le (Nat.le_add_left ..)) fun s' => free_bind (costs_engine ..) fun r => ?_
      split
      · exact free_bind (Costs.sample _ 0).map fun _ => trivial
      · trivial
  case post =>
    refine free_bind (costs_engine ..) fun r => ?_
    split
    · exact Costs.ite (free_bind (costs_mapM (fun _ => (Costs.sample _ 0).map) _) fun _ => free_bind (costs_own ..) fun _ => trivial) trivial
    · trivial
  case collect j n =>
    cases s.home.runs j n with
    | none => trivial
    | some r =>
      refine Costs.ite (free_bind (costs_engine ..) fun g => ?_) trivial
      split
      · exact (costs_names ..).bind (b := w + w) (fun _ => (costs_step u v w rfl).bind
          (fun _ => bind_free (costs_step u v w rfl) fun _ => trivial) le_rfl) (by simp only [onTurn]; omega)
      · trivial
  case cover => trivial
  case move => exact Costs.ite (costs_moved ..) trivial
theorem costs_translate {P : Player Y E α} {n} (h : Costs (onTurn u v w) P n) : Costs (onMove u v w) (translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_move X u v w s x]
end Leaves

theorem translatorCalls : TranslatorCalls := fun p F Y C C' E X _ P h h' h'' m b a hP => by
  have k (u v w) : Costs (Leaves.onMove u v w) (translate X P) (u * h + v * h' + 2 * w * m + 3 * F.most * w * b + (p.N + 1) * v * a) :=
    Leaves.costs_translate X u v w
      (((((((Costs.of_calls hP.1).times u).add ((Costs.of_calls hP.2.1).times v)).add ((Costs.of_calls hP.2.2.2.1).times _)).add
        ((Costs.of_calls hP.2.2.2.2.1).times _)).add ((Costs.of_calls hP.2.2.2.2.2).times _)).mono (by
          rintro (z | x)
          · simp [Leaves.onTurn]
          · cases x
            case move x =>
              cases e : x.Tries
              · cases x <;> simp_all [Leaves.onTurn]
              · cases x <;> simp_all [Leaves.onTurn, Move.Tries]
            all_goals simp [Leaves.onTurn]) le_rfl)
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 1 0).mono ?_ (by simp)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals
    rintro (z | x)
    · simp [Leaves.onMove]
    · cases e : x.Tries <;> simp [Leaves.onMove, e]

end RobustTables.Batch
