import Graupel.Adaptive.Keygen.Witness.KeyedSpec
import Graupel.Adaptive.Keygen.Witness.WireAll
/-! # Under keys with falls: the relay looks at cells of pairs in order alone -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Ring Seat Steps Order among)
open Graupel.Keygen.Links.Relay (Spots)
open Wire.Control (Board seeing order turn asks)

/-! ## Programs whose calls meet G and whose results meet P -/
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
def Fair (G : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Fair G P (k b)
  | .ask x k => G x ∧ ∀ r, Fair G P (k r)
variable {G : Q → Prop} {G' : Q' → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem Fair.bind {f : α → Prog Q R β} (h : Fair G P p) (l : ∀ a, P a → Fair G P' (f a)) : Fair G P' (p >>= f) := by
  induction p with
  | ret a => exact l a h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Fair.map {f : α → β} (h : Fair G P p) (l : ∀ a, P a → P' (f a)) : Fair G P' (f <$> p) := h.bind l
theorem fair_call {x : Q} (h : G x) : Fair G (fun _ => True) (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem fair_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Fair G (P i) (f i)) :
    Fair G (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih fun i => h i.succ).bind fun v w i => Fin.cases u w i
theorem fair_among [Zero α] {c : Party → Prop} {f : Party → Prog Q R α} (h : ∀ j, c j → Fair G (fun _ => True) (f j)) :
    Fair G (fun _ => True) (among c f) := by
  have := fair_each (n := 128) (P := fun _ _ => True) (f := fun j => if c j then f j else pure 0) (G := G) fun j => by
    split_ifs with e; exacts [h j e, trivial]
  exact bind_pure (among c f) ▸ this.bind fun _ _ => trivial
theorem fair_fold {ι : Type} {f : α → ι → Prog Q R α} (h : ∀ a i, P a → Fair G P (f a i)) (l : List ι) {a} (u : P a) : Fair G P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact u
  | cons i l ih => rw [List.foldlM_cons]; exact (h a i u).bind fun _ => ih
theorem Fair.via {r : (x : Q) → Prog Q' R' (R x)} (h : Fair G P p) (e : ∀ x, G x → Fair G' (fun _ => True) (r x)) : Fair G' P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact Fair.bind (p := r x) (e x h.1) fun v _ => ih v (h.2 v)
theorem fair_all (p : Prog Q R α) : Fair (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem fair_free (h : Graupel.Proof.Whole.Costs (fun x => if G x then 0 else 1) p 0) : Fair G (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    have e : G x := by by_contra n; exact absurd h.1 (by simp [n])
    exact ⟨e, fun r => ih r (by simpa using h.2 r)⟩
end

/-! ## The code of a party -/
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {when : Party → ℕ} {α : Type}
/-- A call for a pair names two parties. -/
def Apart : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ → Prop
  | .inr (.tag i j ..) | .inr (.test i j ..) | .inr (.point i j ..) | .inr (.encrypt i j ..) | .inr (.decrypt i j ..)
  | .inr (.stored i j _) => j ≠ i
  | _ => True
theorem apart_step (s : Seat Λ) (loads o) : Fair Apart (fun _ => True) (s.step T N loads o) :=
  fair_free (Keygen.Links.Counts.Rated.step (W := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (k := 0) ⟨fun _ => (if_pos trivial).le, fun x n => by
    cases x <;> first | exact (if_pos trivial).le | exact (if_pos (by exact n.1 ▸ n.2.1)).le⟩ (by simp [Keygen.Links.Counts.Rates.Fits]) o)
/-- The cell of a pair names the parties of its input, the lesser first. -/
def Formed : Wire.Secret Λ → Prop | .inl z => z.1.2 = pairOf z.2 ∧ z.2.1 ≠ z.2.2.1 | .inr _ => True
def Placed : Spots Λ → Prop | .inl _ => True | .inr z => Formed z
theorem placed_answer {x : Keygen.Links.Prim Λ} (e : Apart (.inr x)) (w : Ring Λ) : Fair Placed (fun _ => True) (Ring.answer N ∅ x w) := by
  have str {i j : Party} (n : j ≠ i) {y : Keygen.Links.Input Λ.Name Λ.Hist} (f : (y.1, y.2.1) = (i, j) ∨ (y.1, y.2.1) = (j, i) ∨
      (y.1, y.2.1) = (min i j, max i j)) : Fair Placed (fun _ => True) (w.stream ∅ i j y) := by
    rw [Ring.stream, if_neg (notMem_empty j)]
    obtain ⟨a, b, y⟩ := y
    refine ⟨?_, fun _ => trivial⟩
    rcases f with f | f | f <;> cases f
    exacts [⟨rfl, n.symm⟩, ⟨Prod.ext (min_comm ..) (max_comm ..), n⟩,
      ⟨Prod.ext (min_eq_left min_le_max).symm (max_eq_right min_le_max).symm, (min_lt_max.2 n.symm).ne⟩]
  have zero (i ι d) : Fair Placed (fun _ => True) (w.zeroShare N ∅ i ι d) :=
    (fair_among fun _ p => (str p.2 (.inr (.inr rfl))).map fun _ => id).map fun _ => id
  cases x with
  | link | reveal => trivial
  | pad => exact (zero ..).map fun _ => id
  | tag | encrypt => exact (str e (.inl rfl)).map fun _ => id
  | test | decrypt => exact (str e (.inr (.inl rfl))).map fun _ => id
  | point i j s => exact (str e (by cases s; exacts [.inr (.inl rfl), .inl rfl])).map fun _ => id
  | stored => exact (str e (.inr (.inr rfl))).map fun _ => id
  | masks | errors | coinKey | G => exact ⟨trivial, fun _ => trivial⟩
  | vow i d y =>
    simp only [Ring.answer]
    cases w.vowed i
    exacts [(zero ..).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]

/-! ## The relay -/
/-- The calls of the relay: moves to oracles, orders with the first name and no key, and looks at cells in order. -/
def Plain : Wire.Call Λ T N F ⊕ Names → Prop
  | .inl (.move x) => ∃ z, x = .oracle z | .inl (.order _ (.begin _ _ n k)) => n = default ∧ k = 0 | .inl (.look z) => Formed z
  | _ => True
theorem plain_running {p : Steps Λ α} (h : Fair Apart (fun _ => True) p) (w : Ring Λ) :
    Fair Plain (fun r => r.2.2 = fun _ => ∅) (Wire.running N (seeing Λ T N F) ∅ p (w, fun _ => ∅)) := by
  unfold Wire.running
  induction p generalizing w with
  | ret a => exact rfl
  | draw q k ih => exact fun b m => ih b (h b m) w
  | ask z k ih =>
    rcases z with (z | z) | x
    · exact ⟨⟨_, rfl⟩, fun r => ih r (h.2 r) w⟩
    · exact ⟨trivial, fun r => ih r (h.2 r) w⟩
    refine Fair.bind (P := fun r => r.2.2 = fun _ => ∅) (Fair.map ((placed_answer h.1 w).via ?_) fun r _ => ?_) ?_
    · rintro (((z | z) | z) | z | z) e
      exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩,
        ⟨by rwa [show Wire.turned ∅ z = z from if_neg (by simp)], fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
    · cases x <;> first | rfl | exact update_eq_self ..
    · rintro ⟨r, w', _⟩ rfl
      exact ih r (h.2 r) w'
/-- No store on the board holds a key of the coordinator. -/
def Bare (x : Option (Seat Λ × Wire.Store Λ × Secrets)) : Prop := ∀ y ∈ x, y.2.1.2 = fun _ => ∅
theorem bare_none : Bare (Λ := Λ) none := fun _ m => by cases m
theorem plain_order {b : Board Λ} {i o} (h : Bare (b i)) (e : Plain (T := T) (N := N) (F := F) (.inl (.order i o))) :
    Fair Plain (fun r => Bare r.2) (order Λ T N F b i o) := by
  unfold order
  rcases m : b i with _ | ⟨s, ⟨w, x⟩, k⟩
  · exact ⟨e, fun _ => bare_none⟩
  · obtain rfl : x = _ := h _ m
    exact (plain_running (apart_step ..) w).map fun r e y m => Option.some.inj m ▸ e
theorem plain_falls {ι} {b : Board Λ} (h : ∀ i, Bare (b i)) : Fair Plain (fun b => ∀ i, Bare (b i)) (Wire.Control.falls Λ T N F when ι b) :=
  fair_each fun j => by
    split_ifs
    · exact h j
    · exact ⟨trivial, fun r y m => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl⟩
/-- The relay after the naming of the shares. -/
def rest (Λ : Tools) (T N : ℕ) (F : Primitives E) (when : Party → ℕ) : Wire.Control.Player Λ T N F (List Keygen.Links.Part × Board Λ) :=
  (each 128 fun i => order Λ T N F (fun _ => none) i (.begin default [] default 0)) >>= fun m =>
    (List.range' 23 9).foldlM (turn Λ T N F when) ([], fun i => (m i).1, fun _ => none) >>= fun y => (y.1, ·) <$> Wire.Control.falls Λ T N F when 32 y.2.2
theorem plain_rest : Fair Plain (fun _ => True) (rest Λ T N F when) :=
  (fair_each fun i => plain_order (b := fun _ => none) (i := i) (o := .begin default [] default 0) bare_none ⟨rfl, rfl⟩).bind fun _ _ =>
    (fair_fold (P := fun y : Wire.Control.Stand Λ => ∀ i, Bare (y.2.2 i)) (fun _ _ u => (plain_falls u).bind fun _ v =>
      (fair_each fun i => plain_order (o := .reply _ _ _) (v i) trivial).map fun _ => id) _ (a := ([], _, fun _ => none)) fun _ => bare_none).bind fun _ u => (plain_falls u).map fun _ _ => trivial
theorem plain_asks (p : Keygen.Whole.Code α) : Fair Plain (fun _ => True) (asks Λ T N F p) :=
  (fair_all p).via fun z _ => by cases z; exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
end Graupel.Adaptive.Keygen.Keyed.Control
