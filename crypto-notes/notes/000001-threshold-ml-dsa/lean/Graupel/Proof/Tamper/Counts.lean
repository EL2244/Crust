import Graupel.Proof.Tamper.Late
import Graupel.Proof.Top.KeyChain
import Graupel.Proof.WholeCountDown
open Common.Hop
/-! # Layers that take a change: counts of calls -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof
open Graupel.Proof.Whole (Costs Pays Tallied sided)
variable {I Q α I' Q' α' D D' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {L : Layer I R α I' R' α'}
  {o : Q → Bool} {o' : Q' → Bool} {no : (x : Q) → R x} {lost : α'} {k : ℕ → ℕ} {n w m : ℕ}

/-! ## A layer that takes the change -/
section
variable {move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)} {c : Q' ⊕ L.Z → Bool}
theorem profile_late (h : L.Profile o o' k) : (late L o no lost move).Profile (onBelow o) o' k := by
  rintro (x | d) s hx
  swap; · cases hx
  obtain ⟨f, e, u⟩ := h x s.2 hx
  exact ⟨f, (host_live L o no lost move x s (.inr hx)).trans ((congrArg _ e).trans (mm ..)), u⟩
/-- A step keeps the state or is a step of the layer. -/
theorem spends_late {P : Option Bool × L.σ → ℕ → Prop} (x) (s : Option Bool × L.σ) (stay : P s n)
    (host : ∀ x, ¬ o x → Law.Spends c (L.host x s.2) n fun y j => P (s.1, y.2) j)
    (moved : ∀ d, Law.Spends c (move d s.2) n fun y j => P (some y.1, y.2) j) (hx : ¬ onBelow o x) :
    Law.Spends c ((late L o no lost move).host x s) n fun y j => P y.2 j := by
  rcases x with x | d <;> simp only [late] <;> split_ifs
  exacts [Law.spends_map.2 (host x hx), stay, stay, Law.spends_map.2 (moved d)]
theorem calls_lastLate (a) (s : Option Bool × L.σ) (h : Law.Calls c (L.last a s.2) n) :
    Law.Calls c ((late L o no lost move).last a s) n := by
  obtain ⟨_ | b, s⟩ := s
  exacts [trivial, Law.calls_map.2 h]
theorem steps_late {Inv : L.σ → Prop} (h : L.Steps o c Inv w) (moved : ∀ d s, Inv s → Law.Spends c (move d s) w fun y _ => Inv y.2) :
    (late L o no lost move).Steps (onBelow o) c (fun s => Inv s.2) w :=
  ⟨fun i => Law.spends_map.2 (h.first i), fun x s hx i => spends_late (P := fun s _ => Inv s.2) x s i
    (fun x hx => h.host x s.2 hx i) (fun d => moved d s.2 i) hx, fun a s i => calls_lastLate a s (h.last a s.2 i)⟩
/-- The count by what is left at each state. -/
theorem own_late (left : L.σ → ℕ) (first : ∀ i, Law.Spends c (L.first i) n fun y j => left y.2 ≤ j)
    (step : ∀ x s j, ¬ o x → left s ≤ j → Law.Spends c (L.host x s) j fun y i => left y.2 ≤ i)
    (moved : ∀ d s j, left s ≤ j → Law.Spends c (move d s) j fun y i => left y.2 ≤ i)
    (last : ∀ a s, Law.Calls c (L.last a s) (left s)) (A) : (late L o no lost move).Own (onBelow o) c A n :=
  Sign.SetAt.own_of (late L o no lost move) _ c (fun s => left s.2) n (fun i => Law.spends_map.2 (first i))
    (fun x s j hx u => spends_late (P := fun s i => left s.2 ≤ i) x s u (fun x hx => step x s.2 j hx u) (fun d => moved d s.2 j u) hx)
    (fun a s => calls_lastLate a s (last a s.2)) A
theorem pays_late {u : Q → ℕ} {u' : Q' → ℕ} {e a b : ℕ} (h : Pays L u' e u a b) (moved : ∀ d s, Costs (sided u' e) (move d s) m) :
    Pays (late L o no lost move) u' e (Sum.elim u fun _ => m) a b := by
  refine ⟨fun i => Whole.costs_map (h.first i), fun x s => ?_, fun a s => ?_⟩
  · rcases x with x | d <;> simp only [late] <;> split_ifs
    exacts [Whole.costs_map (h.host ..), trivial, trivial, Whole.costs_map (moved ..)]
  · obtain ⟨_ | b, s⟩ := s
    exacts [trivial, Whole.costs_map (h.last ..)]
theorem leaves_late {P : α → Prop} {P' : α' → Prop} (h : ∀ a s, P a → Leaves P' (L.last a s)) (u : P' lost) (a s) (v : P a) :
    Leaves P' ((late L o no lost move).last a s) := by
  obtain ⟨_ | b, s⟩ := s
  · exact u
  · exact leaves_bind (h a s v) fun y hy => by cases b; exacts [u, hy]
theorem counts_late (h : Up.Counts L o o' k w m) (calls : ∀ d s, Law.Calls (onBelow o') (move d s) w)
    (sends : ∀ d s, Law.Calls (onBelow (!o' ·)) (move d s) m) : Up.Counts (late L o no lost move) (onBelow o) o' k w m :=
  ⟨h.some.elim fun s => ⟨(none, s)⟩, profile_late h.profile, steps_late h.calls fun d s _ => Law.calls_iff.1 (calls d s),
    steps_late h.sends fun d s _ => Law.calls_iff.1 (sends d s)⟩
end

/-! ## A layer above a game that takes the change -/
section
variable {p : Prog (Q' ⊕ Z) (Two R' V) β}
theorem weigh_widen {j : ℕ} (h : Weigh o' j p n) : Weigh (onBelow o') j (p.via (widen (D' := D'))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask y f ih => rcases y with x | z; exacts [⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem spends_widen {c : Q' → Bool} {c' : D' → Bool} {e : Z → Bool} {P} (h : Law.Spends (Sum.elim c e) p n P) :
    Law.Spends (Sum.elim (Sum.elim c c') e) (p.via widen) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_widen {c : Q' → Bool} {c' : D' → Bool} {e : Z → Bool} (h : Law.Calls (Sum.elim c e) p n) :
    Law.Calls (Sum.elim (Sum.elim c c') e) (p.via widen) n := Law.calls_iff.2 (spends_widen (Law.calls_iff.1 h))
theorem costs_widen {u : Q' → ℕ} {u' : D' → ℕ} {e : ℕ} (h : Costs (sided u e) p n) :
    Costs (sided (Sum.elim u u') e) (p.via widen) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_widen {P : β → Prop} (h : Leaves P p) : Leaves P (p.via (widen (D' := D'))) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => rcases y with x | z <;> exact fun r => ih r (h r)
end
theorem not_below : (fun y : Q' ⊕ D' => !onBelow o' y) = Sum.elim (!o' ·) fun _ => true := by funext y; cases y <;> rfl
variable {down : D → D'} {move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) L.σ}
theorem profile_passing (h : L.Profile o o' k) : (passing L o no lost down move).Profile (onBelow o) (onBelow o') k :=
  profile_late fun x s hx => let ⟨f, e, u⟩ := h x s hx
    ⟨f.via widen, (congrArg (Prog.via widen) e).trans (Common.via_map ..), fun j => weigh_widen (u j)⟩
/-- The change costs one call, if changes are marked. -/
theorem steps_passing {c : Q' → Bool} {e : L.Z → Bool} {b : Bool} {Inv : L.σ → Prop} (h : L.Steps o (Sum.elim c e) Inv w)
    (room : b.toNat ≤ w) (moved : ∀ d s, Inv s → Law.Spends (Sum.elim c e) (move d s) (w - b.toNat) fun y _ => Inv y) :
    (passing L o no lost down move).Steps (onBelow o) (Sum.elim (Sum.elim c fun _ => b) e) (fun s => Inv s.2) w :=
  steps_late (L := wider L D') ⟨fun i => spends_widen (h.first i), fun x s hx i => spends_widen (h.host x s hx i),
    fun a s i => calls_widen (h.last a s i)⟩ fun d s i => ⟨room, fun _ => Law.spends_map.2 (spends_widen (moved d s i))⟩
theorem tallied_passing {s : ℕ} (h : Tallied L o o' k w m s) (room : 1 ≤ m) (calls : ∀ d t, Law.Calls (onBelow o') (move d t) 0)
    (sends : ∀ d t, Law.Calls (onBelow (!o' ·)) (move d t) (m - 1)) (side : ∀ d t, Law.Calls (onSide fun _ => true) (move d t) 0) :
    Tallied (passing L o no lost down move) (onBelow o) (onBelow o') k w m s := by
  refine ⟨profile_passing h.1, steps_passing (b := false) h.2.1 w.zero_le fun d t _ =>
    Law.calls_iff.1 (Law.calls_mono (calls d t) (Nat.zero_le _)), ?_, ?_⟩
  · rw [not_below]; exact steps_passing (b := true) h.2.2.1 room fun d t _ => Law.calls_iff.1 (sends d t)
  · have := steps_passing (no := no) (lost := lost) (down := down) (b := false) h.2.2.2 s.zero_le fun d t _ =>
      Law.calls_iff.1 (Law.calls_mono (side d t) (Nat.zero_le _))
    rwa [show (Sum.elim (fun _ => false) fun _ => false : Q' ⊕ D' → Bool) = fun _ => false from funext fun y => by cases y <;> rfl]
      at this
theorem counts_passing (h : Up.Counts L o o' k w m) (room : 1 ≤ m) (calls : ∀ d t, Law.Calls (onBelow o') (move d t) 0)
    (sends : ∀ d t, Law.Calls (onBelow (!o' ·)) (move d t) (m - 1)) :
    Up.Counts (passing L o no lost down move) (onBelow o) (onBelow o') k w m := by
  refine ⟨h.some.elim fun s => ⟨(none, s)⟩, profile_passing h.profile, steps_passing (b := false) h.calls w.zero_le
    fun d t _ => Law.calls_iff.1 (Law.calls_mono (calls d t) (Nat.zero_le _)), ?_⟩
  rw [not_below]; exact steps_passing (b := true) h.sends room fun d t _ => Law.calls_iff.1 (sends d t)
theorem leaves_passing {P : α → Prop} {P' : α' → Prop} (h : ∀ a s, P a → Leaves P' (L.last a s)) (u : P' lost) {A}
    (v : ∀ i, Leaves P (A i)) (i) : Leaves P' ((passing L o no lost down move).run A i) :=
  Key.leaves_run _ v (leaves_late (L := wider L D') (fun a s w => leaves_widen (h a s w)) u) i
end Graupel.Tamper
