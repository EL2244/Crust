import RobustTables.Proof.Ahead.Plan
import RobustTables.Proof.Ahead.Bare.Counts
import Common.Tools.Calls

/-! # The counts of calls ahead of the message -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Bare (calls_mono calls_bind calls_map calls_serve calls_aside)
namespace Counting

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem quiet_seq {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o 0) (hf : ∀ x, (f x).Calls o n) : (c >>= f).Calls o n :=
  h.bind_le hf (Nat.zero_add n).le
theorem seq_quiet {c : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : c.Calls o n) (hf : ∀ x, (f x).Calls o 0) : (c >>= f).Calls o n :=
  h.bind_le hf le_rfl
theorem quiet_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := Prog.Calls.each h
theorem quiet_mapM {f : α → Prog Q R β} (h : ∀ x, (f x).Calls o 0) (l : List α) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact quiet_seq (h x) fun _ => quiet_seq ih fun _ => trivial
/-- A host with no marked call gives a program with no marked call. -/
theorem quiet_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' 0) (c : Prog Q R α) (s : σ) : (c.serve h s).Calls o' 0 := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact quiet_seq (c := h x s) (hh x s) fun r => ih r.1 r.2
end General

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ)

/-! ## The simulation -/
/-- The calls of the middle game, beside a look at the record, that a move may pass on. -/
def Uses : X.Move → X.Mid → Prop
  | .late x, y => y = .late x
  | .ask _, _ => False
  | _, .late z => z.Tries = false
  | _, _ => True
section Simulation
variable {o : Bytes ⊕ X.Mid → Bool}
theorem early (z : X.Early) : (drawnEarly z).Calls (Sum.elim o fun _ => false) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem keys (a : Name) : (drawnKeys (X := X) a).Calls (Sum.elim o fun _ => false) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem passes {y : X.Mid} {n : ℕ} (h : (o (.inr y)).toNat ≤ n) : (mid y).Calls (Sum.elim o fun _ => false) n := ⟨h, fun _ => trivial⟩
theorem made (A : Mat) (a j c) : (remake (X := X) drawnEarly A a j c).Calls (Sum.elim o fun _ => false) 0 :=
  quiet_seq (early _) fun _ => quiet_seq (quiet_each fun _ => Prog.Calls.ite (early _) trivial) fun _ => trivial
theorem moves (core : o (.inr .core) = false) (x : X.Move) (G : X.Grove) {n : ℕ} (h : ∀ y, Uses x y → (o (.inr y)).toNat ≤ n) :
    (aheadMove C C' x G).Calls (Sum.elim o fun _ => false) n := by
  have look : (mid (X := X) .core).Calls (Sum.elim o fun _ => false) 0 := passes (by rw [core]; rfl)
  have up {α : Type} {c : X.AheadCode α} (e : c.Calls (Sum.elim o fun _ => false) 0) : c.Calls (Sum.elim o fun _ => false) n := e.mono (Nat.zero_le n)
  cases x with
  | ask z => refine up (Prog.Calls.map ?_); cases G.set z; exacts [early z, trivial]
  | keys a => exact up (keys a).map
  | name y m k => exact up look.map
  | spoil | ready | pass | dismiss => trivial
  | shown y => refine Prog.Calls.map ?_; exact Prog.Calls.ite (passes (h (.reveal y) trivial)) trivial
  | lock j b =>
    refine up (Prog.Calls.ite (quiet_seq (quiet_mapM (fun _ => ?_) _) fun _ => quiet_seq (early _) fun _ => trivial) trivial)
    exact fun _ _ => trivial
  | hold j y => exact Prog.Calls.ite (passes (h (.late (.call ..)) rfl)).map trivial
  | commit j a =>
    refine Prog.Calls.ite (seq_quiet (passes (h (.commit j a) trivial)) fun r => ?_) trivial
    split
    · exact Prog.Calls.ite (quiet_seq (keys a) fun _ => quiet_seq (quiet_each fun _ => Prog.Calls.ite (early _) trivial) fun _ => trivial) trivial
    · trivial
  | audit j a =>
    exact Prog.Calls.ite (quiet_seq look fun _ => seq_quiet (passes (h (.reveal (.attempt a)) trivial)).map fun _ =>
      quiet_seq (keys a) fun _ => quiet_seq (made ..) fun _ => trivial) trivial
  | sums j a s =>
    exact Prog.Calls.ite (seq_quiet (passes (h (.reveal (.attempt a)) trivial)).map fun _ =>
      quiet_seq (keys a) fun _ => quiet_seq (early _) fun _ => trivial) trivial
  | single j a => exact up (Prog.Calls.ite (keys a).map trivial)
  | judge j c =>
    refine up (Prog.Calls.ite ?_ trivial)
    cases c; exacts [(early _).map, trivial]
  | late x =>
    have := (passes (h (.late x) rfl)).map (f := (·, { G with front := G.front.note ∅ (.late x) }))
    cases x with
    | call y named => cases y <;> first | exact this | trivial
    | _ => exact this
theorem simulation (ν : Shares → PMF Pair) {α : Type} {A : X.Player α} {o' : Bytes ⊕ X.Move → Bool} {n : ℕ} (core : o (.inr .core) = false)
    (hash : ∀ z, o (.inl z) = o' (.inl z)) (h : ∀ x y, Uses x y → (o (.inr y)).toNat ≤ (o' (.inr x)).toNat) (c : Law.Calls o' A n) :
    Law.Calls o (ahead C C' ν A) n := by
  refine calls_map _ (calls_aside _ (calls_serve (fun x G => ?_) c _))
  rcases x with z | x
  · exact ⟨(congrArg Bool.toNat (hash z)).le, fun _ => trivial⟩
  · exact (moves C C' core x G (h x)).law
end Simulation

/-! ## The caller -/
variable {τ : Type} (k : (x : Bytes) → τ → PMF (Out × τ))
theorem silent {x : Op X} (h : placed x = false) : (op x).Calls placed 0 := Prog.Calls.call_zero h 0
theorem behind {β : Type} (c : X.Rear β) (t : τ) : (rear k c t).Calls placed 0 := by
  refine quiet_serve (fun x t => ?_) c t
  rcases x with (x | z) | z
  exacts [fun _ => trivial, (silent rfl).map, (silent rfl).map]
theorem forms (key : Key) (F : X.Front) (V a j) : (form C' key F V a j).Calls placed 0 :=
  quiet_seq (silent rfl) fun _ => quiet_seq (quiet_each fun _ => Prog.Calls.ite (silent rfl) trivial) fun _ => trivial
theorem hosts (key : Key) (x : X.Move) (s : St X τ) : (host C C' Q k .real key x s).Calls placed x.Tries.toNat := by
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask z => refine Prog.Calls.map ?_; cases G.set z; exacts [Prog.Calls.call_one _, trivial]
  | keys a => exact (silent rfl).map
  | name | spoil | ready | pass | dismiss | shown => trivial
  | lock j b =>
    exact Prog.Calls.ite (quiet_seq (quiet_mapM (fun _ => quiet_seq (forms ..) fun _ => (silent rfl).map) _) fun _ =>
      quiet_seq (silent rfl) fun _ => trivial) trivial
  | hold j y => exact Prog.Calls.ite (behind ..).map trivial
  | commit j a =>
    exact Prog.Calls.ite (quiet_seq (behind ..) fun _ => Prog.Calls.ite (Prog.Calls.ite
      (quiet_seq (c := pure _) trivial fun _ => Prog.Calls.map (silent rfl).map) trivial) trivial) trivial
  | audit j a =>
    exact Prog.Calls.ite (quiet_seq (silent rfl) fun _ => quiet_seq (c := pure _) trivial fun _ => Prog.Calls.map (silent rfl).map) trivial
  | sums j a s => exact Prog.Calls.ite (quiet_seq (silent rfl) fun _ => quiet_seq (silent rfl) fun _ => trivial) trivial
  | single j a => exact Prog.Calls.ite (silent rfl).map trivial
  | judge j c =>
    refine Prog.Calls.ite ?_ trivial
    cases c; exacts [(silent rfl).map, trivial]
  | late x =>
    have := ((behind k (step C C' Q key x (W, V)) t).map
      (f := fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2))).mono (Nat.zero_le x.Tries.toNat)
    cases x with
    | call y named => cases y <;> first | exact this | trivial
    | _ => exact this
end Counting
open Counting

theorem counts : Counts := fun p X C C' Q ν key α A h h' m c => by
  refine ⟨⟨simulation C C' ν rfl (fun _ => rfl) (fun _ _ _ => Nat.zero_le _) c.1, simulation C C' ν rfl (fun _ => rfl) (fun x y u => ?_) c.2.1,
    simulation C C' ν rfl (fun _ => rfl) (fun x y u => ?_) c.2.2⟩, fun test τ k t => ?_⟩
  · cases y with
    | late z => cases x <;> first | exact u.elim | (cases u; exact le_rfl) | exact (congrArg Bool.toNat u).le
    | _ => exact Nat.zero_le _
  · cases x <;> first | exact u.elim | (cases u; exact le_rfl) | exact Bool.toNat_le _
  · refine calls_bind (b := 0) (calls_serve (fun x s => ?_) c.2.1 _) fun _ _ _ => trivial
    rcases x with z | x
    · exact fun _ _ => trivial
    · exact (hosts C C' Q k key x s).law

end RobustTables.Ahead
