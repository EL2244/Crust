import Gyre.Records.Quantum.Proof.StaysColumn
import Gyre.Records.Quantum.Proof.StaysLate
import Gyre.Records.Quantum.Proof.Count
/-! # Classical calls of private oracles in one move of the simulator -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
variable {p : Setup} {π : Primitives} {α β : Type}

theorem format_calls [Inhabited π.kem.EK] (mat) (k : Public p.N π) (a) : ((format mat k).code a).Calls (fun _ => true) 7 := by
  rcases a with ⟨⟨_, _ | _⟩ | ⟨⟨_, _ | _⟩, _⟩ | ⟨⟨_, _ | _⟩, _⟩, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ | _ | _ <;>
    simp [format, call, Calls, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.pure_eq]
/-- Two hosts below the simulator, a mark on the calls below them, and a price for each move of the late game. -/
structure Tariff (p : Setup) (π : Primitives) where
  (Q Q' σ τ : Type) (R : Q → Type) (R' : Q' → Type) (o : Q' → Bool) (W : ℕ)
  (k : (y : (Late.In (kinds p π) ⊕ Late.Move (kinds p π)) ⊕ Side p π) → σ → Prog Q R (Two (Two Late.In.Out fun _ => Late.Reply (kinds p π)) Side.Out y × σ))
  (k' : (y : Q) → τ → Prog Q' R' (R y × τ))
  (move : ∀ mv s t, Late.Load.Brief (2 ^ 24) mv → ((k (.inl (.inr mv)) s).serve k' t).Calls o W)
  (read : ∀ z ν honest all inlaid m x s t, (((lift (look z ν honest all inlaid m x)).serve k s).serve k' t).Calls o 5)
  (keys : ∀ a s t, (((lift (drawn a)).serve k s).serve k' t).Calls o 5)
/-- The calls of at most `a` moves of the late game and `b` reads of the oracle. -/
def Load (P : Tariff p π) (c : Outer p π α) (a b : ℕ) : Prop := ∀ s t, ((c.serve P.k s).serve P.k' t).Calls P.o (P.W * a + 5 * b)
namespace Load
variable {P : Tariff p π}
theorem pure (x : α) (a b) : Load P (pure x : Outer p π α) a b := fun _ _ => trivial
theorem bind {c : Outer p π α} {f : α → Outer p π β} {a b a' b' a'' b''} (h : Load P c a b) (hf : ∀ x, Load P (f x) a' b')
    (l : a + a' ≤ a'' := by omega) (l' : b + b' ≤ b'' := by omega) : Load P (c >>= f) a'' b'' := fun s t => by
  rw [serve_seq, serve_seq]
  exact (h s t).bind_le (fun r => hf r.1.1 r.1.2 r.2) (by have := Nat.mul_le_mul_left P.W l; rw [Nat.mul_add] at this; omega)
theorem map {c : Outer p π α} {f : α → β} {a b} (h : Load P c a b) : Load P (f <$> c) a b := h.bind fun _ => pure _ 0 0
theorem mono {c : Outer p π α} {a b a' b'} (h : Load P c a b) (l : a ≤ a' := by omega) (l' : b ≤ b' := by omega) : Load P c a' b' :=
  fun s t => (h s t).mono (by have := Nat.mul_le_mul_left P.W l; omega)
theorem ite {c : Prop} [Decidable c] {x y : Outer p π α} {a b} (h : Load P x a b) (h' : Load P y a b) : Load P (if c then x else y) a b := by
  split <;> assumption
theorem draw {l : PMF α} {f : α → Outer p π β} {a b} (h : ∀ x, Load P (f x) a b) : Load P (sample l >>= f) a b := fun s t x => h x s t
theorem ideal (mv) (b) (h : Late.Load.Brief (2 ^ 24) mv := by exact fun _ _ e => nomatch e) : Load P (ideal mv) 1 b := fun s t => by
  rw [Lifted.ideal, serve_call]; exact (P.move mv s t h).mono (by omega)
theorem free {c : Tabs p π α} (h : c.Calls (fun _ => true) 0) : Load P (lift c) 0 0 := by
  induction c with
  | ret => exact pure _ _ _
  | draw l k ih => exact fun s t x => ih x (h x) s t
  | ask => exact nomatch h.1
theorem keysAt (x : Proc p π) (sid M) : Load P (lift (keysAt x sid M)) 0 1 := by
  rw [Lifted.keysAt, lift, via_bind]
  exact bind (a := 0) (b := 1) (a' := 0) (b' := 0) (fun s t => (P.keys _ s t).mono (by omega)) fun _ => free fun _ => trivial
theorem run (z) (m : Mem p π) {c : Code p π α} {n} (ν) (h : Busy c n) : Load P (run z m c ν) 0 n := by
  rw [Lifted.run, inside, lift, via_serve]
  generalize m.book = b
  induction c generalizing n b with
  | ret => exact pure _ _ _
  | draw l k ih => exact fun s t x => ih x (h x) b s t
  | ask x k ih =>
    refine bind (a := 0) (b := x.isRight.toNat) ?_ (fun r => ih r.1 (h.2 r.1) r.2) le_rfl (by have := h.1; omega)
    rcases x with x | x
    · refine free ?_
      cases x <;> simp only [service, serveWith]
      case decaps => exact .map (by cases uniformKey .. <;> trivial)
      all_goals repeat' first | exact trivial | exact .map (Busy.closed' ..) | split
    · dsimp only
      rw [via_map]
      exact map fun s t => (P.read _ _ _ _ _ _ _ s t).mono (by simp)
variable [Inhabited π.kem.EK] (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem mimic (mv) (m : Mem p π) : Load P (mimic z enc mat Γ H E mv m) 1 (3 * busy p) := by
  have hb : 3 * (p.N * p.N) + 12 * p.N + 12 ≤ busy p := by unfold busy; nlinarith
  have sh (mv : Move p π) (ν) {β} (f : _ → Outer p π β) {a b} (hf : ∀ x, Load P (f x) a b) :
      Load P (Lifted.run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν >>= f) a (p.N * 2 + 1 + busy p + b) :=
    (run z m ν ((Busy.sieve ..).bind fun _ => busy_drive ..)).bind hf
  unfold Lifted.mimic; dsimp only
  simp only [LawfulMonad.bind_assoc, pure_bind]
  split
  · refine (sh _ _ _ (a := 1) (b := 1) fun _ => ?_).mono
    split; exacts [(ideal _ 0).bind fun _ => (run z m _ (Busy.signOn ..)).bind (a'' := 0) (b'' := 1) fun _ => pure _ 0 0, pure _ _ _]
  · refine (run z m _ (Busy.welcome ..)).bind (a' := 1) (b' := p.N * 1 + 1) fun _ => ?_
    split
    swap; · exact pure _ _ _
    exact (run z m _ (Calls.each (a := 1) fun _ => Busy.elim _ fun _ => (Busy.use _).bind fun _ => (Busy.ask _).bind fun _ => .pure _ 0)).bind
      (a' := 1) (b' := 1) fun _ => (ideal _ 0).bind (a' := 0) (b' := 1) fun _ => ite (pure _ _ _) ((run z _ _ (Busy.receipt ..)).bind fun _ => pure _ 0 0)
  · refine (run z m _ (Busy.checkList ..)).bind (a' := 1) (b' := 3 * p.N + 2) fun _ => ?_
    split
    swap; · exact pure _ _ _
    exact (keysAt _ _ _).bind (a' := 1) (b' := 3 * p.N + 1) fun _ => draw fun _ =>
      (run z _ _ (Busy.parcels ..)).bind (a' := 1) (b' := 1) fun _ => (ideal _ 0).bind (a' := 0) (b' := 1) fun _ =>
        (run z _ _ (Busy.signOn ..)).bind fun _ => pure _ 0 0
  · refine (sh _ _ _ (a := 1) (b := p.N * 2) fun _ => ?_).mono
    split
    swap; · exact pure _ _ _
    exact ite (pure _ _ _) (ite (ideal _ _).map (ite ((run z m _ (Calls.each (a := 2) fun _ => .ite (.pure _ _) <|
      (Busy.ask _).bind fun _ => (Busy.ask _).bind fun _ => .pure _ 0)).bind fun _ => (ideal _ 0).map) (pure _ _ _)))
  · split
    swap; · exact pure _ _ _
    split
    swap; · exact pure _ _ _
    rename_i h
    refine (ideal _ _ fun _ _ e i hi => ?_).map
    cases e
    exact if_neg (by omega)
  · split
    swap; · exact pure _ _ _
    refine ite ((run z m _ (Busy.reach ..)).bind (a' := 1) (b' := 2 * p.N + 3) fun _ => ?_)
      (ite ((ideal _ 0).bind fun _ => (run z m _ ((Busy.sharing ..).bind fun _ => Calls.map (.ite (Busy.tagsOn ..) (.pure _ _)))).bind
        (a'' := 0) (b'' := 2 + p.N * 2) fun _ => pure _ 0 0) (pure _ _ _))
    split
    swap; · exact pure _ _ _
    exact (ideal _ 0).bind (a' := 0) (b' := 2 * p.N + 3) fun _ => (run z _ _ ((Busy.sharing ..).bind fun _ => (Busy.wrapped ..).bind fun _ =>
      Calls.map (Busy.signGifts ..))).bind fun _ => pure _ 0 0
  · refine (sh _ _ _ (a := 1) (b := 0) fun _ => ?_).mono
    split; exacts [ite (pure _ _ _) (ite (pure _ _ _) ((ideal _ 0).bind fun _ => pure _ 0 0)), pure _ _ _]
  iterate 7 exact (sh _ _ _ (a := 1) (b := 0) fun _ => ite (ideal _ _).map (pure _ _ _)).mono
  exact (sh _ _ _ (a := 1) (b := 0) fun _ => pure _ _ _).mono
end Load
end Gyre.Records.Typed.Lifted
