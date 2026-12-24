import Graupel.Adaptive.Whole.Proof.SignLabel
import Graupel.Adaptive.Whole.Proof.SignLock
import Graupel.Adaptive.Whole.Proof.SignRows
import Graupel.Adaptive.Whole.Proof.SumPlan
open Common.Hop
/-! # Graupel under adaptive corruption: the calls of the layers below the ideal signer -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Layer Sends onBelow)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_map costs_serve costs_call costs_of_calls)

section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {A : I → Prog Q R α}
  {w : Q → ℕ} {w' : Q' → ℕ} {e a b n : ℕ}
/-- The weight of all calls that a caller makes through a layer. -/
theorem costs_run (h : Pays L w' e w a b) (c : ∀ i, Whole.Costs w (A i) n) (i) : Whole.Costs w' (L.run A i) (a + (n + b)) := by
  refine costs_map (costs_serve (w := sided w' e) (fun x T => ?_)
    (costs_add (h.first i) fun y => costs_add (costs_serve h.host (c y.1) y.2) fun r => h.last r.1 r.2) _)
  rcases x with x | z
  · exact costs_map (costs_call x le_rfl)
  · simp only [keeps]
    split
    exacts [trivial, fun _ _ => trivial]
theorem costs_all {p : Prog Q R α} (h : Law.Calls (fun _ => true) p n) (l : ∀ x, w x ≤ 1) : Whole.Costs w p n :=
  (costs_of_calls (d := 1) h l).mono (one_mul n).le
theorem costs_none {p : Prog Q R α} (h : Law.Calls (fun _ => true) p 0) : Whole.Costs w p n := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact absurd h.1 (by simp)
theorem spends_fewer {c c' : Q → Bool} (l : ∀ x, c x → c' x) {p : Prog Q R α} {P : α → Prop} {m : ℕ}
    (h : Law.Spends c' p n fun y _ => P y) (le : n ≤ m) : Law.Spends c p m fun y _ => P y := by
  induction p generalizing n m with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb) le
  | ask x f ih =>
    have e : (c x).toNat ≤ (c' x).toNat := by have := l x; revert this; cases c x <;> cases c' x <;> simp
    exact ⟨by have := h.1; omega, fun r => ih r (h.2 r) (by omega)⟩
theorem steps_fewer {o : Q → Bool} {o' : Q' → Bool} {Inv k k'} (h : L.Steps o (Sum.elim o' fun _ => true) Inv k) (l : k ≤ k') :
    L.Steps o (onBelow o') Inv k' :=
  have few : ∀ y : Q' ⊕ L.Z, onBelow o' y = true → Sum.elim o' (fun _ => true) y = true := by rintro (_ | _) <;> simp
  ⟨fun i => spends_fewer few (h.first i) l, fun x s hx v => spends_fewer few (h.host x s hx v) l,
    fun a s v => Law.calls_mono (calls_fewer few (h.last a s v)) l⟩
/-- A layer that answers an oracle call by at most one call below, and makes at most k calls in each other step. -/
theorem calls_steps {o : Q → Bool} {o' d : Q' → Bool} {c Inv} {k j : ℕ} (h : L.Profile o o' c) (hj : c j < 2 * j)
    (st : L.Steps o (onBelow d) Inv k) (cost : ∀ i, Whole.Costs (byMark o 1 k) (A i) n) (i) :
    Law.Calls d (L.run A i) (k + (n + k)) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, Inv s → Whole.Costs (byMark o 1 k) p n →
      Law.Calls (onBelow d) ((p.serve L.host s).bind fun r => L.last r.1 r.2) (n + k) := by
    induction p with
    | ret b => exact fun s n v _ => Law.calls_mono (st.last b s v) (Nat.le_add_left ..)
    | draw p f ih => exact fun s n v c b hb => ih b s n v (c b hb)
    | ask x f ih =>
      intro s n v ⟨c1, c2⟩
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      by_cases hx : o x
      · obtain ⟨g, e, u⟩ := h x s hx
        rw [byMark, if_pos hx] at c1 c2
        rw [e, Law.spends_map]
        have one : Law.Calls (onBelow d) g 1 :=
          calls_fewer (fun y hy => by rcases y with y | y <;> simp_all [onBelow]) (Solver.weigh_below (b := 1) (u j) (by omega))
        exact Law.spends_of_calls one (by omega) fun r m l => Law.calls_mono (ih r s (n - 1) v (c2 r)) (by omega)
      · rw [byMark, if_neg hx] at c1 c2
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c1
        rw [add_assoc]
        exact ((st.host x s hx v).add (m + k)).imp fun r _ ⟨_, u, e⟩ => Law.calls_mono (ih r.1 r.2 _ u (c2 r.1)) (by omega)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (((st.first i).add (n + k)).imp
    fun y _ ⟨_, u, e⟩ => Law.calls_mono (all _ _ _ u (cost y.1)) (by omega)))) _
end

variable (C : Caps) (E : Engine) (d s g e : ℕ)
/-- The layer toCore sends each call below unchanged, or answers it from its own oracle. -/
theorem pays_core (l : e ≤ d) : Pays (toCore C E) (Call.rate d s g) e (Call.rate d s g) 0 0 := by
  refine ⟨fun _ _ _ => trivial, fun x P => ?_, fun _ _ => trivial⟩
  rcases x with (z | z) | x | x | x | x | x
  case ora.inr =>
    refine costs_map ?_
    rcases z with z | z | z <;> unfold Sign.Plant.read <;> dsimp only <;> split_ifs <;>
      first | trivial | exact ⟨l, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- So does the layer toInner. -/
theorem pays_inner (l : e ≤ d) : Pays (toInner C) (Call.rate d s g) e (Call.rate d s g) 0 0 := by
  refine ⟨fun _ => trivial, fun x T => ?_, fun _ _ => trivial⟩
  rcases x with (z | z) | x | x | x | x | x
  case ora.inr =>
    refine costs_map ?_
    unfold Sign.Marks.read; cases T z
    exacts [⟨l, fun _ => trivial⟩, trivial]
  case more =>
    refine ⟨le_rfl, fun r => ?_⟩
    cases r
    · trivial
    · exact costs_map (costs_none (Law.calls_mono (Sign.calls_rewrite (d := 0) (make := (·, ()) <$> sample (unif Streams))
        (fun _ _ => trivial) x T) (by simp)))
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- Below the layer late, seal and string cost nothing, and the lock costs one message and one oracle call. -/
theorem pays_late : Pays (late C E) (byMark Sign.Call.isOra d g) e (Call.rate d s (g + d)) 0 0 := by
  refine ⟨fun _ => trivial, fun x t => ?_, fun _ _ => trivial⟩
  rcases x with ((y | ⟨τ, j, sd⟩) | z) | x | x | ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [late]
    split
    · split
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.le_add_right .., fun _ => trivial⟩
  · exact ⟨Nat.le_add_right .., fun _ => trivial⟩
  · simp only [late]
    split
    exacts [fun _ _ => trivial, trivial]
  · simp only [late]
    split
    · split
      exacts [fun _ _ => trivial, trivial]
    · trivial
  · simp only [late]
    split
    · split
      · refine ⟨Nat.le_add_right .., fun y => ?_⟩
        beta_reduce
        split
        · exact fun _ _ => trivial
        · exact ⟨(Nat.add_sub_cancel_left ..).ge, fun _ _ _ _ _ => trivial⟩
      · trivial
    · trivial

/-! ## Counts for a caller with n calls of any kind -/
variable {C E} {n : ℕ}
theorem rate_le {Z γ : Type} (x : Call Z γ) : x.rate 1 1 1 ≤ 1 := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl
theorem le_rate {Z γ : Type} (x : Call Z γ) : true.toNat ≤ x.rate 1 1 1 := by rcases x with _ | _ | _ | _ | _ | _ <;> rfl
theorem calls_core {B} (b : ∀ i, Asks (B i) n) (i) : Asks ((toCore C E).run B i) n := by
  simpa only [zero_add, add_zero] using (costs_run (pays_core C E 1 1 1 0 zero_le_one) (fun i => costs_all (b i) rate_le) i).calls le_rate
theorem calls_inner {B} (b : ∀ i, Asks (B i) n) (i) : Asks ((toInner C).run B i) n := by
  simpa only [zero_add, add_zero] using (costs_run (pays_inner C 1 1 1 0 zero_le_one) (fun i => costs_all (b i) rate_le) i).calls le_rate
/-- Each call costs at most one oracle call below the layer late. -/
theorem calls_late {B} (b : ∀ i, Asks (B i) n) (i) : Law.Calls Sign.Call.isOra ((late C E).run B i) n := by
  simpa only [zero_add, add_zero] using (costs_run (pays_late C E 1 1 0 0) (fun i => costs_all (b i) rate_le) i).calls
    fun x => by unfold byMark; cases x.isOra <;> rfl
theorem calls_ora {Z γ ρ α : Type} {V : Z → Type} {p : Prog (Call Z γ) (Call.Reply C V ρ) α} (b : Asks p n) :
    Law.Calls Call.isOra p n := calls_fewer (fun _ _ => rfl) b

/-! ## What the named solvers ask of their problems -/
variable (rel : Bool) (B : Caller)
theorem asks_blocks : Asks ((toBlocks caps engine rel).run (tableless B) ()) (2 ^ 64) := blocks_sends caps engine rel _ ()
theorem asks_centre (S : Lock.Setting) (m : Fin 5) (X : Hop.Caller (Centre.Call.Reply S)) :
    Asks ((Centre.reduction S m).run X ()) (S.cap * 768 * 64) := by
  refine Law.calls_mono ((centre_cost.1 S m).2.2 X ()) ?_
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (centre_cost.2.1 m))
theorem asks_lock (m : Fin 5) : Asks ((Centre.reduction (Sign.setup caps engine) m).run
    ((toLock caps engine rel).run (freshBlocks B)) ()) (2 ^ 60 * 768 * 64) := asks_centre _ m _
attribute [local irreducible] Law.Calls Whole.Costs in
/-- The forger calls the hash once for an oracle call, never for a string, and at most 35 times for any other call. -/
theorem asks_forger (b : ∀ i, Whole.Costs (Call.rate 1 0 35) (B i) n) (x) :
    Asks ((toForger rel).run ((late caps engine).run (freshBlocks B)) x) (n + 68) := by
  have low (i) : Whole.Costs (byMark Sign.Call.isOra 1 34) ((late caps engine).run (freshBlocks B) i) n := by
    simpa only [zero_add, add_zero, freshBlocks, tableless] using costs_run (pays_late caps engine 1 0 34 0) (costs_run (pays_inner caps 1 0 35 0 zero_le_one)
      (costs_run (pays_core caps engine 1 0 35 0 zero_le_one) b)) i
  generalize (late caps engine).run (freshBlocks B) = X at low
  have e : 34 + (n + 34) = n + 68 := by omega
  cases rel
  · exact e ▸ calls_steps (L := Graupel.toForger caps engine) (j := 1) (Solver.shaped_profile forger_shaped) (by decide)
      (steps_fewer forger_shaped.2 (by omega)) low x
  · exact e ▸ calls_steps (L := LastMessage.toForger caps engine) (j := 1)
      (Solver.shaped_profile (LastMessage.forger_shaped caps engine)) (by decide)
      (steps_fewer (LastMessage.forger_shaped caps engine).2 le_rfl) low x
end Graupel.Falls.Signer
