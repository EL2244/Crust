import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Proof.Tamper.Counts
open Common.Hop
/-! # After influenced keys: the calls of the layers below the ideal signer -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Layer)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_map costs_call)
open Graupel.Falls.Signer (costs_run costs_all pays_core pays_inner rate_le le_rate calls_steps steps_fewer)
open Graupel.Tamper (passing profile_late steps_late leaves_passing)

/-- A layer that passes the change on pays the weight g of a change for it. -/
theorem pays_passing {I Q α I' Q' α' Δ : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o no lost} {u : Q → ℕ}
    {u' : Q' → ℕ} {e a b : ℕ} (h : Pays L u' e u a b) (g : ℕ) : Pays (passing L o no lost (id : Δ → Δ) fun _ s => pure s)
      (Sum.elim u' fun _ => g) e (Sum.elim u fun _ => g) a b :=
  Tamper.pays_late (L := Tamper.wider L Δ) ⟨fun i => Tamper.costs_widen (h.first i), fun x s => Tamper.costs_widen (h.host x s),
    fun y s => Tamper.costs_widen (h.last y s)⟩ fun _ _ => ⟨le_rfl, fun _ => trivial⟩
variable {S : Source} (D : Drift S) (rel : Bool) (d s g e : ℕ)
theorem pays_toCore (l : e ≤ d) :
    Pays (toCore D) (Sum.elim (Signer.Call.rate d s g) fun _ => g) e (rate (Signer.Call.rate d s g) g) 0 0 := by
  have p := pays_core caps engine d s g e l
  refine ⟨fun i => costs_map (costs_map (Tamper.costs_widen (p.first i))), ?_, ?_⟩
  · have early (b x) (t : (Bodies × Option S.Choice) × _) : Whole.Costs (sided (Sum.elim (Signer.Call.rate d s g) fun _ => g) e)
        ((toCore D).host (.inl (.inl x)) (.inl (b, t))) (x.rate d s g) := by
      refine costs_map ?_
      unfold oracles; split_ifs
      exacts [costs_map (Tamper.costs_widen (p.host x t.2)), trivial]
    rintro ((x | y) | c) (⟨_ | _, ⟨h, _ | c'⟩, t⟩ | t)
    exacts [early .., early .., early .., early .., costs_map (Tamper.costs_widen (p.host x t.2)), trivial, trivial, trivial,
      ⟨le_rfl, fun _ => trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial]
  · rintro y (_ | ⟨_ | _, t⟩) <;> trivial
theorem pays_toInner (l : e ≤ d) : Pays (toInner D) (Sum.elim (Signer.Call.rate d s g) fun _ => g) e
    (Sum.elim (Signer.Call.rate d s g) fun _ => g) 0 0 := pays_passing (pays_inner caps d s g e l) g
theorem pays_toStatic (k : ℕ) : Pays (toStatic D) (Sum.elim (byMark Sign.Call.isOra d g) fun _ => k) e
    (Sum.elim (Signer.Call.rate d s (g + d)) fun _ => k) 0 0 := pays_passing (Signer.pays_late caps engine d s g e) k
variable {D} {B : Caller S} {n : ℕ}
theorem staged_le {C Δ Z γ : Type} (x : (Signer.Call Z γ ⊕ Δ) ⊕ C) : rate (Signer.Call.rate 1 1 1) 1 x ≤ 1 := by
  rcases x with (x | _) | _; exacts [rate_le x, le_rfl, le_rfl]
theorem named_le {Δ Z γ : Type} (x : Signer.Call Z γ ⊕ Δ) : Sum.elim (Signer.Call.rate 1 1 1) (fun _ => 1) x ≤ 1 := by
  rcases x with x | _; exacts [rate_le x, le_rfl]
theorem le_named {Δ Z γ : Type} (x : Signer.Call Z γ ⊕ Δ) : true.toNat ≤ Sum.elim (Signer.Call.rate 1 1 1) (fun _ => 1) x := by
  rcases x with x | _; exacts [le_rate x, le_rfl]
theorem calls_tableless (b : ∀ i, Asks (B i) n) (i) : Asks (tableless D B i) n := by
  simpa only [zero_add, add_zero, tableless] using
    (costs_run (pays_toCore D 1 1 1 0 zero_le_one) (fun i => costs_all (b i) staged_le) i).calls le_named
theorem calls_toInner {X} (b : ∀ i, Asks (X i) n) (i) : Asks ((toInner D).run X i) n := by
  simpa only [zero_add, add_zero] using
    (costs_run (pays_toInner D 1 1 1 0 zero_le_one) (fun i => costs_all (b i) named_le) i).calls le_named
/-- Each call costs at most one oracle call below the layer toStatic. -/
theorem calls_toStatic {X} (b : ∀ i, Asks (X i) n) (i) : Law.Calls (onBelow Sign.Call.isOra) ((toStatic D).run X i) n := by
  simpa only [zero_add, add_zero] using (costs_run (pays_toStatic D 1 1 0 0 1)
    (fun i => costs_all (b i) named_le) i).calls (c := onBelow Sign.Call.isOra) fun
      | .inl x => by show x.isOra.toNat ≤ byMark _ 1 0 x; unfold byMark; cases x.isOra <;> rfl
      | .inr _ => zero_le_one
attribute [local irreducible] Leaves in
theorem hinted_toStatic (few : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toStatic D).run (freshBlocks D B) i) := by
  have none : Key.Hinted none := nofun
  have a (i) : Leaves Key.Hinted (tableless D B i) := by
    refine Key.leaves_run _ few (fun o t h => ?_) i
    rcases t with _ | ⟨_ | _, t⟩ <;> unfold Leaves
    exacts [none, none, h]
  have b (i) : Leaves Key.Hinted (freshBlocks D B i) := by
    refine leaves_passing (fun _ _ h => ?_) none a i; unfold Leaves; exact h
  refine leaves_passing (fun _ _ h => ?_) none b i; unfold Leaves; exact h

/-! ## What the named solvers ask of their problems -/
/-- A forger whose state moves at the change keeps its count. -/
theorem calls_moved {I Q α I' Q' α' Δ : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o no lost c Inv} {k n : ℕ}
    (pr : L.Profile o (fun _ => true) c) (hc : c 1 < 2 * 1) (st : L.Steps o (onBelow fun _ => true) Inv k) (mv : Δ → L.σ → L.σ)
    (keep : ∀ d s, Inv s → Inv (mv d s)) {A} (cost : ∀ i, Whole.Costs (byMark (onBelow o) 1 k) (A i) n) (i) :
    Asks ((Tamper.late L o no lost fun d s => pure (true, mv d s)).run A i) (k + (n + k)) :=
  calls_steps (profile_late pr) hc (steps_late st keep) cost i
variable (D B)
theorem asks_lock (m : Fin 5) : Asks ((Centre.reduction (Sign.setup caps engine) m).run
    ((toLock rel D).run (freshBlocks D B)) ()) (2 ^ 60 * 768 * 64) := Signer.asks_centre _ m _
attribute [local irreducible] Law.Calls Whole.Costs in
/-- The forger calls the hash once for an oracle call, never for a string, and at most 35 times for any other call. -/
theorem asks_forger (b : ∀ i, Whole.Costs (rate (Signer.Call.rate 1 0 35) 35) (B i) n) (x) :
    Asks ((toForger rel D).run ((toStatic D).run (freshBlocks D B)) x) (n + 68) := by
  have low (i) : Whole.Costs (byMark (onBelow Sign.Call.isOra) 1 34) ((toStatic D).run (freshBlocks D B) i) n := by
    have := costs_run (pays_toStatic D 1 0 34 0 35)
      (costs_run (pays_toInner D 1 0 35 0 zero_le_one) (costs_run (pays_toCore D 1 0 35 0 zero_le_one) b)) i
    simp only [zero_add, add_zero] at this
    exact this.weaken (fun | .inl _ => le_rfl | .inr _ => (by decide : 34 ≤ 35)) le_rfl
  generalize (toStatic D).run (freshBlocks D B) = X at low
  have e : 34 + (n + 34) = n + 68 := by omega
  cases rel
  · exact e ▸ calls_moved (L := Graupel.toForger caps engine) (Solver.shaped_profile forger_shaped) (by decide)
      (steps_fewer forger_shaped.2 (by omega)) (fun d s => ({ s.1 with r := fun k => s.1.r k + D.offset d k }, s.2)) (fun _ _ i => i) low x
  · exact e ▸ calls_moved (L := LastMessage.toForger caps engine) (Solver.shaped_profile (LastMessage.forger_shaped caps engine)) (by decide)
      (steps_fewer (LastMessage.forger_shaped caps engine).2 le_rfl)
      (fun d s => ({ s.1 with r := fun k => s.1.r k + D.offset d k }, s.2)) (fun _ _ i => i) low x
end Graupel.Adaptive.After
