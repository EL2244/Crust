import Glaze.Finer.Game.Statement.Wired
import Glaze.Finer.Game.Proof.Generated.AllViews
-- A copy of `Glaze.Game.Proof.Generated.WireClosedViews` for cells of 11 bits and more signers.
/-! # At most `R₀` views get a number, on signatures and a KEM

A step of a party runs one or two steps of its code over ideal channels, and it shows the message of the last one. So the invariant of that game holds here. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
namespace WireClosed
open Views
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop}

theorem passed {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {c : Prog Q R α} (h : Leaves P c)
    (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (c.via k) := by
  induction c with
  | ret a => exact h
  | draw l k' ih => exact fun b => ih b (h b)
  | ask x k' ih => exact seq fun r => ih r (h r)
/-- The input without signatures. -/
def bare (x : Command (types₅ Γ) ⊕ In₆ π) : Command (types₅ Γ) ⊕ In₅ Γ :=
  x.map id fun | .next es _ => .next es | .last _ => .last | .session a b => .session a b
/-- Two steps that start no run act as one, with the message of the second. -/
theorem twice {run : ℕ} {x x' : Command (types₅ Γ) ⊕ In₅ Γ} {s s' s'' : (scheme₅ Γ test).State} {y y' : Said₅ Γ} (n : ¬ Starts x) (n' : ¬ Starts x')
    (h : Step run x s y s') (h' : Step run x' s' y' s'') : Step run x s y' s'' := by
  have a := (h.1.resolve_left fun c => n c.1).2
  have b := (h'.1.resolve_left fun c => n' c.1).2
  exact ⟨.inr ⟨n, fun p => a.1 (b.1 p), fun o => ⟨a.1 (b.2 o).1, (b.2 o).2⟩⟩, fun k e => (h'.2 k e).trans (h.2 k e)⟩
theorem wired_steps (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (s : Inner₆ π test) :
    Leaves (fun r => Step run (bare x) s.1 r.1.1.1 r.2.1) (wired test i run x s) := by
  refine seq fun keys => ?_
  have inner (es sigs y z w) : Leaves (fun r => Step run y z r.1.1.1 r.1.2)
      (((scheme₅ Γ test).step i run y () z).serve (answering i keys es sigs) w) := served (steps i run y () z) _ _
  rcases x with t | y
  · cases t with
    | keygen c a =>
      exact branch (fun _ => seq fun _ => map_of (inner ..) fun _ h => h) fun _ => ⟨.inl ⟨trivial, id⟩, fun _ _ => rfl⟩
    | _ => exact map_of (inner ..) fun _ h => h
  · cases y with
    | next es sigs =>
      refine branch (fun _ => seq fun _ => bind_of (inner ..) fun r h => ?_) fun _ => seq fun _ => bind_of (inner ..) fun r h => ?_
      all_goals
        exact map_of (P := fun r : ((Said₅ Γ × _) × _) × _ => Step run (.inr (.next es)) s.1 r.1.1.1 r.1.2)
          (branch (fun _ => Views.within (inner ..) fun _ h' => twice (x' := .inr (.seal _)) id id h h') fun _ => h) fun _ h => h
    | last sigs =>
      refine bind_of (inner ..) fun r h => ?_
      dsimp only
      split
      exacts [seq fun _ => h, h]
    | session y z => exact map_of (inner ..) fun _ h => h

variable {O : Type} {RO : O → Type} {ora : (z : Hash₆ Γ) → Prog O RO (Hashes₆ Γ z)}
  {use : Party Γ.ρ → π.sig.SK × π.kem.DK → (x : Crypt π) → Prog O RO x.Ans} {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK}
  {R₀ Qa Qs Qr : ℕ} {i : Party Γ.ρ}
theorem unsigned_add (w : Log (schemeOn test ora use list)) (l run x y notes) :
    unsigned (w.add (.step l run x y notes)) = (unsigned w).add (.step l run (bare x) y.1 notes) := by
  rcases x with _ | _ | _ | _ <;> rfl
theorem answers (x : Move (schemeOn test ora use list)) (g : Config (schemeOn test ora use list))
    (h : Inv R₀ i (unsigned g.log) (g.state i).2.1) :
    Leaves (fun y => Inv R₀ i (unsigned y.2.log) (y.2.state i).2.1) ((modelOn test ora use list R₀ Qa Qs Qr).answer x g) := by
  rcases x with z | ⟨l, run, x⟩ | l | ⟨c, x⟩ <;> rw [Model.answer]
  · exact mapped fun _ => h
  · split
    swap
    · exact h
    rename_i ok
    refine seq fun c => bind_of (served (P := fun y => Step run (bare x) (g.state l).2.1 y.1.1.1 y.2.2.1)
      (map_of (passed (wired_steps l run x _) _) fun _ h => h) _ _) ?_
    rintro ⟨⟨⟨y, notes⟩, s⟩, z⟩ step
    show Inv R₀ i (unsigned (g.log.add (.step l run x y notes))) (@update _ _ (_) g.state l s i).2.1
    rw [unsigned_add]
    by_cases e : l = i
    · subst e
      simp only [update_self]
      refine h.own (fun start => ?_) step
      rcases x with (_ | _ | _ | _ | _) | _
      exacts [ok.2.1, start.elim, start.elim, start.elim, start.elim, start.elim]
    · rw [@update_of_ne _ _ (_) _ _ (Ne.symm e)]
      exact h.other e
  · split
    · rename_i c; exact c.1.elim
    · exact h
  · split
    exacts [mapped fun _ => h, h]
theorem plays {α : Type} {C : Finset (Party Γ.ρ)} (hi : i ∉ C) (A : Adversary (schemeOn test ora use list) α) :
    Leaves (fun y => #(numbered (unsigned y.2.log)) ≤ R₀) ((modelOn test ora use list R₀ Qa Qs Qr).play C A) := by
  have start : Inv (test := test) (binds := True) R₀ i (unsigned (ora := ora) (use := use) (list := list) ⟨(), C.toList.map .corrupt⟩)
      (fun _ => (none, {}), fun _ => none) := by
    refine ⟨by simpa [Log.Corrupt, unsigned] using hi, ?_, ∅, fun _ h => (not_pending h).elim, ?_⟩ <;>
      simp [starts, opens, unsigned, List.countP_map, List.filterMap_map, Function.comp_def, Views.opening]
  refine bind_of (P := fun y : _ × (_ → (schemeOn test ora use list).State) × _ => (y.2.1 i).2.1 = (fun _ => (none, {}), fun _ => none))
    (seq fun _ => seq fun _ => rfl) fun ⟨_, state, _⟩ e => ?_
  rw [← e] at start
  refine Views.within (Views.kept (I := fun g => Inv R₀ i (unsigned g.log) (g.state i).2.1) answers _ start) ?_
  exact fun y ⟨honest, cap, P, _, count⟩ => (numbered_le honest).trans (by omega)
end WireClosed

end Glaze.Game.Generated
