import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Statement.EngineShared
open Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.Parts.Shapes
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Parts.Layouts
open Moulin.Engine (Move Code After Face Mid Top Mode World M Task Rules)
open Moulin.Engine (inTop family elt draws)
open MoulinUnaided.Engine.Shared (Naming noStr simulator)
open Moulin.Base
open _root_.Common (Layer Nothing)
open Common.Hop (lower)
open Shared.Gauss.Core (calls_map)
open Moulin.Proof.Chain (spends_any)
open Common.Hop.Pass (weigh_bind)
variable {β α : Type} {n : ℕ} {E : Moulin.Engine.Setup} {F : Face E} {e : Moulin.Engine.Top F → Bool} {o : F.Q → Bool} (ν : Naming E)

attribute [local irreducible] family elt Moulin.Engine.below
theorem cnt_planting (hd : ∀ x l, e (.draw x l) = false) : Cnt e (trapdoors ν : Mid F _) 0 := by
  unfold trapdoors
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
attribute [local irreducible] crs trapdoors
theorem cnt_on (hd : ∀ x l, e (.draw x l) = false) (hb : ∀ v x, Cnt e (inTop F (F.box v x)) n) (ρ : Rules E) (S : Moulin.Engine.Task E → Crs E)
    {μ : Mode F} (hg : ∀ w i a v, Cnt e (μ.pass w i a v) n) (x : Move F) (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n)
    (w : World E) : Cnt e (Engine.Shared.answer ρ S μ x w) n := by
  cases x
  case coin => exact .ite trivial (cnt_answer hd hb ρ noStr hg _ hx w)
  case start j t => exact cnt_answer hd hb ρ (S t) hg _ hx w
  all_goals exact cnt_answer hd hb ρ noStr hg _ hx w
theorem answer_base (ρ : Rules E) (S : Moulin.Engine.Task E → Crs E) (μ : Mode F) (y : F.Q) (w : World E) :
    Engine.Shared.answer ρ S μ (.base y) w = Moulin.Engine.answer ρ noStr μ (.base y) w := rfl
theorem gate_text (he : ∀ v x, (e (.enter v x)).toNat ≤ n) (ρ : Rules E) (w i a v) :
    Cnt e ((Engine.Shared.real ρ : Mode F).pass w i a v) n := gate_real he ρ _ w i a v
theorem gate_mixed (hb : ∀ v x, Cnt e (inTop F (F.box v x)) n) (he : ∀ v x, (e (.enter v x)).toNat ≤ n) (ρ : Rules E)
    (S : Moulin.Engine.Task E → Crs E) (π j own back) (w i a v) : Cnt e ((Engine.Shared.hybrid ρ S π j own back : Mode F).pass w i a v) n := by
  simp only [Engine.Shared.hybrid]
  split_ifs
  · unfold World.finalCall
    split
    · split
      exacts [hb _ _, trivial]
    · trivial
  · exact gate_text he ρ w i a v

theorem reads (h : Open F o) (ρ : Rules E) : (Engine.Shared.simulator (F := F) (α := α) ν ρ).Reads (Move.isOra o) o (fun _ => ())
    (fun _ => forward) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with y | _ | _ | _ | _ | _ | _ <;> try cases hx
  · simp only [Engine.Shared.simulator, answer_base, Moulin.Engine.answer]
    rw [if_pos (h.outer y hx)]; rfl
  · exact ⟨hx, le_rfl, fun _ => trivial⟩
theorem steps (h : Open F o) (ρ : Rules E) (d : F.Q ⊕ Empty → Bool) (hd : ∀ y, ¬ o y → (d (.inl y)).toNat ≤ n) :
    (Engine.Shared.simulator (F := F) (α := α) ν ρ).Steps (Move.isOra o) d (fun _ => True) n := by
  let e : Moulin.Engine.Top F → Bool := fun | .base y => d (.inl y) | _ => false
  have out {β : Type} {p : Mid F β} {j} (h : Cnt e p j) : Law.Calls d (inIdeal p) j :=
    (one_mul j) ▸ via_calls (k := 1) (fun
      | .base y => calls_call _ (by simp [e]) | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  refine ⟨fun i => spends_any (Law.calls_mono (out (cnt_string.bind (m := 0) fun _ =>
    (cnt_planting ν fun _ _ => rfl).bind (m := 0) fun _ => trivial)) (Nat.zero_le _)),
    fun x t hx _ => spends_any (out (.map _ (cnt_on (fun _ _ => rfl) (h.box e n hd) ρ _
      (gate_mixed (h.box e n hd) (fun _ _ => Nat.zero_le _) ρ _ _ _ _ _) x (fun y h => hd y (by subst h; exact hx)) _))),
    fun _ _ _ => trivial⟩
theorem leads (h : Open F o) (ρ : Rules E) (j) : ShapedAbove (Engine.Shared.simulator (F := F) (α := α) ν ρ) (Move.isOra o) o
    (fun _ => ()) (fun _ => True) id 0 1 j False :=
  ⟨_, _, reads ν h ρ, steps ν h ρ _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
    steps ν h ρ _ fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩

variable {K : After F α} {w : ℕ} {φ : K.σ → ℕ} (hK : Layouts.Small K o w φ)
include hK
omit hK in
theorem after_planting {f : Trapdoor ν.N → β × Mode F} (h : ∀ π, Lean (f π).2) :
    Law.Spends asks (ofCoins ((trapdoors ν : Mid F _) >>= fun π => pure (f π))) 0 fun y _ => Lean y.2 := by
  erw [ofCoins_bind]
  exact Law.spends_bind.2 (Law.spends_of_calls (cnt_planting ν fun _ _ => rfl) le_rfl fun π _ _ => h π)
end MoulinUnaided.Whole.Parts.Shapes
