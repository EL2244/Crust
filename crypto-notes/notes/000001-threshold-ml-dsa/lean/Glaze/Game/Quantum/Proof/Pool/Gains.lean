import Glaze.Game.Quantum.Proof.Pool.Ends
import Glaze.Game.Quantum.Proof.Sessions.Owns
import Glaze.Game.Quantum.Proof.Sessions.Lifts
/-! # The pool against quantum calls: the gains of the adversary over the check -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum
open Finset hiding image
open Sess (Costs)
open Hybrid.Count
namespace Clerked

/-- Gains pass to the program whose private oracles are drawn aside. -/
theorem bounds_aside {I Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Q → Bool}
    {A : I → Prog (Q ⊕ Z) (Two R V) α} {v : Gains} (h : v.Bounds (Sum.elim o fun _ => true) A) :
    (v.under (max · 1) 0).Bounds o fun i => aside ν (A i) := by
  let L : Layer I (Two R V) α I R α := ⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩
  have e : L.run A = fun i => aside ν (A i) := funext fun i => by
    simp only [Layer.run, L, pure_bind, serve_still, via_self, bind_map_left, bind_pure]
  rw [← e]
  refine Pass.bounds_layer (L := L) () (fun x s hx => ⟨call x, rfl, fun k => ?_⟩) (Sessions.own_of_costs (a := 0) (n := 0) (e := 0) (wt := fun _ => 0)
    (fun _ => Costs.pure) (fun x s hx => Costs.map (Costs.call ?_)) (fun _ _ => Costs.pure) fun _ => Costs.free _) h
  · cases x
    exacts [⟨hx, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
  · cases x
    exacts [by simpa using hx, le_rfl]
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
/-- The code of the simulator. -/
def realizer : _root_.Quantum.Code ((types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State)) (Move.Reply (S := scheme₂ Γ)) α (Handed Γ)
    (Move.Reply (S := scheme Γ)) α where
  σ := Public × Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ
  first x := pure ((x.1, fun i => (x.2 i).map (·, fun _ => none)), x.1.1, ⟨x.1, C.toList.map .corrupt⟩, fun i =>
    ((x.1.1, {}, { key := ⟨0, 0⟩, pair l := if l ∈ C then (x.2 l).elim 0 (·.2.2.pair i) else 0 }), fun _ => none), {})
  host x s := (fun r => (r.1, s.1, r.2)) <$> standing C Qa Qs Qr s.1 x s.2
  last a _ := pure a
theorem run_realizer (A : Adversary (scheme₂ Γ) α) : (plain (realizer C Qa Qs Qr)).run A = realize C Qa Qs Qr A := by
  refine (JointTest.Quantum.Proof.plain_run _ A).trans (funext fun ⟨pub, st⟩ => ?_)
  exact (Lifting.carried (standing C Qa Qs Qr) pub.1 _ _ fun (a : α) _ => pure a).symm
theorem costs_standing (row : Γ.ρ ∈ rows) (a b : ℕ) (k x g) :
    Costs (moveCost a b) (standing C Qa Qs Qr k x g) (rate a a 0 (2 ^ 16 * a + 2 * b) x) := paid_iff.1 <| by
  rcases x with (y | z | z) | _ | _ | _
  · exact map (below_paid ..)
  · cases z <;> exact map (below_paid ..)
  · exact map (below_paid ..)
  all_goals exact standing_paid C (rows_le row).1 (rows_le row).2 ..
theorem bounds_realize (row : Γ.ρ ∈ rows) {A : Adversary (scheme₂ Γ) α} {v : Gains} {n : ℕ} (h : v.Bounds passed A)
    (hA : ∀ x, Costs (rate 0 1 0 (2 ^ 16)) (A x) n) : (v.under id n).Bounds Move.isOracle (realize C Qa Qs Qr A) := by
  rw [← run_realizer]
  let k : Public := ((0, 0), 0)
  refine Pass.bounds_layer (L := plain (realizer C Qa Qs Qr)) (k, ⟨(k, 0), []⟩, fun _ => ((k, {}, { key := ⟨0, 0⟩, pair := 0 }), fun _ => none), {})
    (JointTest.Quantum.Proof.profile_plain fun x s hx => ?_) (Sessions.Paid.own_mono (Sessions.own_of_costs (a := 0) (e := 0)
      (fun _ => Costs.pure) (fun x s hx => ?_) (fun _ _ => Costs.pure) hA) (by omega)) h
  · rcases x with (y | z | z) | _ | _ | _
    · exact .inr ⟨.oracle (.inl y), id, rfl, rfl⟩
    · exact .inr ⟨.oracle (.inr z), id, rfl, rfl⟩
    all_goals cases hx
  · refine Costs.of_le (fun y => ?_) (Sessions.Paid.costs_via (p := 0) (((costs_standing C Qa Qs Qr row 1 0 s.1 x s.2).mono ?_).map))
    · rcases y with (_ | _ | _ | _) | _ <;> exact le_rfl
    · rcases x with (y | z | z) | _ | _ | _
      · exact absurd rfl hx
      · cases z <;> first | exact absurd rfl hx | exact le_rfl
      all_goals exact le_rfl
theorem signed_under {v : Gains} (h : Signed v) (c : ℕ → ℕ) (n : ℕ) : Signed (v.under c n) := fun _ _ => h _ _
theorem under_under (v : Gains) (c : ℕ → ℕ) (n : ℕ) : (v.under c 0).under id n = v.under c n := rfl
end Clerked
open Clerked

/-- The adversary over the check has the gains and the count of steps that the claim names. -/
theorem gained (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (Z : Type) (V : Z → Type) (ν) (𝒜 : Quantal (scheme₂ Γ) V) (q d h M : ℕ)
    (row : Γ.ρ ∈ rows) (cnt : 𝒜.Counts q d h M) :
    Gained { n with qM := 2 * M } (overCheck q d h M) (realize C n.Qa n.Qs Qr ((clerked C 𝒜).plays (both ν Mine₂.law))) := by
  have hN := (rows_le row).1
  rw [overCheck]
  refine ⟨signed_under (Sessions.signed_sharp _ _ _) _ _, ?_, fun x => ?_⟩
  · rw [← under_under]
    exact bounds_realize C n.Qa n.Qs Qr row (n := 2 ^ 17 * (M + 1)) (bounds_aside (both ν Mine₂.law)
      (Lifting.sharp_bounds (caps_clerked (C := C) hN cnt))) fun x => (costs_moves hN cnt _ 1 0 _ x).mono (by omega)
  · refine Costs.calls (Costs.of_le (c₂ := moveCost 0 1) (fun y => by cases y <;> exact le_rfl) (Costs.map
      (Costs.serve (costs_standing C _ _ _ row 0 1 _) ((costs_moves hN cnt _ 0 0 _ _).mono (by dsimp only; omega)) _)))

end Glaze.Game.Quantum.Pool
