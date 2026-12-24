import Ml87.Glaze.SmallPool.Proof.Session.Below
-- At the constants of ML-DSA-87.
/-! # Hosts that draw as the machines do

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Moulin.Engine (Setup Face Mode World Crs Top Mid)
attribute [local irreducible] Prog.Same

/-! ## The calls of `couple` -/
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {E : Type} {r : ℕ} {s : Crs (setup Γ C)}
theorem couple_calls {c : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ → Bool} {k : ℕ} (act : ∀ x, (∀ c, x ≠ .pass c) → c (.inl (.inl x)) = false)
    (one : ∀ y, (∀ id u, y ≠ .inr (.finish id u)) → (c y).toNat ≤ k) (x z) : Law.Calls c (couple r s x z) (3 * k) := by
  rcases x with x | y
  · let d : Act (setup Γ C) ⊕ Seat Γ C → Bool | .inl (.pass _) | .inr _ => true | _ => false
    have carry : Law.Calls d (forward s x z.1) 1 := by
      cases x with
      | crs => trivial
      | start | coin | pass => exact Law.calls_map.2 (Hop.calls_one _)
      | reply c x held =>
        refine ⟨Nat.zero_le _, fun l => ?_⟩
        show Law.Calls d (Option.elim _ _ _) 1
        cases l[c]? with
        | none => trivial
        | some a => exact Hop.calls_ite trivial (Law.calls_map.2 (Hop.calls_one _))
      | seat id c =>
        refine ⟨Nat.zero_le _, fun l => ?_⟩
        show Law.Calls d (Option.elim _ _ _) 1
        cases l[c]? with
        | none => trivial
        | some a => exact Hop.calls_ite (Law.calls_map.2 (Hop.calls_one _)) trivial
    refine Law.calls_map.2 (mul_one (3 * k) ▸ Hop.calls_via carry fun y => ?_)
    rcases y with y | y
    · refine Hop.calls_call _ ?_
      cases y with
      | pass => exact (one _ fun _ _ e => by cases e).trans (by simp only [d, Bool.toNat_true]; omega)
      | _ => rw [act _ fun _ e => by cases e]; exact Nat.zero_le _
    · refine Hop.calls_le (n := k) (m := k + k) ?_ (fun _ => Hop.calls_add (Hop.calls_call _ (one _ fun _ _ e => by cases e)) fun _ => Hop.calls_call _ (one _ fun _ _ e => by cases e))
        (by simp only [d, Bool.toNat_true]; omega)
      cases (Moulin.Engine.honest y.2.2.2.old).head?
      exacts [trivial, Hop.calls_call _ (one _ fun _ _ e => by cases e)]
  · refine Hop.calls_le (n := k) (m := 0) (Hop.calls_call _ (one _ fun _ _ e => by cases e)) (fun seen => ?_) (by omega)
    have fold (n G) (q : List (Run Γ)) : ∀ kept, Law.Calls c (q.foldlM (fun kept x => do
        let m : Moulin.Engine.Seen _ ← call (R := Both Γ C) (.inl (.inl (feed n x)))
        pure (if x matches .open .. then m.map (linksIn ·.1.vals G) else kept)) kept) 0 := by
      induction q with
      | nil => exact fun _ => trivial
      | cons x q ih => exact fun _ => Hop.calls_add (n := 0) (m := 0) (Hop.calls_add (n := 0) (m := 0) (Hop.calls_call _ (by rw [act _ fun _ e => by cases e]; rfl)) fun _ => trivial) ih
    generalize (do pure (← seen, ← z.1.seat y) : Option _) = o
    cases o
    exacts [trivial, Hop.calls_add (n := 0) (m := 0) (fold ..) fun _ => trivial]
theorem couple_never (x z) : Law.Calls finishes (couple r s x z) 0 :=
  couple_calls (k := 0) (fun _ _ => rfl) (fun y h => by rcases y with _ | y; exacts [le_rfl, by cases y <;> first | exact le_rfl | exact absurd rfl (h _ _)]) x z
variable {μ : Mode (bare (setup Γ C))} {pass hint}
theorem beneath_sane (x) (u : World (setup Γ C) × E × Pools Γ) (h : u.1.Sane (rules r)) : ∀ y ∈ (beneath r s μ pass hint x u).support, y.2.1.Sane (rules r) := by
  intro y hy
  rcases x with (x | x) | x
  · exact h.moves (moves_acted hy)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact h
theorem joint_sane (x z) {w} (l : E × Pools Γ) (h : w.Sane (rules r)) : ∀ y ∈ (joint r s μ pass hint x z w l).support, y.2.2.1.Sane (rules r) := fun y hy =>
  lawWith_inv (Inv := fun u : World (setup Γ C) × E × Pools Γ => u.1.Sane (rules r)) beneath_sane (couple r s x z) (s := (w, l)) h ((y.1, y.2.1), y.2.2)
    (by rw [law_couple]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
/-- `couple` beside a host that draws as `beneath` does. -/
theorem couple_hosted {O Y : Type} {RO : O → Type} {k : (q : (Act (setup Γ C) ⊕ Seat Γ C) ⊕ Late.Net Γ) → Y → Prog O RO (Both Γ C q × Y)} (φ : World (setup Γ C) × E × Pools Γ → Y)
    (e : ∀ q u, finishes q = false → u.1.Sane (rules r) → (k q (φ u)).Same ((fun y => (y.1, φ y.2)) <$> sample (beneath r s μ pass hint q u))) (x z) {w} (l) (h : w.Sane (rules r)) :
    ((couple r s x z).serve k (φ (w, l))).Same ((fun y => ((y.1, y.2.1), φ y.2.2)) <$> sample (joint r s μ pass hint x z w l)) := by
  refine (serve_law_on φ e beneath_sane (couple_never x z) h).trans ?_
  rw [law_couple]
  exact (mapped _ (fun y : _ × _ × _ => ((y.1, y.2.1), y.2.2)) fun y => (y.1, φ y.2)).symm

end Glaze.Game.Joined.OnEngine.Squares
