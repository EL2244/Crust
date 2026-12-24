import Glaze.Game.Quantum.Proof.Pool.ClerkCounts
import Quantum.Lift.Proof.Mixture
/-! # The pool against quantum calls: queries and measurements of the clerk, and the games on tables -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Finset hiding image
open Sess (Costs)
namespace Clerked
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {u v : ℕ}
/-- The weights: `u` for a query of the database and `v` for a measurement. -/
def toll {Q : Type} (u v : ℕ) : Call (Cell₂ Γ) (Label Γ × Dig) Q → ℕ | .hash _ => u | .extract _ => v | .other _ => 0
theorem toll_inside {p : Deep₂ Γ α} {n} (h : Costs (toll u v) p n) : Costs (toll u v) (inside (V := V) p) n :=
  h.via fun x => by cases x <;> exact Costs.call le_rfl
theorem toll_mine (z : Mine₂ Γ) : Costs (toll u v) (inside (V := V) (mine₂ z)) 0 := toll_inside (Costs.call le_rfl)
theorem toll_commitment (s : Lists Γ) (h x salt) : Costs (toll u v) (inside (V := V) (s.commitment h x salt)) u :=
  toll_inside (Costs.elim (Costs.call le_rfl) fun _ => Costs.ite Costs.pure (Costs.call le_rfl))
theorem toll_find (s : Lists Γ) (h cm) : Costs (toll u v) (inside (V := V) (s.find h cm)) v :=
  toll_inside (Costs.ite Costs.pure (Costs.map (Costs.call le_rfl)))
theorem toll_outside (x : Move (scheme₂ Γ)) : Costs (toll u v) (outside (V := V) x) 0 := Costs.call le_rfl
theorem toll_given (z : Ora₂ Γ) : Costs (toll u v) (given₂ (V := V) z) 0 := Costs.call le_rfl
theorem toll_excess (z : Ora₂ Γ) [Sub z.Ans] : Costs (toll u v) (excess (V := V) z) 0 :=
  (toll_mine _).free_bind fun _ => (toll_outside _).free_bind fun _ => Costs.pure
variable (s : Clerk Γ) (C : Finset (Party Γ.ρ))
theorem toll_copy (zs) : Costs (toll u v) (s.copy (V := V) zs) 0 :=
  (Costs.foldlM (a := 0) (fun _ _ => Costs.ite (toll_outside _).map Costs.pure) _).mono (by simp)
theorem toll_expose (z z' under) : Costs (toll u v) (s.expose (V := V) z z' under) 0 :=
  Costs.ite ((toll_outside _).free_bind fun _ => toll_copy ..) Costs.pure
theorem toll_replace (i h cm) : Costs (toll u v) (s.replace (V := V) i h cm) v :=
  Costs.ite Costs.pure ((toll_find ..).bind_free fun _ => (toll_outside _).free_bind fun _ => Costs.pure)
theorem toll_tosses (id) : Costs (toll u v) (s.tosses (V := V) id) 0 :=
  (toll_outside _).free_bind fun _ => (Costs.foldlM (a := 0) (fun _ _ => Costs.elim Costs.pure fun _ => toll_expose ..) _).mono (by simp)
theorem toll_checks (id) : Costs (toll u v) (s.checks (V := V) id) 0 :=
  (Costs.foldlM (a := 0) (fun _ _ => Costs.elim Costs.pure fun _ => (toll_expose ..).free_bind fun _ => toll_copy ..) _).mono (by simp)
theorem toll_after (i id p x y) : Costs (toll u v) (s.after (V := V) C i id p x y) 0 := by
  unfold Clerk.after
  split
  · exact (toll_tosses ..).map
  · exact (toll_outside _).free_bind fun _ => Costs.pure
  · exact (toll_checks ..).map
  · refine Costs.bind_free ((Costs.forMembers (a := 0) fun _ => ?_).mono (by simp)) fun _ => Costs.pure
    exact toll_excess (.checkPad ..)
  all_goals exact Costs.pure
theorem toll_note (i x y) : Costs (toll u v) (s.note (V := V) C i x y) 0 := by
  unfold Clerk.note
  split
  · exact Costs.pure
  · exact Costs.pure
  · split
    · exact Costs.free_bind ((Costs.masks (a := 0) fun _ => toll_outside _).mono (by simp)) fun _ =>
        Costs.bind_free ((Costs.masks (a := 0) fun _ => toll_mine _).mono (by simp)) fun _ => Costs.pure
    · exact Costs.pure
  · exact Costs.pure
theorem toll_renamed (id S B last named) : Costs (toll u v) (s.renamed (V := V) C id S B last named) 0 := by
  refine Costs.bind_free ((Costs.each fun _ => Costs.forMembers fun _ => Costs.map (Costs.forMembers (a := 0) fun _ => ?_)).mono (by simp))
    fun _ => Costs.pure
  exact toll_excess (.pads ..)
variable (hN : Γ.ρ.N ≤ 20)
include hN
theorem toll_before (i id p x) : Costs (toll u v) (s.before (V := V) i id p x) (20 * u + 40 * v) := by
  have fits (kind S cms y) : Costs (toll u v) (s.fits (V := V) kind id S cms y) (20 * u + 40 * v) :=
    (Costs.map (Costs.forMembers fun _ => toll_commitment ..)).mono (le_add_right (Nat.mul_le_mul_right u hN))
  cases x with
  | pool2 _ lines =>
    refine Costs.ite (Costs.bind_free ((Costs.foldlM (a := v + v) (fun t l => (toll_replace ..).bind fun _ => toll_replace ..) _).mono ?_)
      fun _ => Costs.pure) Costs.pure
    exact (Nat.mul_le_mul_right _ ((length_set _).trans hN)).trans (by omega)
  | pool3 | pool5 | pool7 => exact Costs.ite (fits ..).map Costs.pure
  | pool6 _ commits =>
    refine Costs.ite (Costs.bind_free ((Costs.foldlM (a := v) (fun _ _ => toll_find ..) _).mono ?_) fun _ =>
      Costs.bind_free ((Costs.forMembers (a := 0) fun _ => ?_).mono (Nat.mul_zero _).le) fun _ => Costs.pure) Costs.pure
    swap
    · exact toll_given (.shareCommit ..)
    exact (Nat.mul_le_mul_right _ ((length_set _).trans hN)).trans (by omega)
  | _ => exact Costs.pure
/-- A move costs at most 20 queries and 40 measurements. -/
theorem toll_clerking (x) (hx : ¬ asked x) : Costs (toll u v) (clerking (V := V) C x s) (20 * u + 40 * v) := by
  have out (x : Move (scheme₂ Γ)) {n} : Costs (toll u v) ((·, s) <$> outside (V := V) x) n := ((toll_outside x).mono n.zero_le).map
  rcases x with (x | ⟨i, run, t | x⟩ | i | ⟨c, x⟩) | z
  · exact absurd rfl hx
  · exact out _
  · refine Costs.elim ((toll_outside _).free_bind fun y => ?_) fun id => ?_
    · cases y; exacts [Costs.pure, ((toll_note ..).mono (Nat.zero_le _)).map]
    split
    · exact Costs.pure
    split
    · refine (toll_before s hN ..).bind_free ?_
      rintro ⟨_ | x', t⟩
      · exact Costs.pure
      refine (toll_outside _).free_bind fun y => ?_
      cases y; exacts [Costs.pure, (toll_after ..).map]
    · exact Costs.pure
  · exact out _
  · cases c <;> cases x
    case none.make => exact Costs.ite ((toll_renamed ..).free_bind fun _ => out _) Costs.pure
    all_goals exact out _
  · exact absurd rfl hx
end Clerked
open Clerked

theorem clerkCosts : ClerkCosts := by
  intro Γ C Z V 𝒜 q d h M row cnt ℬ
  have hN := (Sess.row_sizes row).2
  have e {Y : Type} : slotCall (Γ := Γ) (Z := Y) = slotted := funext fun y => by
    rcases y with ((_ | z | _) | _ | _ | _) | _
    any_goals rfl
    cases z <;> rfl
  rw [e]
  refine ⟨caps_clerked hN cnt, fun x => ⟨?_, ?_, rfl, ?_⟩⟩
  · refine Costs.calls (Costs.of_le (fun y => ?_) ((skel_clerked hN cnt 0 1 1 0 x).mono (by omega)))
    rcases y with ((_ | z | _) | _ | _ | _) | _
    any_goals exact le_rfl
    cases z <;> exact le_rfl
  · refine Costs.calls (Costs.of_le (fun y => ?_) ((skel_clerked hN cnt 0 0 0 1 x).mono (by omega)))
    rcases y with ((_ | z | _) | _ | _ | _) | _
    any_goals exact le_rfl
    cases z <;> exact le_rfl
  · let s : Clerk Γ := { key := x.1.1, pair l i := (x.2 l).elim 0 (·.1.2.2.pair i) }
    refine (Extract.fronts _ _ _ _ _ _ _ _ _ _ (fun _ => mark₂) (Clerked.front C s) 𝒜 asked slotted 1 q d h M cnt.1 cnt.2 (Clerked.answers C s)).1 20 40 x
      ⟨fun y t hy => Costs.calls (Costs.of_le (fun z => ?_) (toll_clerking (u := 1) (v := 0) t C hN y hy)), fun _ _ => trivial⟩
      ⟨fun y t hy => Costs.calls (Costs.of_le (fun z => ?_) (toll_clerking (u := 0) (v := 1) t C hN y hy)), fun _ _ => trivial⟩
    all_goals cases z <;> exact le_rfl

theorem poolPlayed : PoolPlayed := fun Γ Qa Qs Qr => by
  refine ⟨⟨?_, Lifting.tabled_random ..⟩, ?_, Lifting.tabled_random ..⟩
  all_goals
    rintro (x | _ | _ | _) s hx
    · exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals cases hx

end Glaze.Game.Quantum.Pool
