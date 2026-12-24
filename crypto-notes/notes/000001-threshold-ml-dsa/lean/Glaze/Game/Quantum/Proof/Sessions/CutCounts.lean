import Glaze.Game.Quantum.Proof.Sessions.CutBase
import Glaze.Game.Quantum.Proof.Sessions.Owns
import Glaze.Game.Proof.Sessions.Counts
import JointTest.Quantum.Proof.Pass
/-! # Sessions against quantum calls: the counts of the caller of the desk -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Common.Hop
open Sess (Costs Weights moveWeight callWeight honest)
variable {Γ : Setting} {a u b : ℕ}

/-- `a` for a call of the adversary, and `u` for a message that has a price. -/
def deskWeight (a u : ℕ) : Desk Γ ⊕ Bytes → ℕ
  | .inl (.ask _) => a | .inl (.open _) | .inl (.pair ..) | .inr _ => 0 | .inl _ => u
def partyWeights (ρ : Row) (u : ℕ) : Weights := ⟨0, u, u, ρ.N * u, 0, 0, ρ.N * u⟩
def innerWeight (a u : ℕ) : Sess.Inner Γ → ℕ
  | .hash _ | .ask .. => 0 | .ora _ => a | .act _ x => (partyWeights Γ.ρ u).at x
theorem costs_checked (c x z) : Costs (deskWeight a u) (checked (Γ := Γ) c x z) 0 :=
  Costs.via (c := Sum.elim (fun _ => 0) fun _ => u) (fun y => by cases y <;> exact Costs.call le_rfl) (Costs.elim Costs.pure fun _ =>
    Costs.map (Sess.costs_poolServe Costs.sample (fun _ _ => Costs.sample) (fun _ => Costs.sample) ..))
theorem costs_hand (i : Party Γ.ρ) (x z) : Costs (deskWeight a u) (hand i x z) (callWeight 0 u x) := by
  rcases x with (x | x) | x
  exacts [Costs.map (Costs.call le_rfl), Costs.map (Costs.call le_rfl), costs_checked ..]
theorem costs_parties (U : Finset (Party Γ.ρ)) (k : Public) (y s) : Costs (deskWeight a u) (parties U k y s) (innerWeight a u y) := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact (costs_checked ..).map
  by_cases h : Direct x
  · rw [parties_direct _ _ _ _ h]
    refine (Costs.serve (costs_hand i) (Sess.costs_operate 0 u k i x _) _).map.mono ?_
    cases x <;> first | exact h.elim | exact le_rfl
  cases x with
  | commit id S b =>
    rw [parties_commit]
    refine Costs.bind_free (Costs.call le_rfl) fun _ => Costs.bind_free (Costs.serve (costs_hand i)
      (Costs.each (a := 0) fun _ => Costs.free_bind (Costs.call le_rfl) fun _ => ?_) _) fun _ => Costs.pure
    split
    · exact Costs.sample_bind fun _ => Costs.pure
    · exact Costs.pure
  | «open» id b v => exact Costs.bind_free (Costs.each fun _ => Costs.call le_rfl) fun _ => Costs.map (Costs.call le_rfl)
  | respond => exact Costs.bind_free (Costs.masks fun _ => Costs.ite (Costs.call le_rfl) (Costs.call (Nat.zero_le _))) fun _ => Costs.pure
  | _ => exact absurd trivial h
theorem costs_above (hb : (partyWeights Γ.ρ u).Under Γ.ρ b) (n : Numbers) (U : PieceSet Γ.ρ) (x s) :
    Costs (deskWeight a u) ((above n U).host x s) (moveWeight 0 a b x) := by
  refine Costs.map (Costs.serve (costs_parties U.1 _) ?_ _)
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.via (fun y => Costs.call le_rfl) (Sess.costs_control hb ..))) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) Costs.pure
theorem costs_first (n : Numbers) (U : PieceSet Γ.ρ) (i) : Costs (deskWeight a u) ((above n U).first i) 0 :=
  Costs.sample_bind fun _ => Costs.sample_bind fun _ => Costs.sample_bind fun _ => Costs.pure
theorem costs_last (n : Numbers) (U : PieceSet Γ.ρ) (f s) : Costs (deskWeight a u) ((above n U).last f s) 0 :=
  have h (x) : Costs (deskWeight (Γ := Γ) a u) (hash x) 0 := Costs.call le_rfl
  Costs.map (Costs.bind_free (Costs.free_bind (Costs.free_bind (Costs.digest h ..) fun _ => Costs.bind_free (h _) fun _ => Costs.pure)
    fun _ => Costs.bind_free (h _) fun _ => Costs.pure) fun _ => Costs.pure)
theorem costs_filling {h o : ℕ} (hb : (honest Γ.ρ h o).Under Γ.ρ b) (M : Model (scheme Γ)) (C x g) :
    Costs (moveWeight h o b) (filling M C x g) (moveWeight h o b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.bind_free (Costs.elim (Costs.map (Costs.call le_rfl)) fun s => Costs.sample_bind fun _ => Costs.map
      (Sess.costs_obey i (Costs.map (Costs.serve (Sess.costs_operate h o _ i) (Sess.costs_control hb ..) _)))) fun _ => Costs.pure) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) Costs.pure
theorem costs_right {G Z Z₀ β : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {c : G → Bool} {p : Prog (G ⊕ Z) (Two RG V) β} {m : ℕ}
    (h : Costs (fun y => (onBelow c y).toNat) p m) : Costs (fun y => (onBelow c y).toNat) (right (V₀ := V₀) p) m := by
  induction p generalizing m with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => rcases x with x | x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem marked_le (y : Desk Γ ⊕ Bytes) : (onBelow Desk.isAsk y).toNat ≤ deskWeight 1 0 y := by
  rcases y with y | y
  · cases y <;> exact le_rfl
  · exact le_rfl
theorem filler_run {α : Type} (n : Numbers) (C : Finset (Party Γ.ρ)) (A : Adversary (scheme Γ) α) :
    (plain (filler n C)).run A = fill (model Γ n.Qa n.Qs) C A := (JointTest.Quantum.Proof.plain_run ..).trans <| funext fun x => by
  refine congrArg (fun st => Prod.fst <$> (A (x.1, st)).serve (filling (model Γ n.Qa n.Qs) C) (⟨x.1, C.toList.map .corrupt⟩, x.2))
    (funext fun i => ?_)
  by_cases h : i ∈ C <;> simp only [h, if_true, if_false]
theorem profile_filler {α : Type} (n : Numbers) (C : Finset (Party Γ.ρ)) :
    (plain (filler (α := α) n C)).Profile Move.isOracle Move.isOracle id :=
  JointTest.Quantum.Proof.profile_plain (c := filler n C) fun x s hx => by
    cases x <;> first | exact .inr ⟨.oracle _, id, rfl, rfl⟩ | cases hx
theorem profile_above (n : Numbers) (U : PieceSet Γ.ρ) : (above n U).Profile Move.isOracle Desk.isAsk (max · 1) := fun x s hx => by
  rcases x with (x | x) | _ | _ | _
  · exact ⟨hash x, rfl, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩
  · exact ⟨desk (.ask x), rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  all_goals cases hx
theorem costs_steps {α : Type} {p : Prog (Move (scheme Γ)) Move.Reply α} {m : ℕ} (h : Law.Calls (· matches .step ..) p m) :
    Costs (moveWeight 0 0 b) p (b * m) :=
  Costs.of_le (fun x => by rcases x with (x | x) | _ | _ | _ <;> simp [moveWeight]) (Costs.of_marked h b)

theorem counts : Each fun Γ n C U _ A v => let D := (above n U).run (fill (model Γ n.Qa n.Qs) C A); let w := 2 ^ 17 * (n.qM + 1)
    (v.under (max · 1) w).Bounds Desk.isAsk D ∧ Costs Desk.cost (D ()) w := by
  intro Γ n C U _ A v fit _ ⟨_, gains, steps⟩ D w
  obtain ⟨hK, hN⟩ := Sess.row_sizes fit.row
  have e := Nat.mul_le_mul hK hN
  have cheap (x) : Costs (moveWeight 0 0 (2 ^ 17)) (A x) (2 ^ 17 * n.qM) := costs_steps (steps x)
  refine ⟨?_, ?_⟩
  · let L := (plain (filler (α := Forgery (types Γ)) n C)).comp (above n U)
    have pro : L.Profile Move.isOracle Desk.isAsk (max · 1) :=
      (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_filler n C)).2.2 _ _ _ _ _ _ _ (profile_above n U)
    have inner (y s) : Costs (fun y => (onBelow Desk.isAsk y).toNat) ((above n U).inner Nothing y s)
        (Sum.elim (moveWeight 0 1 (2 ^ 17)) (fun _ => 0) y) := by
      rcases y with y | y
      · exact costs_right (Costs.of_le marked_le (costs_above (by simp [Weights.Under, partyWeights]) ..))
      · exact y.elim
    have own : L.Own Move.isOracle (onBelow Desk.isAsk) A (0 + 2 ^ 17 * n.qM + 2 ^ 17) := own_of_costs
      (fun i => Costs.free_bind (costs_right (Costs.of_le marked_le (costs_first n U i))) fun _ => Costs.pure)
      (fun x s hx => Costs.map (Costs.serve inner (Costs.via (fun _ => Costs.call le_rfl) ((costs_filling (h := 0) (o := 1)
        (by simp only [Weights.Under, honest]; ring_nf at e ⊢; omega) ..).mono (by cases x <;> first | exact absurd rfl hx | exact le_rfl))) _))
      (fun _ _ => (costs_right (Costs.of_le marked_le (costs_last ..))).mono (Nat.zero_le _)) cheap
    have k : Public := Classical.arbitrary _
    have := (Hop.passes _ _ _ _ _ _ _ _ L _ _ _ pro).1 ⟨(⟨⟨(k, 0), []⟩, fun _ => none⟩, k, Sess.top₀ U k 0, Sess.real₀ k ⟨0, 0⟩ 0)⟩ A v _ own gains
    rwa [Hop.composes, filler_run, show 0 + 2 ^ 17 * n.qM + 2 ^ 17 = w by simp only [w]; ring] at this
  · refine Costs.map (Costs.serve (c := deskWeight 0 1) (fun y T => ?_) (Costs.free_bind (costs_first n U ()) fun _ => Costs.bind_free (Costs.mono
      (Costs.serve (costs_above (b := 2 ^ 17) ?_ n U) (Costs.map (Costs.serve (costs_filling ?_ (model Γ n.Qa n.Qs) C) (cheap _) _)) _) ?_) fun _ => costs_last ..) _)
    · rcases y with y | y
      · exact Costs.map (Costs.call (by cases y <;> exact le_rfl))
      · simp only [keeps]; split; exacts [Costs.pure, Costs.sample.map]
    · simp only [Weights.Under, partyWeights]; ring_nf at e ⊢; omega
    · simp [Weights.Under, honest]
    · simp only [w]; omega

end Glaze.Game.Quantum.Sessions.Cutting
