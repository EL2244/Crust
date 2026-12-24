import Glaze.Finer.Game.Proof.Generated.WireSealsCostsStep
-- A copy of `Glaze.Game.Proof.Generated.WireSealsCosts` for cells of 11 bits and more signers.
/-! # The counts of the desk and of the simulator of the channels -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
namespace Costing
open Hybrid Hybrid.Count
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr k : ℕ} {z : Stock π R₀}

/-! ## The desk -/
theorem ideal_free (d : Desk π test) (c x) : Paid cost (d.ideal C c x) 0 := map (board_free ..)
theorem mixed_paid (d : Desk π test) (v i l) : Paid cost (d.mixed v i l) 1 := elim trivial fun _ => map (one _ le_rfl)
/-- The pairs of a piece and a party. -/
abbrev spots (Γ : Setting) : ℕ := Fintype.card (PieceSet Γ.ρ × Party Γ.ρ)
theorem pads_paid (d : Desk π test) (v i P) : Paid cost (d.pads C v i P) (spots Γ * 2) :=
  spread fun _ => cond (seq 1 1 le_rfl (mixed_paid ..) fun _ => one _ le_rfl) trivial
theorem hosting_paid (i y) (d : Desk π test) : Paid cost (hosting C k z i y d) (masks y) := by
  rcases y with y | y
  · exact map (one _ le_rfl)
  cases y with
  | mask v l =>
    exact cond (seq 1 1 le_rfl (mixed_paid ..) fun _ => cond ((ideal_free ..).mono (Nat.zero_le _)) (elim trivial fun _ => map (one _ le_rfl)))
      (cond ((ideal_free ..).mono (Nat.zero_le _)) (map (one _ le_rfl)))
  | _ => exact ideal_free ..
variable (hN : Γ.ρ.N ≤ 25)
include hN
theorem play_paid (i run x) (d : Desk π test) : Paid cost (play C n Qr k z i run x d) 50 :=
  cond (map (serve (hosting_paid i) (step_paid hN ..) _)) trivial
theorem acting_paid (i run x t) (d : Desk π test) : Paid cost (acting C n Qr k z i run x t d) 50 := by
  refine rest (play_paid hN ..) fun r => ?_
  dsimp only
  split
  exacts [free (shut _) fun _ => trivial, trivial, trivial, trivial]
theorem dealing_paid (i run v) (d : Desk π test) : Paid cost (dealing C n Qr k z i run v d) (4 * spots Γ + 100) :=
  seq 50 (4 * spots Γ + 50) (by omega) (play_paid hN ..) fun _ => seq (spots Γ * 2) (spots Γ * 2 + 50) (by omega) (pads_paid ..) fun _ =>
    seq _ 50 le_rfl (spread fun _ => cond trivial (cond trivial (cond (map (one _ le_rfl)) (draw _)))) fun _ => acting_paid hN ..
theorem reading_paid (i run t es) (d : Desk π test) : Paid cost (reading C n Qr k z i run t es d) (4 * spots Γ + 100) :=
  seq (spots Γ * 2) (spots Γ * 2 + 50) (by omega) (pads_paid ..) fun _ =>
    seq _ 50 le_rfl (spread fun _ => cond (one _ le_rfl) trivial) fun _ => acting_paid hN ..
theorem working_paid (i run x) (d : Desk π test) : Paid cost (working C n Qr k z i run x d) (4 * spots Γ + 100) := by
  have a (x t) (d : Desk π test) : Paid cost (acting C n Qr k z i run x t d) (4 * spots Γ + 100) := (acting_paid hN ..).mono (by omega)
  rcases x with x | x
  · cases x with
    | keygen => exact cond (free (loop_free fun _ => cond trivial (by split; exacts [trivial, map (shut _)])) fun _ => rest (a ..) fun _ => trivial) trivial
    | _ => exact a ..
  cases x with
  | session => exact a ..
  | last => exact elim (a ..) fun _ => cond (a ..) (a ..)
  | next =>
    refine elim trivial fun _ => cond ?_ (a ..)
    split; · exact dealing_paid hN ..
    split; exacts [reading_paid hN .., a ..]
omit hN in
theorem spots_le (h : Γ.ρ ∈ rows) : 4 * spots Γ + 100 ≤ 2 ^ (Γ.ρ.N + 6) := by
  have hN := (rows_le h).1
  have five : 5 ≤ Γ.ρ.N := by
    generalize Γ.ρ = ρ at h
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have e : spots Γ = Γ.ρ.N.choose (Γ.ρ.T - 1) * Γ.ρ.N := by simp [spots, Fintype.card_prod, Fintype.card_finset_len]
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m, Γ.ρ.N = m + 2 := ⟨Γ.ρ.N - 2, by omega⟩
  rw [hm] at hN ⊢
  have : (m + 2).choose (Γ.ρ.T - 1) * (m + 2) ≤ 2 ^ (m + 1) * 25 := Nat.mul_le_mul (Nat.choose_succ_le_two_pow (m + 1) _) hN
  have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ] at *
  rw [show 2 ^ (m + 2 + 5) = 2 ^ m * 128 by ring]
  omega
/-- Steps and calls of the coins. -/
def counted {S : Scheme (types₅ Γ) (Hash₆ Γ) (Hashes₆ Γ)} (coins : S.Ask → Bool) : Move S → Bool | .step .. => true | .ideal _ x => coins x | _ => false
omit hN in
theorem desk_paid (h : Γ.ρ ∈ rows) (x : Move (scheme₆ π test)) (d) : Paid cost (desk C n Qr k z x d)
    (2 * x.isOracle.toNat + 2 ^ (Γ.ρ.N + 6) * (x matches .step .. | .ideal _ (.coins ..)).toNat) := by
  cases x with
  | oracle y =>
    rcases y with y | y
    · exact map (one _ (Nat.zero_le _))
    cases y with
    | mask =>
      simp only [desk]
      refine Paid.mono (cond ?_ ?_) (Nat.le_add_right 2 _)
      · exact seq 1 1 le_rfl (mixed_paid ..) fun _ => cond ((ideal_free ..).mono (Nat.zero_le _)) (map (one (R := Chan.Ans) _ le_rfl))
      · exact seq 1 1 le_rfl trivial fun _ => cond ((ideal_free ..).mono (Nat.zero_le _)) (map (one (R := Chan.Ans) _ le_rfl))
    | _ => exact map (one _ (one_le_two.trans (Nat.le_add_right ..)))
  | corrupt => trivial
  | ideal c x =>
    refine Paid.mono (cond ?_ trivial) (Nat.zero_le _)
    cases x with
    | coins => exact cond (map (ideal_free ..)) (map (listing_free ..))
    | _ => exact map (listing_free ..)
  | step i run x => exact cond (map ((working_paid (rows_le h).1 ..).mono ((spots_le h).trans (by simp [Move.isOracle])))) trivial
omit hN in
/-- The run at the desk, in each mode. -/
theorem run_paid (h : Γ.ρ ∈ rows) {A : Adversary (scheme₆ π test) (Claimed π)} (hA : Counted₆ n A) (R f) :
    Paid cost (run C n Qr R A k z f) (reads n Γ.ρ.N) :=
  rest (serve (desk_paid h) (both 2 _ (hA _).1 (hA _).2) _) fun _ => free (accepted (a := 0) (fun _ => one _ le_rfl) ..) fun _ => trivial

/-! ## The simulator -/
section Simulator
omit hN
variable {a b : ℕ}
/-- An oracle call costs `a`, and a step or a call of the coins `b`. -/
def price (a b : ℕ) (x : Move (scheme₅ Γ test)) : ℕ := a * x.isOracle.toNat + b * (x matches .step .. | .ideal _ (.coins ..)).toNat
theorem read_free (g : Bench π) (y) : Paid (price a b) (g.read (test := test) y) 0 := elim (map (draw _)) fun _ => trivial
theorem key_free (v i l) (g : Bench π) : Paid (price a b) (mixedKey (test := test) C z v i l g) 0 := by
  unfold mixedKey; split
  exacts [map (cond (read_free ..) (read_free ..)), trivial]
theorem pad_free (v i x) (g : Bench π) : Paid (price a b) (mixedPad (test := test) C z v i x g) 0 := free (key_free ..) fun _ => read_free ..
theorem stepping_paid (i run x t) (g : Bench π) : Paid (price a b) (stepping (test := test) z i run x t g) b := by
  refine rest (one _ (by simp [price, Move.isOracle])) fun r => ?_
  dsimp only
  split
  exacts [free (shut _) fun _ => trivial, trivial, trivial, trivial]
theorem wiringStep_paid (i run x) (g : Bench π) : Paid (price a b) (wiringStep (test := test) C z i run x g) (2 * b) := by
  have s (x t) (g : Bench π) : Paid (price a b) (stepping (test := test) z i run x t g) (2 * b) := (stepping_paid ..).mono (by omega)
  have sign (l : Party Γ.ρ) (y) : Paid (price a b) (askAs (test := test) l (.sign y)) 0 := one _ (by simp [price, Move.isOracle])
  have pads (v g) {p : Prog (PieceSet Γ.ρ × Party Γ.ρ) (fun _ => B32) (PieceSet Γ.ρ × Party Γ.ρ → B32)} :
      Paid (price a b) (p.serve (mixedPad (test := test) C z v i) g) 0 := serve (c := fun _ => 0) (fun _ _ => pad_free ..) (zero _) _
  rcases x with x | x
  · cases x with
    | keygen =>
      exact cond (free (loop_free fun _ => cond trivial (map (by split; exacts [trivial, shut _]))) fun _ => rest (s ..) fun _ => trivial) trivial
    | _ => exact s ..
  cases x with
  | session => exact s ..
  | last => exact elim (s ..) fun _ => cond (free (members_free fun _ => sign ..) fun _ => s ..) (s ..)
  | next =>
    simp only [wiringStep]
    split
    · refine cond (free (members_free fun _ => sign ..) fun _ => cond ?_ (cond ?_ (s ..))) (s ..)
      · exact seq b b (by omega) (one _ (by simp [price, Move.isOracle])) fun _ => free (pads ..) fun _ =>
          free (spread_free fun _ => cond trivial (cond (map (one _ (by simp [price, Move.isOracle]))) (draw _))) fun _ => stepping_paid ..
      · exact free (pads ..) fun _ => free (spread_free fun _ => cond (one _ (by simp [price, Move.isOracle])) trivial) fun _ => s ..
    · trivial
theorem wirer_paid (x : Move (scheme₆ π test)) (g) : Paid (price a b) (wirer R₀ C test n Qr z x g)
    (a * x.isOracle.toNat + 2 * b * (x matches .step .. | .ideal _ (.coins ..)).toNat) := by
  obtain ⟨w, g⟩ := g
  cases x with
  | oracle y =>
    rcases y with y | y
    · exact map (one _ (by simp [price, Move.isOracle]))
    refine Paid.mono ?_ (Nat.zero_le _)
    cases y with
    | mask =>
      simp only [wirer]
      have m (l : Party Γ.ρ) (v i) : Paid (price a b) (askAs (test := test) l (.mask v i)) 0 := one _ (by simp [price, Move.isOracle])
      refine cond (free (key_free ..) fun _ => ?_) (free trivial fun _ => ?_) <;> exact cond (map (m ..)) (map (read_free ..))
    | _ => exact map (read_free ..)
  | corrupt => trivial
  | ideal c x =>
    refine cond ?_ trivial
    cases x with
    | coins => exact cond (map (one _ (by simp [price, Move.isOracle]; omega))) ((map (listing_free ..)).mono (Nat.zero_le _))
    | _ => exact (map (listing_free ..)).mono (Nat.zero_le _)
  | step i run x => exact cond (map ((wiringStep_paid ..).mono (by simp [Move.isOracle]))) trivial
theorem wiring_paid {A : Adversary (scheme₆ π test) (Claimed π)} (hA : Counted₆ n A) (x) :
    Paid (price a b) (wiring R₀ C test n Qr A x) (a * n.q + 2 * b * n.qM) :=
  free (shut _) fun _ => rest (serve wirer_paid (both a (2 * b) (hA _).1 (hA _).2) _) fun _ =>
    free (members_free fun _ => one _ (by simp [price, Move.isOracle])) fun _ => trivial
end Simulator
end Costing

theorem costs : Costs := fun _ _ _ _ _ _ _ _ _ h hA => ⟨fun _ => Costing.run_paid h hA .., fun x =>
  ⟨Hybrid.Count.calls (fun _ => by simp [Costing.price]) ((Costing.wiring_paid (a := 1) (b := 0) hA x).mono (by simp [doubled])),
   Hybrid.Count.calls (fun y => by rcases y with _ | _ | _ | ⟨_, _ | _ | _ | _ | _ | _⟩ <;> simp [Costing.price]) ((Costing.wiring_paid (a := 0) (b := 1) hA x).mono (by simp [doubled]))⟩⟩

end Glaze.Game.Generated.Seal
