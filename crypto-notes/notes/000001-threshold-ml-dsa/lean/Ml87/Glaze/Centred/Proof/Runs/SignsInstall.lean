import Ml87.Glaze.Centred.Proof.Runs.SignsFine
import Ml87.Glaze.Centred.Game.Proof.Honest.Choices
-- A copy of `Glaze.Centred.Proof.Runs.SignsInstall` at the constants of ML-DSA-87.
/-! # The file of zero bytes passes its test at some table, and all members install it under one name -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked
open Finset hiding image pi
variable {Γ : Setting}

/-- The file of zero bytes adds nothing to the first polynomial. -/
theorem zero_offset (T dev : ℕ) (k : Public) (x : Pad 11) (j : Fin 256) :
    (Rules.centred T dev (.read (.replicate 619072 0))).offset k x (j.castLE (by norm_num)) = 0 := by
  have byte (i) : (List.replicate 619072 (0 : Fin 256)).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have y (j p) : (File.read (.replicate 619072 0)).y j p = 0 := by simp only [File.read, byte]; simp [sgn]
  have v (p) : (File.read (.replicate 619072 0)).v₀ p = 0 := by simp only [File.read, byte]; simp [sgn]
  refine (if_pos (Fin.ext (Nat.div_eq_of_lt j.2))).trans ?_
  simp only [File.centring, File.centre, JointTest.turn, y, v, mul_zero, sum_const_zero, neg_zero, ite_self, add_zero]
  decide
/-- A trial with no noise. -/
def still : Trial := (0, 0, fun _ => 4095, fun _ _ => (Fin.last _, 0))
/-- The answers of the oracles of names. -/
def names : (z : Ora₇) → z.Ans | .trial .. => still | .basis .. | .picks _ | .name .. | .view .. => 0
theorem names_mem (z : Ora₇) : names z ∈ z.law.support := by
  cases z
  case trial =>
    have m := PMF.mem_support_uniformOfFintype still
    have c : ∀ a j, 2 ^ 28 ≤ (still.2.2.2 a j).1.val := fun _ _ => (by decide : 2 ^ 28 ≤ 2 ^ 64 - 1)
    simp only [Ora₇.law]
    rw [given, dif_pos ⟨_, c, m⟩]
    exact (PMF.mem_support_filter_iff _).2 ⟨c, m⟩
  all_goals exact PMF.mem_support_uniformOfFintype _
variable {g : (y : Bytes ⊕ Ora₇) → Two (fun _ => Out) Ora₇.Ans y} {o : Out} (hash : ∀ x, g (.inl x) = o) (rest : ∀ z, g (.inr z) = names z)
  (fit : Fit (sampleInBall o))
include hash fit
theorem trial_passes (σ : Row) {R : Rules} (zero : ∀ k j, R.offset k 0 (Fin.castLE (by norm_num) (j : Fin 256)) = 0) (a) :
    fixed g (Named.trial σ R a still) = .pure (True, some (take 64 o)) := by
  have quiet (dev p) : Named.noise dev (fun _ => (Fin.last _, 0)) p = 0 := by
    rw [Named.noise, (by decide +kernel : Spec.pair (Fin.last _, 0) = (0, 0)), ite_self]; simp [Spec.times]
  rw [Named.trial, fixed_seq]
  have read (x) : fixed g (call (R := Two (fun _ => Out) Ora₇.Ans) (.inl x)) = .pure o := congrArg PMF.pure (hash x)
  erw [steered_of_const g read fit, PMF.pure_bind]
  refine congrArg (fun c => PMF.pure (c, _)) (eq_true ?_)
  have e (c : Chal) : scale c (fun _ : Fin (8 * 256) => ((4095 : Fin 8192).val : ℤ) - 4095) - (fun _ => 0) = 0 := (sub_zero _).trans (scale_zero c)
  simp only [still, quiet, zero, e, modq_zero, add_zero, Rules.high, Rules.move]
  simp [highBits_form, Common.weight]
include rest
theorem install_passes {r : ℕ} (row : Γ.row r ∈ rows) (rules : Γ.rules = Γ.Δ.steering) (centred : (Γ.row r).Centred) {S} (ls : Γ.Δ.listed S r) {kept F}
    (file : Passable kept F) (a) : fixed g (install Γ a r F kept) = .pure (some (r, 0)) := by
  have read (z) : fixed g (ora₇ z) = .pure (names z) := congrArg PMF.pure (rest z)
  have bar := (by decide +kernel : ∀ ρ ∈ rows, ρ.bar ≤ 4096) _ row
  rw [install, if_pos ⟨file.1, centred, S, ls⟩, fixed_seq, read, PMF.pure_bind, fixed_seq]
  cases kept
  swap; · exact (PMF.pure_bind ..).trans ((Witness.fixed_map ..).trans ((congrArg _ (read _)).trans (PMF.pure_map ..)))
  rw [file.2 rfl, Option.elim_none, rate, fixed_seq,
    fixed_each_pure g (a := fun _ => (True, some (take 64 o))) fun _ => by
      rw [fixed_seq, read, PMF.pure_bind]
      refine trial_passes hash fit _ (fun k j => ?_) a
      rw [rules, Dealer.steering, if_pos centred]; exact zero_offset ..,
    PMF.pure_bind, if_pos (by simpa using bar), Witness.fixed_map, read, PMF.pure_map, PMF.pure_bind, Option.elim_some, Witness.fixed_map, read, PMF.pure_map]
  rfl
omit hash fit rest
/-- **The round of installs**, from any shared state. -/
theorem install_round {D : Draws Γ.Δ Γ.R} {G : Answers₇ Γ} {bad S r F kept sn} {w : Run.Whole (scheme₇ D)}
    (h : ∀ i ∈ S, fixed G.pub (install Γ (w.1 i).1.1.1.1.1.1 r F kept) = .pure (some sn)) :
    ∀ y ∈ (direct G bad ((scheme₇ D).step · 0) S (.round (.inr (.install r F kept))) w).support, y.2.2 = w.2 ∧
      ∀ i ∈ S, y.1 i = some (.installed (some sn)) ∧ y.2.1 i = ((w.1 i).1, { (w.1 i).2 with files := update (w.1 i).2.files sn (some F) }) := fun y hy => by
  obtain ⟨_, c, e⟩ := (cpl_each (turnAt G bad ((scheme₇ D).step · 0) S (.inr (.install r F kept))) (fun _ => .pure ()) (fun i w' => w'.1 i = w.1 i)
    (fun i _ y w' => i ∈ S → y = some (.installed (some sn)) ∧ w'.1 i = ((w.1 i).1, { (w.1 i).2 with files := update (w.1 i).2.files sn (some F) }))
    (fun w' => w'.2 = w.2) (fun i s s' => ∀ j, j ≠ i → s'.1 j = s.1 j) (fun i s a p => by
      unfold turnAt Run.turn
      split_ifs with hi
      · change Cpl _ (PMF.map _ (PMF.bind (PMF.pure ()) _)) _
        rw [PMF.pure_bind]
        beta_reduce
        rw [step₇_eq, wrapped, lawWith_map, lawWith_map, law_shown, p, h i hi, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
        exact Coupled.pure ⟨fun _ => ⟨rfl, update_self ..⟩, a, fun j ne => update_of_ne ne ..⟩
      · exact Coupled.pure ⟨fun f => (hi f).elim, a, fun _ _ => rfl⟩)
    (fun i j s s' ne f p => (f j ne.symm).trans p) (fun i j s s' _ y ne f p m => ⟨(p m).1, (f j ne.symm).trans (p m).2⟩)
    rfl fun _ => rfl).support hy
  exact ⟨e, c⟩

end Glaze.Game.Generated.Signing
