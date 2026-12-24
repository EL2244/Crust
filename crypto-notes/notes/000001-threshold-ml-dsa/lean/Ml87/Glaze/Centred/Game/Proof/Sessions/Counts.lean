import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsCosts
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Counts` at the constants of ML-DSA-87.
/-! # Sessions: the calls of the filled adversary under the simulator and under the control layer -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-! ## The control part of a step -/
/-- A weight for each kind of operation that may cost. The weight of an opening reads the name of the pool. -/
structure Weights where (hash ora commit : ℕ) (reveal : B32 → ℕ) (score prove respond : ℕ)
def Weights.at (w : Weights) : Op Γ → ℕ
  | .hash _ => w.hash | .ora _ => w.ora | .commit .. => w.commit | .open id .. => w.reveal id | .score .. => w.score
  | .prove .. => w.prove | .respond .. => w.respond | .join .. | .tag _ | .check .. => 0
/-- Each step costs at most `b`, since a block has at most 388 attempts. -/
def Weights.Under (w : Weights) (ρ : Row) (b : ℕ) : Prop :=
  w.commit ≤ b ∧ (∀ id, 2 * w.hash + (w.ora + w.reveal id) ≤ b) ∧
  ρ.N * w.ora + (2 * w.hash + 388 * (ρ.N * w.ora + (64 * w.hash + 64 * w.hash + w.score))) ≤ b ∧ w.prove ≤ b ∧ w.respond ≤ b
theorem costs_op {w : Weights} {x : Op Γ} {n : ℕ} (h : w.at x ≤ n) : Costs w.at (op x) n := Costs.call h
theorem costs_steer (w : Weights) (t : Rules) (k : Public) (mu : Bytes) (x : Pad 11) :
    Costs (w.at (Γ := Γ)) (steer t k mu x) (64 * w.hash + 64 * w.hash) :=
  Costs.bind (Costs.each fun _ => costs_op le_rfl) fun _ =>
    Costs.bind_free (Costs.each fun _ => Costs.map (costs_op le_rfl)) fun _ => Costs.pure
/-- The attempts of a block at the step Score. -/
theorem costs_scores (w : Weights) (k : Public) (mu : Bytes) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ)
    (seeds : Party Γ.ρ → B32) (v : View Γ) : Costs w.at (each B.K fun n => do
      let pads ← forMembers S 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
      let c ← steer B.rules k mu (v.sums n - ∑ j ∈ S, trim B.rules.ten (pads j))
      (c, ·) <$> c.elim (pure 0) fun c => op (.score id S B (B.number b n) c))
      (B.K * (Γ.ρ.N * w.ora + (64 * w.hash + 64 * w.hash + w.score))) :=
  Costs.each fun _ => Costs.bind (Costs.forMembers fun _ => costs_op le_rfl) fun _ =>
    Costs.bind (costs_steer w ..) fun _ => Costs.map (Costs.elim Costs.pure fun _ => costs_op le_rfl)
theorem costs_control (hρ : Γ.Δ.OnRows) {w : Weights} {b : ℕ} (h : w.Under Γ.ρ b) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (l : Ledger Γ) :
    Costs w.at (control k i run x l) b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases x with x | x
  · cases x <;> exact Costs.pure
  cases x <;> simp only [control]
  · exact Costs.ite (Costs.free_bind (costs_op le_rfl) fun _ => Costs.ite Costs.pure Costs.pure) Costs.pure
  · split
    · exact Costs.free_bind (costs_op le_rfl) fun _ => Costs.pure
    · exact Costs.pure
  · split
    · exact Costs.ite (Costs.bind_free (costs_op h1) fun _ => Costs.pure) Costs.pure
    · exact Costs.pure
  · rename_i id _ _ _
    split
    · refine Costs.ite (Costs.mono ?_ (h2 id)) Costs.pure
      exact Costs.bind (Costs.digest (fun _ => costs_op le_rfl) ..) fun _ => Costs.bind (costs_op le_rfl) fun _ =>
        Costs.bind_free (costs_op le_rfl) fun _ => Costs.pure
    · exact Costs.pure
  · split
    · split
      · refine Costs.mono ?_ h3
        exact Costs.bind (Costs.forMembers fun _ => costs_op le_rfl) fun _ => Costs.ite (Costs.bind
          (Costs.digest (fun _ => costs_op le_rfl) ..) fun _ => Costs.bind_free ((costs_scores ..).mono
            (Nat.mul_le_mul_right _ (row_sizes (hρ _)).1)) fun _ => Costs.pure) Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · split
        · exact Costs.ite (Costs.bind_free (costs_op h4) fun _ => Costs.ite Costs.pure Costs.pure) Costs.pure
        · exact Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · exact Costs.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ =>
          Costs.ite (Costs.bind_free (costs_op h5) fun _ => Costs.pure) Costs.pure
      · exact Costs.pure
    · exact Costs.pure

/-! ## The filled adversary -/
/-- Weights of moves: `h` for the hash, `o` for a typed oracle and `b` for a step. -/
def moveWeight (h o b : ℕ) : Move (scheme Γ) → ℕ
  | .oracle (.inl _) => h | .oracle (.inr _) => o | .step .. => b | .ideal .. | .corrupt _ => 0
def callWeight (h o : ℕ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl (.inl _) => h | .inl (.inr _) => o | .inr _ => 0
/-- The weights of the operations of an honest party. -/
def honest (ρ : Row) (h o : ℕ) : Weights := ⟨h, o, o + 388 * o, fun _ => 0, 0, 0, ρ.N * o⟩
theorem costs_operate (hρ : Γ.Δ.OnRows) (h o : ℕ) (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s : Vault Γ) :
    Costs (callWeight h o) (operate k i x s) ((honest Γ.ρ h o).at x) := by
  have a (x : Ask Γ) : Costs (callWeight h o) (ask x) 0 := Costs.call le_rfl
  have z (x : Ora Γ) : Costs (callWeight h o) (ora x) o := Costs.call le_rfl
  cases x <;> simp only [operate]
  · exact Costs.map (Costs.call le_rfl)
  · exact (z _).map
  · exact Costs.free_bind (a _) fun _ => Costs.ite (Costs.sample_bind fun _ =>
      Costs.ite (Costs.free_bind (a _) fun _ => Costs.pure) Costs.pure) Costs.pure
  · exact (a _).map
  · refine Costs.sample_bind fun _ => Costs.bind (z _) fun _ =>
      Costs.bind_free ((Costs.each fun _ => Costs.free_bind (a _) fun _ => ?_).mono (Nat.mul_le_mul_right _ (row_sizes (hρ _)).1))
        fun _ => Costs.pure
    split
    · exact Costs.sample_bind fun _ => Costs.bind_free (z _) fun _ => Costs.pure
    · exact Costs.pure
  · exact Costs.pure
  · refine Costs.free_bind (a _) fun _ => ?_
    split
    · exact Costs.sample.map
    · exact Costs.pure
  · exact (a _).map
  · exact (a _).map
  · exact Costs.bind_free (Costs.masks fun _ => z _) fun _ => Costs.pure
theorem costs_obey {α : Type} {h o b n : ℕ} (i : Party Γ.ρ) {p : Calls Γ α} (hp : Costs (callWeight h o) p n) :
    Costs (moveWeight h o b) (Rounds.obey (S := scheme Γ) i p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih =>
    rcases x with (x | x) | x
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · rw [Rounds.obey]; exact ⟨hp.1, fun r => by cases r with | none => trivial | some r => exact ih r (hp.2 r)⟩
theorem costs_fill (hρ : Γ.Δ.OnRows) {α : Type} {n : Numbers} {A : Adversary (scheme Γ) α} (hA : Counted n A) {h o b : ℕ} (ha : h ≤ 1) (ho : o ≤ 1)
    (hb : (honest Γ.ρ h o).Under Γ.ρ b) (M : Model (scheme Γ)) (C : Finset (Party Γ.ρ)) (x) :
    Costs (moveWeight h o b) (fill M C A x) (1 * n.q + b * n.qM) := by
  refine Costs.map (Costs.serve (fun x g => ?_) ((Costs.of_marked (hA _).1 1).add (Costs.of_marked (hA _).2 b)) _)
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call ha)
  · exact Costs.map (Costs.call ho)
  · refine Costs.mono (a := b) ?_ (by simp)
    exact Costs.ite (Costs.bind_free (Costs.elim (Costs.map (Costs.call le_rfl)) fun s => Costs.sample_bind fun _ => Costs.map
      (costs_obey i (Costs.map (Costs.serve (costs_operate hρ h o _ i) (costs_control hρ hb ..) _)))) fun _ => Costs.pure) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call (Nat.zero_le _))) Costs.pure

/-! ## Under the control layer -/
theorem costs_ruling (hρ : Γ.Δ.OnRows) {b : ℕ} (hb : Weights.Under ⟨0, 1, 1, fun _ => 0, 0, 0, Γ.ρ.N⟩ Γ.ρ b) (U : PieceSet Γ.ρ) (Qa Qs : ℕ)
    (k : Public) (x) (g) : Costs Inner.cost (ruling U Qa Qs k x g) (moveWeight 0 1 b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.via (fun y => Costs.call (by cases y <;> rfl)) (costs_control hρ hb ..))) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) Costs.pure
theorem counting : Counting := fun Γ n C U _ A fit _ hA k d K => by
  have hN := (row_sizes fit.row).2
  refine (Costs.serve (costs_ruling fit.sized (b := 2 ^ 16) ?_ U _ _ k) (costs_fill fit.sized hA (by omega) le_rfl ?_ _ C _) _).mono ?_
  · simp only [Weights.Under, forall_const]; omega
  · simp only [Weights.Under, honest, forall_const]; omega
  · unfold Numbers.calls; omega

/-! ## Under the simulator -/
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (h t c : ℕ)
/-- `h` for the hash, `t` for the start or toss of an attempt, and `c` for the other calls of the game on attempts. -/
def coreWeight : Bytes ⊕ (Γ.test U Z).Call → ℕ
  | .inl _ => h | .inr (.inr (_, .start _)) | .inr (.inr (_, .toss _)) => t | .inr _ => c
variable {U Z h t c} in
theorem costs_core {a n : ℕ} {x : (Γ.test U Z).Act} (l : coreWeight U Z h t c (.inr (.inr (a, x))) ≤ n) :
    Costs (coreWeight U Z h t c) (core a x) n := Costs.call l
theorem costs_simOra {Q : Type} {R : Q → Type} (w : Q → ℕ) (z : Ora Γ) (s : Sim Γ) : Costs w (Sim.ora (R := R) z s) 0 :=
  Costs.elim Costs.sample.map fun _ => Costs.pure
theorem costs_poolServe {Q : Type} {R : Q → Type} {w : Q → ℕ} {fresh : Prog Q R Dig} {tossing dealing}
    (hf : Costs w fresh 0) (ht : ∀ p n, Costs w (tossing p n) 0) (hd : ∀ p, Costs w (dealing p) 0) (p : Pool Γ) (caller x) :
    Costs w (p.serve fresh tossing dealing caller x) 0 := by
  cases caller <;> cases x <;> simp only [Pool.serve] <;> first
    | exact Costs.pure
    | exact Costs.ite hf.map Costs.pure
    | exact Costs.ite (Costs.cell (ht ..)).map Costs.pure
    | exact Costs.ite (Costs.cell (hd _)).map Costs.pure
    | exact Costs.ite (Costs.bind_free (Costs.cell (ht ..)) fun _ => Costs.bind_free (Costs.cell (hd _)) fun _ => Costs.pure) Costs.pure
/-- The toss of an attempt in the simulator's check. -/
theorem costs_tossing (s : Sim Γ) (id : B32) (p : Pool Γ) (n : ℕ) : Costs (coreWeight U Z h t c) (do
    if h : #p.set = (Γ.row p.order.row).T' ∧ Γ.Δ.listed p.set p.order.row then core (s.place id n) (.start ⟨p.set, p.order, h, j⟩)
    let ω ← core (s.place id n) (.toss fun l => if l ∈ U.1 then (p.entries l).bind (· n) else none)
    ω.elim (sample (tossed Γ.ρ Γ.R)) pure : OnCore U Z _) (t + t) := by
  split_ifs
  · exact Costs.bind (costs_core le_rfl) fun _ => Costs.bind_free (costs_core le_rfl) fun _ => Costs.elim Costs.sample fun _ => Costs.pure
  · exact Costs.bind_free (costs_core (Nat.le_add_left t t)) fun _ => Costs.elim Costs.sample fun _ => Costs.pure
theorem costs_simCheck (s : Sim Γ) (caller) (x : Ask Γ) : Costs (coreWeight U Z h 0 c) (s.check U Z j caller x) 0 :=
  Costs.elim Costs.pure fun _ => Costs.map (costs_poolServe Costs.sample (costs_tossing U Z j h 0 c s _) (fun _ => Costs.sample) ..)
theorem costs_opening (i id b p sd padded last s n) : Costs (coreWeight U Z h t c) (opening U Z i id b p sd padded last s n) c := by
  unfold opening
  split
  · refine Costs.bind_free (Costs.elim (Costs.map (costs_core le_rfl)) fun _ => Costs.free_bind (Costs.serve (fun x s => ?_) (Costs.free _) _)
      fun _ => Costs.map (costs_core le_rfl)) fun _ => Costs.pure
    cases x <;> first | exact Costs.pure | exact costs_simOra ..
  · exact Costs.pure
/-- The weights of the operations of a hidden party, where `len` bounds the blocks of each pool. -/
def veiled (h c : ℕ) (len : B32 → ℕ) : Weights := ⟨h, 0, 0, fun id => len id * c, c, 0, c⟩
theorem costs_pretend (o K i) {len : B32 → ℕ} (x : Op Γ) (s : Sim Γ) (hs : ∀ id, ∀ p ∈ s.pools id, p.order.K ≤ len id) :
    Costs (coreWeight U Z h 0 c) (pretend U Z j o K i x s) ((veiled h c len).at x) := by
  have a := costs_simCheck U Z j h c
  cases x <;> simp only [pretend]
  · exact Costs.map (Costs.call le_rfl)
  · exact costs_simOra ..
  · exact Costs.free_bind (a ..) fun _ => Costs.ite (Costs.free_bind (a ..) fun _ => Costs.pure) Costs.pure
  · exact a ..
  · exact Costs.bind_free (Costs.foldlM (a := 0) (fun _ _ => (a ..).map) _) fun _ =>
      Costs.bind_free Costs.sample.map fun _ => Costs.pure
  · refine Costs.sample_bind fun _ => ?_
    split
    · rename_i p hp
      split
      · exact Costs.bind_free ((Costs.foldlM (fun _ _ => costs_opening ..) _).mono (by
          rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (hs _ p hp))) fun _ => Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · exact Costs.free_bind (a ..) fun _ => Costs.bind_free (costs_core le_rfl) fun _ =>
      Costs.bind_free (Costs.elim Costs.sample fun _ => Costs.pure) fun _ => Costs.pure
  · exact Costs.pure
  · exact a ..
  · refine Costs.free_bind (Costs.serve (costs_simOra _) (Costs.free _) _) fun _ => ?_
    exact Costs.ite (Costs.bind_free (costs_core le_rfl) fun _ => Costs.pure) (Costs.sample_bind fun _ => Costs.pure)
theorem costs_simulating (hρ : Γ.Δ.OnRows) {b : ℕ} (hb : (veiled h c fun _ => 388).Under Γ.ρ b) (Qa Qs k o K x g) :
    Costs (coreWeight U Z h 0 c) (simulating U Z j Qa Qs k o K x g) (moveWeight h 0 b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact (costs_simOra ..).map
  · exact Costs.ite (Costs.serve (fun x s => costs_pretend U Z j h c o K i x s fun _ _ _ => (row_sizes (hρ _)).1)
      (costs_control hρ hb ..) _).map Costs.pure
  · exact Costs.pure
  · exact Costs.ite (costs_simCheck ..).map Costs.pure
/-- The hash calls of the simulator around the filled adversary. -/
theorem calling_hash : Each fun Γ n C U _ A => ∀ j o,
    Law.Calls Sum.isLeft (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A) o) n.calls := fun Γ n C U _ A fit _ hA j o => by
  refine Costs.calls (Costs.of_le (c₂ := coreWeight U n.Z 1 0 0) (fun x => by cases x; exacts [le_rfl, Nat.zero_le _]) ?_)
  refine Costs.free_bind (Costs.call le_rfl) fun _ => Costs.sample_bind fun _ => Costs.bind_free (Costs.mono (Costs.serve
    (costs_simulating U n.Z j 1 0 fit.sized (b := 2 ^ 16) ?_ _ _ _ o _) (costs_fill fit.sized hA le_rfl (by omega) ?_ _ C _) _) ?_)
    fun _ => Costs.pure
  · simp [Weights.Under, veiled]
  · simp [Weights.Under, honest]
  · unfold Numbers.calls; omega

end Glaze.Game.Sess
