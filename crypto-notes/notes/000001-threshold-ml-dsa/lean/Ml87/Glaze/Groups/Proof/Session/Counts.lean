import Ml87.Glaze.Groups.Proof.Session.StepsCosts
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Counts` for keys on small groups.
/-! # Sessions: the calls of the filled adversary under the simulator and under the control layer -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-! ## The control part of a step -/
/-- A weight for each kind of operation that may cost. The weight of an opening reads the name of the pool. -/
structure Weights where (hash ora commit : ℕ) (reveal : Sid → ℕ) (score respond : ℕ)
def Weights.at (w : Weights) : Op Γ → ℕ
  | .hash _ => w.hash | .ora _ => w.ora | .commit .. => w.commit | .open id .. => w.reveal id | .score .. => w.score
  | .respond .. => w.respond | .join .. | .tag _ | .prove .. | .link .. | .check .. => 0
/-- Each step costs at most `b`, since a block has at most 306 attempts and its trees have a depth of at most 9. -/
def Weights.Under (w : Weights) (ρ : Row) (b : ℕ) : Prop :=
  w.commit ≤ b ∧ (∀ id, 2 * w.hash + (w.ora + w.reveal id) ≤ b) ∧ 306 * (w.hash + w.score) ≤ b ∧
  ρ.N * w.ora + 12 * w.ora + (ρ.N * w.ora + 2048 * w.hash) ≤ b ∧ w.ora + w.respond ≤ b
theorem costs_op {w : Weights} {x : Op Γ} {n : ℕ} (h : w.at x ≤ n) : Costs w.at (op x) n := Costs.call h
theorem costs_steer (w : Weights) (t : Rules) (k : Public) (mu : Bytes) (x : Pad 11) :
    Costs (w.at (Γ := Γ)) (steer t k mu x) (2048 * w.hash) :=
  Costs.bind_le (Costs.each (a := w.hash) fun _ => costs_op le_rfl) (fun _ =>
    Costs.bind_free (Costs.each (a := w.hash) fun _ => Costs.map (costs_op le_rfl)) fun _ => Costs.pure) (by omega)
theorem costs_rebound (hρ : Γ.OnLines) (w : Weights) (id : Sid) (p : Held Γ) (b k sum path seeds) :
    Costs w.at (rebound id p b k sum path seeds) (Γ.ρ.N * w.ora + 12 * w.ora) :=
  have z (x : Ora Γ) : Costs w.at (op (.ora x)) w.ora := costs_op le_rfl
  Costs.bind (Costs.forMembers fun _ => z _) fun _ => Costs.mono (a := w.ora + (w.ora + (p.order.depth * w.ora + w.ora)))
    (Costs.bind (z _) fun _ => Costs.bind (z _) fun _ =>
      Costs.bind (Costs.climb (fun l r => z (.sumTree l r)) ..) fun _ => Costs.elim Costs.pure fun _ => (z _).map)
    (by have := Nat.mul_le_mul_right w.ora (block_sizes hρ p.order).2.2.2.2.2; omega)
theorem costs_control (hρ : Γ.OnLines) {w : Weights} {b : ℕ} (h : w.Under Γ.ρ b) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x) (l : Ledger Γ) :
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
  · rename_i id _ _
    split
    · refine Costs.ite (Costs.mono ?_ (h2 id)) Costs.pure
      exact Costs.bind (Costs.digest (fun _ => costs_op le_rfl) ..) fun _ => Costs.bind (costs_op le_rfl) fun _ =>
        Costs.bind_free (costs_op le_rfl) fun _ => Costs.pure
    · exact Costs.pure
  · split
    · split
      · exact Costs.bind_free ((Costs.each (a := w.hash + w.score) fun _ => Costs.bind (costs_op le_rfl) fun _ =>
          Costs.ite (costs_op le_rfl).map Costs.pure).mono ((Nat.mul_le_mul_right _ (block_sizes hρ _).2.2.2.2.1).trans h3)) fun _ => Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · refine Costs.ite (Costs.mono ?_ h4) Costs.pure
        exact Costs.bind (costs_rebound hρ ..) fun _ => Costs.bind (Costs.forMembers fun _ => costs_op le_rfl) fun _ =>
          Costs.bind_free (costs_steer ..) fun _ => Costs.elim Costs.pure fun _ => Costs.ite (costs_op le_rfl).map Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · split
    · split
      · exact Costs.free_bind (costs_op le_rfl) fun _ => Costs.free_bind (Costs.forMembers (a := 0) fun _ => costs_op le_rfl) fun _ =>
          Costs.ite (Costs.bind_le (a := w.ora) (costs_op le_rfl) (fun _ => Costs.bind_free (n := w.respond) (costs_op le_rfl) fun _ => Costs.pure) h5)
            Costs.pure
      · exact Costs.pure
    · exact Costs.pure

/-! ## The filled adversary -/
/-- Weights of moves: `h` for the hash, `o` for a typed oracle and `b` for a step. -/
def moveWeight (h o b : ℕ) : Move (scheme Γ) → ℕ
  | .oracle (.inl _) => h | .oracle (.inr _) => o | .step .. => b | .ideal .. | .corrupt _ => 0
def callWeight (h o : ℕ) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → ℕ
  | .inl (.inl _) => h | .inl (.inr _) => o | .inr _ => 0
/-- The weights of the operations of an honest party. -/
def honest (ρ : Row) (h o : ℕ) : Weights := ⟨h, o, o + 306 * o, fun _ => 0, 0, ρ.N * o⟩
theorem costs_operate (hρ : Γ.OnLines) (h o : ℕ) (k : Public) (i : Party Γ.ρ) (x : Op Γ) (s : Vault Γ) :
    Costs (callWeight h o) (operate k i x s) ((honest Γ.ρ h o).at x) := by
  have a (x : Ask Γ) : Costs (callWeight h o) (ask x) 0 := Costs.call le_rfl
  have z (x : Ora Γ) : Costs (callWeight h o) (ora x) o := Costs.call le_rfl
  cases x <;> simp only [operate]
  · exact Costs.map (Costs.call le_rfl)
  · exact (z _).map
  · exact Costs.free_bind (a _) fun _ => Costs.ite (Costs.sample_bind fun _ => Costs.free_bind (a _) fun _ => Costs.pure) Costs.pure
  · exact (a _).map
  · refine Costs.sample_bind fun _ => Costs.bind (z _) fun _ => Costs.free_bind (a _) fun _ =>
      Costs.bind_free ((Costs.each fun _ => ?_).mono (Nat.mul_le_mul_right _ (block_sizes hρ _).2.2.2.2.1)) fun _ => Costs.pure
    split
    · exact Costs.sample_bind fun _ => Costs.bind_free (z _) fun _ => Costs.pure
    · exact Costs.pure
  · exact Costs.pure
  · refine Costs.free_bind (a _) fun _ => ?_
    split
    · exact Costs.sample.map
    · exact Costs.pure
  · exact Costs.free_bind (a _) fun _ => (a _).map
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
theorem costs_fill (hρ : Γ.OnLines) {α : Type} {n : Numbers} {A : Adversary (scheme Γ) α} (hA : Counted n A) {h o b : ℕ} (ha : h ≤ 1) (ho : o ≤ 1)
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
theorem costs_ruling (hρ : Γ.OnLines) {b : ℕ} (hb : Weights.Under ⟨0, 1, 1, fun _ => 0, 0, Γ.ρ.N⟩ Γ.ρ b) (U : PieceSet Γ.ρ) (Qa Qs : ℕ)
    (k : Public) (x) (g) : Costs Inner.cost (ruling U Qa Qs k x g) (moveWeight 0 1 b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.via (fun y => Costs.call (by cases y <;> rfl)) (costs_control hρ hb ..))) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) Costs.pure
theorem counting : Counting := fun Γ n C U _ A fit _ hA k d K => by
  have hN := (block_sizes fit.lines 0).2.1
  refine (Costs.serve (costs_ruling fit.lines (b := 2 ^ 12) ?_ U _ _ k) (costs_fill fit.lines hA (by omega) le_rfl ?_ _ C _) _).mono ?_
  · simp only [Weights.Under, forall_const]; omega
  · simp only [Weights.Under, honest, forall_const]; omega
  · unfold Numbers.calls; omega

/-! ## Under the simulator -/
variable (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (h t c : ℕ)
/-- `h` for the hash, `t` for the start of a block, and `c` for the other calls of the game on blocks. -/
def coreWeight : Bytes ⊕ (Γ.test U Z).Call → ℕ
  | .inl _ => h | .inr (.start ..) => t | .inr _ => c
variable {U Z h t c} in
theorem costs_core {n : ℕ} {x : (Γ.test U Z).Call} (l : coreWeight U Z h t c (.inr x) ≤ n) : Costs (coreWeight U Z h t c) (core x) n :=
  Costs.call l
theorem costs_simOra {Q : Type} {R : Q → Type} (w : Q → ℕ) (z : Ora Γ) (s : Sim Γ) : Costs w (Sim.ora (R := R) z s) 0 :=
  Costs.elim Costs.sample.map fun _ => Costs.pure
theorem costs_poolServe {Q : Type} {R : Q → Type} {w : Q → ℕ} {tossing dealing}
    (ht : ∀ p b, Costs w (tossing p b) 0) (hd : ∀ p τ n, Costs w (dealing p τ n) 0) (p : Pool Γ) (caller x) :
    Costs (R := R) w (p.serve sample tossing dealing caller x) 0 := by
  cases caller <;> cases x <;> simp only [Pool.serve] <;> first
    | exact Costs.pure
    | exact Costs.ite Costs.sample.map Costs.pure
    | exact Costs.ite (Costs.cell (ht ..)).map Costs.pure
    | exact Costs.elim Costs.pure fun _ => Costs.ite (Costs.cell (hd ..)).map Costs.pure
    | exact Costs.elim Costs.pure fun _ => Costs.ite (Costs.bind_free (Costs.cell (ht ..)) fun _ =>
        Costs.bind_free (Costs.cell (hd ..)) fun _ => Costs.pure) Costs.pure
/-- The toss of a block in the simulator's check. -/
theorem costs_tossing (id : Sid) (p : Pool Γ) (b : ℕ) : Costs (coreWeight U Z h t c) (do
    let ω ← if h : #p.set = p.order.line.T' ∧ Γ.Δ.listed p.set p.order.row then core (.start (place id b) ⟨p.set, p.order, h, j⟩ (p.cheating U b)) else pure none
    ω.elim (sample (spun _ Γ.R p.order.K)) pure : OnCore U Z _) t := by
  split_ifs
  · exact Costs.bind_free (costs_core le_rfl) fun _ => Costs.elim Costs.sample fun _ => Costs.pure
  · exact Costs.free_bind Costs.pure fun _ => Costs.elim Costs.sample fun _ => Costs.pure
theorem costs_simCheck (s : Sim Γ) (caller) (x : Ask Γ) : Costs (coreWeight U Z h 0 c) (s.check U Z j caller x) 0 :=
  Costs.elim Costs.pure fun _ => Costs.map (costs_poolServe (costs_tossing U Z j h 0 c _) (fun _ _ _ => Costs.sample) ..)
theorem costs_opening (i id b p ω sd padded last s n) : Costs (coreWeight U Z h t c) (opening U Z i id b p ω sd padded last s n) c :=
  Costs.bind_free (Costs.elim (Costs.map (costs_core le_rfl)) fun _ => Costs.free_bind (Costs.serve (costs_simOra _) (Costs.free _) _)
    fun _ => Costs.map (costs_core le_rfl)) fun _ => Costs.pure
/-- The weights of the operations of a hidden party, where `len` bounds the blocks of each pool. -/
def veiled (h c : ℕ) (len : Sid → ℕ) : Weights := ⟨h, 0, 0, fun id => len id * c, c, c⟩
theorem costs_pretend (o K i) {len : Sid → ℕ} (x : Op Γ) (s : Sim Γ) (hs : ∀ id, ∀ p ∈ s.pools id, p.order.K ≤ len id) :
    Costs (coreWeight U Z h 0 c) (pretend U Z j o K i x s) ((veiled h c len).at x) := by
  have a := costs_simCheck U Z j h c
  cases x <;> simp only [pretend]
  · exact Costs.map (Costs.call le_rfl)
  · exact costs_simOra ..
  · exact Costs.free_bind (a ..) fun _ => Costs.ite (a ..).map Costs.pure
  · exact (a ..).map
  · exact Costs.free_bind (a ..) fun _ => Costs.bind_free Costs.sample.map fun _ => Costs.pure
  · refine Costs.sample_bind fun _ => ?_
    split
    · rename_i p hp
      split
      · split
        · exact Costs.bind_free ((Costs.foldlM (fun _ _ => costs_opening ..) _).mono (by
            rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (hs _ p hp))) fun _ => Costs.pure
        · exact Costs.pure
      · exact Costs.pure
    · exact Costs.pure
  · exact Costs.free_bind (a ..) fun _ => Costs.bind_free (costs_core le_rfl) fun _ =>
      Costs.bind_free (Costs.elim Costs.sample fun _ => Costs.pure) fun _ => Costs.pure
  · exact Costs.free_bind (a ..) fun _ => Costs.pure
  · exact (a ..).map
  · exact a ..
  · exact Costs.free_bind (Costs.serve (costs_simOra _) (Costs.free _) _) fun _ => Costs.bind_free
      (Costs.elim Costs.pure fun _ => Costs.ite (costs_core le_rfl).map Costs.sample) fun _ => Costs.pure
theorem costs_simulating (hρ : Γ.OnLines) {b : ℕ} (hb : (veiled h c fun _ => 306).Under Γ.ρ b) (Qa Qs k o K x g) :
    Costs (coreWeight U Z h 0 c) (simulating U Z j Qa Qs k o K x g) (moveWeight h 0 b x) := by
  rcases x with (x | x) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact (costs_simOra ..).map
  · exact Costs.ite (Costs.serve (fun x s => costs_pretend U Z j h c o K i x s fun _ _ _ => (block_sizes hρ _).2.2.2.2.1)
      (costs_control hρ hb ..) _).map Costs.pure
  · exact Costs.pure
  · exact Costs.ite (costs_simCheck ..).map Costs.pure
/-- The hash calls of the simulator around the filled adversary. -/
theorem calling_hash : Each fun Γ n C U _ A => ∀ j o,
    Law.Calls Sum.isLeft (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A) o) n.calls := fun Γ n C U _ A fit _ hA j o => by
  refine Costs.calls (Costs.of_le (c₂ := coreWeight U n.Z 1 0 0) (fun x => by cases x; exacts [le_rfl, Nat.zero_le _]) ?_)
  refine Costs.free_bind (Costs.call le_rfl) fun _ => Costs.sample_bind fun _ => Costs.bind_free (Costs.mono (Costs.serve
    (costs_simulating U n.Z j 1 0 fit.lines (b := 2 ^ 12) ?_ _ _ _ o _) (costs_fill fit.lines hA le_rfl (by omega) ?_ _ C _) _) ?_)
    fun _ => Costs.pure
  · simp [Weights.Under, veiled]
  · simp [Weights.Under, honest]
  · unfold Numbers.calls; omega

end Glaze.Game.Joined.Sess
