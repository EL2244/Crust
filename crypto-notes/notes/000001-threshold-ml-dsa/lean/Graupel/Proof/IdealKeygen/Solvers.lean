import Graupel.Proof.IdealKeygen.LowCounts
import Graupel.Proof.IdealKeygen.RowCounts
import Graupel.Proof.Tamper.Release.Solvers
import Graupel.Statement.IdealKeygen.Costs
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the counts of the layers and of the reductions -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays Tallied byMark)
open Graupel.Proof.Up (Counts)
open Graupel.Proof.Two.Up.Held (Ask)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted)
open Graupel.Tamper (Stepped ora)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-! ## The layers above the ideal signer -/
theorem counts_toWide : Counts (toWide F T N C) (isOracle F T N) (onBelow (onBelow Wide.Call.isOra)) (max · 1) 16 112 :=
  counts_relayed (Tamper.counts_toWide F T N C) (by decide)
theorem counts_control : Counts (control F T N C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (Tamper.counts_control F T N C) (by decide)
theorem counts_toHanded : Counts (toHanded F T N C) (onBelow (onBelow Wide.Op.isOra)) (onBelow (onBelow Ask.isOra)) (max · 2) 3 1 :=
  counts_relayed (Tamper.counts_toHanded F T N C) le_rfl
theorem counts_listing : Counts (listing F T N C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (Tamper.Release.counts_listing F T N C) (by decide)
variable (E) in
theorem counts_toHeld : Counts (toHeld E T N C) (onBelow (onBelow Ask.isOra)) (onBelow (onBelow Up.Held.Call.isOra)) id 3 1 :=
  counts_relayed (Tamper.counts_toHeld E T N C) le_rfl
variable (E) in
theorem counts_toSign : Counts (toSign E T N C) (onBelow (onBelow Up.Held.Call.isOra)) (onBelow ora) id 133 1 :=
  counts_relayed (Tamper.Release.counts_toSign E T N C) le_rfl
theorem counts_twice {I Q α I' Q' α' D D₀ κ ρ : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' k w m no lost}
    {mv : D → L.σ → Bool × L.σ} {f : I × L.σ → I × Unit × L.σ} {μ : D₀ → Unit → L.σ → PMF κ} {put : κ → L.σ → ρ × L.σ}
    (h : Counts L o o' k w m) : Counts (twice L o no lost mv (fun i => f <$> L.first i) μ put) (onBelow (onBelow o)) o' k w m :=
  have u := Tamper.counts_late (no := fun x => no (.inl x)) (lost := lost) (move := fun d s => pure (mv d s)) h
    (fun _ _ => trivial) fun _ _ => trivial
  ⟨u.some.elim fun s => ⟨(none, s)⟩, profile_drawn u.profile,
    steps_drawn u.calls (fun i => Law.spends_map.2 (Law.spends_map.2 (h.calls.first i))) fun _ _ _ _ _ _ => trivial,
    steps_drawn u.sends (fun i => Law.spends_map.2 (Law.spends_map.2 (h.sends.first i))) fun _ _ _ _ _ _ => trivial⟩
theorem counts_shares : Counts (shares F T N C) (onBelow (onBelow Wide.Op.isOra)) Commit.Call.isOra id 6 1 := by
  unfold shares
  refine counts_twice ?_
  exact Graupel.Release.counts_shares ..
theorem tallied_toWide : Tallied (toWide F T N C) (isOracle F T N) (onBelow (onBelow Wide.Call.isOra)) (max · 1) 16 112 312 :=
  tallied_relayed (Tamper.tallied_toWide F T N C) (by decide)
theorem tallied : Tallied (control F T N C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 0 ∧
    Tallied (toHanded F T N C) (onBelow (onBelow Wide.Op.isOra)) (onBelow (onBelow Ask.isOra)) (max · 2) 3 1 128 ∧
    Tallied (toHeld E T N C) (onBelow (onBelow Ask.isOra)) (onBelow (onBelow Up.Held.Call.isOra)) id 3 1 128 ∧
    Tallied (toSign E T N C) (onBelow (onBelow Up.Held.Call.isOra)) (onBelow ora) id 133 1 0 :=
  let ⟨a, b, c, d⟩ := Tamper.Release.tallied F T N C
  ⟨tallied_relayed a (by decide), tallied_relayed b le_rfl, tallied_relayed c le_rfl, tallied_relayed d le_rfl⟩
theorem leaves_kept {I Q α I' Q' α' D D' D₀ ρ ρ' : Type} [Nonempty ρ'] {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'}
    {o no lost o₀ no₀ shown} {up : ρ' → ρ} {down : D → D'} {move store} {P : α → Prop} {P' : α' → Prop} (f : α → L.σ → α')
    (e : ∀ a s, L.last a s = pure (f a s)) (h : ∀ a s, P a → P' (f a s)) (u : P' lost) {A} (v : ∀ i, Leaves P (A i)) (i) :
    Leaves P' ((relayed (D := D₀) (Tamper.passing L o no lost down move) o₀ no₀ shown up store).run A i) :=
  leaves_relayed (Tamper.leaves_late (L := Tamper.wider L D') (fun a s w => Tamper.leaves_widen (e a s ▸ h a s w)) u) v i
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted_central (i) : Leaves Key.Hinted (central F T N C A i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((toWide F T N C).run A i) :=
    leaves_kept (P := fun _ => True) _ (fun _ _ => rfl) (fun f _ _ => few f) none (fun i => leaves_true (A i)) i
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((control F T N C).run ((toWide F T N C).run A) i) := by
    refine leaves_kept (L := Reductions.control ..) (fun o s => (o, s.2.log)) (fun _ _ => rfl) (fun _ _ h => ?_) ?_ a i; exacts [h, none]
  have c (i) : Leaves Key.Hinted ((toHanded F T N C).run _ i) :=
    leaves_kept (fun o _ => o.1) (fun _ _ => rfl) (fun _ _ h => h) none b i
  have d (i) : Leaves Key.Hinted ((toHeld E T N C).run _ i) := leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none c i
  exact leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none d i
attribute [local irreducible] Leaves in
theorem hinted_tableless (i) : Leaves Key.Hinted (tableless F T N C A i) := core_hinted (hinted_central F T N C A) i

/-! ## The layers on the table -/
theorem core_sends : toCore.Steps (onBelow ora) (messages ora) (fun _ => True) 1 := by
  have ⟨_, a⟩ := Sign.core_shaped engine.toEngine
  have s := Graupel.Release.recorded_steps (start := (⟨0, by simp⟩ : Coset)) (next := fun _ _ _ c => c)
    (last := fun a s _ => (Reductions.toCore engine.toEngine).last a s) a fun _ _ _ _ => trivial
  show Layer.Steps _ _ (onBelow fun y => !onBelow _ y) _ _
  rw [Tamper.not_below]
  unfold toCore
  refine steps_drawn (Inv := fun _ => True) (Tamper.steps_late (Inv := fun _ => True) ⟨fun i => ?_, fun x t hx i => ?_, ?_⟩ ?_) ?_ ?_
  exacts [fun _ _ => trivial, Tamper.spends_widen (c' := fun _ => true) (s.host x t hx i), fun _ _ _ => trivial,
    fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial, fun _ _ _ _ => trivial]
theorem opening_stepped : Stepped toOpening (onBelow ora) (fun _ => false) (fun _ => 1) 35 := tabled_stepped
theorem circular_stepped : Stepped toCircular (onBelow ora) (fun _ => false) (fun _ => 1) 35 := tabled_stepped

/-! ## The reductions to the PRF and to the hash -/
theorem pays_toPrf {d e : ℕ} : Pays (toPrf F T N C) (fun _ => e) d
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) fun _ => 0) (d * 3) (d * 4) := by
  have p := Tamper.Release.pays_toPrf F T N C (d := d) (e := e)
  unfold toPrf
  refine pays_drawn p (fun i => Whole.costs_map (p.first i)) ?_
  exact fun _ _ _ _ _ => trivial
theorem pays_toCollision {d : ℕ} : Pays (toCollision F T N C) (fun _ => 0) d
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * d) fun _ => 0) fun _ => 0) (d * 3) 0 := by
  have p := Tamper.pays_toCollision F T N C (d := d)
  unfold toCollision
  refine pays_drawn p (fun i => Whole.costs_map (p.first i)) ?_
  exact fun _ _ _ _ _ => trivial
theorem profile_toPrf : (toPrf F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 :=
  profile_drawn (Tamper.Release.profile_toPrf F T N C)
theorem profile_toCollision : (toCollision F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 :=
  profile_drawn (Tamper.profile_toCollision F T N C)
theorem asks_prf (M : ℕ) (sends : Sends (isOracle F T N) A M) : Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C (d := 0) (e := 1)).own (k := 2 ^ 14) sends
    (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
    (by rintro (_ | _) <;> simp) (by omega)) ()
namespace Solver
theorem run_central : (central F T N C).run A = IdealKeygen.central F T N C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))
theorem run_tableless : (tableless F T N C).run A = IdealKeygen.tableless F T N C A :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks F T N C).run A = IdealKeygen.freshBlocks F T N C A :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C).run A = toOpening.run (IdealKeygen.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_circular : (circular F T N C).run A = toCircular.run (IdealKeygen.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_generator : (generator F T N C).run A = toBlocks.run (IdealKeygen.tableless F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C m).run A =
    (Lock.reduction (Sign.setup caps engine) m).run (toLock.run (IdealKeygen.freshBlocks F T N C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C).run A = toForger.run (IdealKeygen.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem named : Named := fun _ F T N C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
theorem profile_central : (central F T N C).Profile (isOracle F T N) (onBelow ora) fun k => max (max k 2) 1 :=
  let ⟨a, b, e, f⟩ := tallied F T N C
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (tallied_toWide F T N C).1 a.1) b.1) e.1) f.1
theorem profile_forger : (forger F T N C).Profile (isOracle F T N) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C) core_stepped.1)
    inner_stepped.1.1) forger_stepped.1) fun k => by omega
/-- Each step of the adversary costs at most 5,684,568 calls below and of the layers' own oracles. -/
theorem pays_central : Pays (central F T N C) (byMark (onBelow ora) 1 1) 1 (byMark (isOracle F T N) 2 5684568)
    (134 + (265 + (396 + (50752 + 5684568)))) (5684568 + 50752 + 396 + 265 + 134) :=
  let ⟨a, b, e, f⟩ := tallied F T N C
  (((((tallied_toWide F T N C).pays (d := 2) (d' := 2) (g := 50752) (k := 5684568) le_rfl le_rfl (by norm_num)).comp
    (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
attribute [local irreducible] Layer.Own
variable {A} {M : ℕ} (sends : Sends (isOracle F T N) A M)
include sends
theorem counted_central : Counted (central F T N C) (isOracle F T N) (onBelow ora) A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F T N C, rfl⟩, (pays_central F T N C).own sends (k := 6000000) (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F T N C).Own (isOracle F T N) (messages (onBelow ora)) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := tallied F T N C
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide F T N C).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Counted (freshBlocks F T N C) (isOracle F T N) ora A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F T N C).Own (isOracle F T N) (messages ora) A (14336 * (M + 2) + 266) := by
  have told := told_central F T N C sends
  have told2 := own_messages core_stepped.1 core_sends told
  have three := Tamper.Solver.below (Tamper.Solver.below (counted_central F T N C sends) told core_stepped rfl) told2 inner_stepped.1 rfl
  have told3 := own_messages inner_stepped.1.1 inner_stepped.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger : Counted (forger F T N C) (isOracle F T N) (fun _ => true) A 2
    (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  Tamper.Solver.below (counted_fresh F T N C sends).1 (counted_fresh F T N C sends).2 forger_stepped rfl
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.IdealKeygen.costs : Costs := fun _ F T N C A qH M b => by
  refine ⟨asks_prf F T N C A M fun x => (b x).2, opening_asks _, circular_asks _, blocks_asks _, fun m => lock_asks _ m _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C sends
  have told := told_central F T N C sends
  have two : Counted (tableless F T N C) _ _ _ _ _ := Tamper.Solver.below one told core_stepped rfl
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages core_stepped.1 core_sends told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := Tamper.Solver.below three told3 lock_stepped.1 rfl
  have told4 := own_messages lock_stepped.1.1 lock_stepped.2 told3
  have a : Counted (opening F T N C) _ _ _ _ _ := Tamper.Solver.below one told opening_stepped rfl
  have b : Counted (circular F T N C) _ _ _ _ _ := Tamper.Solver.below one told circular_stepped rfl
  have g : Counted (generator F T N C) _ _ _ _ _ := Tamper.Solver.below two told2 blocks_stepped rfl
  have e (m) : Counted (lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have u : Counted (toPrf F T N C) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, profile_toPrf F T N C, rfl⟩, (pays_toPrf F T N C (d := 1) (e := 0)).own (k := 2 ^ 14) sends
      (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Counted (toCollision F T N C) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_toCollision F T N C, rfl⟩, (pays_toCollision F T N C (d := 1)).own (k := 2 ^ 15) sends
      (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  refine ⟨u.row caps' (by omega) fun _ => asks_prf F T N C _ M sends, v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C sends).row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · rw [run_opening F T N C B.shadow]; exact fun _ => opening_asks _
  · rw [run_circular F T N C B.shadow]; exact fun _ => circular_asks _
  · rw [run_generator F T N C B.shadow]; exact fun _ => blocks_asks _
  · rw [run_lock F T N C B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N C) caps' (by decide)
end Solver
end Graupel.IdealKeygen
