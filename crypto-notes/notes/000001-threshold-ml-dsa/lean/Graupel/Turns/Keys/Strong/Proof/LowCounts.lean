import Graupel.Proof.Strong.Release.Solvers
import Graupel.Turns.Keys.Proof.Tokens.LowerCounts
import Graupel.Turns.Keys.Strong.Proof.LowPlan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms: the calls of the solvers below the ideal signer -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages)
open Graupel.Solver (shaped_profile)
open Graupel.Release.Marks (Points pointed pointed_shaped pointed_steps calls_beaten via_beaten)
open Graupel.Tamper (Named Near Stepped profile_late steps_late stepped_late spends_late own_late)
open Graupel.IdealKeygen (Choice profile_drawn steps_drawn)
open WithTokens (Moved move stepped_showing)
variable (o : Origin) (up : Sign.Output → Prop)

namespace Low
section
variable {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_won {mark : Q → Bool} {d : ℕ} (n : Points) {hash : Bytes → Prog Q R Out} (pk : PK) (h : ∀ y, Calls mark (hash y) d) (y) :
    Calls mark (won up n hash pk y) (6 * d) := by
  unfold won; split_ifs
  exacts [trivial, calls_beaten n pk h y]
theorem via_won (n : Points) {hash : Bytes → Prog Q R Out} (pk : PK) (r : (x : Q) → Prog Q' R' (R x)) (y) :
    (won up n hash pk y).via r = won up n (fun x => (hash x).via r) pk y := by
  unfold won; split_ifs
  exacts [rfl, via_beaten n pk r y]
/-- The signing steps on a table from below, with the record. -/
abbrev tabling (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) := pointed (Reductions.tabled caps engine rows) id (·.2.1.pk)
  fun y s n => won up n ((Sign.planted caps engine s.1).hash s.2.2) s.1.2.1.pk y
theorem tabling_shaped (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) :
    Sign.Shaped (tabling up rows) Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  pointed_shaped (Two.Sign.tabled_shaped caps engine rows one).1 fun y s n => Law.calls_mono
    (calls_won up n _ ((Sign.planted_counts (R := R) caps engine _ 1 (fun _ => le_rfl) s.1).hash _) y) (by decide)
theorem dealt_stepped (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) :
    Stepped (dealtTable up rows) Tamper.ora (fun _ => false) (fun _ => 1) 35 := stepped_late (tabling_shaped up rows one) fun _ _ i => i
theorem dealt_sends (rows : Sign.Holder → Prog Q R (Sign.Rowed engine)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) (B) :
    Sends (fun _ => false) ((dealtTable up rows).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (dealt_stepped up rows one).1 ?_
  exact own_late (L := tabling up rows) (move := fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2))
    (fun _ => 0) (fun i => Law.spends_map.2 (Law.spends_of_calls (Two.Sign.tabled_first caps engine rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _))
    (fun x s k hx _ => Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.1.1).serve s.1.1.2.1.pk x hx s.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)) (fun _ _ j _ => j.zero_le)
    (fun y s => calls_won up (d := 0) s.2 _ ((b s.1.1).hash _) y) B
variable {start : Sign.Holder → Prog Q R (Halves × τ)} {finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Halves)}
theorem drawn_profile : (drawnTable up start finish).Profile (onBelow Tamper.ora) (fun _ => false) fun _ => 1 :=
  profile_drawn (dealt_stepped up (R := R) (fun _ => pure (0, 0, 0)) fun _ => trivial).1
theorem drawn_stepped : Stepped (drawnTable up start finish) (onBelow Tamper.ora) (fun _ => false) (fun _ => 1) 35 := by
  refine ⟨drawn_profile up, fun _ => True, ?_⟩
  unfold drawnTable
  refine steps_drawn (Inv := fun _ => True) (steps_late (Inv := fun _ => True)
    (tabling_shaped up (R := R) (fun _ => pure (0, 0, 0)) fun _ => trivial).2 ?_) ?_ ?_
  · exact fun _ _ i => i
  · intro _ _ _ k _
    change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (Lock.calls_none (r := fun x => call (Sum.inl x))
      (fun _ => calls_call _ le_rfl) _) ?_ le_rfl) (Nat.zero_le _) fun _ _ _ => trivial
    exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
theorem drawn_sends (one : ∀ k, Calls (fun _ => true) (start k) 1) (B) :
    Sends (fun _ => false) ((drawnTable up start finish).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (drawn_profile up) (Sign.SetAt.own_of (drawnTable up start finish) _ _ (fun _ => 0) 1
    (fun _ => Law.spends_map.2 fun _ _ k _ => ?_) (fun x s j hx _ => ?_) (fun y s => ?_) B)
  · change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)) le_rfl
      fun _ _ _ => Nat.zero_le _
    exact fun _ => trivial
  swap
  · obtain ⟨_, _ | _, s⟩ := s
    exacts [trivial, Law.calls_map.2 (calls_won up (d := 0) s.2 _ ((b s.1.1).hash _) y)]
  rcases x with x | c
  · simp only [drawnTable, IdealKeygen.drawn]; split_ifs
    swap; · exact j.zero_le
    refine Law.spends_map.2 (spends_late (P := fun _ i => 0 ≤ i) x s.2 j.zero_le (fun x hx => ?_) (fun _ => ?_) hx)
    swap; · exact j.zero_le
    exact Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.2.2.1.1).serve s.2.2.1.1.2.1.pk x hx s.2.2.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  · obtain ⟨_ | t, s⟩ := s
    exacts [j.zero_le, fun _ _ _ _ => j.zero_le]
end
/-- The solvers for the dealer, below the layer showing. -/
abbrev dealtOpening := dealtTable up (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret; let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ)); let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
abbrev dealtCircular := dealtTable up (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest; let y ← call (); let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows)
theorem dealtOpening_asks (B) : Asks ((dealtOpening up).run B ()) 1 := by
  refine dealt_sends up _ ?_ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem dealtCircular_asks (B) : Asks ((dealtCircular up).run B ()) 1 := by
  refine dealt_sends up _ ?_ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
/-- The solvers of the generator and of the lock, with no change. -/
abbrev blocks := pointed (Reductions.toBlocks caps engine) id (·.1.pk) fun y s n =>
  won up n ((Sign.marking caps engine (fun _ => call ()) s.1).hash s.2.2) s.1.1.pk y
abbrev locks := pointed (Reductions.toLock caps engine) id (·.pk) fun y s n =>
  won up n ((Sign.locking caps engine s.1).hash s.2.2) s.1.pk y
theorem blocks_shaped : Sign.Shaped (blocks up) Sign.Call.isOra (fun _ => false) (·.1.2.2) (fun _ => 1) (fun s => Sign.Few caps s.1) 35 :=
  pointed_shaped (Two.Sign.labelled_shaped caps engine _ fun _ => calls_one _).1 fun y s n => Law.calls_mono
    (calls_won up n _ ((Sign.marking_use caps engine (fun _ => call ()) _ 1 (fun _ => le_rfl) s.1).hash s.2.2) y) (by decide)
theorem locks_shaped : Sign.Shaped (locks up) Sign.Call.isOra Lock.Call.isOracle (·.1.2.2) id (fun s => Sign.Small caps s.1) 6 ∧
    (locks up).Steps Sign.Call.isOra (onBelow (!Lock.Call.isOracle ·)) (fun _ => True) 1 := by
  have a := Sign.locking_counts caps engine (Sum.elim Lock.Call.isOracle fun _ => true) 1 0 6 (fun _ => le_rfl)
    (fun x h => by simp [h]) le_rfl
  have b := Sign.locking_counts caps engine (onBelow (!Lock.Call.isOracle ·)) 0 1 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) le_rfl
  obtain ⟨c, d, -⟩ := (Two.Sign.profiles caps engine).2.2.2.2.2.1
  refine ⟨pointed_shaped c fun y s n => calls_won up n _ ((a s.1).hash _) y, pointed_steps d fun y s n => ?_⟩
  exact Law.calls_mono (calls_won up n _ ((b s.1).hash _) y) (Nat.zero_le _)
end Low
open Low

theorem opening_asks (B) : Asks ((toOpening up o).run B ()) 1 := by
  cases o
  · exact (congrArg (fun p : Unit → _ => Asks (p ()) 1) (composes ..)).mpr (dealtOpening_asks up _)
  · refine drawn_sends up ?_ B (); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks ((toCircular up o).run B ()) 1 := by
  cases o
  · exact (congrArg (fun p : Unit → _ => Asks (p ()) 1) (composes ..)).mpr (dealtCircular_asks up _)
  · refine drawn_sends up ?_ B (); exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem opening_stepped : Stepped (toOpening up o) (onBelow Tamper.ora) (fun _ => false) (fun _ => 1) 35 := by
  cases o
  · refine stepped_showing (dealt_stepped up _ ?_); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
  · exact drawn_stepped up
theorem circular_stepped : Stepped (toCircular up o) (onBelow Tamper.ora) (fun _ => false) (fun _ => 1) 35 := by
  cases o
  · refine stepped_showing (dealt_stepped up _ ?_); exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
  · exact drawn_stepped up
theorem blocks_stepped : Stepped (toBlocks o up) Tamper.ora (fun _ => false) (fun _ => 1) 35 :=
  let h := blocks_shaped up
  ⟨profile_late (shaped_profile h), _, steps_late h.2 fun _ _ i _ _ => i⟩
theorem lock_stepped : Stepped (toLock o up) Tamper.ora Lock.Call.isOracle id 6 ∧
    (toLock o up).Steps Tamper.ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b⟩ := locks_shaped up
  ⟨⟨profile_late (shaped_profile a), _, steps_late a.2 fun _ _ i _ _ => i⟩, steps_late b fun _ _ i _ _ => i⟩
theorem forger_stepped : Stepped (toForger o) Tamper.ora (fun _ => true) (max · 1) 66 :=
  stepped_late (Graupel.Release.Marks.forger_shaped caps engine) fun _ _ i => i
theorem blocks_asks (B) : Asks ((toBlocks o up).run B ()) (2 ^ 64) := by
  let make : GeneratorSeed → Prog Unit (fun _ => Streams × engine.Block) (Streams × engine.Block) := fun _ => call ()
  have few (K) : Calls (fun _ => true) (make K) 1 := calls_one _
  refine Pass.sends_layer (blocks_stepped o up).1 (m := caps.blocks) ?_ ()
  exact own_late (L := Low.blocks up)
    (move := fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1))
    (fun s => caps.blocks - s.1.2.1.blocks.length) (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
    (fun x s k hx l => Law.spends_map.2 (Two.Sign.marking_step caps engine make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _) x hx s.1 (fun s j => caps.blocks - s.2.1.blocks.length ≤ j)
      ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩ fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩))
    (fun _ _ _ l _ _ => l)
    (fun y s => Law.calls_mono (calls_won up s.2 _ ((Sign.marking_use caps engine make _ 0 (fun _ => le_rfl) s.1.1).hash s.1.2.2) y)
      (Nat.zero_le _)) B
end Graupel.Turns.Keys.Strong
