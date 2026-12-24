import Graupel.Proof.IdealKeygen.Solvers
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Counts
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the calls of the layers on the table -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages spends_right)
open Graupel.Proof.Sign.Tokens.Listed (calls_wins)
open Graupel.Solver (shaped_profile)
open Graupel.Release (noted_shaped)
open Graupel.Tamper (Named Near Stepped ora late profile_late steps_late stepped_late spends_late own_late)
open Graupel.IdealKeygen (Choice profile_drawn steps_drawn)

/-! ## The layer showing -/
theorem showing_profile : showing.Profile (onBelow ora) ora id :=
  profile_drawn fun _ _ hx => ⟨_, rfl, fun _ => ⟨hx, le_rfl, fun _ => trivial⟩⟩
section
variable {I' Q' α' : Type} {R' : Q' → Type}
  {L : Layer (Sign.Public engine.toEngine) (Named (Sign.Reply engine.toEngine) (GeneratorSeed × Near)) Sign.Output I' R' α'}
/-- The layer showing adds no call to a step of the layer below it. -/
theorem steps_showing {c : Q' → Bool} {e : Bool} {Inv w} (h : L.Steps ora (Sum.elim c fun _ => e) Inv w) :
    (showing.comp L).Steps (onBelow ora) (Sum.elim c fun _ => e) (fun s => Inv s.2) w := by
  refine ⟨fun i => Law.spends_bind.2 (spends_right (h.first i)), fun x s hx i => ?_,
    fun a s i => Law.calls_iff.2 (spends_right (Law.calls_iff.1 (h.last a s.2 i)))⟩
  obtain ⟨⟨_ | t, u⟩, s⟩ := s <;> rcases x with x | c
  · exact Law.spends_map.2 (Law.spends_bind.2 (spends_right (h.host x s hx i)))
  · exact i
  · exact (congrArg (fun p => Law.Spends _ (_ <$> Prog.serve _ p s) _ _) (if_neg (by simpa using hx))).mpr i
  · exact i
theorem stepped_showing {o' c w} (h : Stepped L ora o' c w) : Stepped (showing.comp L) (onBelow ora) o' c w :=
  let ⟨p, _, s⟩ := h; ⟨Pass.profile_comp showing_profile p, _, steps_showing s⟩
end
theorem showing_hinted {B} (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted (showing.run B i) :=
  Key.leaves_run showing h (fun _ _ w => w) i

/-! ## The solvers on the table -/
section
variable {Q D τ : Type} {R : Q → Type}
theorem late_sends (rows : Sign.Holder → Prog Q R (Sign.Rowed engine.toEngine)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) {no}
    (move : D → _ → Bool × _) (B) : Sends (fun _ => false) ((late (Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine rows) id id)
      Sign.Call.isOra no false fun d s => pure (move d s)).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (profile_late (shaped_profile (noted_shaped (Sign.Tokens.Listed.tabled_shaped caps engine rows one).1
    fun _ _ i => i))) ?_
  exact own_late (L := Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine rows) id id) (move := fun d s => pure (move d s))
    (fun _ => 0) (fun i => Law.spends_map.2 (Law.spends_of_calls (Two.Sign.tabled_first caps engine rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _))
    (fun x s k hx _ => Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.1.1).serve s.1.1.2.1.pk x hx s.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)) (fun _ _ j _ => j.zero_le) (fun o s => calls_wins ((b s.1.1).forges s.1.1.2.1.pk o _)) B
variable {start : Sign.Holder → Prog Q R (Halves × τ)} {finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Halves)}
theorem planted_shaped : Sign.Shaped (Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id id)
    Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped (Sign.Tokens.Listed.tabled_shaped caps engine (R := R) (fun _ => pure (0, 0, 0)) fun _ => trivial).1 fun _ _ i => i
theorem tabled_profile : (tabled start finish).Profile (onBelow ora) (fun _ => false) fun _ => 1 :=
  profile_drawn (profile_late (shaped_profile planted_shaped))
theorem tabled_stepped : Stepped (tabled start finish) (onBelow ora) (fun _ => false) (fun _ => 1) 35 := by
  refine ⟨tabled_profile, fun _ => True, ?_⟩
  unfold tabled
  refine steps_drawn (Inv := fun _ => True) (steps_late (Inv := fun _ => True) planted_shaped.2 ?_) ?_ ?_
  · exact fun _ _ i => i
  · intro _ _ _ k _
    change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (Lock.calls_none (r := fun x => call (Sum.inl x))
      (fun _ => calls_call _ le_rfl) _) ?_ le_rfl) (Nat.zero_le _) fun _ _ _ => trivial
    exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
theorem tabled_sends (one : ∀ k, Calls (fun _ => true) (start k) 1) (B) : Sends (fun _ => false) ((tabled start finish).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer tabled_profile (Sign.SetAt.own_of (tabled start finish) _ _ (fun _ => 0) 1
    (fun _ => Law.spends_map.2 fun _ _ k _ => ?_) (fun x s j hx _ => ?_) (fun o s => ?_) B)
  · change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)) le_rfl
      fun _ _ _ => Nat.zero_le _
    exact fun _ => trivial
  swap
  · obtain ⟨_, _ | _, s⟩ := s
    exacts [trivial, Law.calls_map.2 (calls_wins ((b s.1.1).forges s.1.1.2.1.pk o _))]
  rcases x with x | c
  · simp only [tabled, IdealKeygen.drawn]; split_ifs
    swap; · exact j.zero_le
    refine Law.spends_map.2 (spends_late (P := fun _ i => 0 ≤ i) x s.2 j.zero_le (fun x hx => ?_) (fun _ => ?_) hx)
    swap; · exact j.zero_le
    exact Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.2.2.1.1).serve s.2.2.1.1.2.1.pk x hx s.2.2.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  · obtain ⟨_ | t, s⟩ := s
    exacts [j.zero_le, fun _ _ _ _ => j.zero_le]
end
/-- The solvers for the dealer, below the layer showing. -/
abbrev dealtOpening := late Whole.Pass.toOpening Sign.Call.isOra Tamper.any false
  fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)
abbrev dealtCircular := late Whole.Pass.toCircular Sign.Call.isOra Tamper.any false
  fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)
theorem dealtOpening_asks (B) : Asks (dealtOpening.run B ()) 1 := by
  refine late_sends _ ?_ _ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem dealtCircular_asks (B) : Asks (dealtCircular.run B ()) 1 := by
  refine late_sends _ ?_ _ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
variable (o : Origin)
theorem opening_asks (B) : Asks ((toOpening o).run B ()) 1 := by
  cases o
  · exact (congrArg (fun p : Unit → _ => Asks (p ()) 1) (composes ..)).mpr (dealtOpening_asks _)
  · refine tabled_sends ?_ B (); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks ((toCircular o).run B ()) 1 := by
  cases o
  · exact (congrArg (fun p : Unit → _ => Asks (p ()) 1) (composes ..)).mpr (dealtCircular_asks _)
  · refine tabled_sends ?_ B (); exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem opening_stepped : Stepped (toOpening o) (onBelow ora) (fun _ => false) (fun _ => 1) 35 := by
  cases o
  exacts [stepped_showing (stepped_late Whole.Pass.opening_shaped fun _ _ i => i), tabled_stepped]
theorem circular_stepped : Stepped (toCircular o) (onBelow ora) (fun _ => false) (fun _ => 1) 35 := by
  cases o
  exacts [stepped_showing (stepped_late Whole.Pass.circular_shaped fun _ _ i => i), tabled_stepped]

/-! ## The layer toCore -/
theorem core_stepped : Stepped (toCore o) (onBelow ora) ora (max · 1) 0 := by
  cases o
  exacts [stepped_showing Tamper.core_stepped.1, IdealKeygen.core_stepped]
theorem core_profile : (toCore o).Profile (onBelow ora) ora (max · 1) := (core_stepped o).1
theorem core_sends : (toCore o).Steps (onBelow ora) (messages ora) (fun _ => True) 1 := by
  cases o
  exacts [steps_showing Tamper.core_stepped.2, IdealKeygen.core_sends]
theorem through_core {B} {v : Gains} (b : v.Bounds (onBelow ora) B) : (v.under (max · 1) 0).Bounds ora ((toCore o).run B) := by
  cases o
  exacts [(core_stepped .dealer).gains ((none, ()), none, ⟨0, 0, 0, 0, 0⟩) b, IdealKeygen.through_core b]
/-- The layer toCore lets no signature with more than 55 hints through. -/
theorem core_hinted {B} (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toCore o).run B i) := by
  cases o
  · refine (congrArg (fun p => Leaves _ (p i)) (composes ..)).mpr (Tamper.leaves_passing ?_ ?_ (showing_hinted h) i)
    exacts [fun _ _ w => w, nofun]
  · exact IdealKeygen.core_hinted h i
end Graupel.Turns.Keys.WithTokens
