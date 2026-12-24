import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Turns.Whole.Proof.CostsSteps
import Graupel.Turns.Whole.Proof.HeldCount
import Graupel.Turns.Whole.Proof.MoreCount
import Graupel.Turns.Whole.Proof.NumGains
import Graupel.Turns.Whole.Proof.Through
/-! # Graupel with tokens: the calls of the layers down to the ideal signer, and of the solvers below it -/
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (Counts calls_lot calls_opens calls_then steps_of)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Look)
variable {α β : Type} {E : Sign.Engine} {S : Up.Setup E} (T : Rosters S) (N : Links S) (C : Sign.Caps)
attribute [local irreducible] Late.look in
theorem side_toHanded : (toHanded T N C α).Steps Op.isOra (onSide fun _ => true) (fun _ => True) 128 := by
  have below {γ : Type} (x : Held.Ask S) (f : _ → Lower C S γ) {j} (u : ∀ y, Law.Calls (onSide fun _ => true) (f y) j) :
      Law.Calls (onSide fun _ => true) (call (Sum.inl x) >>= f : Lower C S γ) j := ⟨j.zero_le, u⟩
  have look (s : Late C S) (st y) : Law.Calls (onSide fun _ => true) (s.look st y) 1 := by
    rcases Classical.em (∃ x h, s.lots.stage h = .opened st (y, x)) with h | h
    · rw [Late.look, dif_pos h]; trivial
    · rw [Late.look, dif_neg h]; exact calls_one _
  have looks (s : Late C S) (P st L) : Law.Calls (onSide fun _ => true) (s.looks P st L) 128 := by
    unfold Late.looks
    exact calls_each (n := 1) fun k => calls_ite (look ..) trivial
  have opening (s : Late C S) (h x) : Law.Calls (onSide fun _ => true) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  refine steps_of (fun _ => below _ _ fun _ => below _ _ fun _ => below _ _ fun _ => trivial) (fun x s hx => Law.calls_map.2 ?_)
    fun _ _ => trivial
  rcases x with z | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | ⟨st, y, u⟩ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | _ | x
  · exact (hx rfl).elim
  all_goals simp only [imitating]
  · cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases handle (C := C) (E := E) none r
    · trivial
    · exact calls_add (m := 0) (calls_ite (calls_add (m := 0) (looks ..) fun _ => below _ _ fun _ _ _ => trivial)
        (Law.calls_map.2 (calls_sample _))) fun _ => opening ..
  · refine Law.calls_map.2 ?_
    unfold State.test State.read
    split_ifs
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.2.lots.place st u
      exacts [trivial, Law.calls_mono (n := 2) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (by omega)]
  · cases t.handle (C := C)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases t.handle (C := C)
    · trivial
    · exact calls_add (m := 0) (calls_ite (calls_add (m := 0) (looks ..) fun _ => below _ _ fun _ => trivial) (calls_sample _))
        fun _ => opening ..
  · exact Law.calls_map.2 (calls_ite (below _ _ fun _ => trivial) (calls_sample _))
  · exact Law.calls_map.2 (calls_ite (below _ _ fun _ => trivial) (calls_sample _))
  · exact calls_le (n := 0) (m := 0) (calls_ite (calls_call _ le_rfl) (below _ _ fun _ => trivial)) (fun _ => calls_ite
      (Law.calls_map.2 (calls_ite (below _ _ fun _ => trivial) (calls_sample _))) trivial) (Nat.zero_le _)
  · exact below _ _ fun _ => trivial
theorem side_toHeld (look : Look S α β) : (Held.toHeldWith T look).Steps Held.Ask.isOra (onSide fun _ => true) (fun _ => True) 128 := by
  have bare (q : Held.Step S) (D) : Law.Calls (onSide fun _ => true) (Held.bare T q D) 128 := by
    have read (cell hidden known) : Law.Calls (onSide fun _ => true)
        (Offsets.streams (fun z => (call (Sum.inr z) : Held.Under S _)) cell hidden known) 128 :=
      calls_each (n := 1) fun _ => calls_ite (calls_one _) trivial
    cases q <;> simp only [Held.bare, Offsets.Setting.answer] <;> try trivial
    all_goals split <;> try trivial
    · exact calls_ite (calls_add (m := 0) (read ..) fun _ _ _ => trivial) trivial
    · exact calls_ite (calls_add (m := 0) (read ..) fun _ => trivial) trivial
  refine steps_of (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ _ => trivial⟩⟩⟩) (fun x s hx => ?_)
    fun _ _ => trivial
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | _
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · cases x <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact calls_ite ⟨Nat.zero_le _, fun _ => trivial⟩ trivial
  · exact calls_ite trivial (Law.calls_map.2 (bare ..))
  · refine calls_ite (calls_add (m := 0) (bare ..) ?_) trivial
    rintro ⟨_ | ⟨k, i, v⟩, D⟩
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.y k
      exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · exact Law.calls_map.2 (calls_sample _)
theorem counts_toTokens (r) : Counts (Sign.Tokens.toTokens E r) Sign.Tokens.Call.isOra Sign.Call.isOra id 1 1 := by
  have one (c x s) : Law.Calls c ((Sign.Tokens.toTokens E r).host x s) 1 := by
    obtain ⟨e, up⟩ := s
    rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, x⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun | none => trivial | some _ => fun _ _ => trivial⟩
    · simp only [Sign.Tokens.toTokens]
      split
      · split
        exacts [⟨Bool.toNat_le _, fun _ => True.intro⟩, True.intro]
      · exact True.intro
    · simp only [Sign.Tokens.toTokens]
      split
      · next o _ =>
          refine calls_ite True.intro (calls_ite True.intro ?_)
          cases o.y; exacts [True.intro, ⟨Bool.toNat_le _, fun _ => True.intro⟩]
      · exact True.intro
  refine ⟨⟨(fun _ => none, false)⟩, fun x s hx => ?_, steps_of (fun _ => trivial) (fun x s _ => one _ x s) fun _ _ => trivial,
    steps_of (fun _ => trivial) (fun x s _ => one _ x s) fun _ _ => trivial⟩
  rcases x with z | _ | _ | _ | _ <;> try cases hx
  exact ⟨call (Sum.inl (Sign.Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩
theorem counts_ownMasks : Counts (Sign.Tokens.ownMasks E) Sign.Tokens.Call.isOra Sign.Tokens.Call.isOra (max · 1) 0 1 :=
  ⟨⟨()⟩, Sign.Tokens.masks_profile, Sign.Tokens.masks_steps fun x hx => by simp [hx],
    Sign.Tokens.masks_steps fun _ _ => Bool.toNat_le _⟩
end Graupel.Proof.Two.Whole.Wide.Tokens

namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Whole (Pays Tallied byMark sided steps_empty costs_call costs_map costs_via costs_serve)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages own_weaker)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Two.Up.Tokens.Held (counts_held counts_sign)
open Graupel.Solver (shaped_profile Counted)
section
variable {I Q α I' Q' α' X : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {c : ℕ → ℕ} {A : I → Prog Q R α} {q m w s : ℕ}
/-- A caller with q oracle calls and m messages, under a layer with these counts. -/
theorem under (h : Up.Counts L o o' c w s) (two : c 2 < 2 * 2) (a : (∀ i, Law.Calls o (A i) q) ∧ Sends o A m) :
    (∀ i, Law.Calls o' (L.run A i) (q + w * (m + 2))) ∧ Sends o' (L.run A) (s * (m + 2)) :=
  ⟨calls_layer h.profile two (h.own a.2 le_rfl) a.1, h.sent a.2⟩
theorem under_shaped {data : L.σ → X} {Inv} (h : Sign.Shaped L o o' data c Inv w) (two : c 2 < 2 * 2)
    (a : (∀ i, Law.Calls o (A i) q) ∧ Sends o A m) (i) : Law.Calls o' (L.run A i) (q + w * (m + 2)) :=
  calls_layer (shaped_profile h) two (own_weaker (by rintro (_ | _) u; exacts [u, rfl])
    ((Pass.owns _ _ _ _ _ _ _ _ L o _ A m a.2).1 _ _ h.2)) a.1 i
theorem sent_shaped {data : L.σ → X} {Inv Inv'} (h : Sign.Shaped L o o' data c Inv w) (st : L.Steps o (onBelow (!o' ·)) Inv' s)
    (a : Sends o A m) : Sends o' (L.run A) (s * (m + 2)) :=
  Pass.sends_layer (shaped_profile h) ((Pass.owns _ _ _ _ _ _ _ _ L o _ A m a).1 _ _ st)
theorem tallied (h : Up.Counts L o o' c w s) [IsEmpty L.Z] : Tallied L o o' c w s 0 := ⟨h.profile, h.calls, h.sends, steps_empty L⟩
end
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
attribute [local irreducible] Law.Calls in
/-- The calls and messages of a caller of the game on single attempts, once the blocks are fresh. -/
theorem fresh_limits {X q m} (r) (one : (∀ i, Law.Calls Tokens.Call.isOra (X i) q) ∧ Sends Tokens.Call.isOra X m) :
    let Y := toInner.run ((toCore engine.toEngine).run ((Sign.Tokens.toTokens engine r).run ((Sign.Tokens.ownMasks engine).run
      (Up.Tokens.Held.caller (rosters E Z C) caps 0 ((Tokens.toHanded (rosters E Z C) (links F Z C) caps _).run
        ((Tokens.control (rosters E Z C) (links F Z C) caps _).run X))))))
    (∀ i, Law.Calls Sign.Call.isOra (Y i) (q + 690 * m + 1384)) ∧ Sends Sign.Call.isOra Y (2 * m + 12) := by
  intro Y
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  have two := under (Tokens.counts_control (rosters E Z C) (links F Z C) caps _) (by decide) one
  have three := (under (Tokens.counts_toHanded (rosters E Z C) (links F Z C) caps _) (by decide) two).1
  have light := Tokens.light_toHanded (rosters E Z C) (links F Z C) caps _
    (Tokens.light_control (rosters E Z C) (links F Z C) caps _ one.2)
  have four := under (counts_held (rosters E Z C) fun a _ _ => a) (by decide) ⟨three, light⟩
  have five := under (counts_sign (rosters E Z C) caps 0 _) (by decide) four
  have six := under (Tokens.counts_toTokens r) (by decide) (under Tokens.counts_ownMasks (by decide) five)
  have seven := And.intro (under_shaped core.1 (by decide) six) (sent_shaped core.1 core.2 six.2)
  have eight := And.intro (under_shaped mid.1 (by decide) seven) (sent_shaped mid.1 mid.2 seven.2)
  refine ⟨fun i => Law.calls_mono (eight.1 i) ?_, fun i => Law.calls_mono (eight.2 i) ?_⟩ <;> omega
attribute [local irreducible] Law.Calls in
theorem costs : Costs := fun E F Z C A qH M b => by
  refine ⟨Sign.Tokens.opening_asks _, Sign.Tokens.circular_asks _, asks_blocks F Z C A, asks_lock F Z C A, fun x => ?_⟩
  have one := under (counts_watched (C := C)) (by decide) ⟨fun i => (b i).1, fun i => (b i).2⟩
  rw [← watched_eq] at one
  exact Law.calls_mono (under_shaped (LastMessage.forger_shaped caps engine) (by decide) (fresh_limits none one) x) (by omega)

namespace Solver
section
variable (top : Top F Z C) (r : Sign.Output) (A : Adversary F Z (Forgery types))
theorem run_carried : (carried top r).run A = (Sign.Tokens.toTokens engine r).run ((Sign.Tokens.ownMasks engine).run
    (Up.Tokens.Held.caller (rosters E Z C) caps 0 ((Tokens.toHanded (rosters E Z C) (links F Z C) caps _).run
      ((Tokens.control (rosters E Z C) (links F Z C) caps _).run (top.run A))))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))))))
theorem run_tableless : (tableless top r).run A = (toCore engine.toEngine).run ((carried top r).run A) := composes ..
theorem run_fresh : (freshBlocks top r).run A = toInner.run ((tableless top r).run A) := composes ..
end
variable (F Z C) (A : Adversary F Z (Forgery types))
theorem carried_eq (r) : (carried (watching F Z C) r).run A = Whole.carried F Z C A r := by
  rw [run_carried, show (watching F Z C).run A = watched F Z C A from composes ..]; rfl
theorem tableless_eq (r) : (tableless (watching F Z C) r).run A = Whole.tableless F Z C A r :=
  (run_tableless ..).trans (congrArg _ (carried_eq F Z C A r))
theorem fresh_eq (r) : (freshBlocks (watching F Z C) r).run A = Whole.freshBlocks F Z C A r :=
  (run_fresh ..).trans (congrArg _ (tableless_eq F Z C A r))
theorem run_opening : (opening F Z C).run A = Sign.Tokens.toOpening.run (Whole.carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_circular : (circular F Z C).run A = Sign.Tokens.toCircular.run (Whole.carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_generator : (generator F Z C).run A = (Sign.Tokens.toBlocks caps engine).run (Whole.tableless F Z C A flag) :=
  (composes ..).trans (congrArg _ (tableless_eq F Z C A flag))
theorem run_lock (m) : (lock F Z C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Tokens.toLock caps engine).run (Whole.freshBlocks F Z C A flag)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (fresh_eq F Z C A flag))))
theorem run_forger : (forger F Z C).run A = (LastMessage.toForger caps engine).run (Whole.freshBlocks F Z C A none) :=
  (composes ..).trans (congrArg _ (fresh_eq F Z C A none))
theorem named : Named := fun _ F Z C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
variable (E) in
theorem layered (r) : Tallied (Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) Tokens.Call.isOra Tokens.Op.isOra id 32 128 0 ∧
    Tallied (Tokens.toHanded (rosters E Z C) (links F Z C) caps Sign.Output) Tokens.Op.isOra Up.Tokens.Held.Ask.isOra (max · 2) 3 2 128 ∧
    Tallied (Up.Tokens.Held.toHeld (rosters E Z C) Sign.Output) Up.Tokens.Held.Ask.isOra Up.Tokens.Held.Call.isOra id 3 1 128 ∧
    Tallied (Up.Tokens.Held.toSign (rosters E Z C) caps 0 Sign.Output) Up.Tokens.Held.Call.isOra Sign.Tokens.Call.isOra id 133 1 0 ∧
    Tallied (Sign.Tokens.ownMasks engine) Sign.Tokens.Call.isOra Sign.Tokens.Call.isOra (max · 1) 0 1 0 ∧
    Tallied (Sign.Tokens.toTokens engine r) Sign.Tokens.Call.isOra Sign.Call.isOra id 1 1 0 :=
  have b := Tokens.counts_toHanded (rosters E Z C) (links F Z C) caps Sign.Output
  have c := counts_held (rosters E Z C) fun (a : Sign.Output) _ _ => a
  have d := Tokens.counts_ownMasks (E := engine)
  have none : IsEmpty Empty := inferInstance
  ⟨@tallied _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Tokens.counts_control ..) none, ⟨b.profile, b.calls, b.sends, Tokens.side_toHanded ..⟩,
    ⟨c.profile, c.calls, c.sends, Tokens.side_toHeld ..⟩, @tallied _ _ _ _ _ _ _ _ _ _ _ _ _ _ (counts_sign ..) none,
    ⟨d.profile, d.calls, d.sends, Sign.Tokens.masks_steps fun _ _ => le_rfl⟩,
    @tallied _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Tokens.counts_toTokens r) none⟩
variable {F Z C A} {top : Top F Z C} (r : Sign.Output)
variable (top) in
/-- The counts of a first layer. -/
structure Fit : Prop where
  counts : Up.Counts top Move.isOracle Tokens.Call.isOra (max · 1) 16 112
  pays : Pays top (byMark Tokens.Call.isOra 2 84928) 1 (fun x => if x.isOracle then max 2 1 else 16 * 2 + 112 * 84928 + 440 * 1)
    (0 + (3 * 2 + 84928)) (0 + 2 * 2)
theorem fit_watching : Fit (watching F Z C) := ⟨counts_watched, pays_watched⟩
variable (fit : Fit top)
include fit
theorem profile_carried : (carried top r).Profile Move.isOracle Sign.Call.isOra fun k => max (max (max k 1) 2) 1 :=
  let ⟨a, b, c, d, e', e⟩ := layered E F Z C r
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    fit.counts.profile a.1) b.1) c.1) d.1) e'.1) e.1
theorem profile_fresh : (freshBlocks top r).Profile Move.isOracle Sign.Call.isOra (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_carried r fit) (shaped_profile core.1)) (shaped_profile mid.1))
    fun k => by omega
variable {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_carried : Counted (carried top r) Move.isOracle Sign.Call.isOra A 2 (10 ^ 7 * (M + 2)) := by
  obtain ⟨a, b, c, d, e', e⟩ := layered E F Z C r
  have p := (((((fit.pays.comp (a.pays (d := 2) (d' := 2) (g := 663) (k := 84928) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 266) (k := 663) le_rfl le_rfl (by norm_num))).comp
    (c.pays (d := 1) (d' := 1) (g := 135) (k := 266) le_rfl le_rfl (by norm_num))).comp
    (d.pays (d := 1) (d' := 1) (g := 2) (k := 135) le_rfl le_rfl (by norm_num))).comp
    (e'.pays (d := 1) (d' := 1) (g := 2) (k := 2) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 1) (k := 2) le_rfl le_rfl (by norm_num))
  exact ⟨⟨_, profile_carried r fit, rfl⟩, p.own sends (k := 10 ^ 7) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_carried : (carried top r).Own Move.isOracle (messages Sign.Call.isOra) A (28672 * (M + 2) + 524) := by
  obtain ⟨a, b, c, d, e', e⟩ := layered E F Z C r
  have := own_messages e.1 e.2.2.1 (own_messages e'.1 e'.2.2.1 (own_messages d.1 d.2.2.1 (own_messages c.1 c.2.2.1
    (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1 ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ fit.counts.sends))))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_tableless : Counted (tableless top r) Move.isOracle Sign.Call.isOra A 2 (10 ^ 7 * (M + 2)) ∧
    (tableless top r).Own Move.isOracle (messages Sign.Call.isOra) A (28672 * (M + 2) + 526) := by
  obtain ⟨core, -⟩ := Sign.profiles caps engine
  have told := told_carried r fit sends
  have two := (counted_carried r fit sends).comp told (shaped_profile core.1) rfl core.1.2
  have told2 := own_messages (shaped_profile core.1) core.2 told
  simp only [zero_mul, add_zero, one_mul] at two told2
  exact ⟨two, told2⟩
theorem counted_fresh : Counted (freshBlocks top r) Move.isOracle Sign.Call.isOra A 2 (10 ^ 7 * (M + 2)) ∧
    (freshBlocks top r).Own Move.isOracle (messages Sign.Call.isOra) A (28672 * (M + 2) + 528) := by
  obtain ⟨-, mid, -⟩ := Sign.profiles caps engine
  obtain ⟨two, told⟩ := counted_tableless r fit sends
  have three := two.comp told (shaped_profile mid.1) rfl mid.1.2
  have told3 := own_messages (shaped_profile mid.1) mid.2 told
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
end Solver
end Graupel.Turns.Whole
