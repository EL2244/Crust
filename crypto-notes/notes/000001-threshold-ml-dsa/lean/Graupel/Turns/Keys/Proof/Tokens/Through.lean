import Graupel.Proof.IdealKeygen.Solvers
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Costs
import Graupel.Turns.Whole.Proof.Pass.Upward
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the calls of the layers above the ideal signer -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Whole (Pays Tallied sided costs_add costs_map costs_call costs_via)
open Graupel.Proof.Up (Counts tests calls_streams calls_digest calls_steer calls_then)
open Graupel.Proof.Two.Up.Tokens.Held (Ask Fits)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Tamper (Change ora)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

/-- Marks the calls that m marks, among calls with a change and a choice. -/
abbrev below₂ {Q D D₀ : Type} (m : Q → Bool) : (Q ⊕ D) ⊕ D₀ → Bool := onBelow (onBelow m)
section
variable {I Q α I' Q' α' D D' : Type} {R : Q → Type} {R' : Q' → Type} [∀ x, Nonempty (R x)] {L : Layer I R α I' R' α'} {m : Q → Bool}
  {m' : Q' → Bool} {lost : α'} {down : D → D'} {move store} {c : ℕ → ℕ} {w k s : ℕ}
theorem tallied_both (h : Tallied L m m' c w k s) (room : 1 ≤ k) :
    Tallied (both o L m lost down move store) (below₂ m) (below₂ m') c w k s :=
  IdealKeygen.tallied_relayed (Tamper.tallied_passing h room (fun _ _ => trivial) (fun _ _ => trivial) fun _ _ => trivial) room
theorem counts_both (h : Counts L m m' c w k) (room : 1 ≤ k) : Counts (both o L m lost down move store) (below₂ m) (below₂ m') c w k :=
  IdealKeygen.counts_relayed (Tamper.counts_passing h room (fun _ _ => trivial) fun _ _ => trivial) room
/-- A layer that sends at most w messages for each message, and none in its other steps, does so with both calls too. -/
theorem sends_both {u : Q → Bool} {u' : Q' → Bool} (room : 1 ≤ w) (first : ∀ i, Law.Calls (onBelow (!u' ·)) (L.first i) 0)
    (host : ∀ x s, Law.Calls (onBelow (!u' ·)) (L.host x s) (w * (!u x).toNat)) (last : ∀ a s, Law.Calls (onBelow (!u' ·)) (L.last a s) 0)
    {A M} (sends : Sends (below₂ u) A M) : Sends (below₂ u') ((both o L m lost down move store).run A) (w * M) := by
  have wide {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} {n} (h : Law.Calls (onBelow (!u' ·)) p n) :
      Law.Calls (onBelow (!below₂ u' ·)) ((p.via (Tamper.widen (D' := D'))).via (IdealKeygen.widen (D := o.Choice) (ρ' := Halves))) n := by
    induction p generalizing n with
    | ret a => trivial
    | draw q f ih => exact fun b hb => ih b (h b hb)
    | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
  have one : 1 ≤ w * 1 := by omega
  refine Tokens.sends_run (both o L m lost down move store) (fun i => Law.calls_map.2 (Law.calls_map.2 ?_)) (fun x ⟨t, b, s⟩ => ?_)
    (fun a ⟨t, b, s⟩ => ?_) sends
  · exact (congrArg (Law.Calls _ · _) (Hop.via_map ..)).mpr (Law.calls_map.2 (wide (first i)))
  · rcases x with (x | d) | d
    · refine calls_ite (Law.calls_map.2 ?_) trivial
      by_cases h : b.isSome ∨ m x
      · exact (congrArg (fun p => Law.Calls _ (Prog.via _ p) _) (Tamper.host_live _ _ _ _ _ x (b, s) h)).mpr
          ((congrArg (Law.Calls _ · _) (Hop.via_map ..)).mpr (Law.calls_map.2 (wide (host x s))))
      · exact (congrArg (fun p => Law.Calls _ (Prog.via _ p) _) (Tamper.host_refused _ _ _ _ _ x (b, s) h)).mpr trivial
    · cases t <;> cases b
      exacts [⟨one, fun _ => trivial⟩, trivial, trivial, trivial]
    · cases t
      exacts [trivial, ⟨one, fun _ => trivial⟩]
  · cases b
    · trivial
    · exact (congrArg (Law.Calls _ · _) (Hop.via_map ..)).mpr (Law.calls_map.2 (wide (last a s)))
theorem leaves_both {P : α → Prop} {P' : α' → Prop} (h : ∀ a s, P a → Leaves P' (L.last a s)) (u : P' lost) {A}
    (v : ∀ i, Leaves P (A i)) (i) : Leaves P' ((both o L m lost down move store).run A i) :=
  IdealKeygen.leaves_relayed (Tamper.leaves_late (L := Tamper.wider L D') (fun a s w => Tamper.leaves_widen (h a s w)) u) v i
end

/-! ## The layers -/
theorem pays_toWide {d g e : ℕ} : Pays (silent F Z C) (Whole.rateAbove d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 440 * e) (3 * d) 0 :=
  have p := Whole.pays_toWide (F := F) (Z := Z) (C := C) (d := d) (g := g) (e := e)
  ⟨fun _ => Proof.Whole.Costs.mono (n := d + (d + (d + 0))) (costs_add (Whole.costs_relay _) fun _ => costs_add (Whole.costs_relay _)
    fun _ => costs_add (Whole.costs_relay _) fun _ => Proof.Whole.costs_drawn fun _ => Proof.Whole.costs_drawn fun _ =>
      costs_pure) (by omega), p.host, p.last⟩
theorem tallied_toWide : Tallied (toWide F Z o C) (isOracle o) (below₂ Tokens.Call.isOra) (max · 1) 16 112 440 := by
  refine IdealKeygen.tallied_relayed (Tamper.tallied_passing (L := silent F Z C) ⟨Whole.profile_toWide,
    LastMessage.steps_of_pays (pays_toWide F Z C (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    LastMessage.steps_of_pays (pays_toWide F Z C (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    LastMessage.steps_of_pays (pays_toWide F Z C (d := 0) (g := 0) (e := 1)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩
    (by decide) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => ⟨show 1 ≤ 111 by decide, fun _ => trivial⟩)
    fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (by decide)
  all_goals rintro (y | y) <;> first | exact le_rfl | exact Nat.zero_le _ | cases y <;> first | exact le_rfl | exact Nat.zero_le _
theorem counts_toWide : Counts (toWide F Z o C) (isOracle o) (below₂ Tokens.Call.isOra) (max · 1) 16 112 :=
  let t := tallied_toWide F Z o C
  ⟨(inferInstance : Nonempty (Holding F Z)).elim fun s => ⟨(none, none, s)⟩, t.1, t.2.1, t.2.2.1⟩
theorem tallied (r) : Tallied (control F Z o C) (below₂ Tokens.Call.isOra) (below₂ Tokens.Op.isOra) id 32 128 0 ∧
    Tallied (toHanded F Z o C) (below₂ Tokens.Op.isOra) (below₂ Ask.isOra) (max · 2) 3 2 128 ∧
    Tallied (toHeld E Z o C) (below₂ Ask.isOra) (below₂ Up.Tokens.Held.Call.isOra) id 3 1 128 ∧
    Tallied (toSign E Z o C) (below₂ Up.Tokens.Held.Call.isOra) (below₂ Sign.Tokens.Call.isOra) id 133 1 0 ∧
    Tallied (ownMasks o) (below₂ Sign.Tokens.Call.isOra) (below₂ Sign.Tokens.Call.isOra) (max · 1) 0 1 0 ∧
    Tallied (toTokens o r) (below₂ Sign.Tokens.Call.isOra) (below₂ Sign.Call.isOra) id 1 1 0 :=
  let ⟨a, b, c, d, e, f⟩ := Whole.Solver.layered E F Z C r
  ⟨tallied_both o a (by decide), tallied_both o b (by decide), tallied_both o c le_rfl, tallied_both o d le_rfl,
    tallied_both o e le_rfl, tallied_both o f le_rfl⟩
theorem counts_control : Counts (control F Z o C) (below₂ Tokens.Call.isOra) (below₂ Tokens.Op.isOra) id 32 128 :=
  counts_both o (Tokens.counts_control ..) (by decide)
theorem counts_toHanded : Counts (toHanded F Z o C) (below₂ Tokens.Op.isOra) (below₂ Ask.isOra) (max · 2) 3 2 :=
  counts_both o (Tokens.counts_toHanded ..) (by decide)
theorem counts_listing : Counts (listing F Z o C) (below₂ Tokens.Call.isOra) (below₂ Tokens.Op.isOra) id 32 128 :=
  counts_both o (Whole.Pass.counts_control ..) (by decide)
theorem counts_shares : Counts (shares F Z o C) (below₂ Tokens.Op.isOra) Commit.Call.isOra id 6 1 := by
  unfold shares
  refine IdealKeygen.counts_twice ?_
  exact Whole.Pass.counts_shares ..
variable (E) in
theorem counts_toHeld : Counts (toHeld E Z o C) (below₂ Ask.isOra) (below₂ Up.Tokens.Held.Call.isOra) id 3 1 :=
  counts_both o (Up.Tokens.Held.counts_held _ fun a _ _ => a) le_rfl
variable (E) in
theorem counts_toSign : Counts (toSign E Z o C) (below₂ Up.Tokens.Held.Call.isOra) (below₂ Sign.Tokens.Call.isOra) id 133 1 :=
  counts_both o (Up.Tokens.Held.counts_sign ..) le_rfl
theorem counts_ownMasks : Counts (ownMasks o) (below₂ Sign.Tokens.Call.isOra) (below₂ Sign.Tokens.Call.isOra) (max · 1) 0 1 :=
  counts_both o Tokens.counts_ownMasks le_rfl
theorem counts_toTokens (r) : Counts (toTokens o r) (below₂ Sign.Tokens.Call.isOra) (below₂ Sign.Call.isOra) id 1 1 :=
  counts_both o (Tokens.counts_toTokens r) le_rfl
/-- The layers control and toHanded send two messages at most for each message above them. -/
theorem light {A M} (m : Sends (below₂ Tokens.Call.isOra) A M) :
    Sends (below₂ Ask.isOra) ((toHanded F Z o C).run ((control F Z o C).run A)) (2 * (1 * M)) := by
  have up (z) : Law.Calls (onBelow (!Tokens.Op.light caps ·)) (Tokens.asking (C := caps) (S := setup E Z C) z) 0 := calls_call _ le_rfl
  have tests (P st L x) : Law.Calls (onBelow (!Tokens.Op.light caps ·)) (Tokens.tested (C := caps) (S := setup E Z C) P st L x) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  refine sends_both o (L := Tokens.toHanded (rosters E Z C) (links F Z C) caps Sign.Output) (u := Tokens.Op.light caps) (u' := Ask.isOra)
    one_le_two (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
    (fun x s => Law.calls_map.2 ?_) (fun _ _ => trivial)
    (sends_both o (L := Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) (u' := Tokens.Op.light caps) le_rfl
      (fun _ => trivial) (fun x s => Law.calls_map.2 ?_) (fun _ _ => trivial) m)
  · by_cases hx : x.isOra
    · obtain ⟨f, e, k⟩ := (Tokens.counts_toHanded (rosters E Z C) (links F Z C) caps Sign.Output).profile x s hx
      exact Law.calls_map.1 (e ▸ Law.calls_map.2 (Law.calls_mono (Common.Hop.Pass.weigh_silent (k 0)) (Nat.zero_le _)))
    · exact Tokens.host_toHanded _ _ caps (a := 1) (fun _ _ => calls_one _) _ x _ hx
  cases x
  case pass x => cases x <;> exact calls_ite (Law.calls_map.2 (calls_one _)) trivial
  all_goals simp only [Tokens.answer]
  case ora => exact Law.calls_map.2 (calls_call _ le_rfl)
  case b1 => exact calls_ite (Law.calls_map.2 (calls_one _)) trivial
  case b2 => split; exacts [calls_ite (Law.calls_map.2 (calls_one _)) trivial, trivial]
  case b3 =>
    split
    · refine calls_le (m := 0) (tests ..) (fun y => ?_) (Nat.zero_le _)
      cases y
      · trivial
      · exact calls_add (n := 0) (m := 0) (up _) fun _ => calls_add (n := 0) (m := 0) (calls_streams up ..) fun _ => trivial
    · trivial
  case b4 =>
    split
    · split; exacts [Law.calls_map.2 (calls_one _), trivial]
    · trivial
  case bind => trivial
  case ready => trivial
  case w1 => split; exacts [calls_ite (calls_then (calls_digest up ..) (Nat.zero_le _)) trivial, trivial]
  case steer =>
    split
    · refine calls_le (m := 0) (tests ..) (fun y => ?_) (Nat.zero_le _)
      cases y; exacts [trivial, Law.calls_map.2 (calls_steer up ..)]
    · trivial
  all_goals split; exacts [Law.calls_map.2 (calls_one _), trivial]
theorem sends_masks {B M} (m : Sends (below₂ Sign.Tokens.Call.isOra) B M) :
    Sends (below₂ Sign.Tokens.Call.isOra) ((ownMasks o).run B) (1 * M) :=
  sends_both o (L := Sign.Tokens.ownMasks engine) (u' := Sign.Tokens.Call.isOra) le_rfl (fun _ => trivial) (by
    rintro (((((_ | _) | _) | _) | _) | _ | _ | _ | _) s <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) m
variable (A : Forger F Z o)
/-- The adversary against Graupel's ideal signer. -/
def signing (r : Sign.Output) := (toTokens o r).run ((ownMasks o).run (central F Z o C A))
theorem run_carried (r) : (carried F Z o C r).run A = signing F Z o C A r :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))))))
theorem run_tableless (r) : (tableless F Z o C r).run A = (toCore o).run (signing F Z o C A r) :=
  (composes ..).trans (congrArg _ (run_carried F Z o C A r))
theorem run_fresh (r) : (freshBlocks F Z o C r).run A = fresh o r ((ownMasks o).run (central F Z o C A)) :=
  (composes ..).trans (congrArg _ (run_tableless F Z o C A r))
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted_signing (i) : Leaves Key.Hinted (signing F Z o C A none i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery Crew.types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have ret {Q β : Type} {R : Q → Type} {P : β → Prop} {b : β} (h : P b) : Leaves P (pure b : Prog Q R β) := by unfold Leaves; exact h
  have a (i) : Leaves Key.Hinted ((toWide F Z o C).run A i) :=
    IdealKeygen.leaves_kept (P := fun _ => True) _ (fun _ _ => rfl) (fun f _ _ => few f) none (fun i => leaves_true (A i)) i
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((control F Z o C).run ((toWide F Z o C).run A) i) := by
    refine leaves_both o (fun _ _ h => ret ?_) ?_ a i; exacts [h, none]
  have c (i) : Leaves Key.Hinted ((toHanded F Z o C).run _ i) := leaves_both o (fun _ _ h => ret (P := Key.Hinted) h) none b i
  have d (i) : Leaves Key.Hinted ((toHeld E Z o C).run _ i) := leaves_both o (fun _ _ h => ret h) none c i
  have e (i) : Leaves Key.Hinted (central F Z o C A i) := leaves_both o (fun _ _ h => ret h) none d i
  have f (i) : Leaves Key.Hinted ((ownMasks o).run _ i) := leaves_both o (fun _ _ h => ret h) none e i
  refine leaves_both o (fun _ _ h => ret ?_) none f i
  show Key.Hinted (if _ then _ else if _ then _ else _)
  split_ifs
  exacts [none, none, h]
theorem fits (fit : Z.Fit) (few : #C ≤ Z.f) : Fits (rosters E Z C) :=
  ⟨⟨fun _ => Actual.fits _ _ _ E.host _ _ _ (fit.2.1.trans fit.2.2.1) fit.2.2.2 (Nat.lt_succ_of_le few), fun _ => le_rfl, fit.2.2.2⟩,
    fun _ => Nat.succ_le_succ fit.1, fun d m x h => aims (NoiseDraw.bits d) m h x _⟩
end Graupel.Turns.Keys.WithTokens
