import Graupel.Proof.Top.NumGains
import Graupel.Proof.Top.NumThrough
import Graupel.Statement.LastMessage.Reductions
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops Graupel.Reductions
/-! # Graupel: the adversary's limits under the layers toWide and watch -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends onBelow onSide)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {β γ : Type} {d g e n k : ℕ}

/-- A call that opens a signing run also pays for the digest of its message. -/
def rateAbove (d g : ℕ) : Below (E := E) T N C → ℕ | .ora _ => d | .w1 .. => g + 2 * d | _ => g
abbrev Priced (d g e : ℕ) (p : Mixed (E := E) T N C β) (n : ℕ) : Prop :=
  Whole.Costs (Sum.elim (Call.rate d e) (rateAbove d g)) p n
theorem priced_own {p : Code E β} (h : Whole.Costs (Call.rate d e) p n) : Priced (T := T) (N := N) (C := C) d g e (own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem priced_wide (y : Below (E := E) T N C) (h : rateAbove d g y = n) : Priced d g e (wide y) n := costs_call _ h.le
theorem priced_along {L : ByAttempt β} {f : Attempt → β → Mixed (E := E) T N C (Option γ)} (h : ∀ a v, Priced d g e (f a v) n) :
    Priced d g e (along L f) (56 * n) := costs_each fun _ => costs_elim costs_pure (h _)
theorem priced_thin (s : State E) (u : Numbers) (r x) :
    Priced (T := T) (N := N) (C := C) d g e (thin F s u r x) (16 * d + 112 * g + 312 * e) := by
  unfold thin
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact priced_wide (n := g) _ rfl
         | exact priced_wide (n := g + 2 * d) _ rfl
         | exact priced_along fun _ _ => priced_wide (n := g) _ rfl
         | exact priced_along fun _ _ => costs_map (priced_wide (n := g) _ rfl)
         | exact priced_own (costs_hash _)
         | exact priced_own (costs_digest ..)
         | exact priced_own (costs_streams ..)
         | exact priced_own (costs_name ..)
         | exact priced_own (costs_gated ..)
       · omega
       try intro _)
    | split
theorem costs_relay (z : Oracle) : Whole.Costs (sided (rateAbove d g) e) (relay (E := E) T N C z) (z.rate d e) := by
  cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_toWide : Pays (toWide F T N C) (rateAbove d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 312 * e) (3 * d + g) 0 := by
  refine ⟨fun _ => Whole.Costs.mono (n := d + (d + (d + (g + 0)))) (costs_add (costs_relay _) fun _ => costs_add (costs_relay _) fun _ =>
    costs_add (costs_relay _) fun _ => Whole.costs_drawn fun _ => costs_add (costs_call _ le_rfl) fun _ => costs_pure)
      (by omega), fun x s => ?_, fun _ _ => costs_pure⟩
  cases x with
  | oracle z => exact costs_then (costs_relay z) (by cases z <;> simp [Oracle.rate, Move.isOracle])
  | step i run x =>
    refine costs_ite (fun _ => costs_map (costs_elim costs_pure fun _ => costs_via ?_ (priced_thin ..))) costs_pure
    rintro ((z | x | ⟨j, x⟩) | y)
    · exact costs_relay z
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact costs_call _ le_rfl
  | corrupt _ => exact costs_pure
  | ideal _ x => exact x.elim
theorem costs_mu (pk m) : Whole.Costs (sided (rateBelow (E := E) (T := T) (N := N) (C := C) d g) e) (muBelow pk m) (2 * d) :=
  ⟨show d ≤ 2 * d by omega, fun _ => ⟨show d ≤ 2 * d - d by omega, fun _ => trivial⟩⟩
theorem pays_watch : Pays (watch (rosters E T N C) caps) (rateBelow d g) e (rateAbove d g) 0 (2 * d) := by
  refine ⟨fun _ => costs_pure, fun x s => ?_, fun _ _ => costs_elim costs_pure fun _ => costs_map (costs_mu ..)⟩
  have after (r) : Whole.Costs (sided (rateBelow (E := E) (T := T) (N := N) (C := C) d g) e) (s.2.after s.1 x r)
      (rateAbove d g x - rateBelow d g x) := by
    unfold Watched.after
    split <;> first
      | exact costs_pure
      | exact costs_elim costs_pure fun _ => costs_then (costs_mu ..) (Nat.add_sub_cancel_left ..).ge
  refine ⟨?_, fun r => costs_map (after r)⟩
  show rateBelow d g x ≤ rateAbove d g x
  cases x <;> simp [rateAbove, rateBelow, Wide.Call.isOra]
variable (F T N C) in
/-- The two layers as one. -/
def toWatched := (toWide F T N C).comp (watch (rosters E T N C) caps)
theorem watched_eq (A : Adversary F T N) : watched F T N C A = (toWatched F T N C).run A := (composes ..).symm
theorem pays_watched : Pays (toWatched F T N C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 312 * e) (0 + (3 * d + g)) (0 + 2 * d) :=
  pays_toWide.comp pays_watch
theorem profile_watch : (watch (rosters E T N C) caps).Profile Wide.Call.isOra Wide.Call.isOra id := by
  intro x s hx
  cases x <;> try cases hx
  exact ⟨_, rfl, fun _ => weigh_below rfl le_rfl⟩
theorem profile_watched : (toWatched F T N C).Profile Move.isOracle Wide.Call.isOra (max · 1) :=
  Pass.profile_comp profile_toWide profile_watch
theorem steps_of_pays {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {w' : Q' → ℕ} {w : Q → ℕ}
    {a b : ℕ} (p : Pays L w' e w a b) {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} (mark : ∀ y, (c y).toNat ≤ sided w' e y)
    (ha : a ≤ k) (hb : b ≤ k) (hw : ∀ x, ¬ o x → w x ≤ k) : L.Steps o c (fun _ => True) k :=
  Up.steps_of (fun i => ((p.first i).mono ha).calls mark) (fun x s hx => ((p.host x s).mono (hw x hx)).calls mark)
    fun a s => ((p.last a s).mono hb).calls mark
theorem counts_watched : Up.Counts (toWatched F T N C) Move.isOracle Wide.Call.isOra (max · 1) 16 112 := by
  refine ⟨⟨(Classical.arbitrary (Holding F T N), key 0 0, ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none,
    fun _ _ _ _ => none, [], []⟩)⟩, profile_watched,
    steps_of_pays (pays_watched (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    steps_of_pays (pays_watched (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem through (A : Adversary F T N) {v : Gains} {x e M} (gains : v.Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M) (pos : Sign.Positive v)
    (signs : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    Wide.Limits caps (watched F T N C A) (atWide v M) (shifted x M) (shifted e M) (sentWide M) :=
  have c := counts_watched (F := F) (T := T) (N := N) (C := C)
  watched_eq A ▸ ⟨c.gains sends (show _ ≤ 2 ^ 15 * (M + 2) by omega) gains,
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (show _ ≤ 2 ^ 15 * (M + 2) by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (show _ ≤ 113 * (M + 2) by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
section
open Graupel.Proof.Two.Up.Held
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Wide.Links S) (C : Sign.Caps) (H : ℕ)
theorem hinted_watch {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted ((watch R C).run X i) := by
  refine Key.leaves_run _ few (fun o s h => ?_) i
  cases o with
  | none => exact h
  | some f => exact Keygen.leaves_fmap (Keygen.leaves_mono (Hop.leaves_true _) fun _ _ => by split_ifs; exacts [nofun, h])
theorem hinted_handed {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) :
    Leaves Key.Hinted ((toHanded R N C _).run ((Reductions.control R N C _).run X) i) := by
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((Reductions.control R N C _).run X i) := by
    refine Key.leaves_run _ few (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run _ b (fun _ _ h => ?_) i; exact h
theorem hinted_caller {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted (caller R C H X i) :=
  Key.leaves_run (P := Key.Hinted) (toSign R C H _) (Key.leaves_run (toHeld R _) few fun _ _ h => h) (fun _ _ h => h) i
theorem hinted_inner {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) :
    Leaves Key.Hinted (toInner.run ((toCore E.toEngine).run X) i) :=
  Key.leaves_run (P := Key.Hinted) toInner (Key.leaves_run (toCore _) few fun _ _ h => h) (fun _ _ h => h) i
end
theorem hinted_wide (A : Adversary F T N) (i) : Leaves Key.Hinted ((toWide F T N C).run A i) := by
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted (A : Adversary F T N) (i) : Leaves Key.Hinted (freshBlocks F T N C A i) :=
  hinted_inner (E := engine) (hinted_caller (rosters E T N C) caps 0 (hinted_handed (rosters E T N C) (links F T N C) caps
    (hinted_watch (rosters E T N C) caps (hinted_wide A)))) i
end Graupel.LastMessage
