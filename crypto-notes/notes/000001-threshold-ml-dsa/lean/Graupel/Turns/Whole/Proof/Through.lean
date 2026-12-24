import Graupel.Proof.LastMessage.Through
import Graupel.Turns.Whole.Proof.TopPlan
/-! # Graupel with tokens: the calls of the layers toWide and watch, and the adversary's limits under them -/
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via)
open Graupel.Proof.Two.Whole.Wide
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {β γ : Type} {d g e n k : ℕ}

/-! ## Weights -/
/-- An oracle of the game below weighs d, and an oracle that the layer keeps as its own weighs e. -/
def oracleRate (d e : ℕ) : Oracle → ℕ | .inl (.gate ..) | .inl (.zMask ..) | .inr _ => e | _ => d
/-- A call of the hash is free, and a call of a PRF weighs e. -/
def callRate (d e : ℕ) : Call E ⊕ Extra → ℕ
  | .inl (.oracle z) => oracleRate d e (.inl z) | .inl (.hash _) | .inr (.hash _) => 0 | _ => e
/-- A call of an oracle below weighs d, and any other call below weighs g. -/
def rateBelow (d g : ℕ) (y : Below (E := E) Z C) : ℕ := if y.isOra then d else g
/-- A call that opens a signing run also pays for the digest of its message. -/
def rateAbove (d g : ℕ) : Below (E := E) Z C → ℕ | .ora _ => d | .w1 .. => g + 2 * d | _ => g
abbrev Priced (d g e : ℕ) (p : Mixed (E := E) Z C β) (n : ℕ) : Prop := Proof.Whole.Costs (Sum.elim (callRate d e) (rateAbove d g)) p n

/-! ## A party's own code -/
theorem costs_old {p : Graupel.Code E β} (h : Proof.Whole.Costs (fun x => callRate d e (.inl x)) p n) : Proof.Whole.Costs (callRate d e) (old p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem costs_hash (x : HashInput E) : Proof.Whole.Costs (callRate d e) (old (hash x)) 0 := costs_old (costs_call _ le_rfl)
theorem costs_named (x : Named) : Proof.Whole.Costs (callRate (E := E) d e) (new (.hash x)) 0 := costs_call _ le_rfl
theorem costs_digest (pk msg) : Proof.Whole.Costs (callRate (E := E) d e) (old (digest shake pk msg)) (2 * d) := costs_old
  ((costs_add (n := d) (costs_call _ le_rfl) fun _ => costs_add (n := d) (m := 0) (costs_call _ le_rfl) fun _ => costs_pure).mono
    (by omega))
theorem costs_streams (coin) (extra : Fin 8) : Proof.Whole.Costs (callRate (E := E) d e) (old
    (each (extra + 1) fun b => oracle (.blockId coin (b.castLE extra.2)) >>= fun id => oracle (.streams id))) (16 * d) :=
  costs_old (Proof.Whole.Costs.mono (n := (extra + 1) * (d + d)) (costs_each fun _ => costs_add (costs_call _ le_rfl) fun _ =>
    costs_call _ le_rfl) (by have := extra.2; nlinarith))
theorem costs_name (tid L coin) (blocks : List E.Block) : Proof.Whole.Costs (callRate d e)
    (old (do hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b))) : Graupel.Code E _)) 0 :=
  costs_old (costs_add (m := 0) (costs_call _ le_rfl) fun _ => costs_add (m := 0) (costs_mapM fun _ => costs_call _ le_rfl)
    fun _ => costs_call _ le_rfl)
theorem costs_among {D f} (h : ∀ j, Proof.Whole.Costs (callRate (E := E) d e) (f j) e) : Proof.Whole.Costs (callRate d e) (among D f) (128 * e) :=
  costs_each fun _ => costs_ite (fun _ => costs_map (h _)) costs_pure
theorem costs_gates (p D view) : Proof.Whole.Costs (callRate (E := E) d e) (among D fun j => gateValue p view j j) (128 * e) :=
  costs_among fun _ => costs_call _ le_rfl
theorem costs_maskKeys (p x) : Proof.Whole.Costs (callRate (E := E) d e) (maskKeys p x) (256 * e) :=
  Proof.Whole.Costs.mono (n := 128 * e + 128 * e) (costs_add (costs_among fun _ => costs_call _ le_rfl) fun _ =>
    costs_map (costs_among fun _ => costs_call _ le_rfl)) (by omega)
theorem costs_masks (o : ByAttempt Opener) (session keys) : Proof.Whole.Costs (callRate (E := E) d e) (each 56 fun a => (o a).elim (pure none)
    fun y => (fun m => some (xor y m)) <$> new (.mask ⟨session, a, keys⟩)) (56 * e) :=
  costs_each fun _ => costs_elim costs_pure fun _ => costs_map (costs_call _ le_rfl)
theorem costs_approvals (p : Secrets) (msg rid S D) (f : ByParty Key → β) : Proof.Whole.Costs (callRate (E := E) d e) (do
    let μ ← old (digest shake p.table.pk msg)
    f <$> among D fun j => approvalValue p rid S μ j j) (2 * d + 128 * e) :=
  costs_add (costs_digest ..) fun _ => costs_map (costs_among fun _ => costs_call _ le_rfl)

/-! ## The public work of one step -/
theorem priced_own {p : Code E β} (h : Proof.Whole.Costs (callRate d e) p n) : Priced (Z := Z) (C := C) d g e (own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem priced_wide (y : Below (E := E) Z C) (h : rateAbove d g y = n) : Priced d g e (wide y) n := costs_call _ h.le
theorem priced_along {L : ByAttempt β} {f : Attempt → β → Mixed (E := E) Z C (Option γ)} (h : ∀ a v, Priced d g e (f a v) n) :
    Priced d g e (along L f) (56 * n) := costs_each fun _ => costs_elim costs_pure (h _)
theorem priced_thin (s : State E) (u : Numbers) (r x) :
    Priced (Z := Z) (C := C) d g e (thin F s u r x) (16 * d + 112 * g + 440 * e) := by
  unfold thin
  dsimp only
  repeat' first
    | with_reducible exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | exact (priced_own (costs_approvals ..)).mono (by omega)
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact priced_wide (n := g) _ rfl
         | exact priced_wide (n := g + 2 * d) _ rfl
         | exact priced_along fun _ _ => priced_wide (n := g) _ rfl
         | exact priced_along fun _ _ => costs_map (priced_wide (n := g) _ rfl)
         | exact priced_own (costs_hash _)
         | exact priced_own (costs_named _)
         | exact priced_own (costs_digest ..)
         | exact priced_own (costs_streams ..)
         | exact priced_own (costs_name ..)
         | exact priced_own (costs_maskKeys ..)
         | exact priced_own (costs_gates ..)
         | exact priced_own (costs_masks ..)
       · omega
       try intro _)
    | split

/-! ## The layers -/
theorem costs_relay (z : Oracle) : Proof.Whole.Costs (sided (rateAbove d g) e) (relay (E := E) Z C z) (oracleRate d e z) := by
  rcases z with z | z
  · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem pays_toWide : Pays (toWide F Z C) (rateAbove d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 440 * e) (3 * d + g) 0 := by
  refine ⟨fun _ => Proof.Whole.Costs.mono (n := d + (d + (d + (g + 0)))) (costs_add (costs_relay _) fun _ => costs_add (costs_relay _) fun _ =>
    costs_add (costs_relay _) fun _ => Proof.Whole.costs_drawn fun _ => Proof.Whole.costs_drawn fun _ =>
      costs_add (costs_call _ le_rfl) fun _ => costs_pure) (by omega), fun x s => ?_, fun _ _ => costs_pure⟩
  cases x with
  | oracle z =>
    refine costs_then (costs_relay z) ?_
    unfold oracleRate; split <;> simp [Move.isOracle]
  | step i run x =>
    refine costs_ite (fun _ => costs_map (costs_elim costs_pure fun _ => costs_via ?_ (priced_thin ..))) costs_pure
    rintro (((z | x | ⟨j, x⟩) | (q | x | ⟨j, x⟩ | ⟨j, x⟩)) | y)
    · exact costs_relay (.inl z)
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact costs_relay (.inr q)
    · exact costs_pure
    · exact costs_ite (fun _ => costs_pure) (costs_call _ le_rfl)
    · exact costs_ite (fun _ => costs_pure) (costs_map (costs_call _ le_rfl))
    · exact costs_call _ le_rfl
  | corrupt _ => exact costs_pure
  | ideal _ x => exact x.elim
theorem profile_toWide : (toWide F Z C).Profile Move.isOracle Tokens.Call.isOra (max · 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  refine ⟨relay Z C z, rfl, fun k => ?_⟩
  rcases z with z | z
  · cases z <;> first
      | exact weigh_below rfl (le_max_left ..) | exact weigh_map _ (weigh_below rfl (le_max_left ..))
      | exact weigh_side _ (le_max_right ..)
  · exact weigh_side _ (le_max_right ..)
theorem costs_mu (pk m) : Proof.Whole.Costs (sided (rateBelow (E := E) (Z := Z) (C := C) d g) e) (Tokens.muBelow pk m) (2 * d) :=
  ⟨show d ≤ 2 * d by omega, fun _ => ⟨show d ≤ 2 * d - d by omega, fun _ => trivial⟩⟩
theorem pays_watch : Pays (Tokens.watch (rosters E Z C) caps) (rateBelow d g) e (rateAbove d g) 0 (2 * d) := by
  refine ⟨fun _ => costs_pure, fun x s => ?_, fun _ _ => costs_elim costs_pure fun _ => costs_map (costs_mu ..)⟩
  have after (r) : Proof.Whole.Costs (sided (rateBelow (E := E) (Z := Z) (C := C) d g) e) (s.2.after s.1 x r)
      (rateAbove d g x - rateBelow d g x) := by
    unfold Tokens.Watched.after
    split <;> first
      | exact costs_pure
      | exact costs_elim costs_pure fun _ => costs_then (costs_mu ..) (Nat.add_sub_cancel_left ..).ge
  refine ⟨?_, fun r => costs_map (after r)⟩
  show rateBelow d g x ≤ rateAbove d g x
  cases x <;> simp [rateAbove, rateBelow, Tokens.Call.isOra]
variable (F Z C) in
/-- The two layers as one. -/
def toWatched := (toWide F Z C).comp (Tokens.watch (rosters E Z C) caps)
theorem watched_eq (A : Adversary F Z (Forgery types)) : watched F Z C A = (toWatched F Z C).run A := (composes ..).symm
theorem pays_watched : Pays (toWatched F Z C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 440 * e) (0 + (3 * d + g)) (0 + 2 * d) :=
  pays_toWide.comp pays_watch
theorem profile_watch : (Tokens.watch (rosters E Z C) caps).Profile Tokens.Call.isOra Tokens.Call.isOra id := by
  intro x s hx
  cases x <;> try cases hx
  exact ⟨_, rfl, fun _ => weigh_below rfl le_rfl⟩
theorem profile_watched : (toWatched F Z C).Profile Move.isOracle Tokens.Call.isOra (max · 1) :=
  Pass.profile_comp profile_toWide profile_watch
instance : Nonempty (Holding F Z) :=
  let t : Table := .above (Classical.arbitrary _)
  ⟨⟨⟨t, []⟩, fun i => ⟨⟨i, 0, 0, t, 0, 0, 0⟩, 0, fun _ => .idle, fun _ => none⟩, fun _ => ⟨0, 0⟩⟩⟩
theorem counts_watched : Up.Counts (toWatched F Z C) Move.isOracle Tokens.Call.isOra (max · 1) 16 112 := by
  refine ⟨⟨(Classical.arbitrary (Holding F Z), LastMessage.key 0 0, ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none,
    fun _ _ _ _ => none, [], []⟩)⟩, profile_watched,
    LastMessage.steps_of_pays (pays_watched (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    LastMessage.steps_of_pays (pays_watched (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem through : Through := fun _ F Z C A _ _ v x e M gains parts sends pos signs =>
  have c := counts_watched (F := F) (Z := Z) (C := C)
  watched_eq A ▸ ⟨c.gains sends (by omega) gains,
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
theorem counts_toWide : Up.Counts (toWide F Z C) Move.isOracle Tokens.Call.isOra (max · 1) 16 112 := by
  refine ⟨inferInstanceAs (Nonempty (Holding F Z)), profile_toWide,
    LastMessage.steps_of_pays (pays_toWide (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    LastMessage.steps_of_pays (pays_toWide (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> first | exact le_rfl | exact Nat.zero_le _
/-- The same limits under toWide alone. -/
theorem through_wide (A : Adversary F Z (Forgery types)) (v : Gains) (x e) (M : ℕ) (gains : v.Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M) (pos : Sign.Positive v)
    (signs : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    Tokens.Limits caps ((toWide F Z C).run A) (v.under (max · 1) (2 ^ 15 * (M + 2)))
      (fun k n => x (max k 1) (n + k * (2 ^ 15 * (M + 2)))) (fun k n => e (max k 1) (n + k * (2 ^ 15 * (M + 2))))
      (113 * (M + 2)) :=
  have c := counts_toWide (F := F) (Z := Z) (C := C)
  ⟨c.gains sends (by omega) gains,
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
/-- The layer toWide lets no signature with more than 55 hints through. -/
theorem hinted_wide (A : Adversary F Z (Forgery types)) (i) : Leaves Key.Hinted ((toWide F Z C).run A i) := by
  have few (f : Forgery types) : Key.Hinted (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
/-- Nor does the layer watch. -/
theorem hinted_watched (A : Adversary F Z (Forgery types)) (i) : Leaves Key.Hinted (watched F Z C A i) := by
  refine Key.leaves_run _ (hinted_wide A) (fun o s h => ?_) i
  cases o with
  | none => exact h
  | some f => exact Keygen.leaves_fmap (Keygen.leaves_mono (Hop.leaves_true _) fun _ _ => by split_ifs; exacts [nofun, h])
end Graupel.Turns.Whole
