import Graupel.Proof.CommitPart
import Graupel.Proof.Top.Plan
import Graupel.Proof.UpCountBase
import Graupel.Proof.WholeCountCost
import Graupel.Proof.WholeCountDownSpec
open Common.Hop Graupel.Proof
/-! # Graupel: the calls of the layer toWide, and the adversary's limits under it -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Layer Gains Sends onBelow onSide)
open Graupel.Proof.Whole (Costs Pays Tallied sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {β γ Q : Type} {R : Q → Type} {w : Q → ℕ}
  {d g e n k : ℕ}

/-! ## Weights -/
/-- An oracle of the game below weighs d. The gate's oracle, which the layer keeps as its own, weighs e. -/
def Oracle.rate (d e : ℕ) : Oracle → ℕ | .gate .. => e | _ => d
/-- A call of the hash is free, and a call of the PRF weighs e. -/
def Call.rate (d e : ℕ) : Call E → ℕ | .oracle z => z.rate d e | .hash _ => 0 | .prf .. => e
/-- A call of an oracle below weighs d, and any other call below weighs g. -/
def rateBelow (d g : ℕ) (y : Below (E := E) T N C) : ℕ := if y.isOra then d else g
abbrev Priced (d g e : ℕ) (p : Mixed (E := E) T N C β) (n : ℕ) : Prop :=
  Costs (Sum.elim (Call.rate d e) (rateBelow d g)) p n

theorem costs_pure {a : β} : Costs w (pure a : Prog Q R β) n := trivial
/-- The first part costs n, and the rest is paid from what is left. -/
theorem costs_next {p : Prog Q R β} {f : β → Prog Q R γ} (h : Costs w p n) (l : n ≤ k) (h' : ∀ a, Costs w (f a) (k - n)) :
    Costs w (p >>= f) k := (costs_add h h').mono (by omega)
theorem costs_mapM {ι : Type} {l : List ι} {f : ι → Prog Q R β} (h : ∀ i, Costs w (f i) 0) : Costs w (l.mapM f) 0 := by
  induction l with
  | nil => exact costs_pure
  | cons i l ih => rw [List.mapM_cons]; exact costs_add (m := 0) (h i) fun _ => costs_add (m := 0) ih fun _ => costs_pure

/-! ## A party's own code -/
theorem costs_hash (x : HashInput E) : Costs (Call.rate d e) (hash x) 0 := costs_call _ le_rfl
theorem costs_forEach {m : ℕ} {L : Fin m → Option β} {f : Fin m → β → Code E γ} (h : ∀ a v, Costs (Call.rate d e) (f a v) n) :
    Costs (Call.rate d e) (forEach L f) (m * n) := costs_each fun _ => costs_elim costs_pure fun _ => costs_map (h ..)
theorem costs_digest (pk msg) : Costs (Call.rate (E := E) d e) (digest shake pk msg) (2 * d) :=
  (costs_add (n := d) (costs_call _ le_rfl) fun _ => costs_add (n := d) (m := 0) (costs_call _ le_rfl) fun _ => costs_pure).mono
    (by omega)
theorem costs_streams (coin) (extra : Fin 8) : Costs (Call.rate (E := E) d e)
    (each (extra + 1) fun b => oracle (.blockId coin (b.castLE extra.2)) >>= fun id => oracle (.streams id)) (16 * d) :=
  Costs.mono (n := (extra + 1) * (d + d)) (costs_each fun _ => costs_add (costs_call _ le_rfl) fun _ => costs_call _ le_rfl)
    (by have := extra.2; nlinarith)
theorem costs_name (tid L coin) (blocks : List E.Block) : Costs (Call.rate d e)
    (do hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b))) : Code E _) 0 :=
  costs_add (m := 0) (costs_hash _) fun _ => costs_add (m := 0) (costs_mapM fun _ => costs_hash _) fun _ => costs_hash _
theorem costs_gated (p S view r) : Costs (Call.rate (E := E) d e) (gated p S view r) (312 * e) :=
  Costs.mono (n := 128 * e + (128 * e + 56 * e)) (costs_add (costs_forEach fun _ _ => costs_call _ le_rfl) fun _ =>
    costs_add (costs_forEach fun _ _ => costs_call _ le_rfl) fun _ =>
      costs_map (costs_forEach fun _ _ => costs_map (costs_call _ le_rfl))) (by omega)

/-! ## The public work of one step -/
theorem priced_own {p : Code E β} (h : Costs (Call.rate d e) p n) : Priced (T := T) (N := N) (C := C) d g e (own p) n :=
  costs_via (fun x => costs_call (Sum.inl x) le_rfl) h
theorem priced_wide (y : Below (E := E) T N C) (h : y.isOra = false) : Priced d g e (wide y) g :=
  costs_call _ (if_neg (by simp [h])).le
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
         | exact priced_wide _ rfl
         | exact priced_along fun _ _ => priced_wide _ rfl
         | exact priced_along fun _ _ => costs_map (priced_wide _ rfl)
         | exact priced_own (costs_hash _)
         | exact priced_own (costs_digest ..)
         | exact priced_own (costs_streams ..)
         | exact priced_own (costs_name ..)
         | exact priced_own (costs_gated ..)
       · omega
       try intro _)
    | split

/-! ## The layer -/
theorem costs_relay (z : Oracle) : Costs (sided (rateBelow d g) e) (relay (E := E) T N C z) (z.rate d e) := by
  cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
/-- The first step costs 3 d + g, a call of an oracle max d e, each other move 16 d + 112 g + 312 e, and the last step 0. -/
theorem pays_toWide : Pays (toWide F T N C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 16 * d + 112 * g + 312 * e) (3 * d + g) 0 := by
  refine ⟨fun _ => Costs.mono (n := d + (d + (d + (g + 0)))) (costs_add (costs_relay _) fun _ => costs_add (costs_relay _) fun _ =>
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
theorem profile_toWide : (toWide F T N C).Profile Move.isOracle Wide.Call.isOra (max · 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  refine ⟨relay T N C z, rfl, fun k => ?_⟩
  cases z <;> first
    | exact weigh_below rfl (le_max_left ..) | exact weigh_map _ (weigh_below rfl (le_max_left ..))
    | exact weigh_side _ (le_max_right ..)
/-- Each step makes at most k calls that c marks, if a marked call weighs 1 or more. -/
theorem steps_toWide {c : Below (E := E) T N C ⊕ Cell → Bool} (mark : ∀ y, (c y).toNat ≤ sided (rateBelow d g) e y)
    (l : 16 * d + 112 * g + 312 * e ≤ k) : (toWide F T N C).Steps Move.isOracle c (fun _ => True) k :=
  have p := pays_toWide (F := F) (T := T) (N := N) (C := C) (d := d) (g := g) (e := e)
  Up.steps_of (fun i => ((p.first i).mono (by omega)).calls mark)
    (fun x s hx => ((p.host x s).mono ((if_neg hx).trans_le l)).calls mark) fun a s => ((p.last a s).mono (by omega)).calls mark
/-- A step makes at most 16 calls of oracles below, 112 other calls below, and 312 calls of the layer's own oracles. -/
theorem tallied_toWide : Tallied (toWide F T N C) Move.isOracle Wide.Call.isOra (max · 1) 16 112 312 := by
  refine ⟨profile_toWide, steps_toWide (d := 1) (g := 0) (e := 0) ?_ le_rfl, steps_toWide (d := 0) (g := 1) (e := 0) ?_ le_rfl,
    steps_toWide (d := 0) (g := 0) (e := 1) ?_ le_rfl⟩ <;> rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
instance : Nonempty (Holding F T N) :=
  let t : Table := .above (Classical.arbitrary _)
  ⟨⟨⟨t, []⟩, fun i => ⟨⟨i, 0, 0, t, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, fun _ => ⟨0, 0⟩⟩⟩
theorem counts_toWide : Up.Counts (toWide F T N C) Move.isOracle Wide.Call.isOra (max · 1) 16 112 :=
  ⟨inferInstanceAs (Nonempty (Holding F T N)), profile_toWide, tallied_toWide.2.1, tallied_toWide.2.2.1⟩

theorem through : Through := fun _ F T N C A _ _ _ v x e M gains parts sends pos signs =>
  have c := counts_toWide (F := F) (T := T) (N := N) (C := C)
  ⟨c.gains sends (by omega) gains,
    (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (by omega), fun _ _ _ _ u => pos _ _ _ _ u, fun _ _ => signs ..⟩
end Graupel
