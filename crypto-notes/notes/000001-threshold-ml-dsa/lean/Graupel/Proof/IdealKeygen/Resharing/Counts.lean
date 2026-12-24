import Graupel.Proof.IdealKeygen.Resharing.Plan
import Graupel.Proof.IdealKeygen.Solvers
import Graupel.Proof.Resharing.NumThrough
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the counts of the layers above the ideal signer -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays Tallied sided costs_add costs_map)
open Graupel.Proof.Two.Up.Held (Ask)
open Graupel.Tamper (ora counts_passing tallied_passing)
open Graupel.IdealKeygen (counts_relayed tallied_relayed)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F) {d g s k : ℕ}
attribute [local irreducible] rings

/-! ## A layer for each name of the first sharing -/
section
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type} {σ : Hashed E L → Type} {ν : (z : Z) → PMF (V z)}
  {first : I → Prog (Q ⊕ Z) (Two R V) (Given F × Σ g, σ g)}
  {host : ∀ g, (x : Move (scheme (F.naming g))) → σ g → Prog (Q ⊕ Z) (Two R V) (x.Reply × σ g)}
  {last : ∀ g, Forgery (types L kem.EK) → σ g → Prog (Q ⊕ Z) (Two R V) α}
theorem pays_family {w : Q → ℕ} {e a b u v : ℕ} (start : ∀ i, Whole.Costs (sided w e) (first i) a)
    (step : ∀ g x t, Whole.Costs (sided w e) (host g x t) (if x.isOracle then u else v))
    (ends : ∀ g f t, Whole.Costs (sided w e) (last g f t) b) :
    Pays (family F ν first host last) w e (fun x => if x.isOracle then u else v) a b := by
  refine ⟨start, fun x t => costs_map ?_, fun f t => ends ..⟩
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  exacts [step _ (.oracle z) _, step _ (.step i r x) _, step _ (.corrupt i) _, x.elim]
theorem profile_family {o : Q → Bool} {c : ℕ → ℕ}
    (h : ∀ g z t, ∃ f, host g (.oracle z) t = (·, t) <$> f ∧ ∀ k, Weigh o k f (c k)) :
    (family F ν first host last).Profile Move.isOracle o c := by
  rintro (z | _ | _ | _) t hx <;> try cases hx
  obtain ⟨f, e, u⟩ := h t.1 z t.2
  exact ⟨f, (congrArg _ e).trans (Text.map_twice ..), u⟩
end

/-! ## The top layer -/
theorem pays_silent : Pays (silent F C) (rateBelow d g) s
    (fun x => if x.isOracle then max d s else 8960 * d + 112 * g + 46928 * s) (3 * d) 0 :=
  pays_family F (fun _ => Whole.Costs.mono (n := 0 + (d + (d + (d + 0)))) (costs_add (costs_closed _) fun _ =>
    costs_add (costs_relay le_rfl _) fun _ => costs_add (costs_relay le_rfl _) fun _ => costs_add (costs_relay le_rfl _) fun _ =>
      costs_pure) (by omega)) (fun _ x t => costs_map (pays_toWide.host x t.2)) fun _ f t => pays_toWide.last f t.2
theorem profile_silent : (silent F C).Profile Move.isOracle Wide.Call.isOra (max · 1) := profile_family F fun g z t =>
  let ⟨f, e, u⟩ := profile_toWide (F := F.naming g) (C := C) (.oracle z) t.2 rfl
  ⟨f, (congrArg _ e).trans (Text.map_twice ..), u⟩
theorem stepped_silent {c : Below E C ⊕ Side L kem.CT → Bool} (mark : ∀ y, (c y).toNat ≤ sided (rateBelow d g) s y)
    (l : 8960 * d + 112 * g + 46928 * s ≤ k) : (silent F C).Steps Move.isOracle c (fun _ => True) k :=
  have p := pays_silent F C (d := d) (g := g) (s := s)
  Up.steps_of (fun i => ((p.first i).mono (by omega)).calls mark)
    (fun x t hx => ((p.host x t).mono ((if_neg hx).trans_le l)).calls mark) fun a t => ((p.last a t).mono (by omega)).calls mark
theorem tallied_silent : Tallied (silent F C) Move.isOracle Wide.Call.isOra (max · 1) 8960 112 46928 := by
  refine ⟨profile_silent F C, stepped_silent F C (d := 1) (g := 0) (s := 0) ?_ le_rfl, stepped_silent F C (d := 0) (g := 1) (s := 0) ?_ le_rfl,
    stepped_silent F C (d := 0) (g := 0) (s := 1) ?_ le_rfl⟩ <;> rintro (y | y) <;>
    first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
theorem counts_silent : Up.Counts (silent F C) Move.isOracle Wide.Call.isOra (max · 1) 8960 112 :=
  let t : Table := .above (Classical.arbitrary _)
  have ⟨k⟩ := closed_some (rings L kem)
  have u := tallied_silent F C
  ⟨⟨held F C k t 0 (title none t)⟩, u.1, u.2.1, u.2.2.1⟩
/-- A step makes at most 8,960 calls of oracles below, 112 other calls below, and 46,928 calls of the layer's own cells. -/
theorem tallied_toWide : Tallied (toWide F C) (isOracle F) (onBelow (onBelow Wide.Call.isOra)) (max · 1) 8960 112 46928 :=
  tallied_relayed (tallied_passing (tallied_silent F C) (by decide) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => ⟨show 1 ≤ 111 by decide, fun _ => trivial⟩) fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (by decide)
theorem profile_toWide : (toWide F C).Profile (isOracle F) (onBelow (onBelow Wide.Call.isOra)) (max · 1) := (tallied_toWide F C).1
theorem counts_toWide : Up.Counts (toWide F C) (isOracle F) (onBelow (onBelow Wide.Call.isOra)) (max · 1) 8960 112 :=
  counts_relayed (counts_passing (counts_silent F C) (by decide) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩)
    fun _ _ => ⟨show 1 ≤ 111 by decide, fun _ => trivial⟩) (by decide)

/-! ## The layers below it -/
theorem counts_control : Up.Counts (control F C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (counts_passing (Wide.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial) (by decide)
theorem counts_toHanded : Up.Counts (toHanded F C) (onBelow (onBelow Wide.Op.isOra)) (onBelow (onBelow Ask.isOra)) (max · 2) 3 1 :=
  counts_relayed (counts_passing (Wide.counts_toHanded ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial) le_rfl
theorem counts_listing : Up.Counts (listing F C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (counts_passing (Graupel.Release.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial) (by decide)
variable (E) in
theorem counts_toHeld : Up.Counts (toHeld E C) (onBelow (onBelow Ask.isOra)) (onBelow (onBelow Up.Held.Call.isOra)) id 3 1 :=
  counts_relayed (counts_passing (Up.Held.counts_held ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial) le_rfl
variable (E) in
theorem counts_toSign : Up.Counts (toSign E C) (onBelow (onBelow Up.Held.Call.isOra)) (onBelow ora) id 133 1 :=
  counts_relayed (counts_passing (Graupel.Release.counts_toSign ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial) le_rfl
theorem counts_sharing : Up.Counts (sharing F C) (onBelow (onBelow Wide.Op.isOra)) Commit.Call.isOra id 6 1 := by
  unfold sharing
  refine IdealKeygen.counts_twice ?_
  exact Graupel.Release.counts_shares ..
theorem tallied : Tallied (control F C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 0 ∧
    Tallied (toHanded F C) (onBelow (onBelow Wide.Op.isOra)) (onBelow (onBelow Ask.isOra)) (max · 2) 3 1 128 ∧
    Tallied (toHeld E C) (onBelow (onBelow Ask.isOra)) (onBelow (onBelow Up.Held.Call.isOra)) id 3 1 128 ∧
    Tallied (toSign E C) (onBelow (onBelow Up.Held.Call.isOra)) (onBelow ora) id 133 1 0 := by
  obtain ⟨a, b, c, -⟩ := Graupel.layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output fun a _ _ => a
  have e := Graupel.Release.counts_toSign (rosters E C) caps (2 ^ 32) Sign.Output
  refine ⟨tallied_relayed (tallied_passing a (by decide) ?_ ?_ ?_) (by decide), tallied_relayed (tallied_passing b le_rfl ?_ ?_ ?_) le_rfl,
    tallied_relayed (tallied_passing c le_rfl ?_ ?_ ?_) le_rfl, tallied_relayed (tallied_passing ⟨e.profile, e.calls, e.sends,
      @Whole.steps_empty _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))⟩ le_rfl ?_ ?_ ?_) le_rfl⟩ <;> exact fun _ _ => trivial
open Graupel.IdealKeygen (leaves_kept) in
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted_central (i) : Leaves Key.Hinted (central F C A i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery (types L kem.EK)) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((toWide F C).run A i) :=
    leaves_kept (P := fun _ => True) _ (fun _ _ => rfl) (fun f _ _ => few f) none (fun i => leaves_true (A i)) i
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1) ((control F C).run ((toWide F C).run A) i) := by
    refine leaves_kept (L := Reductions.control ..) (fun o s => (o, s.2.log)) (fun _ _ => rfl) (fun _ _ h => ?_) ?_ a i; exacts [h, none]
  have c (i) : Leaves Key.Hinted ((toHanded F C).run _ i) :=
    leaves_kept (fun o _ => o.1) (fun _ _ => rfl) (fun _ _ h => h) none b i
  have d (i) : Leaves Key.Hinted ((toHeld E C).run _ i) := leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none c i
  exact leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none d i
attribute [local irreducible] Leaves in
theorem hinted_tableless (i) : Leaves Key.Hinted (tableless F C A i) := IdealKeygen.core_hinted (hinted_central F C A) i
end Graupel.Reshare.AfterKeygen
