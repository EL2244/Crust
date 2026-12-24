import Graupel.Flat.Proof.Fresh.Room
import Graupel.Proof.SignBase
import Graupel.Proof.Signer.WCDitherPoints
/-! # Flat Graupel: the steps of the games keyed and set at a fixed table -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Held values Yields ballsOf Valid Apart yields_digest yields_verify)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Signer.W.Chain.Dither (writes_off writes_at points_injective point_ne_take)
open scoped ENNReal
variable {Q X α β δ : Type} {R : Q → Type}
theorem ranked_eq : rankedPoints = Proof.Signer.points Proof.Sign.row := rfl
attribute [local irreducible] Proof.Signer.least bestOffset offsetPoint firstGood

/-! ## Sums over the attempts -/
section
variable {N : Type} [Fintype N] [DecidableEq N] (w : α → ℕ) (f : N → α) (τ : N)
def weight : ℕ := ∑ a, w (f a)
theorem weight_update (x) : weight w (update f τ x) + w (f τ) = weight w f + w x := by
  have e : ∑ a ∈ Finset.univ.erase τ, w (update f τ x a) = ∑ a ∈ Finset.univ.erase τ, w (f a) :=
    Finset.sum_congr rfl fun a h => by rw [update_of_ne (Finset.ne_of_mem_erase h)]
  rw [weight, weight, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
    ← Finset.add_sum_erase _ (fun a => w (f a)) (Finset.mem_univ τ), e, update_self]
  omega
omit [DecidableEq N]
theorem le_weight : w (f τ) ≤ weight w f :=
  Finset.single_le_sum (f := fun a => w (f a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
theorem weight_zero (h : ∀ a, w (f a) = 0) : weight w f = 0 := Finset.sum_eq_zero fun a _ => h a
end
attribute [irreducible] weight
def load (w : Stage δ → ℕ) (t : Tries β δ) : ℕ := weight w t.stage
theorem load_put (w : Stage δ → ℕ) (t : Tries β δ) (τ x) : load w (t.put τ x) + w (t.stage τ) = load w t + w x :=
  weight_update w t.stage τ x
theorem le_load (w : Stage δ → ℕ) (t : Tries β δ) (τ) : w (t.stage τ) ≤ load w t := le_weight w t.stage τ
theorem load_start {w : Stage δ → ℕ} (h : w .new = 0) : load w (.start : Tries β δ) = 0 := weight_zero w _ fun _ => h

/-! ## Values of the steps with no draw -/
def pickOf (v : Bytes → Out) (o : Fin 16 → Out) : Option Pick :=
  (firstGood (ballsOf v o)).map fun j => (fun i => o j (i.castLE (by decide)), ballsOf v o j)
variable (C : Caps) (k : Holder)
def heldOf (v : Bytes → Out) (d : Try) (o : Fin 16 → Out) : Option Held :=
  (pickOf v o).map fun c => let v := rejectionTest d.block d.k c.2 k.s k.Γ
    (c.1, ⟨0, v.1, v.2⟩, modq (d.y.1 + scale c.2 k.s.1))
def toldOf (v : Bytes → Out) (d : Try) (r : Report) : Option (Fin P4 × Try) :=
  let d' := { d with report := r }
  if r.Names d.gk then d.held.map fun h => (h.2.1.v, d')
  else (heldOf k v d' fun j => v (points k.toGiven d'.μ d'.W d'.report.key j)).map fun h => (h.2.1.v, { d' with held := some h })
def forgesOf (v : Bytes → Out) (pk : PK) (freed : List Bytes) (o : Output) : Bool :=
  o.elim false fun f => decide (Valid v pk f ∧ muOf v pk f.1 ∉ freed)
section
variable {ev : Prog Q R δ → X} {hash : Bytes → Prog Q R Out} {v : Bytes → Out} (h : ∀ y, Yields ev (hash y) (v y))
include h
theorem yields_pick (o) : Yields ev (firstPick hash o) (pickOf v o) := (Yields.each fun _ => (h _).map _).bind (.pure _)
theorem yields_picked (d o) : Yields ev (picked k hash d o) (heldOf k v d o) := (yields_pick h o).map _
theorem yields_told (d r) : Yields ev (telling (repicked k hash) d r) (toldOf k v d r) := by
  unfold telling toldOf; dsimp only; split_ifs
  · exact .pure _
  · exact ((Yields.each fun _ => h _).bind (yields_picked k h _ _)).bind (.pure _)
theorem yields_forges (pk freed o) : Yields ev (forges pk hash freed o) (forgesOf v pk freed o) := by
  cases o; exacts [.pure _, (yields_verify h _ _ _).bind ((yields_digest h _ _).bind (.pure _))]
end

/-! ## Written values -/
variable (G : (z : Inner) → z.Ans) (T : Cover)
def seen (y : Bytes) : Out := (T y).getD (G (.inl (.H y)))
def look : (z : Inner) → z.Ans | .inl (.H y) => seen G T y | z => G z
theorem yields_read (y) : Yields (fixed G : Prog Inner _ δ → _) (read call T y) (seen G T y) := by
  unfold read seen; cases T y; exacts [.call G _, .pure _]
theorem yields_reading (z) : Yields (fixed G : Prog Inner _ δ → _) (reading call z T) (look G T z) := by
  rcases z with (y | _) | _; exacts [yields_read G T y, .call G _, .call G _]
variable {P : Given} (μ W gk) (o : Fin 16 → Out)
theorem points_inj (h : Apart P.A) : Injective (points P μ W gk) := by
  rw [points, ranked_eq]; exact points_injective h ..
theorem points_ne (j v) : points P μ W gk j ≠ take 48 v := by rw [points, ranked_eq]; exact point_ne_take _ _ _ _ _ _
theorem seen_put (h : Apart P.A) (j) : seen G (T.put (points P μ W gk) o) (points P μ W gk j) = o j := by
  rw [seen, Cover.put, writes_at (y := points P μ W gk) o (points_inj μ W gk h) _ (List.mem_finRange j)]; rfl
theorem balls_put (v) : ballsOf (seen G (T.put (points P μ W gk) o)) v = ballsOf (seen G T) v := funext fun j => by
  rw [ballsOf, seen, Cover.put, writes_off (y := points P μ W gk) o _ fun i _ => points_ne μ W gk i (v j)]; rfl
/-- Values that are written back change no reading. -/
theorem seen_back (h : Apart P.A) : seen G (T.put (points P μ W gk) fun j => seen G T (points P μ W gk j)) = seen G T :=
  funext fun y => by
    by_cases e : ∃ j, points P μ W gk j = y
    · obtain ⟨j, rfl⟩ := e; exact seen_put G T μ W gk _ h j
    · rw [seen, Cover.put, writes_off (y := points P μ W gk) _ _ fun i _ u => e ⟨i, u⟩]; rfl

/-! ## The two codes -/
variable (new : Bool)
def mode : Bool → Mode | true => .set | false => .keyed
abbrev code := lateCode C (mode new) k
/-- The written values after an opening. -/
def wrote (y : Fin 16 → Bytes) (o : Fin 16 → Out) : Cover := T.put y (if new then o else fun j => seen G T (y j))
/-- The data after an opening, when H reads as v. -/
def openedOf (v : Bytes → Out) (d : Try) : Try :=
  { d with μ := μ, W := W, held := heldOf k v { d with μ := μ, W := W } fun j => v (points k.toGiven μ W d.gk j) }
theorem code_ora (z s) : (code C k new).ora z s = (·, s) <$> reading call z s.1 := by cases new <;> rfl
theorem code_hash (s) : (code C k new).hash s = read call s.1 := by cases new <;> rfl
theorem code_more : (code C k new).more = fresh C fun _ => Rejection.idealBlock := by cases new <;> rfl
theorem code_fixes (x b s) : fixed G ((code C k new).fixes x b s) = joint k.toGiven x b := by cases new <;> rfl
theorem code_tells (d r s) : (code C k new).tells d r s = telling (repicked k (read call s.1)) d r := by cases new <;> rfl
theorem code_closes (x d s) : (code C k new).closes x d s = (fun y => (y.1, s.1, y.2)) <$> digits C k x d s.2 := by
  cases new <;> rfl
theorem code_frees : (code C k new).frees = Released := by cases new <;> rfl
theorem code_opens (h : Apart k.A) (d) : fixed G ((code C k new).opens d μ W (T, ())) = values.map fun o =>
    let T' := wrote G T new (points k.toGiven μ W d.gk) o; (d.gk, openedOf k μ W (seen G T') d, T', ()) := by
  cases new
  · refine (((Yields.each fun j => yields_read G T _).bind ((yields_picked k (yields_read G T) _ _).map _)).map _).fixed.trans ?_
    simp only [wrote, Bool.false_eq_true, if_false, seen_back G T μ W _ h]
    exact (PMF.map_const ..).symm
  · refine congrArg values.bind (funext fun o => ?_)
    refine (((yields_picked k (yields_read G T) _ o).map _).map _).fixed.trans (congrArg PMF.pure ?_)
    simp only [wrote, if_true, openedOf, seen_put G T μ W _ o h, heldOf, pickOf, balls_put]

/-! ## The call close does not read H -/
def isH : Inner → Bool | .inl (.H _) => true | _ => false
theorem calls_digits (x d s) : Law.Calls isH (digits C k x d s) 0 := by
  refine calls_add (n := 0) (m := 0) (calls_sample _) fun uk => ?_
  unfold closing
  cases d.held
  · trivial
  have fin (y) : Law.Calls isH ((fun z => (((y : x.Symbols × Unit).1, z), y.2)) <$>
      sample ((unlockMasks C.bits k.zMatrix uk).bind (covered C x (Prod.snd (Prod.snd ‹Held›))))) 0 :=
    Law.calls_map.2 (calls_sample (R := Inner.Ans) _)
  simp only [Option.elim]; split_ifs
  · refine calls_add (n := 0) (m := 0) (Law.calls_map.2 ?_) fin
    unfold digitsLock
    exact calls_ite (calls_sample _)
      (calls_add (n := 4 * 0) (m := 0) (calls_each fun _ => calls_call _ le_rfl) fun _ => calls_sample _)
  · exact fin _
end Graupel.Flat.Signer.Anew
