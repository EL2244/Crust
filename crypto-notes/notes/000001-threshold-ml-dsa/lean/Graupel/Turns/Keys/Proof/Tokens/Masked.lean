import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.OwnMasks
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the private oracle for masks changes no chance -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common
open Common (Game Layer)
open Graupel.Proof.Up (Fix Part)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Tokens (spot back spot_inj route isMask fixed_spot masks_pass answer_calls forging_calls)
open scoped ENNReal

namespace Masks
variable {C : Sign.Caps} {E : Two.Sign.Engine}
variable (C E) in
/-- The tables of the signer with tokens, with the masks apart. -/
def masksPart : Part (Whole.Pass.tokens C E) (laws (fun _ : Sign.Name × Party × Key => unif Sign.Fine) (Sign.Top.dist E)) :=
  ⟨spot, back, spot_inj, by rintro ((((_ | _) | _) | _) | _) <;> exact PMF.map_id _⟩
theorem quiet {β : Type} (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) {p : Prog Sign.Top (Sign.Top.Ans E) β}
    (c : Law.Calls isMask p 0) : fixed ((masksPart C E).pull g) p = fixed (fun z => g (.inr z)) p :=
  (Up.fixed_via g spot back p).symm.trans (fixed_spot g c)
theorem host_masks (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (x s) :
    ((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).host x s = fixed ((masksPart C E).pull g)
      ((fun r => (r.1, (s.1.1, r.2), Whole.Pass.noted s.2 s.1.2.1.1 r.2.1.1 x)) <$> Sign.Tokens.answer C E s.1.1 x s.1.2) := Up.host_on ..
theorem ora_masks (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (z s) :
    ((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).host (.ora z) s = .pure ((masksPart C E).pull g z, s) := rfl
/-- The signer with tokens under the layer ownMasks, at a fixed table. -/
abbrev masksBelow (E : Two.Sign.Engine) (C : Sign.Caps) (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) :=
  ((Whole.Pass.tokens C E).fix fun z => g (.inr z)).under (Sign.Tokens.ownMasks E) fun z => g (.inl z)
theorem avg_masks (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (x s F) : avg ((masksBelow E C g).host x ((), s)) F =
    avg (((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).host x s) fun r => F (r.1, (), r.2) := by
  refine (Up.avg_under ..).trans ?_
  by_cases m : x.isMask
  · rcases x with ((((_ | ⟨τ, j, sd⟩) | _) | _) | _) | _ | _ | _ | _ <;> try cases m
    simp only [Sign.Tokens.ownMasks, val_ask, val_ret]
    rfl
  · refine (congrArg (fun p => val _ _ p s) (masks_pass x m ())).trans ((val_ask ..).trans ?_)
    refine congrArg₂ avg ?_ (funext fun r => val_ret ..)
    refine (Up.host_on ..).trans (Eq.symm ((host_masks ..).trans ?_))
    exact quiet _ (Law.calls_map.2 (answer_calls _ x m _))
theorem fin_below (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (a s) :
    (masksBelow E C g).fin a ((), s) = fixed (fun z => g (.inr z)) (Up.Held.forging a s.1.1.1.pk s.2.freed) true := by
  unfold masksBelow Whole.Pass.tokens
  exact (val_ret ..).trans (Up.fin_on ..)
theorem quiet_first {β γ : Type} (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (p : Prog Sign.Top (Sign.Top.Ans E) β)
    (f : β → γ) (c : Law.Calls isMask p 0) : fixed ((masksPart C E).pull g) (raise (f <$> p.via fun z => call (Sum.inr z))) =
      fixed (fun z => g (.inr z)) (raise (f <$> p.via fun z => call (Sum.inr z))) := by
  have e : raise (f <$> p.via fun z => call (Sum.inr z) : Prog (Empty ⊕ Sign.Top) (Two Nothing (Sign.Top.Ans E)) γ) = f <$> p :=
    (raise_map ..).trans (congrArg _ (raise_lower p))
  exact (congrArg (fixed ((masksPart C E).pull g)) e).trans ((quiet (C := C) g (Law.calls_map.2 c)).trans
    (congrArg (fixed fun z => g (.inr z)) e).symm)
theorem ora_le (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (x s F F') (hx : x.isOra)
    (u : ∀ r, F (r, s) ≤ F' (r, ((), s))) : avg (((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).host x s) F ≤
      avg ((masksBelow E C g).host x ((), s)) F' := by
  refine le_of_le_of_eq ?_ (avg_masks g x s F').symm
  rcases x with z | _ | _ | _ | _ <;> try cases hx
  rw [ora_masks, avg_pure, avg_pure]; exact u _
/-- From the same state, the signer with tokens does as well under the layer ownMasks. -/
theorem val_masks (g : (z : Sign.Tokens.Spot) → Sign.Tokens.Spot.Ans E z) (q : Prog Sign.Tokens.Call (Sign.Tokens.Call.Reply E) Sign.Output) (s) :
    val ((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).host ((Whole.Pass.tokens C E).fix ((masksPart C E).pull g)).fin q s ≤
      val (masksBelow E C g).host (masksBelow E C g).fin q ((), s) := by
  refine val_le_rel (fun s t => t = ((), s)) (fun a s _ e => ?_) (fun x s _ F F' e u => ?_) q s _ rfl
  · subst e
    exact le_of_eq ((Up.fin_on ..).trans ((congrArg (· true) (quiet _ (forging_calls ..))).trans (fin_below ..).symm))
  · subst e
    exact (avg_le_avg fun r _ => u _ _ _ rfl).trans_eq (avg_masks ..).symm
end Masks
open Masks in
/-- The signer with tokens reads no mask, so the layer ownMasks changes no chance, for both origins. -/
theorem masked : Masked := fun o B => by
  have : ∀ z : Sign.Tokens.Spot, Countable (Sign.Tokens.Spot.Ans engine z) := by
    rintro (_ | (z | _ | _ | _) | _ | _ | _) <;> infer_instance
  unfold tokens ownMasks both
  refine le_of_le_of_eq ?_ (IdealKeygen.chance_relayed (Sign.Tokens.ownMasks engine) (Whole.Pass.tokens caps engine) (o := Sign.Tokens.Call.isOra)
    (o' := Sign.Tokens.Call.isOra) (no := Tamper.any) (no' := Tamper.any) Sign.Tokens.masks_profile (fun _ => trivial) (fun _ _ => trivial) none
    (id : GeneratorSeed × Tamper.Near → _) (fun _ s => s) (fun d s => (true, (Tamper.shifted d s.1.1, s.1.2), s.2)) id id (fun _ s => s)
    _ (fun (c : o.Choice) κ _ => low o c κ) (fun κ s => (IdealKeygen.halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)) B).symm
  refine IdealKeygen.twice_le B _ _ (masksPart caps engine) (.self _) (fun g => IdealKeygen.worth_twice rfl _ _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => IdealKeygen.worth_twice (Up.fix_comp ..) _ _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  have start : Law.Calls isMask (Two.Up.start engine) 0 :=
    fun _ _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  refine le_of_eq_of_le (congrArg (avg · _) (quiet_first g _ _ start)) (le_of_le_of_eq ?_
    (IdealKeygen.avg_first _ _ rfl _ _ _ _ _ _ .rfl .rfl _).symm)
  refine avg_le_avg fun y _ => ?_
  refine le_of_le_of_eq ?_ (val_ret ..).symm
  refine IdealKeygen.ahead_all ?_ ?_ ?_ _
  · exact fun x F F' hx u => ora_le g x _ F F' hx u
  · exact fun _ => rfl
  · exact fun c k _ => ⟨rfl, fun q => Tamper.early_all (fun x F F' hx u => ora_le g x _ F F' hx u) (fun d q h => ⟨h, val_masks g q _⟩) q⟩
