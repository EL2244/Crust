import Graupel.Flat.Proof.Keys.All
import Graupel.Flat.Tamper.Proof.Plan
import Graupel.Proof.IdealKeygen.Draws
/-! # Flat Graupel after a change: bounds that hold for each holder, and the keys drawn late -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open Graupel.Tamper (Named any upto upto_mono mm)
open Graupel.Flat.Signer hiding late drawn Named Rows Blocks Last Keyed Fresh Locks Unlock False Early Rejects Ending Few
open Graupel.Flat.Signer.Ahead (value)
variable {β β' σ σ' : Type} (K : Caps)

namespace Each
/-- The replies before the change, at a fixed table. -/
def heard (g : (z : Inner) → z.Ans) : (x : Signer.Call Inner (Fin 8)) → InReply x | .ora z => g z | x => any x
theorem tried_eq (code : Holder → InCode β σ) (s : σ) (ora : ∀ k z, (code k).ora z s = (·, s) <$> call z) (B : Below) :
    ∃ p, (tried K code s).chance B = (lazy Inner.dist p (fun _ => none) true).toReal ∧ ∀ g, fixed g p true =
      avg Signer.holders fun k => upto (heard g) (fun d q => avg (d.move k) fun k' => value g (code k') K k'.pk q (.start, s))
        (B k.toGiven) := by
  refine ⟨_, IdealKeygen.chance_phases Inner.dist (sample Signer.holders) Holder.toGiven (fun k => (k, Tries.start, s))
    (Signer.hosting K code (·.pk)) (fun o s => (code s.1).forges s.1.pk o s.2) Signer.Call.isOra
    (fun (d : Turn) s => d.move s.1) (fun _ k s => (k, s.2)) waiting (fun k x hx => ?_) (fun x hx => ?_) B, fun g => ?_⟩
  · rcases x with z | _ | _ <;> try cases hx
    exact (mm ..).trans ((congrArg _ (ora k z)).trans (mm ..))
  · rcases x with z | _ | _ <;> first | rfl | exact (hx rfl).elim
  refine (bind_true ..).trans (congrArg _ (funext fun k => (Graupel.Tamper.Phase.fixed_phases g (a := heard g)
    (fun x => by rcases x with z | _ | _ <;> rfl) ..).trans (congrArg (upto _ · _) (funext₂ fun d q => ?_))))
  refine (bind_true ..).trans (congrArg _ (funext fun k' =>
    (fixed_run g _ (fun o (s : Holder × _) => (code s.1).forges s.1.pk o s.2) _ (k', .start, s)).trans ?_))
  exact Lock.val_proj (Prod.mk k') (fun _ _ => rfl) (fun _ _ => fixed_map ..) _ _
/-- A bound for each holder at each table holds after the change. -/
theorem tried_le {code : Holder → InCode β σ} {code' : Holder → InCode β' σ'} {s : σ} {s' : σ'}
    (ora : ∀ k z, (code k).ora z s = (·, s) <$> call z) (ora' : ∀ k z, (code' k).ora z s' = (·, s') <$> call z)
    (h : ∀ g k q, value g (code k) K k.pk q (.start, s) ≤ value g (code' k) K k.pk q (.start, s')) (B) :
    (tried K code s).chance B ≤ (tried K code' s').chance B := by
  have : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
  obtain ⟨p, e, hp⟩ := tried_eq K code s ora B
  obtain ⟨p', e', hp'⟩ := tried_eq K code' s' ora' B
  rw [e, e']
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Ahead.lazy_mono Inner.dist fun g => ?_)
  rw [hp, hp']
  exact avg_le_avg fun k _ => upto_mono _ fun d q => avg_le_avg fun k' _ => h g k' q
end Each
theorem keyed_holds : Keyed := fun K B => Each.tried_le K (fun _ _ => rfl) (fun _ z => by rcases z with (_ | _) | _ <;> rfl)
  (fun g k q => ((Ahead.lastless_eq k K splice g k.pk q).symm.trans
    ((Ahead.two_eq k K g k.pk q).trans (Ahead.keyed_eq k K g k.pk q))).le) B
end Graupel.Flat.Tamper
