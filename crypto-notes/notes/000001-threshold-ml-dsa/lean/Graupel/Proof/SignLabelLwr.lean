import Graupel.Proof.SignLabelOut
import Graupel.Proof.SignLabelReal
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure told_call told_via fixed_told)
open Common.Reprogram (unif_prod)
variable {Q σ α : Type} {R : Q → Type} (C : Caps) (E : Engine)

theorem with_told {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {a : (x : Q) → PMF (R x)} (keep : ∀ x, h x s = (a x).map (·, s))
    (p : Prog Q R α) : lawWith h p s = (told a p).map (·, s) := by
  induction p with
  | ret c => exact (PMF.pure_map (·, s) c).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => rw [lawWith, keep, PMF.bind_map, told, PMF.map_bind]; exact congrArg _ (funext ih)
def beside (a : (x : Q) → PMF (R x)) (G : (z : Mid) → z.Ans) : (y : Q ⊕ Mid) → PMF (Two R Mid.Ans y)
  | .inl x => a x
  | .inr z => .pure (G z)
theorem told_side (a : (x : Q) → PMF (R x)) (G : (z : Mid) → z.Ans) (z : Inner) :
    told (beside a G) (call (Sum.inr (Sum.inl z))) = .pure (G (.inl z)) := told_call ..
theorem told_mid (G : (z : Mid) → z.Ans) (z : Inner) : told (fun z => .pure (G z)) (call (Sum.inl z)) = .pure (G (.inl z)) :=
  told_call ..
theorem told_marking {a : (x : Q) → PMF (R x)} (G : (z : Mid) → z.Ans) {make : GeneratorSeed → Prog Q R (Streams × E.Block)} {k : Holder}
    {K K' : GeneratorSeed} {b : Bool} (h : told a (make K) = making E b K') (x) (t : Tries E.Block) (T : Marks) :
    told (beside a G) ((marking C E make (k, K)).serve C k.pk x (t, T)) =
      fixed G ((real C E (fun z => call (Sum.inl z)) marks (mixing C E b K') k).serve C k.pk x (t, T)) := by
  rcases x with (z | z) | x | u
  · exact PMF.pure_bind ..
  · refine (told_map ..).trans (Eq.trans (congrArg _ ?_) (fixed_map ..).symm)
    show told _ ((T z).elim _ _) = fixed G ((T z).elim _ _)
    cases T z; exacts [PMF.pure_bind .., rfl]
  · refine (told_map ..).trans (Eq.trans (congrArg _ ?_) (fixed_map ..).symm)
    show told _ (if _ then _ else _) = fixed G (mixing ..)
    rw [mixing, fixed_sample]
    split_ifs; swap; · rfl
    rw [told_map, told_rewrite, told_via, ← h]
    exact congrArg (fun a => (rewritten (told a (make K)) x T).map some) (funext fun _ => told_call ..)
  · exact (told_use C E _ _ _ (told_side a G) ..).trans ((fixed_told ..).trans (told_use C E _ _ _ (told_mid G) ..)).symm

end Graupel.Proof.Sign.Labels
