import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Graupel.Proof.SignSpec
import Graupel.Proof.SignTableRun
open Common.Hop Graupel.Reductions
noncomputable section
namespace Graupel.Proof.Sign
namespace Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (E : Engine)

def swapped : (z : Top) → Prog (Fixed ⊕ Mid) (Two (Fixed.Ans E) Mid.Ans) (z.Ans E)
  | .inl z => call (Sum.inr z)
  | .inr z => call (Sum.inl z)
theorem lazy_swapped (p : Prog Top (Top.Ans E) Bool) :
    lazy (laws (Fixed.dist E) Mid.dist) (p.via (swapped E)) (fun _ => none) = lazy (Top.dist E) p fun _ => none := by
  have := Moment.tables.1 Top (Fixed ⊕ Mid) Bool (Top.Ans E) (Two (Fixed.Ans E) Mid.Ans) (Top.dist E) (laws (Fixed.dist E) Mid.dist)
    Sum.swap (fun | .inl _ => id | .inr _ => id) p Sum.swap_leftInverse.injective (by rintro (z | z) <;> exact PMF.map_id _)
  refine Eq.trans (congrArg (fun r => lazy _ (p.via r) _) (funext fun z => ?_)) this
  rcases z with z | z <;> rfl
theorem coring_eq (P : Plant E) (k : Holder × GeneratorSeed) : routed (fun z => (route P z).via (swapped E)) (signing C E k) =
    real C E (fun z => call (Sum.inr (Sum.inl z))) (fun _ z => (route P z).via (swapped E))
      (batch C E (fun z => call (Sum.inr (Sum.inr z))) k.2) k.1 := by
  rw [signing, routed_real]
  simp only [via_batch, via_call, route, swapped]
theorem second_eq (k : Holder × GeneratorSeed) : routed (fun z => call (R := Two (Fixed.Ans E) Mid.Ans) (Sum.inr z)) (coring C E k) =
    real C E (fun z => call (Sum.inr (Sum.inl z))) (fun _ z => call (Sum.inr z))
      (batch C E (fun z => call (Sum.inr (Sum.inr z))) k.2) k.1 := by
  rw [coring, routed_real]
  simp only [via_batch, via_call]
abbrev State (E : Engine) := (Holder × GeneratorSeed) × Tries E.Block × Unit
def below := under (Fixed.Ans E) (hosting C (coring C E) (·.1.pk))
theorem pass_eq (P : Plant E) (x : Call Mid Batch) (s : State E) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two MidReply (Fixed.Ans E)) (.inl x) fun v => .ret (v, P)).serve (below C E) s =
      (fun r => (r.1, P, s.1, r.2)) <$> (routed (fun z => call (Sum.inr z)) (coring C E s.1)).serve C s.1.1.pk x s.2 := by
  show _ <$> (second (hosting C (coring C E) (·.1.pk) x s) >>= fun r => pure ((r.1, P), r.2)) = _
  rw [second, hosting, Hop.via_map, via_code, bind_map_left, _root_.map_bind]
  rfl
theorem core_step (P : Plant E) (x : Call Top Batch) (s : State E) : Law.nest (toCore E).host (below C E) x (P, s) =
    (fun y => (y.1, P, y.2)) <$> (hosting C (signing C E) (·.1.pk) x s).via fun z => (route P z).via (swapped E) := by
  obtain ⟨k, t, s⟩ := s
  simp only [hosting, Hop.via_map, via_code, coring_eq, Functor.map_map]
  rcases x with (z | z) | x | x | x
  · rfl
  · rcases z with z | z | z <;> simp only [Law.nest, toCore, Code.serve, real, route, Plant.read] <;> split_ifs <;> rfl
  all_goals exact (pass_eq C E P _ _).trans (by rw [second_eq]; rfl)
end Table
end Graupel.Proof.Sign
