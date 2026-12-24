import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepRelayOwners
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} (k : Kit G)
abbrev Far := Two (Two Nothing Cell.Ans) Ora.Ans
instance : ∀ z, Countable (Far z) := fun | .inl (.inl _) | .inl (.inr _) | .inr _ => inferInstance
def route : Ora ⊕ Cell → (Empty ⊕ Cell) ⊕ Ora | .inl z => .inr z | .inr c => .inl (.inr c)
def back : (z : Ora ⊕ Cell) → Far (route z) → Two Ora.Ans Cell.Ans z | .inl _, v | .inr _, v => v
variable (g' : (z : _) → Far z)
theorem far_ora (p : X β) : fixed g' (second p) = fixed (fun z => back z (g' (route z))) (onOra p) :=
  (fixed_via _ (fun z => g' (.inr z)) _ (fun _ => rfl) p).trans (fixed_via _ _ _ (fun _ => rfl) p).symm
theorem far_cell (p : Sh β) (z : Stand G) : fixed g' ((right (V₀ := Nothing) (p.via (R' := Two (Act.Reply (G := G)) Cell.Ans)
    fun y => .ask (.inr y) .ret)).serve (Hop.under _ Stand.answer) z) = (fixed (fun z => back z (g' (route z))) (onCell p)).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask c k ih => exact ih _
theorem far_up (p : Up G β) (z : Stand G) : fixed g' ((right (V₀ := Nothing) (p.via (R' := Two (Act.Reply (G := G)) Cell.Ans)
    fun y => .ask (.inl y) .ret)).serve (Hop.under _ Stand.answer) z) = fixed (fun z => g' (.inr z)) (p.serve Stand.answer z) := by
  induction p generalizing z with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b z)
  | ask x k ih =>
    refine (fixed_bind g' (second (z.answer x)) _).trans (Eq.trans ?_ (fixed_bind _ (z.answer x) _).symm)
    rw [show fixed g' (second (z.answer x)) = fixed (fun z => g' (.inr z)) (z.answer x) from fixed_via _ _ _ (fun _ => rfl) _]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem right_map {Q Z₀ Z γ : Type} {R : Q → Type} {V₀ : Z₀ → Type} {V : Z → Type} (f : β → γ) (p : Prog (Q ⊕ Z) (Two R V) β) :
    right (V₀ := V₀) (f <$> p) = f <$> right p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => rcases x with x | x <;> exact congrArg (Prog.ask _) (funext ih)
theorem far_call (y : StepCall G ⊕ SecretCall G) (s : HiddenStore G) (z : Stand G) :
    fixed g' (((relay k α).inner Nothing (.inl y) (s, owners z)).serve (Hop.under _ Stand.answer) z) =
      (fixed (fun z => back z (g' (route z))) (lowI k y (z, s))).map fun r => ((r.1, r.2.2, owners r.2.1), r.2.1) := by
  rcases y with x | y
  · refine (congrArg (fun p => fixed g' (Prog.serve _ p z)) (right_map ..)).trans ?_
    refine (congrArg (fixed g') (serve_map ..)).trans ((fixed_map ..).trans ((congrArg (PMF.map _) ((far_up g' (x.pass (owners z)) z).trans
      ((congrArg (fixed _) (pass_serve x z)).trans (fixed_map ..)))).trans ?_))
    refine (PMF.map_comp ..).trans (Eq.trans ?_ ((congrArg (PMF.map _) (fixed_map ..)).trans (PMF.map_comp ..)).symm)
    exact congrArg (PMF.map _) ((fixed_via _ _ _ (fun _ => rfl) _).symm.trans (far_ora g' (stepI x z)))
  · refine (congrArg (fun p => fixed g' (Prog.serve _ p z)) (right_map ..)).trans ?_
    refine (congrArg (fixed g') (serve_map ..)).trans ((fixed_map ..).trans ((congrArg (PMF.map _) (far_cell g' (s.answer k y) z)).trans ?_))
    refine (PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map _) (fixed_map ..)).trans ((PMF.map_comp ..).trans ?_)))
    rfl
theorem far_low (p : Low G β) (s : HiddenStore G) (z : Stand G) : fixed g' (((p.via (R' := Two (Beneath G) Nothing)
    fun y => .ask (.inl y) .ret).serve ((relay k α).inner Nothing) (s, owners z)).serve (Hop.under _ Stand.answer) z) =
      (fixed (fun z => back z (g' (route z))) (p.serve (lowI k) (z, s))).map fun r => ((r.1, r.2.2, owners r.2.1), r.2.1) := by
  induction p generalizing s z with
  | ret a => exact (PMF.pure_map (fun r : β × Stand G × HiddenStore G => ((r.1, r.2.2, owners r.2.1), r.2.1)) (a, z, s)).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s z)).trans (PMF.map_bind ..).symm
  | ask y f ih =>
    refine (congrArg (fixed g') (Law.serve_bind ..)).trans ((fixed_bind ..).trans ?_)
    refine (congrArg (PMF.bind · _) (far_call k g' y s z)).trans ((PMF.bind_map ..).trans ?_)
    refine Eq.trans ?_ (congrArg (PMF.map _) (fixed_bind ..)).symm
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    exact congrArg _ (funext fun r => ih r.1 r.2.2 r.2.1)
theorem ideal_le (last : α → Stand G → X Bool) (B : Above G α) :
    (ideal k last).chance B ≤ (gameFalls last).chance (((vault true _ α).comp (relay k α)).run B) := by
  unfold gameFalls; rw [comp_on]
  refine on_le_lost route back (fun a b h => by rcases a with a | a <;> rcases b with b | b <;> simp_all [route])
    (fun z => by rcases z with z | z <;> exact PMF.map_id _) (fun _ => False) (fun s t => t = (((), s.2, owners s.1), s.1)) (fun g' => ?_) B
  refine ⟨fun F F' h => ?_, fun _ _ h => h.elim, fun _ _ h => h.elim, fun x s t F F' r _ h => ?_, fun a s t r => ?_⟩
  · refine le_of_le_of_eq ?_ (congrArg (avg · F') (show _ = ((unif (Party G → Dig)).map fun x =>
      ((fun h => (k.K.gen (x h)).1), (((), ({ seeds := x } : HiddenStore G), [], []), Stand.init))) from PMF.bind_pure_comp ..)).symm
    rw [fixed_map, HiddenStore.first, fixed_map, avg_map, avg_map]
    exact (congrArg (avg · _) (PMF.bind_pure _)).le.trans ((avg_le_avg fun x _ => h _ _ _ rfl).trans_eq (avg_map ..).symm)
  · subst r
    have e := far_low (α := α) k g' (x.answer true) s.2 s.1
    have : fixed g' (Law.nest ((vault true (Party G → Bytes) α).comp (relay k α)).host (Hop.under _ Stand.answer) x (((), s.2, owners s.1), s.1)) =
        (fixed (fun z => back z (g' (route z))) ((x.answer true).serve (lowI k) s)).map fun r => (r.1, ((), r.2.2, owners r.2.1), r.2.1) := by
      refine (fixed_map ..).trans ?_
      refine (congrArg (fun p => (fixed g' p).map _) ((serve_map ..).trans (congrArg _
        ((congrArg (Prog.serve _ · _) (serve_map ..)).trans (serve_map ..))))).trans ?_
      refine (congrArg (PMF.map _) ((fixed_map ..).trans (congrArg (PMF.map _) ((fixed_map ..).trans (congrArg (PMF.map _) e))))).trans ?_
      exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
    refine le_trans ?_ (congrArg (avg · F') this).ge
    exact (avg_le_avg fun r _ => h _ _ _ rfl).trans_eq (avg_map ..).symm
  · subst r; exact (congrArg (· true) (far_ora g' _)).ge
end MoulinHelped.Adaptive.OnBytes.Linking.Step
