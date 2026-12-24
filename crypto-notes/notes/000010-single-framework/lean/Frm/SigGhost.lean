import Frm.Box
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical
variable {H B A C H' B' N D HX HY α : Type} (π : Proto H' B' N D (H ⊕ HX) (B ⊕ HY)) (S : Res H B A C) (uY : List HY)

def flat (s : S.σ) : H ⊕ HX → Prog HX HY ((B ⊕ HY) × S.σ)
  | .inl h => .coin (S.hon s h) fun r => .ret (.inl r.1, r.2)
  | .inr x => .ask x fun y => .ret (.inr y, s)
def impl (s : π.τ × S.σ) : H' ⊕ (N ⊕ (A ⊕ HX)) → Prog HX HY ((B' ⊕ (D ⊕ (C ⊕ HY))) × (π.τ × S.σ))
  | .inl h => ((π.hon s.1 h).via (flat S) s.2).map fun r => (.inl r.1.1, (r.1.2, r.2))
  | .inr (.inl n) => ((π.net s.1 n).via (flat S) s.2).map fun r => (.inr (.inl r.1.1), (r.1.2, r.2))
  | .inr (.inr (.inl a)) => .coin (S.adv s.2 a) fun r => .ret (.inr (.inr (.inl r.1)), (s.1, r.2))
  | .inr (.inr (.inr x)) => .ask x fun y => .ret (.inr (.inr (.inr y)), s)

theorem flat_run {β : Type} (U : Prog (H ⊕ HX) (B ⊕ HY) β) (s : S.σ) (τ : Table HX HY) (G : β × (S.σ × Table HX HY) → Rat) :
    (U.run (S.par (oracle uY)).hon (s, τ)).E G = ((U.via (flat S) s).run (lazy uY) τ).E fun r => G (r.1.1, (r.1.2, r.2)) := by
  rw [E_run_via (flat S) (lazy uY) U s τ G]
  refine Prog.run_map (st := wrap (flat S) (lazy uY)) (st' := (S.par (oracle uY)).hon) id (fun s q G => ?_) U (s, τ) G
  obtain ⟨s, τ⟩ := s
  rw [E_wrap]
  cases q with
  | inl h =>
    show (Dist.map (fun r : B × S.σ => ((.inl r.1 : B ⊕ HY), (r.2, τ))) (S.hon s h)).E G = _
    refine (E_map _ _ _).trans ?_
    simp only [flat, run, E_bind, E_pure, id]; rfl
  | inr x =>
    show (Dist.map (fun r : HY × Table HX HY => ((.inr r.1 : B ⊕ HY), (s, r.2))) (lazy uY τ x)).E G = _
    refine (E_map _ _ _).trans ?_
    simp only [flat, run, E_bind, E_pure, id]; rfl

theorem impl_run (T : Prog (H' ⊕ (N ⊕ (A ⊕ HX))) (B' ⊕ (D ⊕ (C ⊕ HY))) α) (t : π.τ) (s : S.σ) (τ : Table HX HY) (g : α → Rat) :
    (T.run (π.on (S.par (oracle uY))).sys.step (t, (s, τ))).E (fun r => g r.1) =
      ((T.via (impl π S) (t, s)).run (lazy uY) τ).E fun r => g r.1.1 := by
  rw [E_run_via (impl π S) (lazy uY) T (t, s) τ fun r => g r.1]
  refine Prog.run_map (st := wrap (impl π S) (lazy uY)) (st' := (π.on (S.par (oracle uY))).sys.step)
    (fun z : (π.τ × S.σ) × Table HX HY => (z.1.1, (z.1.2, z.2))) (fun z q G => ?_) T ((t, s), τ) fun r => g r.1
  obtain ⟨⟨t, s⟩, τ⟩ := z
  rw [E_wrap]
  rcases q with h | n | a | x
  · show (Dist.map (fun r => (Sum.inl r.1, r.2)) (wrap π.hon (S.par (oracle uY)).hon (t, (s, τ)) h)).E G = _
    rw [E_map, E_wrap]; refine (flat_run S uY _ _ _ _).trans ?_; simp only [impl, E_run_map]; rfl
  · show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inl r.1, r.2))
      (wrap π.net (S.par (oracle uY)).hon (t, (s, τ)) n))).E G = _
    rw [E_map, E_map, E_wrap]; refine (flat_run S uY _ _ _ _).trans ?_; simp only [impl, E_run_map]; rfl
  · show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inr r.1, (t, r.2)))
      (Dist.map (fun r : C × S.σ => ((.inl r.1 : C ⊕ HY), (r.2, τ))) (S.adv s a)))).E G = _
    refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ?_))
    simp only [impl, run, E_bind, E_pure]; rfl
  · show (Dist.map (fun r => (Sum.inr r.1, r.2)) (Dist.map (fun r => (Sum.inr r.1, (t, r.2)))
      (Dist.map (fun r : HY × Table HX HY => ((.inr r.1 : C ⊕ HY), (s, r.2))) (lazy uY τ x)))).E G = _
    refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ?_))
    simp only [impl, run, E_bind, E_pure]; rfl

theorem ghost (hY : uY ≠ []) (T : Prog (H' ⊕ (N ⊕ (A ⊕ HX))) (B' ⊕ (D ⊕ (C ⊕ HY))) α) (t : π.τ) (s : S.σ) (τ : Table HX HY)
    (g : α → Rat) (x : HX) :
    (T.run (π.on (S.par (oracle uY))).sys.step (t, (s, τ))).E (fun r => g r.1) =
      (lazy uY τ x).E fun r₀ => (T.run (π.on (S.par (oracle uY))).sys.step (t, (s, r₀.2))).E fun r => g r.1 := by
  rw [impl_run, run_lazy_presample hY (T.via (impl π S) (t, s)) τ x fun r => g r.1]
  exact E_congr _ fun r₀ => (impl_run π S uY T t s r₀.2 g).symm

end Frm.Sig
