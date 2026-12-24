import Common.Hops.Proof.Table
import Rime.Estimates.Repair.Proof.KeyGeneration.KemGen
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Kem
open Classical Function Shared.GamesRime Common
variable {I Q α I' Q' α' β Z τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def lifted (p : Closed β) : Prog Z V β := p.via fun e => e.elim
def beneath (V : Z → Type) (h : (x : Q') → τ → Closed (R' x × τ)) : (y : Q' ⊕ Z) → τ → Prog Z V (Two R' V y × τ)
  | .inl x, t => lifted (h x t)
  | .inr z, t => .ask z fun v => .ret (v, t)
theorem comp_closed (L : Layer I R α I' R' α') (ν : (e : Empty) → PMF (Nothing e)) (f : Closed (I' × τ))
    (h : (x : Q') → τ → Closed (R' x × τ)) (l : α' → τ → Closed Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance (L.run A) = (Game.on L.ν
      (lifted f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (beneath L.V h) y.2)
      (Law.nest L.host (beneath L.V h))
      fun a s => (L.last a s.1).serve (beneath L.V h) s.2 >>= fun r => lifted (l r.1 r.2)).chance A := by
  let e : L.Z ⊕ Empty → L.Z := fun | .inl z => z | .inr e => e.elim
  let m : (z : L.Z ⊕ Empty) → L.V (e z) → Two L.V Nothing z := fun | .inl _ => id | .inr e => e.elim
  have s {γ : Type} (p : Closed γ) : (second p).via (fun z => m z <$> call (e z)) = lifted p := by
    unfold second lifted; rw [via_via]; congr 1; funext x; exact x.elim
  have u : (fun y t => (under L.V h y t).via fun z => m z <$> call (e z)) = beneath L.V h := by
    funext y t; rcases y with x | z
    · exact s _
    · rfl
  rw [comp_on, ← on_via (ν' := L.ν) (fun z => m z <$> call (e z)) fun p => Moment.tables.1 _ _ _ _ _ _ _ e m p
    (by rintro (a | a) (b | b) c; exacts [congrArg _ c, b.elim, a.elim, a.elim])
    (by rintro (z | z); exacts [PMF.map_id _, z.elim])]
  simp only [Hop.via_bind, Hop.via_map, Hop.via_serve, Law.nest, s, u]
  rfl
theorem on_mix {X σ : Type} {ν : (z : Z) → PMF (V z)} (μ : PMF X) (ρ : X → (z : Z) → Prog Z V (V z))
    (mix : ∀ p : Prog Z V Bool, (μ.bind fun k => lazy ν (p.via (ρ k)) fun _ => none) = lazy ν p fun _ => none)
    (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν (sample μ >>= fun k => (fun r => (r.1, r.2, k)) <$> f.via (ρ k))
      (fun x s => (fun r => (r.1, r.2, s.2)) <$> (h x s.1).via (ρ s.2)) fun a s => (l a s.1).via (ρ s.2)).chance A := by
  rw [chance_on, chance_on, on_drawn ν μ (fun k => f.via (ρ k)) (fun k x s => (h x s).via (ρ k)) fun k a s => (l a s).via (ρ k), ← mix]
  simp only [via_play]
theorem serve_side (h : (x : Q') → τ → Closed (R' x × τ)) (p : Prog Z V β) (t : τ) :
    (p.via fun z => (call (Sum.inr z) : Prog (Q' ⊕ Z) (Two R' V) _)).serve (beneath V h) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem unif_pair (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun a' c => by simp [PMF.map_apply, Ne.symm c], PMF.map_apply,
    tsum_eq_single b fun b' c => by simp [Ne.symm c]]
  simp [ENNReal.mul_inv]
end Rime.Estimates.Repair.Still.Keygen.Kem
