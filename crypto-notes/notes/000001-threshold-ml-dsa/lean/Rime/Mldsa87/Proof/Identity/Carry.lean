import Rime.Mldsa87.Proof.KeyGeneration.NameTool
open Common.Hop Rime.Mldsa87.Keygen
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
variable {I Q α I' Q' α' Z β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem alike_via {p p' : Prog Q R α} (h : Alike p p') (τ : (x : Q) → Prog Q' R' (R x)) : Alike (p.via τ) (p'.via τ) := by
  induction h with
  | ret a => exact .refl _
  | ask x _ ih => exact Alike.bind_right _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem alike_const (q : PMF β) (p : Prog Q R α) : Alike (.draw q fun _ => p) p := by
  have := Alike.map q (fun _ => ()) (k := fun _ => p) (k' := fun _ => p) fun _ _ => .refl _
  rw [show q.map (fun _ => ()) = PMF.pure () from PMF.map_const q ()] at this
  exact this.trans (.sure () _)
theorem alike_again (q : PMF β) (k : β → Prog Q R α) : Alike (.draw q k) (.draw q fun _ => .draw q k) := (alike_const q _).symm
theorem alike_of_eq {p p' : Prog Q R α} (h : p = p') : Alike p p' := h ▸ .refl p
theorem via_id (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem via_kept {τ : (x : Q) → Prog Q R (R x)} {p : Prog Q R α} (h : Keygen.Asks (fun x => τ x = call x) p) : p.via τ = p :=
  (via_congr (fun _ e => e) h).trans (via_id p)
def beside (τ : (x : Q) → Prog Q R (R x)) : (y : Q ⊕ Z) → Prog (Q ⊕ Z) (Two R V) (Two R V y)
  | .inl x => (τ x).via fun y => call (Sum.inl y) | .inr z => call (Sum.inr z)
theorem aside_via (ν : (z : Z) → PMF (V z)) (τ : (x : Q) → Prog Q R (R x)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    aside ν (p.via (beside τ)) = (aside ν p).via τ := by
  unfold aside
  rw [Hop.via_map, Hop.via_serve, Keygen.serve_via]
  refine congrArg (fun h => Prod.fst <$> p.serve h fun _ => none) (funext₂ fun y U => ?_)
  rcases y with x | z
  · refine (Keygen.serve_via ..).trans ((Keygen.serve_still (e := call) (fun z => (bind_pure (keeps (V := R) ν (Sum.inl z) U)).trans rfl) _).trans ?_)
    rw [via_id]; exact ((Hop.via_map ..).trans (congrArg _ (Keygen.via_call ..))).symm
  · refine (bind_pure (keeps (V := R) ν (.inr z) U)).trans ?_
    simp only [keeps]; split <;> rfl
theorem alike_run (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) (i : I') :
    Alike (L.run A i) (L.run A' i) :=
  Alike.fmap (Alike.serve_left (Alike.bind_right _ fun (y : I × L.σ) => Alike.bind_left (Alike.serve_left (h y.1) _ _) _) _ _) _
theorem carry (L : Layer I R α I' R' α') (τ : (x : Q) → Prog Q R (R x)) (τ' : (y : Q') → Prog Q' R' (R' y))
    (first : ∀ i, Alike (L.first i) ((L.first i).via (beside τ')))
    (host : ∀ x s, Alike ((τ x).serve L.host s) (((τ x).serve L.host s).via (beside τ')))
    (last : ∀ a s, Alike (L.last a s) ((L.last a s).via (beside τ')))
    {A : I → Prog Q R α} (h : ∀ i, Alike (A i) ((A i).via τ)) (i : I') : Alike (L.run A i) ((L.run A i).via τ') := by
  have a := alike_run L h i
  refine a.trans (Alike.trans ?_ (alike_via a τ').symm)
  unfold Layer.run
  rw [← aside_via]
  refine Alike.fmap (Alike.serve_left ?_ _ _) _
  rw [Hop.via_bind]
  refine Alike.bind (first i) fun (y : I × L.σ) => ?_
  rw [Hop.via_bind, Keygen.serve_via, Hop.via_serve]
  exact Alike.bind (Alike.serve_host _ host _) fun r => last _ _
end Rime.Mldsa87.Identity
