import Common.Hops.Proof.On
import Common.Hops.Proof.ToolsHold
import MoulinHelped.Proof.LinkHideDefs
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Hpair
open Classical Function Shared.Games Common Shared.Gauss
variable {I Q Q' Z Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

theorem serve_const {h : (x : Q) → τ → Prog Z V (R x × τ)} {t : τ} {a : (x : Q) → Prog Z V (R x)} (e : ∀ x, h x t = (·, t) <$> a x)
    (p : Prog Q R α) : p.serve h t = (·, t) <$> p.via a := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (h x t >>= fun r => (k r.1).serve h r.2) = (·, t) <$> (a x >>= fun r => (k r).via a)
    simp only [e, bind_map_left, ih, _root_.map_bind]
theorem serve_nest {h : (x : Q') → τ → Prog Z V (R' x × τ)} {t : τ} {H : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {H' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, (H x s).serve h t = (·, t) <$> H' x s) (p : Prog Q R α) (s : σ) :
    p.serve (Law.nest H h) (s, t) = (fun r => (r.1, r.2, t)) <$> p.serve H' s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (Law.nest H h x (s, t) >>= fun r => (k r.1).serve _ r.2) = _ <$> (H' x s >>= fun r => (k r.1).serve _ r.2)
    simp only [Law.nest, e, Functor.map_map, bind_map_left, ih, _root_.map_bind]
theorem atop (L : Layer I R α Unit R' Bool) (ν : (z : Z) → PMF (V z)) {t : τ} {h : (x : Q') → τ → Prog Z V (R' x × τ)}
    {f : Prog (L.Z ⊕ Z) (Two L.V V) (I × L.σ)} {H : (x : Q) → L.σ → Prog (L.Z ⊕ Z) (Two L.V V) (R x × L.σ)}
    {l : α → L.σ → Prog (L.Z ⊕ Z) (Two L.V V) Bool} (e₁ : (L.first ()).serve (under L.V h) t = (·, t) <$> f)
    (e₂ : ∀ x s, (L.host x s).serve (under L.V h) t = (·, t) <$> H x s)
    (e₃ : ∀ b s, (L.last b s).serve (under L.V h) t = (·, t) <$> l b s) (A : I → Prog Q R α) :
    (Hop.box ν t h fun _ => True).chance (L.run A) = (Game.on (laws L.ν ν) f H l).chance A := by
  rw [Hop.box, comp_on, chance_on, chance_on]
  congr 3
  unfold play
  show ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.first ()).serve (under L.V h) t >>= _) = _
  simp only [e₁, e₃, Functor.map_map, bind_map_left, serve_nest e₂, decide_true, Bool.and_true]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => bind_pure _))
theorem renamed {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (r : (z : Z) → Prog Z' V' (V z)) (e : Z → Z') (inj : Injective e)
    (each : ∀ z, ∃ (z' : Z') (m : V' z' → V z), e z = z' ∧ (ν' z').map m = ν z ∧ r z = m <$> call z')
    (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν' (f.via r) (fun x s => (h x s).via r) fun a s => (l a s).via r).chance A = (Game.on ν f h l).chance A := by
  have u (z) : ∃ m : V' (e z) → V z, (ν' (e z)).map m = ν z ∧ r z = m <$> call (e z) := by
    obtain ⟨_, m, rfl, u⟩ := each z; exact ⟨m, u⟩
  choose m law eq using u
  obtain rfl : r = fun z => m z <$> call (e z) := funext eq
  exact on_via _ (fun p => tools.tables.1 _ _ _ _ _ ν ν' e m p inj law) f h l A
theorem via_only {ok : Q → Prop} {r : (x : Q) → Prog Q R (R x)} (u : ∀ x, ok x → r x = call x) {p : Prog Q R α} (h : Hide.Only ok p) :
    p.via r = p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih =>
    show (r x >>= fun y => (k y).via r) = _
    rw [u x h.1]; exact congrArg _ (funext fun y => ih y (h.2 y))
theorem coup_refl {ν : (z : Z) → PMF (V z)} (p : Prog Z V α) (T : Tab V) :
    MoulinMajority.Linking.Hide.Coup ν ν p T p T fun a U a' U' => a = a' ∧ U = U' := fun _ _ w =>
  avg_le_avg fun r _ => w r.1 r.2 r.1 r.2 ⟨rfl, rfl⟩
end MoulinHelped.Linking.Hpair
