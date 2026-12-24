import Base.Coupling
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp.Ad
variable {U P X Q A O α : Type} (D : Dist U) (Good : P → Prop) (V Z : P → (U → U) → Prop) (mk : U → P → X) (st st' : Step X Q A)

def Blind (p : P) (q : Q) : Prop := ∃ k : U → Dist (A × P), (∀ u G, (st' (mk u p) q).E G = (k u).E fun r => G (r.1, mk u r.2)) ∧
  (∀ s, Z p s → ∀ u, k (s u) = k u) ∧ ∀ u r, (k u).Supp r → Good r.2 ∧ ∀ s, Z p s → Z r.2 s
theorem blind (h : ∀ p q, Good p → Blind Good Z mk st' p q) (g : α → Rat) (T : Prog Q A α) : ∀ p s u, Good p → Z p s →
    ((T.run st' (mk (s u) p)).E fun r => g r.1) = (T.run st' (mk u p)).E fun r => g r.1 := by
  induction T with
  | ret x => intro p s u _ _; simp only [run, E_pure]
  | coin d k ih => intro p s u hp hs; simp only [run, E_bind]; exact E_congr _ fun b => ih b p s u hp hs
  | ask q k ih =>
    intro p s u hp hs
    obtain ⟨c, h1, h2, h3⟩ := h p q hp
    simp only [run, E_bind, h1, h2 s hs]
    exact E_congr_supp fun r hr => ih r.1 r.2 s u (h3 u r hr).1 ((h3 u r hr).2 s hs)

def Fresh (d : Dist O) (p : P) (q : Q) : Prop := ∃ (val : U → O) (out : O → A × P) (sh : O → U → U) (add : O → O → O),
  (∀ y (G : O → Rat), d.E (fun δ => G (add y δ)) = d.E G) ∧ (∀ δ, Pres D (sh δ) ∧ V p (sh δ) ∧ ∀ u, val (sh δ u) = add (val u) δ) ∧
  (∀ u G, (st (mk u p) q).E G = G ((out (val u)).1, mk u (out (val u)).2)) ∧
  (∀ u G, (st' (mk u p) q).E G = d.E fun y => G ((out y).1, mk u (out y).2)) ∧
  ∀ y, Good (out y).2 ∧ (∀ δ, Z (out y).2 (sh δ)) ∧ ∀ s, V (out y).2 s → V p s ∧ ∀ u, val (s u) = val u
theorem recoin {d : Dist O} (hd : d.mass = 1) (hb : ∀ p q, Good p → Blind Good Z mk st' p q)
    (h : ∀ p q, Good p → Common Good V mk st st' p q ∨ Fresh D Good V Z mk st st' d p q) (g : α → Rat) (T : Prog Q A α) :
    ∀ (p : P) (w : U → Rat), Good p → (∀ s, V p s → ∀ u, w (s u) = w u) →
      D.E (fun u => w u * (T.run st (mk u p)).E fun r => g r.1) = D.E fun u => w u * (T.run st' (mk u p)).E fun r => g r.1 := by
  induction T with
  | ret x => intro p w _ _; simp only [run, E_pure]
  | coin d k ih =>
    intro p w hp hw
    simp only [run, E_bind]
    rw [E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm, E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm D]
    exact E_congr _ fun b => ih b p w hp hw
  | ask q k ih =>
    intro p w hp hw
    have key : ∀ (w : U → Rat) (c : U → Dist (A × P)),
        (∀ u r, (c u).Supp r → Good r.2 ∧ ∀ s, V r.2 s → ∀ u, w (s u) = w u ∧ c (s u) = c u) →
        D.E (fun u => w u * (c u).E fun r => ((k r.1).run st (mk u r.2)).E fun r => g r.1) =
        D.E fun u => w u * (c u).E fun r => ((k r.1).run st' (mk u r.2)).E fun r => g r.1 := fun w c hc => by
      obtain ⟨cov, e⟩ := E_split D c
      rw [e, e]
      refine Skel.lsum_congr fun y _ => ?_
      by_cases hy : ∃ u, (c u).Supp y
      · obtain ⟨u, hu⟩ := hy
        exact ih y.1 y.2 _ (hc u y hu).1 fun s hs u' => by rw [((hc u y hu).2 s hs u').1, ((hc u y hu).2 s hs u').2]
      · exact E_congr _ fun u => by rw [pmf_zero fun x => hy ⟨u, x⟩]; simp only [Rat.mul_zero, Rat.zero_mul]
    simp only [run, E_bind]
    rcases h p q hp with ⟨c, h1, h2, h3, h4⟩ | ⟨val, out, sh, add, h1, h2, h3, h4, h5⟩
    · simp only [h1, h2]
      exact key w c fun u r hr => ⟨(h4 u r hr).1, fun s hs u' => ⟨hw s ((h4 u r hr).2 s hs) u', h3 s ((h4 u r hr).2 s hs) u'⟩⟩
    · simp only [h3, h4]
      have := key w (fun u => Dist.pure (out (val u))) fun u r hr => by
        rw [supp_pure hr]
        exact ⟨(h5 _).1, fun s hs u' => ⟨hw s ((h5 _).2.2 s hs).1 u', by rw [((h5 _).2.2 s hs).2]⟩⟩
      simp only [E_pure] at this
      rw [this]
      generalize hF : (fun (y : O) (u : U) => ((k (out y).1).run st' (mk u (out y).2)).E fun r => g r.1) = F
      have inv : ∀ y δ u, F y (sh δ u) = F y u := fun y δ u => by
        rw [← hF]; exact blind Good Z mk st' hb g _ _ _ u (h5 y).1 ((h5 y).2.1 δ)
      have e0 : ∀ y u, (((k (out y).1).run st' (mk u (out y).2)).E fun r => g r.1) = F y u := fun y u => by rw [← hF]
      simp only [e0]
      calc D.E (fun u => w u * F (val u) u) = d.E fun _ => D.E fun u => w u * F (val u) u := by rw [E_const, hd, Rat.one_mul]
        _ = d.E fun δ => D.E fun u => w u * F (add (val u) δ) u := E_congr _ fun δ => by
          rw [← (h2 δ).1 fun u => w u * F (val u) u]
          exact E_congr _ fun u => by rw [hw _ (h2 δ).2.1, (h2 δ).2.2, inv]
        _ = D.E fun u => w u * d.E fun y => F y u := by
          rw [E_comm]; exact E_congr _ fun u => by rw [E_mul_left, h1 (val u) fun y => F y u]

end Frm.Sum
