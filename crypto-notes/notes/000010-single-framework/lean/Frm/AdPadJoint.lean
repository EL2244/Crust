import Frm.AdMvKey
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Ad.Mv (E_plus)
variable {Pt Ky σ Q D α : Type} {DK : Dist (Pt → Ky)} {u : Dist Ky}

noncomputable def mrg (c : List Pt) (a b : Pt → Ky) : Pt → Ky := fun j => if j ∈ c then a j else b j
theorem split (h1 : DK.mass = 1) (hK : ∀ k F, DK.E F = DK.E fun a => u.E fun x => F (put a k x)) :
    ∀ (c : List Pt) (G : (Pt → Ky) → Rat), DK.E G = DK.E fun a => DK.E fun b => G (mrg c a b)
  | [], G => by
    have : ∀ a b : Pt → Ky, mrg [] a b = b := fun a b => funext fun j => if_neg List.not_mem_nil
    simp only [this, E_const, h1, Rat.one_mul]
  | i :: c, G => by
    have e : ∀ (a b : Pt → Ky) x, mrg (i :: c) (put a i x) b = put (mrg c a b) i x := fun a b x => funext fun j => by
      unfold mrg put; by_cases j = i <;> simp_all
    rw [hK i fun a => DK.E fun b => G (mrg (i :: c) a b), hK i G, E_comm, E_comm DK u]
    exact E_congr _ fun x => by simp only [e]; exact split h1 hK c fun a => G (put a i x)

/-- Keys that are tested while they are hidden, each shown when its owner is corrupted. All tests draw on one bound. -/
theorem until_each (h1 : DK.mass = 1) (hK : ∀ k F, DK.E F = DK.E fun a => u.E fun x => F (put a k x))
    (st st' : (Pt → Ky) → Step σ Q D) (cor : σ → List Pt) (pot : σ → Rat) (pn : ∀ s, 0 ≤ pot s)
    (same : ∀ s q a b, (∀ j ∈ cor s, a j = b j) → st' a s q = st' b s q)
    (step : ∀ s q, ∃ (bad : (Pt → Ky) → Bool) (p : Rat), (∀ a, bad a = false → st a s q = st' a s q) ∧
      (∀ a, DK.Pr (fun b => bad (mrg (cor s) a b)) ≤ p) ∧ p ≤ pot s ∧ ∀ a r, (st' a s q).Supp r → cor s ⊆ cor r.2 ∧ pot r.2 ≤ pot s - p)
    (T : Prog Q D α) (g : α → Rat) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (s : σ) (a : Pt → Ky) :
    DK.E (fun b => (T.run (st (mrg (cor s) a b)) s).E fun r => g r.1) ≤
      DK.E (fun b => (T.run (st' (mrg (cor s) a b)) s).E fun r => g r.1) + pot s := by
  induction T generalizing s a with
  | ret x => simp only [E_ret]; have := pn s; grind
  | coin d k ih =>
    simp only [E_coin]; rw [E_comm DK d, E_comm DK d]
    exact Rat.le_trans (E_mono _ fun b => ih b s a) (E_plus d (pn s) fun _ _ => Rat.le_refl)
  | ask q k ih =>
    obtain ⟨bad, p, h2, h3, h4, h5⟩ := step s q
    have fx : ∀ b, st' (mrg (cor s) a b) s q = st' a s q := fun b => same _ _ _ _ fun j m => if_pos m
    have x : DK.E (fun b => ((Prog.ask q k).run (st (mrg (cor s) a b)) s).E fun r => g r.1) ≤
        DK.E fun b => ind (bad (mrg (cor s) a b)) + (st' a s q).E fun r => ((k r.1).run (st (mrg (cor s) a b)) r.2).E fun z => g z.1 :=
      E_mono _ fun b => by
        have n : 0 ≤ (st' a s q).E fun r => ((k r.1).run (st (mrg (cor s) a b)) r.2).E fun z => g z.1 :=
          E_nonneg _ fun _ => E_nonneg _ fun z => (hg _).1
        cases e : bad (mrg (cor s) a b)
        · rw [E_ask, h2 _ e, fx]; simp [ind]
        · have := E_le_const ((Prog.ask q k).run (st (mrg (cor s) a b)) s) (c := 1) (by decide) fun z _ => (hg z.1).2
          simp only [ind, if_true]; grind
    rw [E_add, E_comm DK (st' a s q)] at x
    have y : ((st' a s q).E fun r => DK.E fun b => ((k r.1).run (st (mrg (cor s) a b)) r.2).E fun z => g z.1) ≤
        (st' a s q).E fun r => (DK.E fun b => ((k r.1).run (st' (mrg (cor s) a b)) r.2).E fun z => g z.1) + pot r.2 :=
      E_mono_supp fun r hr => by
        have e : ∀ b b' : Pt → Ky, mrg (cor s) a (mrg (cor r.2) b b') = mrg (cor r.2) (mrg (cor s) a b) b' := fun b b' => funext fun j => by
          unfold mrg
          by_cases m : j ∈ cor s
          · simp only [m, (h5 a r hr).1 m, if_true]
          · simp only [m, if_false]
        rw [split h1 hK (cor r.2), split h1 hK (cor r.2) fun b => ((k r.1).run (st' (mrg (cor s) a b)) r.2).E fun z => g z.1]
        simp only [e]
        exact Rat.le_trans (E_mono _ fun b => ih r.1 r.2 _) (E_plus DK (pn _) fun _ _ => Rat.le_refl)
    have z := Rat.le_trans y (E_plus (st' a s q) (c := pot s - p) (by grind) fun r hr => (h5 a r hr).2)
    have w := h3 a
    simp only [E_ask (st' _), fx]; rw [E_comm DK (st' a s q)]
    unfold Pr at w; grind

end Frm.Ad.Pad
