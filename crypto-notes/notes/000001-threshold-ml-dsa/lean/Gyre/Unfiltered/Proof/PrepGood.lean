import Gyre.Unfiltered.Proof.Base4
import Gyre.Unfiltered.Proof.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
open Classical Finset

variable {α β : Type} {A : Mat}

attribute [local irreducible] Coin.unif box masks

def again (A : Mat) (r : Seen) : Coin.P Seen :=
  r.2.elim (pure (r.1, none)) fun rd => (fun h => (r.1, some h)) <$> hidden A rd.d
def Good (A : Mat) (p : Coin.P Seen) : Prop := Eqv p (p >>= again A)

theorem Good.congr {p p' : Coin.P Seen} (h : Eqv p p') (h' : Good A p') : Good A p :=
  h.trans (Eqv.trans h' (h.symm.bind_left _))

theorem Good.bind (s : Coin.P α) {f : α → Coin.P Seen} (h : ∀ a, Good A (f a)) : Good A (s >>= f) := by
  unfold Good
  rw [bind_assoc]
  exact Eqv.bind_right fun a _ => h a

theorem Good.void (l : List (List Fq)) : Good A (pure (l, none)) := Eqv.refl _

theorem cons_bind (v : List Fq) (s : Coin.P α) (f : α → Coin.P (List (List Fq) × β)) :
    cons v (s >>= f) = s >>= fun a => cons v (f a) := by
  unfold cons
  rw [map_bind]

theorem Eqv.cons {p p' : Coin.P (List (List Fq) × β)} (h : Eqv p p') (v : List Fq) : Eqv (Prepare.cons v p) (Prepare.cons v p') :=
  h.map _

theorem Good.cons (v : List Fq) {p : Coin.P Seen} (h : Good A p) : Good A (Prepare.cons v p) := by
  have e : Prepare.cons v p >>= again A = Prepare.cons v (p >>= again A) := by
    rw [cons_bind]
    unfold Prepare.cons
    rw [bind_map_left]
    refine bind_congr fun r => ?_
    obtain ⟨l, _ | rd⟩ := r
    · rfl
    · simp only [again, Option.elim, Functor.map_map]
  unfold Good
  rw [e]
  exact Eqv.cons h v

theorem Good.apart {p : Coin.P α} {f : α → Coin.P Seen} (h : Good A (p >>= f)) (s : Coin.P β) (v : β → List Fq) :
    Good A (p >>= fun a => s >>= fun b => Prepare.cons (v b) (f a)) := by
  refine Good.congr (Eqv.comm p s fun a b => Prepare.cons (v b) (f a)) (Good.bind s fun b => ?_)
  rw [← cons_bind]
  exact h.cons _

abbrev Masks := Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)
def xAt (A : Mat) (m : Masks) : Vec 6 Fq := xOf A m.2.2.1 (A.app m.1 - m.2.1) m.2.2.2
def ready (A : Mat) (m : Masks) (d : Vec 6 Fq) : Ready Fq :=
  ⟨m.2.2.1, m.1, xAt A m, digits d (w1Of d (xAt A m) m.2.2.2) + 1, d⟩

theorem hidden_eq (d : Vec 6 Fq) : hidden A d = masks >>= fun m => pure (ready A m d) := by
  unfold hidden
  refine bind_congr fun m => ?_
  obtain ⟨lam, lam', xi, u⟩ := m
  rfl

theorem Good.hidden (l : List (List Fq)) (d : Vec 6 Fq) : Good A ((fun h => (l, some h)) <$> Unfiltered.hidden A d) := by
  unfold Good
  rw [bind_map_left]
  refine ((Eqv.bind_right fun h hh => ?_).trans (Eqv.drop (Unfiltered.hidden A d) _)).symm
  have e : h.d = d := by
    rw [hidden_eq] at hh
    obtain ⟨m, -, hm⟩ := leaf_bind.1 hh
    rw [leaf_pure.1 hm]
    rfl
  rw [← e]
  exact Eqv.refl _

theorem Good.masks (N : Vec 6 Fq → Coin.P (List (List Fq))) : Good A (Unfiltered.masks >>= fun m => Coin.unif (Vec 6 Fq) >>= fun R =>
    N (xAt A m - R) >>= fun l => pure (l, some (ready A m (xAt A m - R)))) := by
  refine Good.congr (Eqv.bind_right fun m _ => (Eqv.unif_bijective (Equiv.subLeft (xAt A m)).bijective
    fun d => N d >>= fun l => pure (l, some (ready A m d))).symm) ?_
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun d => ?_)
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun l => ?_)
  have e : (Unfiltered.masks >>= fun m => (pure (l, some (ready A m d)) : Coin.P Seen))
      = (fun h => (l, some h)) <$> Unfiltered.hidden A d := by
    rw [hidden_eq, map_bind]
    rfl
  rw [e]
  exact Good.hidden l d

end Gyre.Unfiltered.Prepare
