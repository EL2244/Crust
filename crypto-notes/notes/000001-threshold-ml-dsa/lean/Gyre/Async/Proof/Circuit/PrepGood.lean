import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Arith.PrepGood
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (Seen Masks cons cons_bind)

variable {α β : Type} {A : Arith.Mat}

attribute [local irreducible] Coin.unif Arith.box draws

def again (A : Arith.Mat) (r : Seen) : Coin.P Seen :=
  r.2.elim (pure (r.1, none)) fun rd => (fun h => (r.1, some h)) <$> hidden A rd.d
def Good (A : Arith.Mat) (p : Coin.P Seen) : Prop := Eqv p (p >>= again A)

theorem Good.congr {p p' : Coin.P Seen} (h : Eqv p p') (h' : Good A p') : Good A p :=
  h.trans (Eqv.trans h' (h.symm.bind_left _))

theorem Good.bind (s : Coin.P α) {f : α → Coin.P Seen} (h : ∀ a, Good A (f a)) : Good A (s >>= f) := by
  unfold Good
  rw [bind_assoc]
  exact Eqv.bind_right fun a _ => h a

theorem Good.void (l : List (List Fq)) : Good A (pure (l, none)) := Eqv.refl _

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
  exact Prepare.Eqv.cons h v

def xAt (A : Arith.Mat) (m : Masks) : Vec 6 Fq := xOf A m.2.2.1 (A.app m.1 - m.2.1) m.2.2.2
def ready (A : Arith.Mat) (m : Masks) (d : Vec 6 Fq) : Ready Fq :=
  ⟨m.2.2.1, m.1, xAt A m, digits d (w1Of d (xAt A m) m.2.2.2) + 1, d⟩

theorem hidden_eq (d : Vec 6 Fq) : hidden A d = draws >>= fun m => pure (ready A m d) := by
  unfold hidden
  refine bind_congr fun m => ?_
  obtain ⟨lam, lam', xi, u⟩ := m
  rfl

theorem Good.hidden (l : List (List Fq)) (d : Vec 6 Fq) : Good A ((fun h => (l, some h)) <$> Async.Circuit.hidden A d) := by
  unfold Good
  rw [bind_map_left]
  refine ((Eqv.bind_right fun h hh => ?_).trans (Eqv.drop (Async.Circuit.hidden A d) _)).symm
  have e : h.d = d := by
    rw [hidden_eq] at hh
    obtain ⟨m, -, hm⟩ := leaf_bind.1 hh
    rw [leaf_pure.1 hm]
    rfl
  rw [← e]
  exact Eqv.refl _

theorem Good.draws (N : Vec 6 Fq → Coin.P (List (List Fq))) : Good A (Async.Circuit.draws >>= fun m => Coin.unif (Vec 6 Fq) >>= fun R =>
    N (xAt A m - R) >>= fun l => pure (l, some (ready A m (xAt A m - R)))) := by
  refine Good.congr (Eqv.bind_right fun m _ => (Eqv.unif_bijective (Equiv.subLeft (xAt A m)).bijective
    fun d => N d >>= fun l => pure (l, some (ready A m d))).symm) ?_
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun d => ?_)
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun l => ?_)
  have e : (Async.Circuit.draws >>= fun m => (pure (l, some (ready A m d)) : Coin.P Seen))
      = (fun h => (l, some h)) <$> Async.Circuit.hidden A d := by
    rw [hidden_eq, map_bind]
    rfl
  rw [e]
  exact Good.hidden l d

end Gyre.Async.Circuit.Prep
