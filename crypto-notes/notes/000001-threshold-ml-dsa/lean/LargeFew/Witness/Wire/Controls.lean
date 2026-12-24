import LargeFew.Witness.Wire.Sums
import SeedEngine.Proof.Pads

/-! # Controls on values: what the code of messages gives under fixed tables. No game is played here. -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh
open MoulinTables (Name)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {v v' : View p} {J : Job R} (G : Outer R)

variable (C J) in
/-- The terms d_a of a hand-off. -/
def termsOf (x : p.Req) (a : p.Helper) : Fin p.most → Slot R → Vec 6 Fq := padTerms C J a x fun z => G (.makers x (nameOf x.attempts z.1 z.2.1)) s(a, z.2.2)
/-- What the code of a hand-off, of a message and of a response gives. -/
theorem ev_hand (x a) : ev G (hand C C' Cs J.key J.vault J.named x a) =
    .pure (rowsOf C' Cs x J (guardsOf x fun κ => G (.guards κ)) (G (.streams x)) a, termsOf C J G x a) := by
  simp only [hand, eachAttempt, ev_bind, ev_map, ev_ite, ev_look, ev_pure, ev_each, PMF.pure_bind, PMF.pure_map, ← apply_ite PMF.pure, each_pure']
  rfl
theorem ev_send (j v) : ev G (send C Cs j v) = .pure ((only v (termOf G C (G (.streams v.list.coin.1)) v j +
    ∑ l ∈ (v.list.signers \ Cs).erase j, signed j l (G (.pads v) s(j, l))), 0) + bd G v j) := by
  simp only [send, shares, ev_bind, ev_map, ev_look, ev_pure, ev_keys, ev_bodies, PMF.pure_bind, PMF.pure_map]; rfl
theorem ev_respond (j v i) : ev G (respond C j v i) = .pure (response (weigh v.list.coin.1 C (G (.streams v.list.coin.1) · j)) v i + lockOf G v i j) := by
  simp only [respond, shares, ev_bind, ev_map, ev_look, PMF.pure_bind, PMF.pure_map]; rfl

/-- **An honest signer is needed.** If all members of S are corrupt, the rows of the hand-off and the points of the corrupt helpers give s₁. -/
theorem rows_show (ok : Fine R C ∅ C') {x : p.Req} (sz : Sized x) (hJ : J.Ok C x) (all : x.signers ⊆ Cs) (gd r) {s : Slot R} (hs : s.val < x.slots) :
    (fun i => rest C C' Cs J x gd r s (.s₁ i)) = modq J.key.2.1 := by
  have e : rest C C' Cs J x gd r = rest C C' ∅ J x gd 0 := by
    unfold rest rowsOf; simp only [sdiff_eq_empty_iff_subset.2 all, sum_empty, Pi.zero_apply, sum_const_zero]
  have := shares_sum ok sz hJ gd 0 hs
  simp only [Pi.zero_apply, weigh_eq, ← Pi.zero_def, map_zero, sum_const_zero, zero_add] at this
  rw [e, this]; exact held_s₁ ..
/-- **At most f corrupt holders.** The points of any f + 1 holders give s₁. This is on values. The game itself lets the adversary name the points of f holders only. -/
theorem points_show (ok : Fine R C Cs C') (κ) (m : Slot R → Wires R) (s₁) (y : p.Helper → Wires R) (O : Finset p.Helper) (hO : p.f < #O) :
    ∑ a ∈ O, R.gridQ.pts.weight (R.gridQ.slots.x ()) O a • (Wires.fill C' κ m s₁ y a).s₁ = s₁ := by
  have := (fits_through (G := R.gridQ) (U := univ) (B := C') (m := fun _ => s₁) (y := (y · |>.s₁)) ok.rings.apart.2.2 (mem_univ ())).weigh (O := O)
    (by rw [ok.card]; simpa using hO)
  simp only [OutsideTables.Wire.Grid.weigh, sdiff_empty] at this; exact this
/-- **The lock is needed, and so is a salt that serves once.** Let one attempt of one request stand in two views. The responses less the streams of their locks, with the rest,
show (c - c') s₁. This is on values. That two such views are reached is not played on messages. -/
theorem two_responses (ok : Fine R C Cs C') (h : Sound R v) (h' : Sound R v') (same : v'.list.coin.1 = v.list.coin.1) (fit : Fits v.list.coin.1) (hJ : J.Ok C v.list.coin.1)
    {i i'} (hi : i < v.list.positions.length) (hi' : i' < v'.list.positions.length) (e : (v'.list.at i').attempt = (v.list.at i).attempt) {z z' : p.Signer → Vec 5 Fq}
    (hz : ∀ j, ev G (respond C j v i) = .pure (z j)) (hz' : ∀ j, ev G (respond C j v' i') = .pure (z' j)) :
    let σ := rest C C' Cs J v.list.coin.1 (fun κ => G (.guards κ)) (G (.streams v.list.coin.1))
    (∑ j ∈ v.list.signers \ Cs, (z j - lockOf G v i j) + response σ v i) - (∑ j ∈ v.list.signers \ Cs, (z' j - lockOf G v' i' j) + response σ v' i') =
      modq (scale (chal v i) J.key.2.1) - modq (scale (chal v' i') J.key.2.1) := by
  have inj {a b : Vec 5 Fq} (q : (PMF.pure a : PMF _) = .pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (q ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have a := (terms_sum ok h fit hJ (fun κ => G (.guards κ)) (G (.streams v.list.coin.1))).2 i hi
  have b := (terms_sum ok h' (same ▸ fit) (same ▸ hJ) (fun κ => G (.guards κ)) (G (.streams v.list.coin.1))).2 i' hi'
  have s : (G (.streams v'.list.coin.1) : p.Helper → p.Signer → Rows R) = G (.streams v.list.coin.1) := by rw [same]
  simp only [fun j => inj ((hz j).symm.trans (ev_respond G j v i)), fun j => inj ((hz' j).symm.trans (ev_respond G j v' i')), add_sub_cancel_right]
  simp only [Listing.signers, same, e, s] at a b ⊢
  rw [a, b, add_sub_add_left_eq_sub]
/-- **Pads need the view in their label.** If two views with the same signers have equal pads, each mix of their messages, less the streams over bodies, sums to the mix of bare
terms at each position that both views mask. That this sum shows a secret is not proved. -/
theorem one_pad (same : v'.list.signers = v.list.signers) (pad : G (.pads v') = G (.pads v)) (A : Finset p.Signer) {m : p.Signer → Message R}
    (hm : ∀ j, ev G (send C Cs j (if j ∈ A then v else v')) = .pure (m j)) (i : Fin 16) (c : Masks v i) (c' : Masks v' i) :
    ∑ j ∈ v.list.signers \ Cs, (m j).1.1 i = ∑ j ∈ v.list.signers \ Cs, let u := if j ∈ A then v else v'
      (terms (weigh u.list.coin.1 C (G (.streams u.list.coin.1) · j)) u).1 i := by
  have inj {a b : Message R} (q : (PMF.pure a : PMF _) = .pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (q ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have z := congrArg (fun m : Msg R => m.1 i) (SeedEngine.Proof.Pad.sum_signed (v.list.signers \ Cs) (G (.pads v)))
  simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at z
  refine Eq.trans ?_ ((congrArg (_ + ·) z).trans (add_zero _))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have := hm j
  by_cases a : j ∈ A
  · rw [if_pos a] at this ⊢; rw [inj (this.symm.trans (ev_send G j _))]
    simp [only, bd, termOf, clip, kv, c, Prod.fst_sum, Finset.sum_apply]
  · rw [if_neg a] at this ⊢; rw [inj (this.symm.trans (ev_send G j _))]
    simp [only, bd, termOf, clip, kv, c', same, pad, Prod.fst_sum, Finset.sum_apply]

end LargeFew.Witness
