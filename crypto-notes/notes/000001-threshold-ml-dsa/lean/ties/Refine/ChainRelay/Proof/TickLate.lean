import Refine.ChainRelay.Proof.RoundBasics
/-! Rule 5 in the code: the marks for asks that are late. -/
namespace Refine.ChainRelay.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

/-- The list with f applied to its first k items. -/
def upTo {α : Type} (f : α → α) (l : List α) (k : ℕ) : List α := (l.take k).map f ++ l.drop k
section
variable {α : Type} (f : α → α) (l : List α) {k : ℕ}
theorem upTo_length : (upTo f l k).length = l.length := by simp [upTo]; omega
theorem upTo_get (hk : k < l.length) (h : k < (upTo f l k).length) : (upTo f l k)[k] = l[k] := by
  simp [upTo, List.getElem_append_right, min_eq_left hk.le]
theorem upTo_succ (hk : k < l.length) : upTo f l (k + 1) = (upTo f l k).set k (f l[k]) := by
  have : ((l.take k).map f).length = k := by simp [min_eq_left hk.le]
  rw [upTo, upTo, List.take_add_one, List.getElem?_eq_getElem hk, List.drop_eq_getElem_cons hk,
    List.set_append_right _ _ this.le, this, Nat.sub_self, List.set_cons_zero, Option.toList_some, List.map_append,
    List.append_assoc]
  rfl
theorem upTo_all : upTo f l l.length = l.map f := by simp [upTo]
end

/-- The peers for which P holds are marked. -/
def markIf (P : ℕ → Bool) (step : ℕ) (l : List Spec.Peer) : List Spec.Peer :=
  l.mapIdx fun p y => if P p then { y with failed := step } else y
theorem markIf_or (P Q : ℕ → Bool) (step : ℕ) (l : List Spec.Peer) :
    markIf Q step (markIf P step l) = markIf (fun p => P p || Q p) step l := by
  simp only [markIf, List.mapIdx_mapIdx]
  congr 1; funext p y
  by_cases hp : P p <;> by_cases hq : Q p <;> simp [hp, hq]
theorem markIf_one (q step : ℕ) (l : List Spec.Peer) :
    (l.modify q fun y => { y with failed := step }) = markIf (fun p => q = p) step l := by
  apply List.ext_getElem (by simp [markIf])
  intro i _ _; simp [markIf, List.getElem_modify]
theorem markIf_none (step : ℕ) (l : List Spec.Peer) : markIf (fun _ => false) step l = l := by
  apply List.ext_getElem (by simp [markIf])
  intro i _ _; simp [markIf]

def calm (C : Spec.Conf) (now : ℕ) (o : Spec.Offer) : Spec.Offer :=
  if o.late now C.timeout then { o with running := false } else o
def lateFor (C : Spec.Conf) (now : ℕ) (l : List Spec.Offer) (p : ℕ) : Bool := l.any fun o => o.late now C.timeout ∧ o.peer = p

variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem late_spec (o : core.Offer) (d : core.time.Duration) :
    core.Offer.late o now d ⦃ b => b = (toOffer o).late now.nanos d.nanos ⦄ := by
  unfold core.Offer.late Spec.Offer.late toOffer
  cases o.open with
  | none => simp
  | some t =>
    cases o.running
    · simp
    · simp only [if_true]
      step as ⟨x, hx⟩
      simp [time_le, hx, after_eq]

theorem late_inner (h : Rep LI HI C r s) (w : Usize) (hw : w.val < r.wants.val.length)
    (hp : ∀ o ∈ (s.want w.val).offers, o.peer < s.peers.length) :
    core.Relay.mark_late_loop0_loop0 LI HI ⟨0#usize, r.wants.val[w.val].offers.len⟩ r now w ⦃ x => Rep LI HI C x
      { s with wants := s.wants.set w.val { s.want w.val with offers := (s.want w.val).offers.map (calm C now.nanos) }
               peers := markIf (lateFor C now.nanos (s.want w.val).offers) s.step s.peers } ⦄ := by
  have hl : r.wants.val[w.val].offers.len.val = (s.want w.val).offers.length := by simp [h.want hw, toWant]
  have hw' : w.val < s.wants.length := by rwa [wants_len h]
  have e0 : s.wants.set w.val (s.want w.val) = s.wants := by
    rw [Spec.State.want, List.getD_eq_getElem _ _ hw', List.set_getElem_self]
  generalize s.want w.val = x at *
  unfold core.Relay.mark_late_loop0_loop0
  refine index_loop _ (fun k (y : core.Relay L H) => Rep LI HI C y
    { s with wants := s.wants.set w.val { x with offers := upTo (calm C now.nanos) x.offers k }
             peers := markIf (lateFor C now.nanos (x.offers.take k)) s.step s.peers }) _ _ _ _ (by simp) ?_ ?_ ?_
  · have : lateFor C now.nanos [] = fun _ => false := rfl
    simpa only [show (0#usize).val = 0 from rfl, this, markIf_none, upTo, List.take_zero, List.map_nil, List.nil_append,
      List.drop_zero, e0] using h
  · intro k it it' y hk e hy
    rw [hl] at hk
    have wy : w.val < y.wants.val.length := by rw [← wants_len hy]; simpa using hw'
    have ey := hy.want wy
    simp only [Spec.State.want, List.getD_eq_getElem?_getD, List.getElem?_set_self hw', Option.getD_some] at ey
    have eo : y.wants.val[w.val].offers.val.map toOffer = upTo (calm C now.nanos) x.offers k.val :=
      (congrArg Spec.Want.offers ey).symm
    have ky : k.val < y.wants.val[w.val].offers.val.length := by
      have := congrArg List.length eo
      rw [List.length_map, upTo_length] at this; omega
    have ek : toOffer y.wants.val[w.val].offers.val[k.val] = x.offers[k.val] := by
      rw [← upTo_get (calm C now.nanos) x.offers hk (by rwa [upTo_length])]; simp [← eo]
    have w2 : ∀ z, w.val < (y.wants.set w z).val.length := fun z => by simpa using wy
    have k2 : ∀ z, k.val < (y.wants.val[w.val].offers.set k z).val.length := fun z => by simpa using ky
    have late : lateFor C now.nanos (x.offers.take (k.val + 1)) = fun p => lateFor C now.nanos (x.offers.take k.val) p ||
        (x.offers[k.val].late now.nanos C.timeout && decide (x.offers[k.val].peer = p)) := by
      funext p; rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [lateFor, List.any_append, Option.toList_some, List.any_cons, List.any_nil, Bool.or_false, Bool.decide_and,
        Bool.decide_eq_true]
    simp only [core.Relay.mark_late_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ wy, idx _ _ ky]
    step with late_spec as ⟨b, hb⟩
    rw [ek, ← timeout_eq hy] at hb
    rw [upTo_succ _ _ hk, late, calm, ← hb]
    cases b
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← upTo_get (calm C now.nanos) x.offers hk (by rwa [upTo_length])]
      simpa only [Bool.false_eq_true, if_false, List.set_getElem_self, Bool.false_and, Bool.or_false] using hy
    · simp only [if_true, idxm' _ _ wy, idxm' _ _ ky, idx' _ _ (w2 _), idx' _ _ (k2 _), get_set, bind_tc_ok,
        uncurry_apply_pair]
      have h1 := setWant hy (alloc.vec.Vec.set_val_eq y.wants w { y.wants.val[w.val] with
        offers := y.wants.val[w.val].offers.set k { y.wants.val[w.val].offers.val[k.val] with running := false } })
      have pk : y.wants.val[w.val].offers.val[k.val].peer.val = x.offers[k.val].peer := congrArg Spec.Offer.peer ek
      step with mark_spec h1 y.wants.val[w.val].offers.val[k.val].peer (by simpa [markIf, pk] using hp _ (List.getElem_mem hk)) as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [pk, ← step_eq hy] at hz
      simp only [Spec.State.mark, Spec.State.onPeer, markIf_one, markIf_or, List.set_set] at hz
      have : toWant { y.wants.val[w.val] with
          offers := y.wants.val[w.val].offers.set k { y.wants.val[w.val].offers.val[k.val] with running := false } } =
          { x with offers := (upTo (calm C now.nanos) x.offers k.val).set k.val { x.offers[k.val] with running := false } } := by
        rw [← ek, ← eo, show x = { x with offers := x.offers } from rfl]
        simp only [toWant, alloc.vec.Vec.set_val_eq, List.map_set, Spec.Want.mk.injEq] at ey ⊢
        obtain ⟨a, -, b⟩ := ey
        exact ⟨a.symm, rfl, b.1.symm, b.2.1.symm, b.2.2.1.symm, b.2.2.2.1.symm, b.2.2.2.2.1.symm, b.2.2.2.2.2.1.symm,
          b.2.2.2.2.2.2.symm⟩
      rw [this] at hz
      simpa only [Bool.true_and] using hz
  · intro it it' y e hy
    simp only [core.Relay.mark_late_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [hl, upTo_all, List.take_length] at hy
    exact ⟨_, rfl, hy⟩

theorem mark_late_spec (h : Rep LI HI C r s) (fine : Spec.Ok C s) :
    core.Relay.mark_late LI HI r now ⦃ x => Rep LI HI C x (Spec.markLate C s now.nanos) ⦄ := by
  unfold core.Relay.mark_late core.Relay.mark_late_loop0
  refine index_loop _ (fun w (y : core.Relay L H) => Rep LI HI C y
    { s with wants := upTo (fun x => { x with offers := x.offers.map (calm C now.nanos) }) s.wants w
             peers := markIf (fun p => (s.wants.take w).any fun x => lateFor C now.nanos x.offers p) s.step s.peers })
    _ _ _ _ (by simp) ?_ ?_ ?_
  · simpa only [show (0#usize).val = 0 from rfl, List.any_nil, markIf_none, upTo, List.take_zero, List.map_nil,
      List.nil_append, List.drop_zero] using h
  · intro w it it' y hw e hy
    have hw : w.val < s.wants.length := by simpa [wants_len h] using hw
    have wy : w.val < y.wants.val.length := by rw [← wants_len hy]; simpa [upTo_length] using hw
    simp only [core.Relay.mark_late_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ wy]
    have inner := late_inner now hy w wy
    simp only [Spec.State.want] at inner
    rw [List.getD_eq_getElem _ _ (by rwa [upTo_length]), upTo_get _ _ hw] at inner
    step with inner (fun o ho => by
      simpa [markIf] using ((fine.wants _ (List.getElem_mem hw)).1 o ho).1.trans_le fine.peers.1) as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [markIf_or, ← upTo_succ (fun x : Spec.Want => { x with offers := x.offers.map (calm C now.nanos) }) _ hw] at hz
    simpa only [List.take_add_one, List.getElem?_eq_getElem hw, List.any_append, Option.toList_some, List.any_cons,
      List.any_nil, Bool.or_false] using hz
  · intro it it' y e hy
    simp only [core.Relay.mark_late_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [alloc.vec.Vec.len_val, show r.wants.length = s.wants.length from (wants_len h).symm, upTo_all,
      List.take_length] at hy
    exact ⟨_, rfl, hy⟩

end Refine.ChainRelay.Round
