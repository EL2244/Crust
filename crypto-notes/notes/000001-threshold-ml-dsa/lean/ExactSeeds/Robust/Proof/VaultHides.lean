import ExactSeeds.Robust.Proof.Sched
import SeedEngine.Proof.CheckLevel
/-! Each masked place hides behind its own mask. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Triple Meets Nodes)
open SeedEngine.Proof.Check (isUnit_reach folds folds_update)

namespace Hiding
variable {Γ : Profile} {G : Engine Γ} (A : Mat) (x : G.Test) (c : Rg) {h h' : G.Store}

/-- The left vector of a slot after some levels, folded over the other levels, is the first one folded over all. -/
theorem folds_folded (h : G.Store) (s : G.Sl) (t : ℕ) (l : t ≤ (x.blocks c).length) :
    folds (G.node c) ((x.blocks c).drop t) (fun i => (x.seen 0).z c (t + i)) ((x.folded A h c t).X s) =
      folds (G.node c) (x.blocks c) ((x.seen 0).z c) ((x.batch A h c).X s) := by
  induction t with
  | zero => simp only [List.drop_zero, Nat.zero_add, Test.folded]
  | succ t ih =>
    rw [← ih (by omega), List.drop_eq_getElem_cons (show t < _ from l), folds, Test.folded,
      List.getD_eq_getElem _ _ (show t < _ from l)]
    simp only [Triple.next, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
theorem folded_last (h : G.Store) (s : G.Sl) :
    (x.folded A h c (x.blocks c).length).X s = folds (G.node c) (x.blocks c) ((x.seen 0).z c) ((x.batch A h c).X s) := by
  rw [← folds_folded A x c h s _ le_rfl, List.drop_length, folds]

section Wires
variable (w : h.wire = h'.wire)
include w
theorem hand_wire (s : G.Seen) (t) : (h.hand s t).wire = (h'.hand s t).wire := by simp only [Store.hand, w]
theorem shifts_wire (s : G.Seen) (t) : s.shifts (h.hand s t) = s.shifts (h'.hand s t) :=
  funext fun P => by cases P <;> simp only [Seen.shifts, hand_wire w s t]
theorem mark_wire (s : G.Seen) (t) : s.markPair (h.hand s t) = s.markPair (h'.hand s t) := by
  funext y n
  simp only [Seen.markPair, hand_wire w s t]
/-- The left factors read no mask. -/
theorem factors_left (t i p) : (x.factors h t i c p).1 = (x.factors h' t i c p).1 := by
  cases c
  · simp only [Test.factors, mark_wire w]
  · rcases p with ⟨P, n⟩ | ⟨y, n⟩ <;> simp only [Test.factors, hand_wire w (x.seen i) t]
  · exact p.elim
/-- The right factors read no mask of a level. -/
theorem factors_right (e : ∀ tag z s, ¬ IsLevel z → h.mask tag z s = h'.mask tag z s) (t i p) :
    (x.factors h t i c p).2 = (x.factors h' t i c p).2 := by
  cases c
  · simp only [Test.factors, mark_wire w]
  · rcases p with ⟨P, n⟩ | ⟨y, n⟩
    · simp only [Test.factors, shifts_wire w]
    · simp only [Test.factors, Seen.fetched, Store.hand]
      rw [e _ _ _ (by rintro ⟨_, _, _, _, c⟩; cases c)]
  · exact p.elim
theorem folded_pair (e : ∀ tag z s, ¬ IsLevel z → h.mask tag z s = h'.mask tag z s) (t : ℕ) :
    (x.folded A h c t).X = (x.folded A h' c t).X ∧ (x.folded A h c t).Y = (x.folded A h' c t).Y := by
  induction t with
  | zero =>
    have o (t) : h.mask (x.seen 0).tag (.opened x.au c t) t = h'.mask (x.seen 0).tag (.opened x.au c t) t :=
      e _ _ _ (by rintro ⟨_, _, _, _, c⟩; cases c)
    simp only [Test.folded, Test.batch, factors_left x c w, factors_right x c w e, o, and_self]
  | succ t ih => simp only [Test.folded, Triple.next, ih.1, ih.2, and_self]
/-- In a slot with products, a change of its `x₀` moves one entry on the left. -/
theorem batch_left {t : G.Sl} (b : x.Busy c t) (d : G.K c)
    (e : h.mask (x.seen 0).tag (.opened x.au c t) t = h'.mask (x.seen 0).tag (.opened x.au c t) t + d) :
    (x.batch A h c).X t = update ((x.batch A h' c).X t) (G.lay x.T x.mode (fun i => (x.seen i).lay) c t none)
      ((x.batch A h' c).X t (G.lay x.T x.mode (fun i => (x.seen i).lay) c t none) + d) := by
  funext n
  have a : (x.batch A h c).X t n =
      (x.batch A h' c).X t n + if G.lay x.T x.mode (fun i => (x.seen i).lay) c t none = n then d else 0 := by
    have b' : x.Stands c t none := b
    simp only [Test.batch, sum_filter, Fintype.sum_option, Option.elim, factors_left x c w, e, b', true_and]
    split_ifs <;> ring
  rw [a]
  by_cases k : G.lay x.T x.mode (fun i => (x.seen i).lay) c t none = n
  · subst k; rw [update_self, if_pos rfl]
  · rw [update_of_ne (Ne.symm k), if_neg k, add_zero]
/-- The form of a place of Fetch reads its own mask only. -/
theorem fetch_moves (s : G.Seen) (cubic : Bool) (y : Seat Γ.σ) (i : Fin y.1.height) (d : Fp)
    (e : ∀ t, h.mask s.tag (.plain .short (.fetch y i)) t = h'.mask s.tag (.plain .short (.fetch y i)) t + d) :
    ∑ n, s.part A h cubic .short (.fetch y i) n = ∑ n, s.part A h' cubic .short (.fetch y i) n - d := by
  have p (t) : s.products (h.hand s t) cubic .short (.fetch y i) = s.products (h'.hand s t) cubic .short (.fetch y i) := by
    simp only [Seen.products, Seen.pair, Seen.inner, Option.filter_none, Option.map_none, Option.getD_none, shifts_wire w,
      hand_wire w s t]
  have k (t) : (h.hand s t).masked .short (.fetch y i) = (h'.hand s t).masked .short (.fetch y i) + d := e t
  simp only [Seen.part, Seen.less, Seen.line, sum_add_distrib, sum_ite_eq, mem_univ, if_true, p, k]
  ring
end Wires

/-- The value at Open in a slot with products is a constant plus a unit times the change of its mask. -/
theorem opened_moves {t : G.Sl} (o : x.Busy c t) (n : Nodes (G.node c)) (b : ∀ b ∈ x.blocks c, 1 ≤ b ∧ b ≤ 8)
    (l : G.lay x.T x.mode (fun i => (x.seen i).lay) c t none < (x.blocks c).prod)
    (z : ∀ i < (x.blocks c).length, ¬ Meets (G.node c) ((x.seen 0).z c i)) :
    ∃ e : (G.K c)ˣ, ∀ (h h' : G.Store) (d : G.K c), h.wire = h'.wire →
      h.mask (x.seen 0).tag (.opened x.au c t) t = h'.mask (x.seen 0).tag (.opened x.au c t) t + d →
      (x.folded A h c (x.blocks c).length).X t 0 = (x.folded A h' c (x.blocks c).length).X t 0 + e * d := by
  refine ⟨(isUnit_reach n (fun x m => (b x m).2.trans (by norm_num)) z l).unit, fun h h' d w q => ?_⟩
  rw [folded_last, folded_last, batch_left A x c w o d q, IsUnit.unit_spec]
  exact folds_update _ _ _ _ l d

/-- The claim after some levels reads wires and masks only. -/
theorem folded_congr (w : h.wire = h'.wire) (e : h.mask = h'.mask) (t : ℕ) : x.folded A h c t = x.folded A h' c t := by
  obtain ⟨_, _, _, _, _⟩ := h
  obtain ⟨_, _, _, _, _⟩ := h'
  cases w
  cases e
  induction t with
  | zero => rfl
  | succ t ih => rw [Test.folded, Test.folded, ih]; rfl
theorem part_congr (w : h.wire = h'.wire) (e : h.mask = h'.mask) (s : G.Seen) (cubic y t) :
    s.part A h cubic c y t = s.part A h' cubic c y t := by
  obtain ⟨_, _, _, _, _⟩ := h
  obtain ⟨_, _, _, _, _⟩ := h'
  cases w
  cases e
  rfl

theorem test_au (u : G.Sight) (k a) : (u.test k a).au = u.au := by
  obtain ⟨_ | _, _, _, _, _, _, _, _⟩ := u <;> rfl
theorem test_first (u : G.Sight) (k a) (e : u.au = true → a = 0) : (u.test k a).seen 0 = u.seen a := by
  obtain ⟨_ | _, _, _, _, _, _, _, _⟩ := u
  · rfl
  · rw [e rfl]; rfl

variable {X : Setup}
/-- The values with the hidden masks `w`. -/
def valsOf (m : X.Mem) (st : X.St) (w : X.G.Tag → X.G.One) : X.Vals :=
  ⟨Shares.Wire.value X.A X.s st.values, Streams.mix ⟨fun x _ => w x, 0, 0, 0, 0, 0⟩ m.streams⟩
/-- The masks of values: the hidden piece plus the known ones. -/
theorem valsOf_mask (m : X.Mem) (st : X.St) (w tag y t) : (valsOf m st w).store.mask tag y t =
    ∑ U ∈ univ.erase X.G.plus, y.up (m.streams.mask tag U y) + y.up (w tag y) := by
  simp only [valsOf, Vals.store, Streams.mix]
  rw [← sum_erase_add _ _ (mem_univ X.G.plus), if_pos rfl]
  exact congrArg (· + _) (sum_congr rfl fun U h => by rw [if_neg (ne_of_mem_erase h)])
theorem valsOf_zero (m : X.Mem) (st : X.St) (w tag y t) :
    (valsOf m st w).store.mask tag y t = (valsOf m st 0).store.mask tag y t + y.up (w tag y) := by
  rw [valsOf_mask, valsOf_mask, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]
theorem down_short (v : Fp) : X.down .short v = v := leftInverse_invFun (f := X.G.up .short) (fun _ _ e => e) v
end Hiding
open Hiding

theorem vault_hides {X : Setup} {u : X.G.Sight} {a : Fin X.G.most} {z} (m : X.Mem) (S) (st : X.St) (h : X.Grown u)
    (q : u.Holds X.t a z) (w : X.Masked z) : Hides (u.seen a).tag ((X.showing ⟨m, u, S⟩ st).f a) z := by
  show Hides (u.seen a).tag (fun w => (valsOf m st w).truth u a) z
  have first := test_first u .first a fun e => ((h.holds_lt q).2.2.2 e).1
  unfold Hides
  rcases z with ⟨c, x⟩ | ⟨au, c, n, i⟩ | ⟨au, c, t⟩
  · rw [if_neg (by rintro ⟨_, _, _, _, c⟩; cases c)]
    rcases c with _ | _ | _
    · exact w.elim
    · rcases x with ⟨x, i⟩ | x
      · refine ⟨(valsOf m st 0).truth u a (.plain .short (.fetch x i)), -1, fun w => ?_⟩
        simp only [Vals.truth, Vals.plain, down_short]
        rw [fetch_moves X.A (h := (valsOf m st w).store) (h' := (valsOf m st 0).store) rfl _ _ x i _ fun t => valsOf_zero m st w _ _ t]
        exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_mul _).symm)
      · exact w.elim
    · exact w.elim
  · rw [if_pos ⟨au, c, n, i, rfl⟩]
    obtain rfl : au = (u.test .first a).au := q.1.trans (test_au u _ _).symm
    refine ⟨fun w => (valsOf m st w).level (u.test .first a) c n i + w (u.seen a).tag (.level _ c n i), fun w w' e => ?_,
      fun w => (add_sub_cancel_right _ _).symm⟩
    obtain ⟨e₁, e₂⟩ := folded_pair X.A (u.test .first a) c (h := (valsOf m st w).store) (h' := (valsOf m st w').store) rfl
      (fun tag z s l => by rw [valsOf_mask, valsOf_mask, e tag z l]) n
    simp only [Vals.level, Test.atNode, e₁, e₂, valsOf_mask, first, Spot.up, RingHom.id_apply]
    ring
  · rw [if_neg (by rintro ⟨_, _, _, _, c⟩; cases c)]
    obtain rfl : au = (u.test .first a).au := q.1.trans (test_au u _ _).symm
    have f := folding_eq q fun _ _ => nofun
    obtain ⟨-, -, o, b⟩ := id q
    rw [f] at o b
    obtain ⟨-, k, -, -, l⟩ := X.fits.engine.folds (u.test .first a).T (u.test .first a).mode c o.2.1
    obtain ⟨e, p⟩ := opened_moves X.A (u.test .first a) c b (X.fits.engine.nodes c) k
      ((l (fun i => ((u.test .first a).seen i).lay) t).2 none trivial) (first ▸ clear h q)
    refine ⟨_, e, fun w => p (valsOf m st w).store (valsOf m st 0).store _ rfl ?_⟩
    rw [first]
    exact valsOf_zero m st w _ _ t

theorem vault_showing {X : Setup} (μ : X.G.Streams) (m : X.Mem) (u S) (st : X.St) (a : Fin X.G.most) :
    (X.showing ⟨m, u, S⟩ st).f a (μ.mask · X.G.plus) = (X.vals μ m st).truth u a := by
  show (valsOf m st (μ.mask · X.G.plus)).truth u a = _
  have e : (valsOf m st (μ.mask · X.G.plus)).store.mask = (X.vals μ m st).store.mask := by
    funext tag y t
    simp only [valsOf, vals, Vals.store, Streams.mix]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with c
    · rw [c]
    · rfl
  have w : (valsOf m st (μ.mask · X.G.plus)).store.wire = (X.vals μ m st).store.wire := rfl
  funext y
  rcases y with ⟨c, x⟩ | ⟨au, c, n, i⟩ | ⟨au, c, t⟩
  · simp only [Vals.truth, Vals.plain, part_congr X.A c w e]
  · simp only [Vals.truth, Vals.level, Test.atNode, folded_congr X.A _ c w e, e]
  · simp only [Vals.truth, Vals.opened, folded_congr X.A _ c w e]
end ExactSeeds.Robust.Proof
