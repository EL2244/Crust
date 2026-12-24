import Refine.Pingo.Proof.Steps.Toss.Kappa
import Refine.PingoHelped.Proof.Steps.Toss.Roots
/-! # Points of kappa at the toss -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
open Refine.Pingo.Signer (sizes kappaWidths)
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem unmask_kappa_spec (pid : Digest) (n x : Usize) (p : Place Γ) (hx : x.val = p) (v : Slice I128) (hv : v.length = 128) :
    glaze_helped.session.unmask_kappa key pid n x v ⦃ r => Holds r.val (kappaPoints K (bytes pid.val) n.val p (ints v.val)) ⦄ := by
  have kp : glaze_helped.session.kappa_points key pid n x ⦃ m => Holds m.ints.val
      (intPoints K p "pingo/kappa" (input (bytes pid.val) [n.val, K.party p]) (.replicate 128 Relation.kappaSize)) ⦄ := by
    unfold glaze_helped.session.kappa_points
    simp only [lift, bind_tc_ok]
    step with c.set_spec p x hx as ⟨i, hi⟩
    step with input_spec c.words pid as ⟨w, hw⟩
    have ev : bytes (alloc.vec.Vec.deref w).val = input (bytes pid.val) [n.val, K.party p] := by
      rw [← hi]; simpa [nats] using hw
    have et : nats names.KAPPA_SIZES.to_slice.val = .replicate 128 Relation.kappaSize := by
      rw [to_slice_val]; exact tabled.2.2.2.2.2.2.2
    refine spec_mono (points_is c (t := glaze_helped.session.KAPPA_MASK) (l := "pingo/kappa") (by unfold glaze_helped.session.KAPPA_MASK; exact named' _ (by simp)) p x hx
      (alloc.vec.Vec.deref w) _ 0#usize (by have := congrArg List.length ev; simp [input_length] at this; simp [this])
      (fun k hk => ?_) (by simp) (by simp)) fun m hm => ?_
    · have : k.val ∈ nats names.KAPPA_SIZES.to_slice.val := List.mem_map_of_mem hk
      rw [et, List.mem_replicate] at this
      rw [this.2]; decide
    · rw [ev, et] at hm; exact hm.1
  unfold glaze_helped.session.unmask_kappa glaze_helped.session.unmask_kappa_loop
  step with kp as ⟨m, hm⟩
  have ml : m.ints.val.length = 128 := by simpa [intPoints] using hm.length
  set y := kappaPoints K (bytes pid.val) n.val p (ints v.val) with hy
  have yl : y.length = 128 := by simp [hy, kappaPoints]
  refine index_loop _ (fun k (o : alloc.vec.Vec field.Fe) => Holds o.val (y.take k)) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < 128 := by simpa [ml] using hi
    have ol : o.val.length = i.val := by simpa [yl, hi.le] using ho.length
    have big := @usize_big
    simp only [glaze_helped.session.unmask_kappa_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    have gi := hm.get i.val (by omega)
    rw [← hg] at gi
    step with sub_spec f g hf.1 gi.1 as ⟨d, hd⟩
    step as ⟨o1, ho1⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho1, List.take_succ_eq_append_getElem (by omega)]
    refine ho.snoc ?_
    convert hd using 1
    rw [hf.2, gi.2, getElem!_pos _ _ (by simp [intPoints]; omega)]
    simp only [hy, kappaPoints, intPoints, List.getElem_map, List.getElem_range, Signer.kappaPieces]
    rw [ha, getElem!_pos _ _ (by simp [ints]; scalar_tac)]
    simp [ints]
  · intro it it' o e ho
    simp only [glaze_helped.session.unmask_kappa_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [yl, ml])] at ho⟩

omit c in
/-- The entries of turns below n0, those of turn n0 in slots below a0, and the own entries hold their points. -/
def Filled (K : Signer Γ) (pid : Bytes) (m : List Roots) (n0 a0 : ℕ) (v : Table) : Prop :=
  v.length = min K.blocks K.turns ∧ (∀ w ∈ v.val, w.length = Γ.row.active) ∧
  ∀ n (a : Slot Γ), n < n0 ∨ n = n0 ∧ a.val < a0 ∨ K.seat n a = K.j → ∀ w ∈ v.val[n]?, ∀ u ∈ w.val[a.val]?,
    Holds u.val (kappaPoints K pid n (K.seat n a) (m[(K.seat n a).val]!).1[n]!)

theorem toss_loop0_spec (pid : Digest) (m : List Roots) (roots : alloc.vec.Vec names.Roots) (rl : roots.length = Γ.row.T)
    (hr : ∀ (p : Place Γ) u, roots.val[p.val]? = some u → RootsRel K p u m[p.val]!) (v : Table) (hv : Filled K (bytes pid.val) m 0 0 v) :
    glaze_helped.session.Pool.toss_loop0 ⟨0#usize, v.len⟩ pid v key.group key.set key.active key.order key.place key.seeds key.pairs key.links key.turns roots ⦃ w =>
      Filled K (bytes pid.val) m (min K.blocks K.turns) 0 w ⦄ := by
  unfold glaze_helped.session.Pool.toss_loop0
  refine index_loop _ (fun n (w : Table) => Filled K (bytes pid.val) m n 0 w) _ _ _ _ (by simp) hv ?_ ?_
  · intro n it it' w hn e hw
    have hn : n.val < min K.blocks K.turns := by rw [← hv.1]; simpa using hn
    simp only [glaze_helped.session.Pool.toss_loop0.body, e, bind_tc_ok, uncurry_apply_pair,
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with c.actives_spec n as ⟨act, ha⟩
    obtain ⟨al, ag⟩ := get_of_map ha
    have lp : glaze_helped.session.Pool.toss_loop0_loop0 ⟨0#usize, act.len⟩ pid w key.group key.set key.active key.order key.place key.seeds key.pairs key.links
        key.turns roots n act ⦃ z =>
        Filled K (bytes pid.val) m (n.val + 1) 0 z ⦄ := by
      unfold glaze_helped.session.Pool.toss_loop0_loop0
      refine index_loop _ (fun a (z : Table) => Filled K (bytes pid.val) m n.val a z) _ _ _ _ (by simp) hw ?_ ?_
      · rintro i it it' z hi e ⟨z1, z2, z3⟩
        have hi : i.val < Γ.row.active := by simpa [al] using hi
        simp only [glaze_helped.session.Pool.toss_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨q, hq⟩
        set p := K.seat n.val ⟨i.val, hi⟩ with hp
        have eq : q.val = p := by rw [hq]; exact ag ⟨i.val, hi⟩ _
        split
        swap
        · rename_i ne
          have : q.val = key.place.val := by simpa using ne
          have pj : p = K.j := Fin.ext (by rw [← eq, this, c.isKey.set.2.2.2])
          refine (spec_ok _).2 ⟨_, rfl, z1, z2, fun n' a h => z3 n' a ?_⟩
          rcases h with h | ⟨h, h'⟩ | h
          · exact .inl h
          · by_cases l : a.val < i.val
            · exact .inr (.inl ⟨h, l⟩)
            · obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext (by simp; omega)
              exact .inr (.inr (h ▸ pj))
          · exact .inr (.inr h)
        have := p.2
        step as ⟨u, hu⟩
        obtain ⟨g1, -, g3, -, g5⟩ := hr p u (by rw [hu, ← eq]; exact List.getElem?_eq_getElem _)
        have ul : u.kappa.val.length = min K.blocks K.turns := by rw [← g3, ← g1]; simp
        step as ⟨t, ht⟩
        have et : ints t.val = (m[p.val]!).1[n.val]! := by
          rw [← g1, getElem!_pos _ _ (by simpa [ul] using hn), List.getElem_map, ht]
        have tl : t.val.length = 128 := by rw [← g5 n.val hn ⟨_, rfl⟩, ← et]; simp [ints]
        step with unmask_kappa_spec c pid n q p eq (alloc.vec.Vec.deref t) (by simpa using tl) as ⟨pts, hpts⟩
        rw [show ints (alloc.vec.Vec.deref t).val = ints t.val by simp, et] at hpts
        step as ⟨y, back, hy, hback⟩
        have yl : y.val.length = Γ.row.active := z2 y (hy ▸ List.getElem_mem _)
        step as ⟨o, back1, ho, hback1⟩
        refine ⟨_, rfl, by simpa [hback] using z1, fun w' hw' => ?_, fun n' a h w' hw' u' hu' => ?_⟩
        · simp only [hback, alloc.vec.Vec.set_val_eq] at hw'
          rcases List.mem_or_eq_of_mem_set hw' with h | rfl
          · exact z2 _ h
          · simpa [hback1] using yl
        · simp only [hback, alloc.vec.Vec.set_val_eq] at hw'
          by_cases qn : n.val = n'
          · subst qn
            rw [List.getElem?_set_self (by scalar_tac)] at hw'
            cases hw'
            simp only [hback1, alloc.vec.Vec.set_val_eq] at hu'
            by_cases qa : i.val = a.val
            · obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext qa.symm
              rw [List.getElem?_set_self (by omega)] at hu'
              cases hu'
              exact hpts
            · rw [List.getElem?_set_ne qa] at hu'
              exact z3 n.val a (by rcases h with h | h | h; exacts [by first | exact .inl (by omega) | exact .inr (.inl (by omega)) | omega, by first | exact .inr (.inl (by omega)) | omega, .inr (.inr h)]) y (by rw [hy]; exact List.getElem?_eq_getElem _) u' hu'
          · rw [List.getElem?_set_ne qn] at hw'
            exact z3 n' a (by rcases h with h | h | h; exacts [by first | exact .inl (by omega) | exact .inr (.inl (by omega)) | omega, by first | exact .inr (.inl (by omega)) | omega, .inr (.inr h)]) w' hw' u' hu'
      · rintro it it' z e ⟨z1, z2, z3⟩
        simp only [glaze_helped.session.Pool.toss_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        refine ⟨_, rfl, z1, z2, fun n' a h => z3 n' a ?_⟩
        have : a.val < act.len.val := by simpa [al] using a.2
        rcases h with h | h | h; exacts [by first | exact .inl (by omega) | exact .inr (.inl (by omega)) | omega, by first | exact .inr (.inl (by omega)) | omega, .inr (.inr h)]
    step with lp as ⟨z, hz⟩
    exact ⟨_, rfl, hz⟩
  · intro it it' w e hw
    simp only [glaze_helped.session.Pool.toss_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [show v.len.val = _ from hv.1] at hw⟩

omit c in
theorem toss_loop1_spec (n : Usize) (roots : alloc.vec.Vec names.Roots) (rl : roots.length = n.val) :
    glaze_helped.session.Pool.toss_loop1 ⟨0#usize, n⟩ roots (alloc.vec.Vec.with_capacity _ n) ⦃ k => k.val = roots.val.map (·.roots) ⦄ := by
  unfold glaze_helped.session.Pool.toss_loop1
  refine index_loop _ (fun i (x : alloc.vec.Vec names.Roots × alloc.vec.Vec (alloc.vec.Vec Digest)) => x.1.length = n.val ∧
    x.1.val.drop i = roots.val.drop i ∧ x.2.val = (roots.val.take i).map (·.roots)) _ _ _ _ (by simp) ⟨rl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, k⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have kl : k.val.length = i.val := by rw [h3]; simp; scalar_tac
    simp only [glaze_helped.session.Pool.toss_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, back, hu, hback⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k1, hk⟩
    have a1 : i.val < x.val.length := by scalar_tac
    have a2 : i.val < roots.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons a1, List.drop_eq_getElem_cons a2] at h2
    refine ⟨_, rfl, by simpa [hback] using h1, ?_, ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq]
      rw [List.drop_set_of_lt (by omega)]
      exact (List.cons.inj h2).2
    · dsimp only
      rw [hk, h3, List.take_succ_eq_append_getElem a2, List.map_append, hu, (List.cons.inj h2).1]; rfl
  · rintro it it' ⟨x, k⟩ e ⟨h1, h2, h3⟩
    simp only [glaze_helped.session.Pool.toss_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by scalar_tac)] at h3⟩

end Refine.PingoHelped
