import Refine.Pingo.Proof.Claim
import Rust.PingoBound.Funs
/-! # The sealed prover gives what the plain one gives -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Folding Common.Threshold.Witness Cl
open _root_.Pingo.Relation (Entry Shared)
namespace Bound.Pv
theorem sums_eq : relation.sealed.fold_loop0_loop0 = relation.fold_down_loop0_loop0 := rfl
theorem halves_eq : relation.sealed.fold_loop0_loop1 = relation.fold_down_loop0_loop1 := rfl

theorem fold_spec (hx : Laws) {c t} (hc : IsClaim c t) (h : Digest) (fold : Slice Fe) {μ} (hμ : Holds fold.val μ)
    (hl : μ.length = 19) : relation.sealed.fold c h fold ⦃ r =>
      Holds r.val.val (foldL 9 0 t.X t.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) (dig h)) ⦄ := by
  obtain ⟨x, y, cx, cy, lx, ly, ex, ey, -⟩ := hc
  unfold relation.sealed.fold
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  have um := hμ.upto
  rw [hl] at um
  step with WIDTH_spec as ⟨w, hw⟩
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone c.x w Fe.ZERO rfl as ⟨v, hv⟩
  step with WIDTH_spec as ⟨w1, hw1⟩
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone c.y w1 Fe.ZERO rfl as ⟨v1, hv1⟩
  rw [hw] at hv; rw [hw1] at hv1
  have ux := (upto_resize cx 512 (by omega)).2
  have uy := (upto_resize cy 512 (by omega)).2
  rw [← hv] at ux; rw [← hv1] at uy
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  set M : ℕ → F × F := fun l => (μ[2 * l]!, μ[2 * l + 1]!)
  refine spec_bind (Pₘ := fun r => ∃ X' pre, Upto r.1.val 1 X' ∧ foldL 9 0 t.X t.Y M (dig h) = pre ++ [X' 0] ∧ pre.length = 18 ∧
    Upto r.2.2.val.val 18 (pre[·]!)) ?_ ?_
  · unfold relation.sealed.fold_loop0
    refine index_loop _ (fun k (s : _ × _ × Digest × zeroize.Zeroizing (Std.Array Fe 19#usize)) => ∃ X' Y' pre, Upto s.1.val (2 ^ (9 - k)) X' ∧ Upto s.2.1.val (2 ^ (9 - k)) Y' ∧
      foldL 9 0 t.X t.Y M (dig h) = pre ++ foldL (9 - k) k X' Y' M (dig s.2.2.1) ∧ pre.length = 2 * k ∧
      Upto s.2.2.2.val.val (2 * k) (pre[·]!)) _ _ _ _ (by simp)
      ⟨t.X, t.Y, [], ux.congr le_rfl fun i _ => (ex i).symm, uy.congr le_rfl fun i _ => (ey i).symm, rfl, rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨a, b, g, o⟩ hi e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      dsimp only at ha hb he ho
      rw [nine] at hi
      have e9 : 9 - i.val = 8 - i.val + 1 := by omega
      simp only [relation.sealed.fold_loop0.body, e, bind_tc_ok, sums_eq, halves_eq, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
      step as ⟨j, hj⟩
      step with WIDTH_spec as ⟨w2, hw2⟩
      step with half_width j w2 hi hj hw2 as ⟨m, hm⟩
      rw [e9, pow_succ', ← hm] at ha hb
      step with sums_spec m ha hb as ⟨a2, b2, s0, s2, _, _, ha2, hb2, h0, h2⟩
      step as ⟨k2, e2⟩
      step with um.slice k2 (by omega) as ⟨f, hf⟩
      step with sub_is h0 hf as ⟨f1, hf1⟩
      step as ⟨k3, e3⟩
      step as ⟨o1, ho1⟩
      step as ⟨k4, e4⟩
      step as ⟨k5, e5⟩
      step with um.slice k5 (by omega) as ⟨f3, hf3⟩
      step with sub_is h2 hf3 as ⟨f4, hf4⟩
      step as ⟨k6, e6⟩
      step as ⟨k7, e7⟩
      step as ⟨o2, ho2⟩
      obtain ⟨u, hu⟩ : ∃ u, u = sent (2 ^ (8 - i.val)) X' Y' (M i.val) := ⟨_, rfl⟩
      have p1 : Is f1 u.1 := hf1.congr (by simp [hu, sent, M, hm, e2])
      have p2 : Is f4 u.2 := hf4.congr (by simp [hu, sent, M, hm, e5, e4])
      have uo : Upto o2.val (2 * (i.val + 1)) ((pre ++ [u.1, u.2])[·]!) := by
        have := (ho.snoc hp (by simp; omega) p1).snoc (by simp [hp]) (by simp; omega) p2
        simpa [ho2, ho1, e7, e6, e3, Nat.mul_succ] using this
      step as ⟨k8, e8⟩
      step with uo.array k8 (by omega) as ⟨f6, hf6⟩
      step as ⟨k9, e9'⟩
      step as ⟨k10, e10⟩
      step with uo.array k10 (by omega) as ⟨f7, hf7⟩
      have q1 : Is f6 u.1 := hf6.congr (by simp [e8, ← hp])
      have q2 : Is f7 u.2 := hf7.congr (by rw [e10, e9', ← hp]; simp)
      step with level_spec hx i (by omega) g q1 q2 as ⟨cn, g1, hcn, hg1⟩
      step with halves_spec m hcn ha2 hb2 as ⟨a4, b4, _, _, ha4, hb4⟩
      have e8' : 2 ^ (9 - (i.val + 1)) = m.val := by rw [hm]; congr 1; omega
      refine ⟨_, rfl, _, _, pre ++ [u.1, u.2], e8' ▸ ha4, e8' ▸ hb4, ?_, by simp [hp]; omega, uo⟩
      · rw [he, e9, show 9 - (i.val + 1) = 8 - i.val by omega, hg1]
        simp [foldL, hu]
    · rintro it it' ⟨a, b, g, o⟩ e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      simp only [relation.sealed.fold_loop0.body, e, bind_tc_ok]
      rw [nine] at ha he hp ho
      exact (spec_ok _).2 ⟨_, rfl, X', pre, ha, he, hp, ho⟩
  · rintro ⟨a, g, o⟩ ⟨X', pre, ha, he, hp, ho⟩
    dsimp only at ha ho
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step with ha.read 0#usize (by simp) as ⟨f, hf⟩
    step as ⟨k, hk⟩
    step as ⟨r, hr⟩
    obtain ⟨_, hz⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) g
    rw [hz, bind_tc_ok, spec_ok]
    rw [he]
    have := ho.snoc hp (by simp) hf
    refine Upto.holds (X := fun n => (pre ++ [X' 0])[n]!) ?_ (by simp [hp]) fun n hn => getElem!_pos (pre ++ [X' 0]) n hn
    simpa [hr, hk, nine, hp] using this


theorem prove_spec (hx : Laws) (hw : Words64) {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (masked : Slice I128) (fold : Slice Fe) {μ}
    (hm : masked.length = 311) (hf : Holds fold.val μ) (hl : μ.length = 19) (s : Shared ℤ) (x : Slice I128) (w : relation.Witness)
    (ex : ints x.val = order s.entry) (ek : IntsAre w.kappa.val s.kappa) (es : (nats w.sums.val).map Nat.cast = List.ofFn s.sums) :
    relation.sealed.prove d st w x masked fold ⦃ y => Holds y.val.val (folding r P nm (s.map Int.cast) (ints masked.val) μ) ⦄ := by
  unfold relation.sealed.prove
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift]
  step with as_bytes_spec hw masked (by omega) as ⟨v, hv, lv⟩
  step with first_spec hx hp (alloc.vec.Vec.deref v) _ (by rw [deref_val]; exact hv) (by simp; scalar_tac) as ⟨h, b, hh, hb⟩
  step as ⟨y, hy⟩
  have uy : Upto (alloc.vec.Vec.deref y).val 311 fun i => (((order s.entry)[i]! : ℤ) : F) := by
    have := hy.upto
    rw [ex, List.length_map, show (order s.entry).length = 311 by simp [order]] at this
    rw [deref_val]
    refine this.congr le_rfl fun i hi => ?_
    have : i < (order s.entry).length := by simpa [order] using hi
    rw [getElem!_pos (order s.entry) i this, getElem!_pos (List.map ..) i (by rwa [List.length_map]), List.getElem_map]
  have big := @usize_big
  have l0 : relation.sealed.prove_loop0 ⟨0#usize, w.kappa.to_slice.len⟩ w.kappa ⟨alloc.vec.Vec.with_capacity Fe w.kappa.to_slice.len⟩ ⦃ k =>
      Holds k.val.val (List.ofFn (s.map (Int.cast : ℤ → F)).kappa) ⦄ := by
    unfold relation.sealed.prove_loop0
    refine index_loop _ (fun k (z : zeroize.Zeroizing V) => Holds z.val.val ((List.range k).map fun j => ((w.kappa.val[j]!).val : F))) _ _ _ _
      (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' z hi e g
      have hi : i.val < 128 := by simpa using hi
      simp only [relation.sealed.prove_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with signed_is c (w.kappa.val[i.val]!).val (by rw [hc, ha, getElem!_pos w.kappa.val _ (by scalar_tac)]; simp) as ⟨u, hu⟩
      step with push_is g (by simp; omega) hu as ⟨t, ht⟩
      exact ⟨_, rfl, by rw [List.range_succ, List.map_append]; exact ht⟩
    · intro it it' z e g
      simp only [relation.sealed.prove_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ofFn_range _ (fun j => ((w.kappa.val[j]!).val : F)) fun j => by
        rw [getElem!_pos _ _ (by simp), intsAre_get ek j j.2]; rfl]
      simpa using g
  step with l0 as ⟨k1, hk⟩
  have l1 : relation.sealed.prove_loop1 ⟨0#usize, w.sums.to_slice.len⟩ w.sums ⟨alloc.vec.Vec.with_capacity Fe w.sums.to_slice.len⟩ ⦃ k =>
      Holds k.val.val (List.ofFn (s.map (Int.cast : ℤ → F)).sums) ⦄ := by
    unfold relation.sealed.prove_loop1
    refine index_loop _ (fun k (z : zeroize.Zeroizing V) => Holds z.val.val ((List.range k).map fun j => ((w.sums.val[j]!).val : F))) _ _ _ _
      (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' z hi e g
      have hi : i.val < 13 := by simpa using hi
      simp only [relation.sealed.prove_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with small_is c (w.sums.val[i.val]!).val (by rw [hc, ha, getElem!_pos w.sums.val _ (by scalar_tac)]; simp) as ⟨u, hu⟩
      step with push_is g (by simp; omega) hu as ⟨t, ht⟩
      exact ⟨_, rfl, by rw [List.range_succ, List.map_append]; exact ht⟩
    · intro it it' z e g
      simp only [relation.sealed.prove_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ofFn_range _ (fun j => ((w.sums.val[j]!).val : F)) fun j => by
        have := congrArg (·[j.val]?) es
        simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show j.val < w.sums.val.length by simp), List.getElem?_ofFn, dif_pos j.2,
          Option.map_some, Option.some.injEq] at this
        rw [getElem!_pos _ _ (by simp)]
        show ((s.sums j : ℤ) : F) = _
        rw [← this, Int.cast_natCast]]
      simpa using g
  step with l1 as ⟨s2, hs⟩
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  step as ⟨i, hi⟩
  step with hf.upto.slice i (by omega) as ⟨g, hg⟩
  rw [show i.val = 18 by omega] at hg
  step with claim_spec hd hp (s.map Int.cast) (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref y) (alloc.vec.Vec.deref k1.val) (alloc.vec.Vec.deref s2.val)
    (by rw [deref_val]; exact hb) uy (fun e => by rw [order_at]; cases e <;> rfl) (by rw [deref_val]; exact hk) (by rw [deref_val]; exact hs) hg as ⟨c, hc⟩
  refine spec_mono (fold_spec hx hc h fold hf hl) fun y hy => ?_
  obtain ⟨t, a, e, ht⟩ := fixed_fold 9 0 (claimOf r P (s.map Int.cast) μ[18]! (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).2).X
    (claimOf r P (s.map Int.cast) μ[18]! (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).2).Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) (dig h)
  simp only [Nat.zero_add] at e
  have e' := (fixed_map ..).trans ((congrArg (PMF.map Prod.fst) e).trans (PMF.pure_map ..))
  rw [hh] at e'
  unfold folding
  dsimp only
  erw [sure_pure e']
  rw [listed, ht]
  exact hy

end Bound.Pv
end Refine.Pingo
