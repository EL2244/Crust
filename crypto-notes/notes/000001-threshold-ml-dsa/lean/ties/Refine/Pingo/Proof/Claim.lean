import Refine.Pingo.Proof.Claim.Whole
import Pingo.Relation.Proof.Entries
/-! # The claim, the prover and the point -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Common.Threshold.Witness
open _root_.Pingo.Relation (Entry Shared)
open Cl

theorem sure_pure {α : Type} [Nonempty α] {p : PMF α} {a : α} (h : p = pure a) : sure p = a := by
  have e : (pure (sure p) : PMF α) = pure a := (Classical.epsilon_spec (p := fun a => p = pure a) ⟨a, h⟩).symm.trans h
  have := congrArg PMF.support e
  simpa [pure] using this
theorem Cl.index_lt (e : Entry) : e.index < 311 := Relation.order_holds.1.1 trivial
theorem Cl.index_onto (i : ℕ) (h : i < 311) : ∃ e : Entry, e.index = i := (Relation.order_holds.1.2.2 h).imp fun _ h => h.2
theorem Cl.order_at {R : Type} [Inhabited R] (x : Entry → R) (e : Entry) : (order x)[e.index]! = x e := by
  have := index_lt e
  rw [order, getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_range, Function.comp,
    Function.leftInverse_invFun (Set.injOn_univ.1 Relation.order_holds.1.2.1)]

theorem first_spec (hx : Laws) {st nm P} (hp : IsPublic st nm P) (m : Slice U8) (v : List ℤ) (hm : bytes m.val = v.flatMap put16)
    (hl : m.length < 2 ^ 61) : relation.first st m ⦃ h b => let a := folds 0 (.first ⟨nm, P.sent.val, v⟩)
      dig h = a.1 ∧ Holds b.val (List.ofFn (a.2 : Fin 37 → F)) ⦄ := by
  obtain ⟨p1, p2, -, -, -, -, -, pse⟩ := hp
  have op : relation.opening st m ⦃ s => Gives s (stream cshake "pingo/fold" [[0], nm, two P.sent.val, v.flatMap put16]) 0 ⦄ := by
    unfold relation.opening
    simp only [lift, bind_tc_ok]
    refine spec_mono (hx.xof _ _ label_named _ ?_) fun s hs => ?_
    · have : st.name.val.length < 2 ^ 56 := p2
      have : m.val.length < 2 ^ 61 := hl
      simp; omega
    · have e : bytes (core.num.U16.to_le_bytes st.sent).val = two P.sent.val := by rw [← pse, u16_to_le]; rfl
      simpa [parts, p1, hm, e, show byte 0#u8 = 0 from rfl] using hs
  unfold relation.first
  step with op as ⟨s, hs⟩
  generalize hf : stream cshake "pingo/fold" _ = f at hs
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, u, h1, h2, h3⟩
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at h1 h2 h3
  have lp : relation.first_loop ⟨0#usize, relation.EQUATIONS⟩ t (alloc.vec.Vec.with_capacity Fe relation.EQUATIONS) ⦃ b =>
      Holds b.val ([] ++ (List.range 37).map fun i => drawF f (64 + 32 * i)) ⦄ := by
    unfold relation.first_loop
    have d : relation.EQUATIONS.val = 37 := by simp [relation.EQUATIONS]
    refine index_loop _ (fun k (x : _ × V) => Gives x.1 f (64 + 32 * k) ∧ Holds x.2.val ([] ++ (List.range k).map fun i => drawF f (64 + 32 * i)))
      _ _ _ _ (by simp) ⟨by simpa using h3, by simp [Holds, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · intro i it it' ⟨s, b⟩ hi e ⟨g1, g2⟩
      simp only [relation.first_loop.body, e, bind_tc_ok]
      step with field_spec s g1 as ⟨y, s1, hy, g3⟩
      step with push_is g2 (by simp; omega) hy as ⟨b1, hb⟩
      exact ⟨_, rfl, g3, grow _ (fun i => drawF f (64 + 32 * i)) _ ▸ hb⟩
    · intro it it' ⟨s, b⟩ e h
      simp only [relation.first_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, d ▸ h.2⟩
  step with lp as ⟨b, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [dig, fixed]
    rw [back_val _ _ h1, h2, ← hf]
    rfl
  · rw [ofFn_range _ (fun i => drawF f (64 + 32 * i)) fun i => by rw [← hf]; rfl]
    exact hb

section
variable (hx : Laws) (hw : Words64) {d r st nm P} (hd : OnRow d r) (hp : IsPublic st nm P) (masked : Slice I128) (fold : Slice Fe) {μ}
  (hm : masked.length = 311) (hf : Holds fold.val μ) (hl : μ.length = 19)
include hx hw hd hp hm hf hl

theorem prove_spec (s : Shared ℤ) (x : Slice I128) (kappa sums) (ex : ints x.val = order s.entry) (ek : IntsAre kappa.val s.kappa)
    (es : (nats sums.val).map Nat.cast = List.ofFn s.sums) : relation.prove d st x kappa sums masked fold ⦃ y =>
      Holds y.val (folding r P nm (s.map Int.cast) (ints masked.val) μ) ⦄ := by
  unfold relation.prove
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
  have l0 : ∀ z, relation.prove_loop0 ⟨0#usize, params.KAPPA⟩ kappa z ⦃ k => Holds k.val (List.ofFn (s.map (Int.cast : ℤ → F)).kappa) ⦄ := fun z => by
    unfold relation.prove_loop0
    have n : params.KAPPA.val = 128 := by simp [params.KAPPA]
    refine spec_mono (fill_loop _ (fun j v => Is v ((kappa.val[j]!).val : F)) _ _ _ (by simp) (by simp [n]) ?_ ?_) ?_
    · intro i it it' z _ hi e _ _
      simp only [relation.prove_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with signed_is c (kappa.val[i.val]!).val (by rw [hc, ha, getElem!_pos kappa.val _ (by scalar_tac)]; simp) as ⟨g, hg⟩
      step as ⟨t, ht⟩
      exact ⟨g, hg, by rw [ht]⟩
    · intro it it' z e; simp [relation.prove_loop0.body, e]
    · rintro k ⟨h1, -⟩
      refine Upto.holds (X := fun j => ((kappa.val[j]!).val : F)) ⟨by rw [List.length_ofFn]; simp, fun j hj => h1 j (by simp) (by rwa [List.length_ofFn, ← n] at hj)⟩
        (by rw [List.length_ofFn]; simp) fun j hj => ?_
      have hj : j < 128 := by rwa [List.length_ofFn] at hj
      rw [List.getElem_ofFn, getElem!_pos _ _ (by simpa), intsAre_get ek j hj]; rfl
  step with l0 as ⟨k1, hk⟩
  have l1 : ∀ z, relation.prove_loop1 ⟨0#usize, params.SCORE_BITS⟩ sums z ⦃ k => Holds k.val (List.ofFn (s.map (Int.cast : ℤ → F)).sums) ⦄ := fun z => by
    unfold relation.prove_loop1
    have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    refine spec_mono (fill_loop _ (fun j v => Is v ((sums.val[j]!).val : F)) _ _ _ (by simp) (by simp [n]) ?_ ?_) ?_
    · intro i it it' z _ hi e _ _
      simp only [relation.prove_loop1.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step with small_is c (sums.val[i.val]!).val (by rw [hc, ha, getElem!_pos sums.val _ (by scalar_tac)]; simp) as ⟨g, hg⟩
      step as ⟨t, ht⟩
      exact ⟨g, hg, by rw [ht]⟩
    · intro it it' z e; simp [relation.prove_loop1.body, e]
    · rintro k ⟨h1, -⟩
      refine Upto.holds (X := fun j => ((sums.val[j]!).val : F)) ⟨by rw [List.length_ofFn]; simp, fun j hj => h1 j (by simp) (by rwa [List.length_ofFn, ← n] at hj)⟩
        (by rw [List.length_ofFn]; simp) fun j hj => ?_
      have hj : j < 13 := by simpa using hj
      have := congrArg (·[j]?) es
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show j < sums.val.length by simpa), List.getElem?_ofFn, dif_pos hj,
        Option.map_some, Option.some.injEq] at this
      rw [List.getElem_ofFn, getElem!_pos _ _ (by simpa)]
      show _ = ((s.sums ⟨j, hj⟩ : ℤ) : F)
      rw [← this, Int.cast_natCast]
  step with l1 as ⟨s2, hs⟩
  step as ⟨s5, h5⟩
  step as ⟨s6, h6⟩
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  step as ⟨i, hi⟩
  step with hf.upto.slice i (by omega) as ⟨g, hg⟩
  rw [show i.val = 18 by omega] at hg
  step with claim_spec hd hp (s.map Int.cast) (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref y) s5 s6 (by rw [deref_val]; exact hb) uy
    (fun e => by rw [order_at]; cases e <;> rfl) (by rw [h5, to_slice_val]; exact hk) (by rw [h6, to_slice_val]; exact hs) hg as ⟨c, hc⟩
  step with wipe_vec
  step with wipe_array
  step with wipe_array
  obtain ⟨t, e, ht⟩ := folds_spec hx hw c _ hc h fold μ hf hl
  rw [hh] at e
  unfold folding
  dsimp only
  rw [sure_pure e]
  exact ht

theorem point_spec (s : Shared F) (sent v) (masks kappa : Slice Fe) (m sums) (hb' : ∀ x ∈ masked.val, |x.val| < 2 ^ 126) (hv : Holds sent.val v)
    (hk' : Holds masks.val m) (lm : m.length = 311) (he : ∀ e, s.entry e = ((ints masked.val)[e.index]! + e.centre : ℤ) - m[e.index]!)
    (hk : Holds kappa.val (List.ofFn s.kappa)) (hs : Holds sums.val (List.ofFn s.sums)) :
    relation.point d st masked sent masks fold kappa sums ⦃ y => Is y (checkPoint r P nm s (ints masked.val) v μ) ⦄ := by
  unfold relation.point
  step with as_bytes_spec hw masked (by omega) as ⟨u, hu, lu⟩
  step with first_spec hx hp (alloc.vec.Vec.deref u) _ (by rw [deref_val]; exact hu) (by simp; scalar_tac) as ⟨h, b, hh, hb⟩
  have en : params.ENTRIES ⦃ n => n.val = 311 ⦄ := by
    unfold params.ENTRIES
    have : params.LEAF.val = 258 := by simp [params.LEAF]
    have : params.LATER.val = 53 := by simp [params.LATER]
    have := @usize_big
    step as ⟨n, hn⟩
    omega
  step with en as ⟨i, _⟩
  step with en as ⟨n, hn⟩
  have lp : relation.point_loop ⟨0#usize, n⟩ masked masks (alloc.vec.Vec.with_capacity Fe i) ⦃ x =>
      Holds x.val ([] ++ (List.range 311).map ((order s.entry)[·]!)) ⦄ := by
    unfold relation.point_loop
    refine index_loop _ (fun k (x : V) => Holds x.val ([] ++ (List.range k).map ((order s.entry)[·]!)))
      _ _ _ _ (by simp) (by simp [Holds, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro j it it' x hj e g
      rw [hn] at hj
      obtain ⟨ε, hε⟩ := index_onto j.val hj
      have lm' : j.val < masked.val.length := by scalar_tac
      simp only [relation.point_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step with tabled.2.1 ε j hε.symm as ⟨c, hc⟩
      have := abs_lt.1 (hb' a (ha ▸ List.getElem_mem _))
      have : 0 ≤ ε.centre ∧ ε.centre ≤ 2 ^ 31 := by
        rcases ε with ε | ε <;> cases ε <;> simp [Entry.centre, Relation.Leaf.centre, Relation.Later.centre]
      step as ⟨t, ht⟩
      step with signed_is t _ rfl as ⟨f, hf'⟩
      step with hk'.upto.slice j (by omega) as ⟨f1, hf1⟩
      step with sub_is hf' hf1 as ⟨f2, hf2⟩
      step with push_is g (by simp; omega) (hf2.congr (y := (order s.entry)[j.val]!) (by
        rw [← hε, order_at, he, hε, ht, hc, ha, ints, getElem!_pos (List.map ..) _ (by simpa), List.getElem_map])) as ⟨x1, hx1⟩
      exact ⟨_, rfl, grow _ ((order s.entry)[·]!) _ ▸ hx1⟩
    · intro it it' x e g
      simp only [relation.point_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ g⟩
  step with lp as ⟨x, hx'⟩
  have ux : Upto (alloc.vec.Vec.deref x).val 311 ((order s.entry)[·]!) := by
    have := hx'.upto
    rw [List.nil_append, List.length_map, List.length_range] at this
    rw [deref_val]
    refine this.congr le_rfl fun i hi => ?_
    rw [getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_range]
  step as ⟨s3, h3⟩
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  step as ⟨k, hk2⟩
  step with hf.upto.slice k (by omega) as ⟨g, hg⟩
  rw [show k.val = 18 by omega] at hg
  step with claim_spec hd hp s (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref x) kappa s3 (by rw [deref_val]; exact hb) ux
    (fun e => order_at _ e) hk (by rw [h3, to_slice_val]; exact hs) hg as ⟨c, hc⟩
  step with wipe_vec
  refine spec_mono (check_spec hx hc h sent fold hv hf hl) fun y hy => hy.congr ?_
  have lv := fixed_levels (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9 0
  simp only [Nat.zero_add] at lv
  have e : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, ints masked.val⟩, pairs v, v[18]!⟩) = pure
      ⟨fun i => digests (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) i, (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).2,
        fun i => coinAt (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) i,
        folds 0 (.last (digests (dig h) (fun l => (v[2 * l]!, v[2 * l + 1]!)) 9) v[18]!)⟩ := by
    have : Common.fixed (folds 0) (Folding.coins (S := shape 0) ⟨⟨nm, P.sent.val, ints masked.val⟩, pairs v, v[18]!⟩) =
        Common.fixed (folds 0) (Folding.levels (S := shape 0) 9 0 (folds 0 (.first ⟨nm, P.sent.val, ints masked.val⟩)).1 (pairs v) >>= _) := rfl
    rw [this, fixed_bind, ← hh]
    exact (congrArg (PMF.bind · _) lv).trans (PMF.pure_bind ..)
  unfold checkPoint
  dsimp only
  rw [sure_pure e]

end
theorem proves : Laws → Proves := fun hx hw _ _ _ _ _ masked fold _ hd hp hm hf hl =>
  ⟨fun s x kappa sums => prove_spec hx hw hd hp masked fold hm hf hl s x kappa sums,
    fun s sent v masks kappa m sums => point_spec hx hw hd hp masked fold hm hf hl s sent v masks kappa m sums⟩

end Refine.Pingo
