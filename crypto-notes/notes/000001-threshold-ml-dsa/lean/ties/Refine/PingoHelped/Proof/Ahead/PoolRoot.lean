import Refine.PingoHelped.Proof.Ahead.PoolOpen
import Refine.PingoHelped.Proof.Steps.Roots
/-! # Helpers ahead: Roots -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open Refine.Pingo.Signer (kappaWidths)
open glaze_helped.ahead
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live)
include c

omit [glaze_helped.Ext] c in
/-- A loop on a..b whose turn k runs g k, which never refuses. -/
theorem mapM_from {σ β γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (g : ℕ → P β) (I : List β → σ → Prop)
    (post : γ → List β → Prop) (a b : Usize) (n : ℕ) (hn : a.val + n = b.val) (x : σ) (s : Bytes) (h0 : I [] x)
    (hs : ∀ (k : Usize) it it' x ys, k.val < b.val → nextOf it = ok (some k, it') → a.val + ys.length = k.val → I ys x →
      Runs (body (it, x)) (g k.val s).run fun r q => ∃ v x', q = .ok (v, s) ∧ r = .cont (it', x') ∧ I (ys ++ [v]) x')
    (hd : ∀ it it' x ys, nextOf it = ok (none, it') → ys.length = n → I ys x → body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ys ⦄) :
    Runs (loop body (⟨a, b⟩, x)) (((List.range' a.val n).mapM g) s).run fun r q => ∃ ys, q = .ok (ys, s) ∧ post r ys := by
  have key : ∀ m (it : Span) x ys, it.end = b → it.start.val + m = b.val → a.val + ys.length = it.start.val → I ys x →
      Runs (loop body (it, x)) (((ys ++ ·) <$> (List.range' it.start.val m).mapM g) s).run fun r q => ∃ ys, q = .ok (ys, s) ∧ post r ys := by
    intro m
    induction m with
    | zero =>
      intro it x ys h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn]
      refine Runs.step (spec_mono (hd it it' x ys e (by omega) h5) ?_)
      rintro _ ⟨y, rfl, h⟩
      exact Runs.ok (y := Except.ok (ys ++ [], s)) ⟨_, rfl, by simpa using h⟩
    | succ m ih =>
      intro it x ys h1 h3 h4 h5
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn, List.range'_succ, List.mapM_cons, map_bind, run_bind]
      refine Runs.bind (hs _ it it' x ys (by omega) e h4 h5) ?_
      rintro _ _ - ⟨v, x', rfl, rfl, h⟩
      have := ih it' x' (ys ++ [v]) (e2.trans h1) (by omega) (by simp; omega) h
      rw [e1] at this
      simpa using this
  have := key n ⟨a, b⟩ x [] rfl hn rfl h0
  rwa [show (fun z : List β => [] ++ z) = id from rfl, id_map] at this

theorem own_party : Slice.index_usize (partsOf key).set (partsOf key).place ⦃ i => i.val = H.party ⦄ := by
  have o : nats (partsOf key).set.val = ofFn H.K.party := by rw [partsOf, deref_val]; exact c.c.isKey.set.2.2.1
  have pl : (partsOf key).place.val = H.K.j := c.place
  have ol : (partsOf key).place.val < (partsOf key).set.val.length := by
    rw [← nats_length, o, List.length_ofFn, pl]; exact H.K.j.2
  step as ⟨i, hi⟩
  have := List.getElem_of_eq o (i := (partsOf key).place.val) (by simpa using ol)
  simp only [nats, List.getElem_map, List.getElem_ofFn] at this
  rw [hi, this, Holder.party]; congr 1; exact Fin.ext pl

theorem early_spec (pid : Digest) (s : Usize) : values.early_known (partsOf key) pid s ⦃
    KnownIs H.key "pingo/early" (input (bytes pid.val) [s.val, H.party]) (sizes.take 258) 0 ⦄ := by
  unfold values.early_known
  refine spec_bind (own_party c) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (input_spec c.c.words pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes pid.val) [s.val, H.party] := by rw [hu, ← hi]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  have := early_known_is c.c (alloc.vec.Vec.deref u) (by simp [lu])
  rw [deref_val, eu] at this
  unfold glaze_helped.session.early_known glaze_helped.session.EARLY at this
  unfold values.EARLY
  exact this

theorem kappa_spec (pid : Digest) : values.kappa_known (partsOf key) pid ⦃
    KnownIs H.key "pingo/kappa" (input (bytes pid.val) [0, H.party]) (.replicate 128 Relation.kappaSize) 0 ⦄ := by
  unfold values.kappa_known
  refine spec_bind (own_party c) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (input_spec c.c.words pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes pid.val) [0, H.party] := by rw [hu, ← hi]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  have := known_is c.c (l := "pingo/kappa") (t := values.KAPPA_MASK) (by unfold values.KAPPA_MASK; exact named' _ (by simp))
    (alloc.vec.Vec.deref u) names.KAPPA_SIZES.to_slice 0#usize (by simp [lu]) (fun k hk => by
      have : k.val ∈ nats names.KAPPA_SIZES.to_slice.val := List.mem_map_of_mem hk
      rw [kappa_sizes c.c] at this
      rw [List.eq_of_mem_replicate this]; decide) (by simp) (by simp)
  rwa [deref_val, eu, kappa_sizes c.c] at this

theorem mask_spec {p : pool.Pool} (hk : p.key.val = key) (pid : Digest) : pool.Pool.mask_kappa p pid (alloc.vec.Vec.new U8) ⦃ r o => match H.K.part 0 with
    | none => r = .Err .Refused
    | some x => if ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa H.key (bytes pid.val) 0 x.2 t) then
        r = .Ok () ∧ bytes o.val = putSigned (kappaWidths Γ) (ofFn (maskedKappa H.key (bytes pid.val) 0 x.2)) else r = .Err .Own ⦄ := by
  have hn : 0 < H.key.turns := c.c.turns.1
  unfold pool.Pool.mask_kappa glaze_helped.session.own_kappa
  simp only [arc_deref, bind_tc_ok, hk, bind_assoc, parts_eq']
  refine spec_bind (kappa_spec c pid) fun mask ⟨hm1, _⟩ => ?_
  refine spec_bind (turn_of_spec c.c 0#usize) fun r hr => ?_
  have ik := c.c.isKey.turns.2 _ hn
  rw [show H.key.turn (0#usize).val = 0 from turn_of_lt hn] at hr
  change Res _ r ((H.K.part 0).elim _ _) at hr
  change match key.turns.val[0]!, H.K.part 0 with | some t, some x => _ | none, none => _ | _, _ => _ at ik
  rcases hp : H.K.part 0 with _ | x <;> rw [hp] at hr ik <;> rcases r with t | a <;> first | exact hr.elim | skip
  · cases (show a = .Refused from hr)
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  have ht : key.turns.val[0]! = some t := by
    have : key.turns.val[0]? = some (some t) := hr
    simp [this]
  rw [ht] at ik
  obtain ⟨-, -, -, kw, kb⟩ := ik
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  step with kappa_half_spec t x.2 kw as ⟨own, hown⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
  set y := ofFn (maskedKappa H.key (bytes pid.val) 0 x.2) with hy
  have ly : y.length = 128 := List.length_ofFn
  have lm : mask.ints.val.length = 128 := by
    have := congrArg List.length hm1
    rwa [ints_length, List.length_map, List.length_range, List.length_replicate] at this
  have big := @usize_big
  have len : own.to_slice.len.val = 128 := by simp
  refine spec_bind (Pₘ := fun r : zeroize.Zeroizing (alloc.vec.Vec I128) => ints r.val.val = y) ?_ fun v hv => ?_
  · unfold pool.Pool.mask_kappa_loop
    refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints v.val.val = y.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e hv
      rw [len] at hi
      have vl : v.val.val.length = i.val := by simpa [ly, hi.le] using congrArg List.length hv
      have g1 := List.getElem_of_eq hm1 (i := i.val) (by rw [ints_length, lm]; exact hi)
      have g0 := List.getElem_of_eq hown (i := i.val) (by simp [hi])
      simp only [ints, List.getElem_map, List.getElem_range, List.getElem_ofFn] at g1 g0
      have g2 := abs_lt.1 (mask_small c.c "pingo/kappa" (input (bytes pid.val) [0, H.party]) (.replicate 128 Relation.kappaSize)
        (fun k h => by rw [List.eq_of_mem_replicate h]; decide) i.val (by rwa [List.length_replicate]))
      have g3 := abs_le.1 (kb ⟨i.val, hi⟩)
      rw [← g1] at g2
      rw [← g0] at g3
      simp only [pool.Pool.mask_kappa_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      step as ⟨q, hq⟩
      have eq : q.val = a.val := by rw [hq]; simp
      step as ⟨w, hw⟩
      step as ⟨t, ht⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), ← hv, hv1]
      simp only [hy, List.getElem_ofFn, maskedKappa]
      unfold Refine.Pingo.Signer.kappaPieces
      rw [show Refine.Pingo.Signer.party H.key.toSigner H.key.j = H.party from rfl, ← g1, ← g0]
      simp [ints, ht, eq, ha, hw]
    · intro it it' v e hv
      simp only [pool.Pool.mask_kappa_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [len, List.take_of_length_le ly.le] at hv⟩
  have vl : v.val.val.length = 128 := by simpa [ly] using congrArg List.length hv
  have ex := c.row.bounds.extra
  have nw : Narrow names.KAPPA_SIZES.to_slice.val key.group.val.d.extra := fun k h => by
    rw [PingoHelped.kappa_widths c.c] at h
    rw [List.eq_of_mem_replicate h, Relation.kappaSize]; omega
  have same : (∀ i < names.KAPPA_SIZES.to_slice.length, Relation.Fits (widths names.KAPPA_SIZES.to_slice.val key.group.val.d.extra)[i]!
      (ints (alloc.vec.Vec.deref v.val).val)[i]!) ↔
      ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa H.key (bytes pid.val) 0 x.2 t) := by
    rw [PingoHelped.kappa_widths c.c, deref_val, hv]
    have w (i) (hi : i < 128) : (kappaWidths Γ)[i]! = Relation.kappaSize + Γ.row.extra ∧ y[i]! = maskedKappa H.key (bytes pid.val) 0 x.2 ⟨i, hi⟩ := by
      rw [getElem!_pos _ _ (by rwa [kappaWidths, List.length_replicate]), getElem!_pos _ _ (by omega)]
      exact ⟨List.getElem_replicate _, List.getElem_ofFn _⟩
    exact ⟨fun h t => by have := h t.val (by simp); rwa [(w _ t.2).1, (w _ t.2).2] at this,
      fun h i hi => by have hi : i < 128 := by simpa using hi
                       rw [(w i hi).1, (w i hi).2]; exact h _⟩
  step with masked_fit_spec (alloc.vec.Vec.deref v.val) _ _ nw (by simp [vl]) as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  subst b1
  rw [same] at hb
  by_cases q : ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (maskedKappa H.key (bytes pid.val) 0 x.2 t)
  swap
  · rw [if_neg (mt hb.1 q)]
    simp only [spec_ok, if_neg q]; rfl
  rw [if_pos (hb.2 q)]
  step
  step with pack_masked_spec c.c.words (alloc.vec.Vec.deref v.val) _ _ (alloc.vec.Vec.new U8) (by simp) nw (by simp [vl]) (same.2 q) (by simp) as ⟨o, ho'⟩
  rw [PingoHelped.kappa_widths c.c, deref_val, hv] at ho'
  simp only [if_pos q]
  simpa using ho'

omit [glaze_helped.Ext] c in
theorem mask_eq (pid : Bytes) (s : ℕ) (e : Relation.Leaf) : H.maskOf pid s e.index = value (without H.key.j (H.key.leafPieces pid s H.key.j e)) :=
  congrArg (fun g => value (without H.K.j g)) (funext fun _ => if_pos (Relation.order_holds.2.1.1 trivial))
theorem leaves_spec (pid : Digest) (b s : Usize) (mask) (hm : KnownIs H.key "pingo/early" (input (bytes pid.val) [s.val, H.party]) (sizes.take 258) 0 mask)
    (lv : alloc.vec.Vec Digest) (hl : lv.val.length ≤ 2 ^ 16) (fixed : alloc.vec.Vec latent.Fixed) (salts : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize)))
    (y : List (latent.Fixed × Bytes)) (f1 : fixed.val = y.map (·.1)) (f2 : salts.val.val.map (bytes ·.val) = y.map (·.2)) (f4 : ∀ z ∈ y, FixedIn z.1)
    (n : Usize) (hn : n.val = y.length) (n16 : y.length ≤ 2 ^ 16) (u : alloc.vec.Vec U8) (eu : bytes u.val = input (bytes pid.val) [b.val, H.party]) :
    pool.Pool.root_loop0_loop0 ⟨0#usize, n⟩ mask lv fixed salts u ⦃ r => r.val.map Pingo.dig = lv.val.map Pingo.dig ++
      y.mapIdx fun k x => fix 64 (leafName (input (bytes pid.val) [b.val, H.party]) k x.2 ((order (Sum.elim (fun e =>
        Signer.leafOf x.1 e - e.centre + H.maskOf (bytes pid.val) s.val e.index) 0)).take 258)) ⦄ := by
  have mx := c.c.words.max
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  simp only [mask_eq]
  set L := y.mapIdx fun k x => fix 64 (leafName (input (bytes pid.val) [b.val, H.party]) k x.2 ((order (Sum.elim (fun e =>
    Signer.leafOf x.1 e - e.centre + value (without H.key.j (H.key.leafPieces (bytes pid.val) s.val H.key.j e))) 0)).take 258)) with hL
  have lL : L.length = y.length := by rw [hL, List.length_mapIdx]
  have lf : fixed.val.length = y.length := by rw [f1, List.length_map]
  have ls : salts.val.val.length = y.length := by simpa using congrArg List.length f2
  unfold pool.Pool.root_loop0_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.map Pingo.dig = lv.val.map Pingo.dig ++ L.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v hk' e hv
    have kl : k.val < y.length := by omega
    have vl : v.val.length = lv.val.length + k.val := by
      have := congrArg List.length hv
      rwa [List.length_append, List.length_map, List.length_map, List.length_take, lL, min_eq_left kl.le] at this
    simp only [pool.Pool.root_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨salt, h1⟩
    step as ⟨f, h2⟩
    have e1 : bytes salt.val = (y[k.val]'kl).2 := by
      have := List.getElem_of_eq f2 (i := k.val) (by simpa [ls] using kl)
      simpa [h1] using this
    have e2 : f = (y[k.val]'kl).1 := by
      have := List.getElem_of_eq f1 (i := k.val) (by omega)
      simpa [h2] using this
    refine spec_bind (masked_leaf_spec c.c f (e2 ▸ f4 _ (List.getElem_mem _)) _ _ mask hm) fun z hz => ?_
    have zl : z.val.val.length = 258 := by rw [← ints_length, hz, List.length_take, order_length]; rfl
    refine spec_bind (leaf_spec c.c.laws c.c.words (alloc.vec.Vec.deref u) k salt (alloc.vec.Vec.deref z.val) (by simp [Short, lu]) (by simp [zl])) fun g hg => ?_
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← List.append_assoc, ← hv, hv1, List.map_append, List.map_singleton]
    simp only [hL, List.getElem_mapIdx]
    rw [Pingo.dig, Rust.fixed, hg, deref_val, deref_val, eu, hz, e1, e2]
  · intro it it' v e hv
    simp only [pool.Pool.root_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hv⟩

/-- A block holds the seed of y. -/
def Seeded (u : blocks.Block) (y : Bytes × List Dig) : Prop := ∃ z, u = .Rooted z ∧ bytes z.val.val = y.1

theorem root_runs {p : pool.Pool} (hk : p.key.val = key) (hz : IsSizes p.z Γ H.Z) (q : pool.Passed) (s : Usize) (hs : s.val < H.Z.series) (fresh)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60) (l1 : q.blocks.val.length = s.val * H.Z.blocks) (l2 : q.series.val.length = s.val) (m : Bytes) :
    Runs (pool.Pool.root p q s fresh out) ((range H.Z.blocks).mapM (fun i => H.leaves O (bytes q.pid.val) (bytes fresh.val) (s.val * H.Z.blocks + i)) m).run
      fun r y => ∃ ys w u, y = .ok (ys, m) ∧ ys.length = H.Z.blocks ∧ r.1.pid = q.pid ∧ r.1.coins = q.coins ∧ r.1.held = q.held ∧
        r.1.blocks.val = q.blocks.val ++ w ∧ List.Forall₂ Seeded w ys ∧ r.1.series.val = q.series.val ++ [u] ∧
        (∀ μ, SeriesIs H (bytes q.pid.val) μ s.val u (some (ys.flatMap (·.2), false))) ∧
        bytes r.2.val = bytes out.val ++ ofFn (H.grove.root (input (bytes q.pid.val) [s.val, H.party]) (ys.flatMap (·.2))) := by
  have mx := c.c.words.max
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := c.fine
  obtain ⟨-, z1, z2, z3, -⟩ := id hz
  have up : (s.val + 1) * H.Z.blocks ≤ H.Z.series * H.Z.blocks := Nat.mul_le_mul_right _ hs
  have one : H.Z.blocks * H.Z.attempts ≤ 2 ^ 16 := by
    refine le_trans ?_ n6; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have dist := add_one_mul s.val H.Z.blocks
  unfold pool.Pool.root
  simp only [arc_deref, bind_tc_ok, hk, parts_eq']
  refine Runs.step (spec_mono c.c.party_spec fun party hp => ?_)
  replace hp : party.val = H.party := hp
  refine Runs.step (spec_mono (early_spec c q.pid s) fun mask hm => ?_)
  have : p.z.blocks.val * p.z.attempts.val ≤ Usize.max := by rw [z2, z3]; omega
  refine Runs.step ?_; step as ⟨i, hi⟩
  have : s.val * p.z.blocks.val ≤ Usize.max := by rw [z2]; omega
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step ?_; step as ⟨i2, h2⟩
  have : i2.val * p.z.blocks.val ≤ Usize.max := by rw [z2, h2]; omega
  refine Runs.step ?_; step as ⟨i3, h3⟩
  rw [z2] at h1 h3
  rw [h2] at h3
  rw [show (range H.Z.blocks).mapM (fun i => H.leaves O (bytes q.pid.val) (bytes fresh.val) (s.val * H.Z.blocks + i)) =
    (List.range' i1.val H.Z.blocks).mapM (H.leaves O (bytes q.pid.val) (bytes fresh.val)) by rw [List.range'_eq_map_range, List.mapM_map, h1]; rfl,
    ← Option.bind_fun_some (ExceptT.run _)]
  let I (ys : List (Bytes × List Dig)) (x : alloc.vec.Vec blocks.Block × alloc.vec.Vec Digest) : Prop := (∃ w, x.1.val = q.blocks.val ++ w ∧ List.Forall₂ Seeded w ys) ∧
    x.2.val.map Pingo.dig = ys.flatMap (·.2) ∧ x.2.val.length = ys.length * H.Z.attempts
  refine Runs.bind (Q := fun r y => ∃ ys, y = .ok (ys, m) ∧ ys.length = H.Z.blocks ∧ I ys r) ?_ ?_
  · unfold pool.Pool.root_loop0
    refine mapM_from _ _ I (fun r ys => ys.length = H.Z.blocks ∧ I ys r) i1 i3 _ (by omega) _ m ⟨⟨[], by simp, .nil⟩, rfl, by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    swap
    · rintro it it' ⟨v, lv⟩ ys e hl h
      simp only [pool.Pool.root_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, rfl, hl, h⟩
    rintro b it it' ⟨v, lv⟩ ys hb e hl ⟨⟨w, g1, g2⟩, g3, g4⟩
    dsimp only at g1 g3 g4
    have bs : b.val / H.Z.blocks = s.val := Nat.div_eq_of_lt_le (by omega) (by omega)
    have room : (ys.length + 1) * H.Z.attempts ≤ H.Z.blocks * H.Z.attempts := Nat.mul_le_mul_right _ (by omega)
    have dist' := add_one_mul ys.length H.Z.attempts
    simp only [pool.Pool.root_loop0.body, e, bind_tc_ok, uncurry_apply_pair, glaze_helped.session.DRAW_SEED, Holder.leaves, run_bind, run_ends, lift]
    refine Runs.step (spec_mono (draws_spec c.c q.pid b 3#u8 fresh) fun d hd => ?_)
    refine Runs.step (spec_mono (Glaze.key_spec d hd) ?_)
    rintro ⟨seed, d'⟩ ⟨hseed, -⟩
    simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have fx := fix_runs c.c q.pid b seed p.z.attempts z3
    have es : bytes seed.val = read (H.key.draws (bytes q.pid.val) b.val 3 (bytes fresh.val)) 0 32 := hseed
    rw [← es]
    rcases hy : H.key.fixes O (bytes q.pid.val) b.val (bytes seed.val) with _ | y <;> rw [hy] at fx
    · rw [show glaze_helped.session.fix key q.pid b seed p.z.attempts = div from fx]; show _ = _; simp
    refine Runs.step (spec_mono fx ?_)
    rintro ⟨fixed, salts⟩ ⟨f1, f2, f3, f4⟩
    replace f3 : y.length = H.Z.attempts := f3
    dsimp only at f1 f2
    simp only [uncurry_apply_pair, Option.map_some, Option.bind_eq_bind, Option.bind_some, run_pure]
    refine Runs.step (spec_mono (input_spec c.c.words q.pid _ (by simp)) fun u hu => ?_)
    have eu : bytes u.val = input (bytes q.pid.val) [b.val, H.party] := by rw [hu, ← hp]; simp [nats]
    have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
    set L := y.mapIdx fun k x => fix 64 (leafName (input (bytes q.pid.val) [b.val, H.party]) k x.2 ((order (Sum.elim (fun e =>
      Signer.leafOf x.1 e - e.centre + H.maskOf (bytes q.pid.val) (b.val / H.Z.blocks) e.index) 0)).take 258)) with hL
    have lL : L.length = H.Z.attempts := by rw [hL, List.length_mapIdx, f3]
    have lf : fixed.val.length = H.Z.attempts := by rw [f1, List.length_map, f3]
    have ls : salts.val.val.length = H.Z.attempts := by simpa [f3] using congrArg List.length f2
    refine Runs.some (spec_bind (Pₘ := fun r : alloc.vec.Vec Digest => r.val.map Pingo.dig = ys.flatMap (·.2) ++ L) ?_ fun l' hv => ?_)
    · rw [← g3, hL, bs]; exact leaves_spec c q.pid b s mask hm lv (by omega) fixed salts y f1 f2 f4 p.z.attempts (z3.trans f3.symm) (by omega) u eu
    have vl : v.val.length < Usize.max := by rw [g1, List.length_append, g2.length_eq]; omega
    step as ⟨v1, hv1⟩
    refine ⟨_, _, rfl, rfl, ⟨w ++ [.Rooted ⟨seed⟩], by rw [hv1, g1, List.append_assoc], List.rel_append g2 (.cons ⟨_, rfl, rfl⟩ .nil)⟩, by simpa using hv, ?_⟩
    have := congrArg List.length hv
    rw [List.length_map, List.length_append, ← g3, List.length_map] at this
    rw [List.length_append, List.length_singleton]; dsimp only; omega
  rintro ⟨v, lv⟩ _ - ⟨ys, rfl, yl, ⟨w, g1, g2⟩, g3, g4⟩
  dsimp only at g1 g3 g4
  rw [yl] at g4
  have lL : (ys.flatMap (·.2)).length = H.Z.blocks * H.Z.attempts := by rw [← g3, List.length_map, g4]
  refine Runs.some ?_
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  step
  refine spec_bind (input_spec c.c.words q.pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes q.pid.val) [s.val, H.party] := by rw [hu, ← hp]; simp [nats]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  step with build_spec c.c.laws c.c.words (alloc.vec.Vec.deref u) (by simp [Short, lu]) (alloc.vec.Vec.deref lv) (by simp [g4]; omega) as ⟨nodes, hn'⟩
  rw [deref_val, deref_val, eu, g3] at hn'
  have n2 : 1 < nodes.val.length := by have := hn'.1; have := Nat.two_pow_pos (Nat.clog 2 (ys.flatMap (·.2)).length); omega
  step as ⟨r, hr⟩
  have : out.val.length + r.to_slice.val.length ≤ Usize.max := by simp; omega
  step as ⟨o, ho'⟩
  step as ⟨v2, hv2⟩
  have top : H.grove.root (input (bytes q.pid.val) [s.val, H.party]) (ys.flatMap (·.2)) = Pingo.dig r := by
    have := hn'.2 _ le_rfl 1 (by simp) (by simp)
    rw [lL, getElem!_pos nodes.val 1 n2, ← hr] at this
    exact sure_of (by rw [Signer.depth, this]; rfl)
  refine ⟨ys, w, _, rfl, yl, g1, g2, hv2, fun _ => ⟨hm, lL, hn', rfl, fun _ h => by cases h⟩, ?_⟩
  rw [ho', bytes_append, top, Pingo.dig, ofFn_fixed _ _ (by simp), to_slice_val]

end Refine.PingoHelped.Ahead
