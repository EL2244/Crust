import Refine.Pingo.Proof.Steps.Facts
import Pingo.Masks.Main
import Refine.Glaze.Proof.Draw.Stream
/-! # The small calls of a session -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family} {α β γ δ : Type}

variable {r : wire.Reader} {s : Bytes}

variable [Ext] [Loose] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem attempt_reads (h : Left r s) {ℓ} (hl : IsLayout K ℓ) : Reading (fun a b => a.val = b ∧ b < K.size) (session.attempt r ℓ) r K.attempt s := by
  unfold session.attempt Signer.attempt Reading
  rw [run_bind]
  refine (number_reads h).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need]
    have := hl.2
    by_cases k : v < K.size
    · rw [if_pos k, if_pos (by scalar_tac)]; exact Runs.ok (y := Except.ok _) ⟨b1, ⟨b2.1, k⟩, b3⟩
    · rw [if_neg k, if_neg (by scalar_tac)]; exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨b1, rfl⟩
theorem draws_spec (pid : Digest) (b : Usize) (step : U8) (fresh) :
    session.draws key pid b step fresh ⦃ d => Gives d (K.draws (bytes pid.val) b.val (byte step) (bytes fresh.val)) 0 ⦄ := by
  unfold session.draws
  step with c.pairs_spec K.j _ c.isKey.set.2 as ⟨own, h1⟩
  step with c.set_spec K.j _ c.isKey.set.2 as ⟨party, h2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨a, h3⟩
  step as ⟨a1, h4⟩
  have n := named' "pingo/draw" (by simp)
  refine spec_mono (Glaze.draw_new_spec ⟨n.1, n.2.1, n.2.2.trans (by norm_num)⟩ _ (by simp)) fun d hd => ?_
  simpa [parts, h1, h2, h3, h4, Signer.draws] using hd
theorem fix_runs (pid : Digest) (b : Usize) (seed) (n : Usize) (hn : n.val = K.size) :
    Runs (session.fix key pid b seed n) (K.fixes O (bytes pid.val) b.val (bytes seed.val)) fun r y =>
      r.1.val = y.map (·.1) ∧ r.2.val.val.map (bytes ·.val) = y.map (·.2) ∧ y.length = K.size ∧ ∀ z ∈ y, FixedIn z.1 := by
  unfold session.fix session.fix_loop Signer.fixes
  refine Runs.step ?_
  step with draws_spec c as ⟨d, hd⟩
  refine Runs.step ?_
  step as ⟨z, hz⟩
  rw [← hn, ← bind_pure (loop _ _)]
  refine Runs.map (Q := fun r y => r.1.val = y.1.map (·.1) ∧ r.2.val.val.map (bytes ·.val) = y.1.map (·.2) ∧ y.1.length = n.val ∧
    ∀ z ∈ y.1, FixedIn z.1) ?_ fun a y _ h => (spec_ok _).2 h
  refine Runs.draws_loop _ _ (fun xs j (x : glaze.draw.Draw × alloc.vec.Vec latent.Fixed × zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) =>
    Gives x.1 (K.draws (bytes pid.val) b.val 4 (bytes seed.val)) j ∧ x.2.1.val = xs.map (·.1) ∧ x.2.2.val.val.map (bytes ·.val) = xs.map (·.2) ∧
    ∀ z ∈ xs, FixedIn z.1) _ n _ 0 ⟨hd, rfl, by rw [hz]; rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, v, w⟩ xs j hk e hl ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3
    have l1 : v.val.length = k.val := by rw [h2]; simpa using hl
    have l2 : w.val.val.length = k.val := by simpa [hl] using congrArg List.length h3
    simp only [session.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.map (c.meets.fix r1 _ j h1) ?_
    rintro ⟨f, r2⟩ ⟨f', j'⟩ - ⟨rfl, g1, g2⟩
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨v1, hv⟩
    step with Glaze.key_spec r2 g1 as ⟨a, r3, ha, g3⟩
    step as ⟨w1, hw⟩
    refine ⟨_, rfl, g3, by simp [hv, h2], by simp [hw, h3, ha], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with m | m
    exacts [h4 z m, List.mem_singleton.1 m ▸ g2]
  · rintro it it' ⟨r1, v, w⟩ xs j e hl ⟨h1, h2, h3, h4⟩
    simp only [session.fix_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h2, h3, hl, h4⟩
/-- A mask that the signer knows is below 2^125 in size. -/
theorem mask_small (l x) (m : List ℕ) (hm : ∀ k ∈ m, k ≤ 63) (e : ℕ) (he : e < m.length) :
    |value (without K.j fun U => piece (K.ofSet l x U) m e)| < 2 ^ 125 := by
  have k : m[e]! ≤ 63 := by rw [getElem!_pos m e he]; exact hm _ (List.getElem_mem he)
  have one (U) : |without K.j (fun U => piece (K.ofSet l x U) m e) U| ≤ 17 * 2 ^ 106 := by
    unfold without; split
    · simp
    · exact (Masks.range _ _ _).le.trans (by gcongr <;> omega)
  have card : Fintype.card (Sets Γ.row.T Γ.row.f) ≤ 24310 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    exact (Nat.choose_le_choose _ c.facts.2.2.2.1).trans ((Nat.choose_le_middle _ 17).trans (by decide))
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun U _ => one U)).trans_lt ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Sets Γ.row.T Γ.row.f) : ℤ) ≤ 24310 := by exact_mod_cast card
  omega
omit c in
theorem piece_take (f : Flow) (S : List ℕ) {n e : ℕ} (h : e < n) : piece f (S.take n) e = piece f S e := by
  rw [piece, piece, place, place, List.take_take, min_eq_left h.le, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h,
    ← List.getElem!_eq_getElem?_getD]
/-- The leaf under masks whose sizes begin with those of direction and u. -/
theorem masked_leaf_on (x : latent.Fixed) (hx : FixedIn x) (pid : Bytes) (b : ℕ) (m) (S : List ℕ) (hS : S.take 258 = sizes.take 258)
    (hm : KnownIs K "pingo/early" (input pid [b, K.party K.j]) S 0 m) : session.masked_leaf x m ⦃ v => ints v.val.val =
      (order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258 ⦄ := by
  set y := (order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258 with hy
  have ly : y.length = 258 := by simp [hy, order_length]
  have l8 : (sizes.take 258).length = 258 := by simp [sizes_length]
  have lm : 258 ≤ m.ints.val.length := by
    have := congrArg List.length hm.1
    have := congrArg List.length hS
    simp only [ints_length, List.length_map, List.length_range, l8, List.length_take] at *
    omega
  have get (e : Relation.Leaf) (he : e.index < 258) : y[e.index]'(ly ▸ he) = Signer.leafOf x e - e.centre + (m.ints.val[e.index]).val ∧
      |(m.ints.val[e.index]).val| < 2 ^ 125 := by
    have h1 := List.getElem_of_eq hm.1 (i := e.index) (by rw [ints_length]; omega)
    simp only [ints, List.getElem_map, List.getElem_range, ← piece_take _ S he, hS] at h1
    refine ⟨?_, h1 ▸ mask_small c _ _ _ (fun k h => sizes_small k (List.mem_of_mem_take h)) _ (by omega)⟩
    have := order_get (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0) (.inl e)
    rw [getElem!_pos _ _ (by rw [order_length]; exact index_lt _)] at this
    rw [h1]
    exact (List.getElem_take ..).trans this
  unfold session.masked_leaf session.masked_leaf_loop
  step with sizes_eq as ⟨a, _⟩
  step as ⟨z0, _⟩
  step as ⟨z, hz⟩
  have d : params.DIM.val = 257 := by simp [params.DIM]
  have u : params.at.U.val = 257 := by simp [params.at.U]
  have big := @usize_big
  refine spec_bind (index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec I128)) => ints v.val.val = y.take k)
    (fun r : latent.Fixed × seeds.Known × zeroize.Zeroizing (alloc.vec.Vec I128) => r.1 = x ∧ r.2.1 = m ∧ ints r.2.2.val.val = y.take 257) _ _ _ (by simp) (by rw [hz]; rfl) ?_ ?_) ?_
  · intro i it it' v hi e hv
    rw [d] at hi
    have vl : v.val.val.length = i.val := by simpa [ly, show i.val ≤ 258 by omega] using congrArg List.length hv
    obtain ⟨g1, g2⟩ := get (.dir ⟨i.val, hi⟩) (by simp [Relation.Leaf.index]; omega)
    simp only [Relation.Leaf.index, Relation.Leaf.centre, Signer.leafOf] at g1 g2
    simp only [session.masked_leaf_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    have := abs_le.1 (hx.1 p (hp ▸ List.getElem_mem _))
    have := abs_lt.1 g2
    step as ⟨q, hq⟩
    have eq : q.val = p.val := by rw [hq]; simp
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← hv, g1, hv1, getElem!_pos _ _ (by simp; omega)]
    simp [ints, ht, eq, hp, hw]
  · intro it it' v e hv
    simp only [session.masked_leaf_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, rfl, d ▸ hv⟩
  · rintro ⟨x', m', v⟩ ⟨e1, e2, hv⟩
    dsimp only at e1 e2 hv
    subst x' m'
    have vl : v.val.val.length = 257 := by simpa [ly] using congrArg List.length hv
    obtain ⟨g1, g2⟩ := get .u (by simp [Relation.Leaf.index])
    simp only [Relation.Leaf.index, Relation.Leaf.centre, Signer.leafOf] at g1 g2
    have := abs_lt.1 g2
    have := hx.2
    simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨p, hp⟩
    have ep : p.val = x.u.val := by rw [hp]; simp; exact Int.bmod_eq_of_le (by omega) (by omega)
    step with tabled.2.1 (.inl .u) params.at.U u as ⟨q, hq⟩
    simp only [Relation.Entry.centre, Sum.elim_inl, Relation.Leaf.centre] at hq
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    simp only [u] at ht
    step as ⟨t1, ht1⟩
    step as ⟨v1, hv1⟩
    rw [← List.take_of_length_le (l := y) (i := 257 + 1) ly.le, List.take_succ_eq_append_getElem (by omega), ← hv, g1, hv1]
    simp [ints, ht1, hw, ep, hq, ht]
theorem masked_leaf_spec (x : latent.Fixed) (hx : FixedIn x) (pid : Bytes) (b : ℕ) (m)
    (hm : KnownIs K "pingo/early" (input pid [b, K.party K.j]) (sizes.take 258) 0 m) : session.masked_leaf x m ⦃ v => ints v.val.val =
      (order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) 0)).take 258 ⦄ :=
  masked_leaf_on c x hx pid b m _ (by rw [List.take_take, min_self]) hm
theorem parties_spec (x : Slice Usize) (l : List (Place Γ)) (h : nats x.val = l.map (·.val)) :
    session.parties key x ⦃ v => nats v.val = l.map K.party ⦄ := by
  unfold session.parties session.parties_loop
  have len : x.val.length = l.length := by simpa using congrArg List.length h
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (l.take k).map K.party) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < l.length := by simpa [len] using hi
    have vl : v.val.length = i.val := by simpa [hi.le] using congrArg List.length hv
    have := x.property
    simp only [session.parties_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step with c.set_spec l[i.val] u (by have := List.getElem_of_eq h (i := i.val) (by simpa [len] using hi); simpa [nats, hu] using this) as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [hv1, nats_append, hv, List.take_succ_eq_append_getElem hi, List.map_append]; simp only [nats, List.map_cons, List.map_nil, hy]⟩
  · intro it it' v e hv
    simp only [session.parties_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len])] at hv⟩
theorem turn_of_spec (b : Usize) : session.turn_of key b ⦃ r => Res (fun t _ => key.turns.val[b.val % Γ.turns]? = some (some t)) r
    ((K.part (b.val % Γ.turns)).elim (.error .Refused) .ok) ⦄ := by
  unfold session.turn_of
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have := c.turns
  step with (Ctx.turns_spec c) as ⟨n, hn⟩
  step as ⟨i, hi⟩
  rw [hn] at hi
  have lt : i.val < Γ.turns := hi ▸ Nat.mod_lt _ this.1
  have len : key.turns.val.length = Γ.turns := c.isKey.turns.1
  step as ⟨o, ho⟩
  have t := c.isKey.turns.2 _ lt
  rw [getElem!_pos _ _ (by omega), ← ho] at t
  rw [← hi]
  rcases o with _ | o <;> rcases e : K.part i.val with _ | y <;> simp only [e] at t <;> refine (spec_ok _).2 ?_
  · rfl
  · show _ = _
    rw [ho, List.getElem?_eq_getElem]
theorem pair_spec (p : Place Γ) (x : Usize) (h : x.val = p) : pingo.key.Key.pair key x ⦃ g => g.val = word {K.S K.j, K.S p} ⦄ := by
  unfold pingo.key.Key.pair
  have := c.party_lt K.j; have := c.party_lt p
  step with c.set_spec K.j _ c.isKey.set.2 as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with c.set_spec p _ h as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have s (k) (hk : k < 25) : 1 <<< k % U64.size = 2 ^ k := by
    rw [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show k < 64 by omega)).trans_eq (by simp [U64.size, U64.numBits]))
  rw [UScalar.val_or, h1, h3, hi, h2, s _ ‹_›, s _ ‹_›, word]
  by_cases e : K.S K.j = K.S p
  · simp [Signer.party, e]
  · rw [Finset.sum_pair e]
    have ne : K.party K.j ≠ K.party p := fun h => e (Fin.ext h)
    have o {a b : ℕ} (l : b < a) : 2 ^ a ||| 2 ^ b = 2 ^ a + 2 ^ b := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) l) 1).symm
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · rw [Nat.or_comm, Nat.add_comm]; exact o l
    · exact o l
theorem gate_spec (o i k : Place Γ) (x y z : Usize) (ct : Digest) (hx : x.val = o) (hy : y.val = K.party i) (hz : z.val = K.party k) :
    session.gate key x ct y z ⦃ g => bytes g.val = K.gate o (bytes ct.val) i k ⦄ := by
  unfold session.gate
  simp only [lift, bind_tc_ok]
  step with input_spec c.words ct as ⟨v, hv⟩
  step with c.pairs_spec o _ hx as ⟨a, ha⟩
  step with pair_spec c o _ hx as ⟨g, hg⟩
  step with one_spec (named' "pingo/gate" (by simp)) a g as ⟨t, ht⟩
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with Mldsa.squeeze_spec t _ ht as ⟨t', w, h1, h2, h3⟩
  rw [Glaze.back_val _ _ (by simpa using h1), h2]
  simp [Signer.gate, Signer.ofPair, ha, hg, hv, nats, hy, hz]
theorem known_is {t l} (h : Named t l) (x m : Slice U8) (n : Usize) (hx : x.length ≤ 95) (hm : ∀ k ∈ m.val, k.val ≤ 63)
    (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16) : seeds.Seeds.known key.seeds t x m n ⦃ KnownIs K l (bytes x.val) (nats m.val) n.val ⦄ := by
  unfold KnownIs PointsIs intPoints
  rw [nats_length]
  exact (masked c.laws c.words _ _ _ _ _ _ _ c.isKey.row.2 c.isKey.seeds t l x m n h hx hm hl hn).1
theorem points_is {t l} (h : Named t l) (p : Place Γ) (o : Usize) (ho : o.val = p) (x m : Slice U8) (n : Usize) (hx : x.length ≤ 95)
    (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16) :
    seeds.Seeds.points key.seeds o t x m n ⦃ PointsIs K p l (bytes x.val) (nats m.val) n.val ⦄ := by
  unfold PointsIs intPoints
  rw [nats_length]
  exact (masked c.laws c.words _ _ _ _ _ _ _ c.isKey.row.2 c.isKey.seeds t l x m n h hx hm hl hn).2.1 p o ho
omit c in
theorem wipe_vec {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ x, ∃ y, i.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok (alloc.vec.Vec.new Z) := by
  have : ∀ l, ∃ m, zeroize.each i.zeroize l = ok m := fun l => by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons x l ih =>
      obtain ⟨y, e⟩ := h x; obtain ⟨m, e'⟩ := ih
      simp [zeroize.each, e, e']
  obtain ⟨m, e⟩ := this v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e]
omit c in
theorem wipe_lists (v : alloc.vec.Vec (alloc.vec.Vec field.Fe)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) v ⦃ r => r.val = [] ⦄ := by
  rw [wipe_vec _ fun x => ⟨_, wipe_vec _ wipe_spec x⟩]; exact (spec_ok _).2 rfl
omit c in
theorem BlockIs.used {pid tr b y} (h : BlockIs K O pid tr b .Used y) : y = .used := by cases y <;> first | rfl | exact h.elim
/-- take reads the number of a block and leaves it used up. -/
theorem take_block {tr p x} (hp : RootedIs K O tr p x) (h : Left r s) : session.take p r ⦃ y p' r' => r'.b = r.b ∧
    if s.length < 2 then y = .Err .Malformed ∧ p' = p else if K.blocks ≤ number (s.take 2) then y = .Err .Refused ∧ p' = p else
      ∃ b u, y = .Ok (b, u) ∧ b.val = number (s.take 2) ∧ Left r' (s.drop 2) ∧ BlockIs K O x.pid tr b.val u x.blocks[b.val]! ∧
        RootedIs K O tr p' { x with blocks := x.blocks.set b.val .used } ∧ p'.pid = p.pid ∧ p'.coins = p.coins ∧ p'.kappa = p.kappa ∧
        (x.blocks[b.val]! ≠ .used → ∀ v ∈ p'.ahead.val[b.val]?, AheadIs K x.pid b.val v.val x.ahead[b.val]!) ⦄ := by
  unfold session.take
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  step with number_spec' h as ⟨y, r1, hy⟩
  obtain ⟨hb, ⟨b, _, l2, ⟨⟩, rfl, eb, l⟩ | ⟨-, e, -⟩ | ⟨l2, rfl, rfl⟩⟩ := hy.cases
  · simp only [branch_ok, bind_tc_ok]
    have p5' : p.blocks.val.length = K.blocks := p5
    have p7' : p.ahead.val.length = K.blocks := p7
    split
    · refine (spec_ok _).2 ⟨hb, ?_⟩
      rw [if_neg (by omega), if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩
    have lt : b.val < K.blocks := by scalar_tac
    unfold session.take_loop
    refine spec_bind (index_loop _ (fun _ (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) => v.val.length = K.blocks ∧
        ∀ i : ℕ, v.val[i]? = p.ahead.val[i]? ∨ p.blocks.val[i]? = some session.Block.Used)
      (fun z : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)) × Slice U8 × Usize => z.2 = (r1.b, r1.at) ∧ z.1.val.length = K.blocks ∧ ∀ i : ℕ, z.1.val[i]? = p.ahead.val[i]? ∨ p.blocks.val[i]? = some session.Block.Used)
      _ _ _ (by simp) ⟨p7', fun _ => .inl rfl⟩ ?_ ?_) ?_
    · intro i it it' v hi e ⟨v1, v2⟩
      have hi : i.val < K.blocks := by simpa [p5'] using hi
      simp only [session.take_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      cases u <;> try exact (spec_ok _).2 ⟨_, rfl, v1, v2⟩
      step as ⟨w, back, hw, hback⟩
      step with wipe_lists as ⟨w1, hw1⟩
      refine ⟨_, rfl, by simp [hback, v1], fun j => ?_⟩
      by_cases ej : i.val = j
      · exact .inr (by rw [← ej, hu, List.getElem?_eq_getElem])
      · rw [hback]; simpa [List.getElem?_set_ne ej] using v2 j
    · intro it it' v e hv
      simp only [session.take_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, hv⟩
    rintro ⟨v, _, _⟩ ⟨⟨⟩, v1, v2⟩
    simp only [uncurry_apply_pair]
    step as ⟨u, back, hu, hback⟩
    refine ⟨hb, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
    have gb := p11 b.val u (by rw [hu]; exact List.getElem?_eq_getElem _)
    have keep (i : ℕ) (u) (hu : p.blocks.val[i]? = some u) : x.blocks[i]! = .used ∨ ∀ w ∈ v.val[i]?, AheadIs K x.pid i w.val x.ahead[i]! := by
      rcases v2 i with e | e
      · rw [e]; exact (p11 i u hu).2
      · exact .inl (p11 i _ e).1.used
    refine ⟨b, u, rfl, eb, l, gb.1, ⟨p1, p2, p3, p4, by simp [hback, p5'], by simpa using p6, v1, p8, p9, p10, fun i w hw => ?_⟩,
      fun ne => (keep _ u (by rw [hu]; exact List.getElem?_eq_getElem _)).resolve_left ne⟩
    dsimp only at hw ⊢
    rw [hback] at hw
    by_cases ei : b.val = i
    · subst ei
      have : (x.blocks.set b.val .used)[b.val]! = .used := by rw [getElem!_pos _ _ (by simp; omega)]; simp
      rw [this]
      obtain rfl : .Used = w := by simpa [List.getElem?_set_self (show b.val < p.blocks.val.length by omega)] using hw
      exact ⟨trivial, .inl rfl⟩
    · have : (x.blocks.set b.val .used)[i]! = x.blocks[i]! := by simp [List.getElem?_set_ne ei]
      rw [this]
      have hw : p.blocks.val[i]? = some w := by simpa [List.getElem?_set_ne ei] using hw
      exact ⟨(p11 i w hw).1, keep i w hw⟩
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, by rw [if_pos l2]; exact ⟨rfl, rfl⟩⟩
omit c in
/-- A block of a pool takes a new state. -/
theorem RootedIs.put {tr p} {x : Pool} {b : ℕ} (hp : RootedIs K O tr p { x with blocks := x.blocks.set b .used }) (hb : b < K.blocks) (u y)
    (hu : BlockIs K O x.pid tr b u y) (ha : y = .used ∨ ∀ v ∈ p.ahead.val[b]?, AheadIs K x.pid b v.val x.ahead[b]!) (v)
    (hv : v.val = p.blocks.val.set b u) : RootedIs K O tr { p with blocks := v } { x with blocks := x.blocks.set b y } := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  have p5' : p.blocks.val.length = K.blocks := p5
  have p6' : x.blocks.length = K.blocks := by simpa using p6
  refine ⟨p1, p2, p3, p4, by simp [hv, p5'], by simpa using p6', p7, p8, p9, p10, fun i w hw => ?_⟩
  dsimp only at hw ⊢
  rw [hv] at hw
  by_cases ei : b = i
  · subst ei
    have : (x.blocks.set b y)[b]! = y := by rw [getElem!_pos _ _ (by simp; omega)]; simp
    rw [this]
    obtain rfl : u = w := by simpa [List.getElem?_set_self (show b < p.blocks.val.length by omega)] using hw
    exact ⟨hu, ha⟩
  · have e (z) : (x.blocks.set b z)[i]! = x.blocks[i]! := by simp [List.getElem?_set_ne ei]
    have := p11 i w (by simpa [List.getElem?_set_ne ei] using hw)
    dsimp only at this
    rwa [e] at this ⊢

end Refine.Pingo
