import Refine.ChainBoard.Proof.Sizes
import Refine.Seed.Proof.Log
import Refine.Seed.Proof.Lock

/-! # The keys of the timelock as bytes -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Rust Refine.Seed
open Refine.Seed.Log (bytesOf)
open Refine.Seed.Log.Proof (dig_at bytesOf_dig flat_length flat_getD)

namespace Keys

theorem max_keys_spec (hw : Wide) {st} (hs : SetupOk st) : posts.max_keys st ⦃ x => x.val = st.plan.count.val * 2647 ⦄ := by
  obtain ⟨c1, c2, -, -, -, c3, -⟩ := consts
  have := (plan_sizes hs.2.2.2.2).2.2.2
  unfold Wide at hw
  unfold posts.max_keys posts.LEAF
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have e : i3.val = 2647 := by omega
  step as ⟨x, hx⟩
  rw [hx, e]

/-! ## Reading -/

variable {L : Locks} {D : Digests} {st : varve.setup.Setup}

theorem chunks (b : List U8) (a d : ℕ) (h : a + 48 * d ≤ b.length) (c : List (Array U8 48#usize))
    (hc : c.map (·.val) = (List.range d).map fun j => (b.drop (a + 48 * j)).take 48) :
    c.map dig = (List.range d).map fun j => digAt (nats b) (a + 48 * j) := by
  have hl : c.length = d := by simpa using congrArg List.length hc
  apply List.ext_getElem (by simpa using hl)
  intro j h1 h2
  have hj : j < c.length := by simpa using h1
  have := List.getElem_of_eq hc (i := j) (by simpa using hj)
  simp only [List.getElem_map, List.getElem_range] at this ⊢
  exact dig_at _ b _ this (by omega)

theorem decode_key_spec [chain_prepared.Ext] (hw : Wide) (hL : LocksAre L) (hD : DigestsAre D) (hs : SetupOk st)
    (root run : Array U8 48#usize) (b : Slice U8) (a rank : Usize) (ha : a.val ≤ b.val.length)
    (hr : rank.val < st.plan.count.val) : posts.decode_key st root run b a rank ⦃ r =>
      (r = none ∧ ∀ m, keysFrom L D st (dig root) (dig run) (m + 1) rank.val (b.val.drop a.val) = none) ∨
      ∃ k e, r = some (k, e) ∧ e.val ≤ b.val.length ∧
        ∀ m, keysFrom L D st (dig root) (dig run) (m + 1) rank.val (b.val.drop a.val) =
          (keysFrom L D st (dig root) (dig run) m (rank.val + 1) (b.val.drop e.val)).map (k.map keyView :: ·) ⦄ := by
  obtain ⟨c1, c2, -, -, -, c3, -⟩ := consts
  have hb : b.length = b.val.length := rfl
  have hw' : Usize.max = 2 ^ 64 - 1 := hw
  unfold posts.decode_key
  dsimp only
  step as ⟨i1, h1⟩
  split
  · simp only [spec_ok]
    refine .inl ⟨trivial, fun m => ?_⟩
    have : (b.val.drop a.val).length < 2 := by rw [List.length_drop]; scalar_tac
    generalize b.val.drop a.val = t at this
    match t, this with
    | [], _ | [_], _ => rfl
    | _ :: _ :: _, h => simp at h
  have h2 : a.val + 2 ≤ b.val.length := by scalar_tac
  have cons : b.val.drop a.val = b.val[a.val] :: b.val[a.val + 1] :: b.val.drop (a.val + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  step as ⟨flag, hf⟩
  rw [cons, ← hf]
  split
  · simp only [spec_ok]
    exact .inl ⟨trivial, fun m => by rw [keysFrom, if_neg (by scalar_tac)]⟩
  have f1 : flag.val ≤ 1 := by scalar_tac
  step as ⟨flag', hf'⟩
  obtain rfl : flag = flag' := hf.trans hf'.symm
  refine spec_bind (?_ : _ ⦃ (l : Usize) => l.val = 1876 * flag.val ⦄) fun leaf hleaf => ?_
  · split
    · refine spec_bind (packed hw (by omega)) fun p hp => ?_
      have : p.val = 308 := by rw [hp.1, c3]; rfl
      step as ⟨x, hx⟩
      scalar_tac
    · simp only [spec_ok]; scalar_tac
  step as ⟨i4, h4⟩
  step as ⟨depth, hd⟩
  simp only [lift, bind_tc_ok]
  have hd' : b.val[a.val + 1] = depth := by rw [hd]; simp only [h4]
  rw [hd']
  have cd : (core.convert.num.FromUsizeU8.from depth).val = depth.val := by simp
  have d8 : depth.val < 256 := by scalar_tac
  step as ⟨path, hp⟩
  rw [cd, c1] at hp
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  rw [Slice.len_val] at h8
  split
  · rename_i c
    have c : i9.val < i10.val := c
    simp only [spec_ok]
    exact .inl ⟨trivial, fun m => by rw [keysFrom, if_neg (by rw [List.length_drop]; omega)]⟩
  rename_i c
  have c : ¬ i9.val < i10.val := c
  have room : 1876 * flag.val + 48 * depth.val ≤ b.val.length - (a.val + 2) := by omega
  step as ⟨i11, h11⟩
  step as ⟨fr, hfr⟩
  refine spec_bind (Proof.Trees.keyed_spec st.plan rank hs.2.2.2.2 hr.le) fun view hv => ?_
  step as ⟨i13, h13⟩
  step as ⟨s, hs1, hs2⟩
  step as ⟨i14, h14⟩
  step as ⟨s1, hs3, hs4⟩
  obtain ⟨c, r, ec, hc⟩ := as_chunks_spec 48#usize (by simp) s1
  rw [ec]
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Proof.Locks.from_path_spec L D hL hD st root run _ s c hs) fun o ho => ?_
  have es : s.val = (b.val.drop (a.val + 2)).take (1876 * flag.val) := by
    rw [hs1, List.slice, h13, show fr.val - (a.val + 2) = 1876 * flag.val by omega]
  have ep : c.val.map dig = (List.range depth.val).map fun j =>
      digAt (nats (b.val.drop (a.val + 2))) (1876 * flag.val + 48 * j) := by
    refine chunks _ _ _ (by rw [List.length_drop]; omega) _ (hc.trans ?_)
    rw [show s1.val.length / (48#usize : Usize).val = depth.val by
      rw [show s1.val.length = s1.length from rfl, hs4]; simp; omega]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    simp only [hs3, List.slice, List.drop_take, List.take_take, List.drop_drop, show (48#usize : Usize).val = 48 by simp]
    congr 1
    · omega
    · congr 1; omega
  rw [usize_cast_u64, hv, es, ep] at ho
  have key : ∀ m, keysFrom L D st (dig root) (dig run) (m + 1) rank.val (flag :: depth :: b.val.drop (a.val + 2)) =
      (o.map (·.map keyView)).bind fun k => (keysFrom L D st (dig root) (dig run) m (rank.val + 1)
        (b.val.drop (fr.val + path.val))).map (k :: ·) := fun m => by
    rw [keysFrom, if_pos ⟨f1, by rw [List.length_drop]; omega⟩, ho, List.drop_drop,
      show a.val + 2 + (1876 * flag.val + 48 * depth.val) = fr.val + path.val by omega]
  rcases o with _ | k
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact .inl ⟨trivial, key⟩
  · simp only [branch_some, bind_tc_ok]
    step as ⟨e, he⟩
    exact .inr ⟨k, e, rfl, by omega, fun m => by rw [key, he]; rfl⟩

theorem decode_keys_spec [chain_prepared.Ext] (hw : Wide) (hL : LocksAre L) (hD : DigestsAre D) (hs : SetupOk st)
    (root run : Array U8 48#usize) (b : Slice U8) : posts.decode_keys st root run b ⦃ r =>
      r.map (fun v => v.val.map (·.map keyView)) = keysFrom L D st (dig root) (dig run) st.plan.count.val 0 b.val ⦄ := by
  have hc := (plan_sizes hs.2.2.2.2).2.2.2
  have big := usize_big
  set all := keysFrom L D st (dig root) (dig run) st.plan.count.val 0 b.val with hall
  set I : ℕ → alloc.vec.Vec (Option varve_keys.key.Key) × Usize × Bool → Prop := fun k x => x.1.val.length ≤ k ∧
    (x.2.2 = true → x.2.1.val ≤ b.val.length ∧ all = (keysFrom L D st (dig root) (dig run) (st.plan.count.val - k) k
      (b.val.drop x.2.1.val)).map (x.1.val.map (·.map keyView) ++ ·)) ∧ (x.2.2 = false → all = none) with hI
  unfold posts.decode_keys
  refine spec_bind (?_ : _ ⦃ x => I st.plan.count.val x ⦄) ?_
  · unfold posts.decode_keys_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp, fun _ => ⟨by simp, by simp [hall]⟩, by simp⟩ ?_ ?_
    · rintro i it it' ⟨keys, a, valid⟩ hi e ⟨k1, k2, k3⟩
      dsimp only at k1 k2 k3 ⊢
      unfold posts.decode_keys_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      rcases valid with _ | _
      · simp only [Bool.false_eq_true, if_false, spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simp, k3⟩
      obtain ⟨k2, k4⟩ := k2 rfl
      simp only [if_true]
      obtain ⟨m, hm⟩ : ∃ m, st.plan.count.val - i.val = m + 1 := ⟨st.plan.count.val - i.val - 1, by omega⟩
      rw [hm] at k4
      refine spec_bind (decode_key_spec hw hL hD hs root run b a i k2 hi) ?_
      rintro o (⟨rfl, h⟩ | ⟨k, e', rfl, h1, h⟩)
      · simp only [spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simp, fun _ => by rw [k4, h]; rfl⟩
      · simp only [uncurry_apply_pair]
        step as ⟨v, hv⟩
        refine ⟨(v, e', true), rfl, by simp only [hv, List.length_append, List.length_singleton]; omega,
          fun _ => ⟨h1, ?_⟩, by simp⟩
        rw [k4, h, show st.plan.count.val - (i.val + 1) = m by omega, Option.map_map, hv]
        congr 1; funext l; simp
    · rintro it it' ⟨keys, a, valid⟩ e h
      dsimp only
      unfold posts.decode_keys_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  rintro ⟨keys, a, valid⟩ ⟨-, k2, k3⟩
  dsimp only at k2 k3
  simp only [uncurry_apply_pair]
  rcases valid with _ | _
  · simp only [Bool.false_eq_true, if_false, spec_ok]
    exact (k3 rfl).symm
  obtain ⟨k2, k4⟩ := k2 rfl
  rw [Nat.sub_self, keysFrom] at k4
  simp only [if_true]
  split
  · rename_i c
    have c : a.val = b.val.length := by rw [c]; simp
    rw [spec_ok, k4, if_pos (List.drop_of_length_le c.ge)]; simp
  · rename_i c
    have c : a.val ≠ b.val.length := fun h => c (UScalar.eq_of_val_eq (by simpa using h))
    rw [spec_ok, k4, if_neg (by rw [List.drop_eq_nil_iff]; omega)]; rfl

/-! ## Writing -/

/-- The bytes of one key. -/
def keyBytes (k : Option varve_keys.key.Key) (path : List Spec.Dig) : List ℕ :=
  [if k.isSome then 1 else 0, path.length % 256] ++ leafBytes k ++ path.flatMap bytesOf

/-- A key has the lengths of its kind. -/
def Shaped (k : Option varve_keys.key.Key) : Prop :=
  ∀ x ∈ k, x.ek.length = 1568 ∧ x.offset.length = 205 ∧ ∀ y ∈ x.offset.val, y.val < 3329

theorem leaf_length {k} (h : Shaped k) : (leafBytes k).length = 1876 * if k.isSome then 1 else 0 := by
  rcases k with _ | x
  · rfl
  · obtain ⟨h1, h2, -⟩ := h x rfl
    simp only [leafBytes, List.length_append, nats_length, Proof.pack12_length, show x.ek.val.length = 1568 from h1,
      show x.offset.val.length = 205 from h2]
    rfl

theorem keyBytes_le {k path} (h : Shaped k) (hp : path.length ≤ 16) : (keyBytes k path).length ≤ 2647 := by
  simp only [keyBytes, List.length_append, leaf_length h, flat_length, List.length_cons, List.length_nil]
  split <;> omega

theorem encode_key_spec [chain_prepared.Ext] (out : alloc.vec.Vec U8) (k) (path : Slice (Array U8 48#usize)) (hk : Shaped k)
    (hp : path.val.length ≤ 16) (ho : out.val.length + 2647 ≤ Usize.max) :
    posts.encode_key out k path ⦃ r => nats r.val = nats out.val ++ keyBytes k (path.val.map dig) ⦄ := by
  have hl := leaf_length hk
  unfold posts.encode_key posts.encode_key_loop
  simp only [lift, bind_tc_ok]
  step as ⟨o1, h1⟩
  step as ⟨o2, h2⟩
  · simp only [h1, List.length_append, List.length_singleton]; omega
  refine spec_bind (Proof.Locks.leaf_spec k fun x hx => ⟨(hk x hx).1, (hk x hx).2.1, fun y hy =>
    ((hk x hx).2.2 y hy).trans (by norm_num)⟩) fun v hv => ?_
  have hv : nats v.val = leafBytes k := by rw [hv]; cases k <;> rfl
  have lv : v.val.length ≤ 1876 := by rw [← nats_length, hv, hl]; split <;> omega
  have l2 : o2.val.length = out.val.length + 2 := by simp [h2, h1]
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun o3 h3 => ?_
  refine index_loop _ (fun j (x : alloc.vec.Vec U8) => nats x.val = nats o3.val ++ ((path.val.take j).map dig).flatMap bytesOf)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi' : i.val < path.val.length := by simpa using hi
    unfold posts.encode_key_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    have lx := congrArg List.length h
    simp only [List.length_append, nats_length, flat_length, List.length_map, List.length_take, h3, deref_val] at lx
    refine spec_bind (extend_spec _ _ (by rw [to_slice_val]; simp only [a.property]; scalar_tac)) fun y hy => ?_
    refine ⟨y, rfl, ?_⟩
    rw [hy, nats_append, h, List.take_succ_eq_append_getElem hi', ← ha, to_slice_val, ← bytesOf_dig]; simp
  · intro it it' x e h
    unfold posts.encode_key_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨x, rfl, ?_⟩
    rw [h, List.take_of_length_le (by simp), h3, nats_append, deref_val, hv, h2, h1, keyBytes]
    cases k <;> simp [nats, core.convert.num.FromU8Bool.from, UScalar.cast_val_eq]

section Made
variable {ks : varve_keys.key.Keys} (hs : SetupOk st) (hk : KeysMade L D st ks)

/-- The path of the key of this rank. -/
abbrev pathOf (ks : varve_keys.key.Keys) (rank : ℕ) : List Spec.Dig :=
  siblings (ks.tree.val.map dig) (ks.tree.length / 2 + rank)

include hk in
theorem tree_length : ks.tree.val.length = 2 * widthOf st.plan.count.val := by
  have := congrArg List.length hk.2.2.2
  simpa [nodesOf, show ks.keys.val.length = _ from hk.2.1] using this

include hk in
theorem shaped {rank : ℕ} {k} (h : ks.keys.val[rank]? = some k) : Shaped k := fun x hx =>
  let ⟨_, _, _, a, _, b, c⟩ := hk.2.2.1 rank x (by rw [h]; exact hx)
  ⟨a, b, c⟩

include hs hk in
theorem path_le {rank} (h : rank < st.plan.count.val) : (pathOf ks rank).length ≤ 16 := by
  have hc := (plan_sizes hs.2.2.2.2).2.2.2
  have w : widthOf st.plan.count.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by norm_num) ((Nat.clog_le_iff_le_pow (by norm_num)).2 hc)
  have := tree_length hk
  rw [Proof.Trees.siblings_length]
  have := Proof.Trees.le_widthOf st.plan.count.val
  exact (Nat.log_lt_of_lt_pow' (by norm_num)
    (show ks.tree.length / 2 + rank < 2 ^ 16 by simp only [alloc.vec.Vec.length]; omega)).le

include hs hk in
theorem key_reads {rank : ℕ} {k} (h : ks.keys.val[rank]? = some k) (leaf : List U8) (hl : nats leaf = leafBytes k) :
    keyOf L D st (L.keysRoot (dig st.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0)) (dig ks.run)
      (st.plan.first.val + rank * st.plan.every.val) leaf (pathOf ks rank) = some (k.map keyView) := by
  have hn : ks.keys.val.length = st.plan.count.val := hk.2.1
  have hr : rank < st.plan.count.val := hn ▸ (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨-, -, l1, l2, -⟩ := Proof.layout st.plan hs.2.2.2.2
  have er := (l1 _ rank).2 ⟨hr, rfl⟩
  have lt := tree_length hk
  obtain ⟨-, -, h3, h4⟩ := id hk
  set leaves := (List.range ks.keys.length).map fun rank =>
    L.keyLeaf (dig ks.run) (st.plan.first.val + rank * st.plan.every.val) (leafBytes (ks.keys.val.getD rank none))
  have ll : leaves.length = st.plan.count.val := by simp [leaves, hn]
  have wl := Proof.Trees.le_widthOf leaves.length
  have w1 := Proof.Trees.widthOf_pos leaves.length
  have hc := (Proof.paths D.node leaves rank (by omega)).2.1
  have el : leaves.getD rank 0 = L.keyLeaf (dig ks.run) (st.plan.first.val + rank * st.plan.every.val) (nats leaf) := by
    rw [List.getD_eq_getElem _ _ (by omega), hl]
    simp [leaves, List.getD_eq_getElem?_getD, h]
  rw [el, ← Proof.Trees.nodesOf_getD _ _ (by omega), ← h4, ll] at hc
  rw [keyOf, if_pos (l2 _ _ er).2, er]
  simp only [pathOf, alloc.vec.Vec.length, lt, Nat.mul_div_cancel_left _ Nat.two_pos, hc, Option.bind_some, if_true]
  rcases k with _ | x
  · rw [if_pos (List.map_eq_nil_iff.1 hl)]; rfl
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := h3 rank x (by rw [h]; rfl)
  have e3 : (nats x.ek.val).length = 1568 := by rw [nats_length]; exact e3
  have t1 : nats (leaf.take 1568) = nats x.ek.val := by
    rw [show nats (leaf.take 1568) = (nats leaf).take 1568 from List.map_take, hl, leafBytes, List.take_left' e3]
  have t2 : nats (leaf.drop 1568) = pack12 (nats x.offset.val) := by
    rw [show nats (leaf.drop 1568) = (nats leaf).drop 1568 from List.map_drop, hl, leafBytes, List.drop_left' e3]
  have ln : 1568 ≤ leaf.length := by rw [← nats_length, hl, leafBytes, List.length_append]; omega
  have u := Proof.unpack12_pack12 (nats x.offset.val) fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact e6 z hz
  rw [nats_length, show x.offset.val.length = 205 from e5] at u
  rw [if_neg (by rintro rfl; simp at ln), t1, if_pos ⟨ln, e4⟩, t2, u]
  simp only [Option.map_some, keyView, e0, e1, e2, Proof.Locks.nats_dig]

include hs hk in
theorem reads_back (m : ℕ) : ∀ rank (b : List U8), rank + m = st.plan.count.val →
    nats b = ((ks.keys.val.drop rank).zipIdx rank).flatMap (fun x => keyBytes x.1 (pathOf ks x.2)) →
    keysFrom L D st (L.keysRoot (dig st.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0)) (dig ks.run) m rank b =
      some ((ks.keys.val.drop rank).map (·.map keyView)) := by
  have hn : ks.keys.val.length = st.plan.count.val := hk.2.1
  induction m with
  | zero =>
    intro rank b h e
    rw [List.drop_of_length_le (by omega)] at e ⊢
    rw [keysFrom, if_pos (List.map_eq_nil_iff.1 e)]; rfl
  | succ m ih =>
    intro rank b h e
    have hr : rank < ks.keys.val.length := by omega
    have hx := List.getElem?_eq_getElem hr
    rw [List.drop_eq_getElem_cons hr] at e ⊢
    generalize ks.keys.val[rank] = k at e hx ⊢
    have ll := leaf_length (shaped hk hx)
    have pl := path_le hs hk (show rank < _ by omega)
    rw [List.zipIdx_cons, List.flatMap_cons, keyBytes] at e
    simp only [List.cons_append, List.nil_append, List.append_assoc] at e
    obtain ⟨flag, b1, rfl, ef, e⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨depth, b, rfl, ed, e⟩ := List.map_eq_cons_iff.1 e
    rw [← ef] at ll
    rw [Nat.mod_eq_of_lt (by omega)] at ed
    replace e : nats b = _ := e
    have lb := congrArg List.length e
    rw [nats_length, List.length_append, List.length_append, ll, flat_length, ← ed] at lb
    have t1 : nats (b.take (1876 * flag.val)) = leafBytes k := by
      rw [show nats (b.take _) = (nats b).take _ from List.map_take, e, List.take_left' ll]
    have t2 : ((List.range depth.val).map fun i => digAt (nats b) (1876 * flag.val + 48 * i)) = pathOf ks rank := by
      apply List.ext_getElem (by simpa using ed)
      intro j _ hj
      funext i
      rw [List.getElem_map, List.getElem_range, digAt, e, List.getD_append_right _ _ _ _ (by omega), ll,
        show 1876 * flag.val + 48 * j + i.val - 1876 * flag.val = 48 * j + i.val by omega, flat_getD _ _ _ hj]
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    rw [keysFrom, if_pos ⟨by rw [ef]; split <;> omega, by omega⟩, t2, key_reads hs hk hx _ t1, Option.bind_some,
      ih (rank + 1) _ (by omega)]
    · rfl
    · rw [show nats (b.drop _) = (nats b).drop _ from List.map_drop, e, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, ll, flat_length, ed])]

include hs hk in
theorem encode_keys_spec [chain_prepared.Ext] (hw : Wide) : posts.encode_keys ks ⦃ v => nats v.val = keysBytes ks ∧
    v.length ≤ st.plan.count.val * 2647 ∧
    keysFrom L D st (L.keysRoot (dig st.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0)) (dig ks.run)
      st.plan.count.val 0 v.val = some (ks.keys.val.map (·.map keyView)) ⦄ := by
  unfold Wide at hw
  have hn : ks.keys.val.length = st.plan.count.val := hk.2.1
  have hc := (plan_sizes hs.2.2.2.2).2.2.2
  have lt := tree_length hk
  have wl := Proof.Trees.le_widthOf st.plan.count.val
  unfold posts.encode_keys posts.encode_keys_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec U8) => x.val.length ≤ j * 2647 ∧
    nats x.val = (ks.keys.val.zipIdx.take j).flatMap fun y => keyBytes y.1 (pathOf ks y.2)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi' : i.val < ks.keys.val.length := by simpa using hi
    unfold posts.encode_keys_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨k, hk'⟩
    refine spec_bind (Proof.Locks.keys_path_spec ks i (by simp only [alloc.vec.Vec.length]; omega)
      (by simp only [alloc.vec.Vec.length]; omega)) fun p hp => ?_
    rw [if_pos hi'] at hp
    have sk : Shaped k := shaped hk (by rw [hk', List.getElem?_eq_getElem hi'])
    have pl := path_le hs hk (show i.val < _ by omega)
    have pl' : p.val.length ≤ 16 := by rw [← List.length_map dig, hp]; exact pl
    refine spec_bind (encode_key_spec x k _ sk (by rwa [deref_val]) (by omega)) fun y hy => ?_
    rw [deref_val, hp] at hy
    have := keyBytes_le sk pl
    have ly := congrArg List.length hy
    rw [List.length_append, nats_length, nats_length] at ly
    refine ⟨y, rfl, by unfold pathOf at this; omega, ?_⟩
    rw [hy, h2, List.take_succ_eq_append_getElem (by simpa using hi'), List.flatMap_append, List.flatMap_singleton,
      List.getElem_zipIdx, hk', Nat.zero_add]
  · rintro it it' x e ⟨h1, h2⟩
    unfold posts.encode_keys_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact ⟨x, rfl, h2, by simpa [hn] using h1, reads_back hs hk _ 0 _ (by omega) h2⟩

end Made
end Keys
open Keys

theorem keys_claim [chain_prepared.Ext] : Keys := fun hw _ _ _ hL hD hs =>
  ⟨max_keys_spec hw hs, decode_keys_spec hw hL hD hs, fun _ hk => encode_keys_spec hs hk hw⟩

end Refine.ChainBoard.Proof
