import Refine.GlazeEngine.Proof.PadCoin
/-! # src/pads.rs and the name of a pool -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs draws Runs)
open Refine.Mldsa (read)
open _root_.Glaze.Game.OnEngine (coinAt)

theorem named (l : String) (h : l ∈ ["glaze/pool-id", "glaze/engine-pair", "glaze/pads", "glaze/engine-coins"]) : Glaze.Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem draws_add {α : Type} (draw : ℕ → Option (α × ℕ)) (n m i : ℕ) :
    draws draw (n + m) i = draws draw n i >>= fun p => (draws draw m p.2).map fun q => (p.1 ++ q.1, q.2) := by
  induction m with
  | zero => cases h : draws draw n i <;> simp [draws, h]
  | succ m ih =>
    rw [← Nat.add_assoc, draws, ih]
    cases draws draw n i with
    | none => rfl
    | some p =>
      simp only [draws, Option.bind_eq_bind, Option.bind_some]
      cases draws draw m p.2 with
      | none => rfl
      | some q => cases h : draw q.2 <;> simp [h]
theorem draws_mul {α : Type} (draw : ℕ → Option (α × ℕ)) (m n i : ℕ) :
    draws draw (m * n) i = (draws (draws draw m) n i).map fun p => (p.1.flatten, p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, draws_add, ih, draws]
    cases draws (draws draw m) n i with
    | none => rfl
    | some p => cases h : draws draw m p.2 <;> simp [h]
theorem flatten_at : ∀ (L : List (List Fp)), (∀ x ∈ L, x.length = 23) → ∀ k < L.length, ∀ v < 23, L.flatten.getD (23 * k + v) 0 = (L[k]!).getD (23 * 0 + v) 0
  | a :: L, h, 0, _, v, hv => by
    rw [List.flatten_cons, List.getD_append _ _ _ _ (by rw [h a (.head _)]; omega)]; rfl
  | a :: L, h, k + 1, hk, v, hv => by
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [h a (.head _)]; omega), h a (.head _),
      show 23 * (k + 1) + v - 23 = 23 * k + v by omega, flatten_at L (fun x m => h x (.tail _ m)) k (by simpa using hk) v hv]; rfl
theorem coinAt_flatten {L : List (List Fp)} (h : ∀ x ∈ L, x.length = 23) {k} (hk : k < L.length) : coinAt L.flatten k = coinAt L[k]! 0 := by
  have e := flatten_at L h k hk
  simp only [coinAt, e 0 (by omega), fun j : Fin 4 => e (1 + j) (by omega), fun l : Fin 3 => e (5 + l) (by omega),
    fun l : Fin 3 => e (8 + l) (by omega), fun (j : Fin 4) (l : Fin 3) => e (11 + 3 * j + l) (by omega)]
/-- A fold that skips one place adds the values of the others. -/
theorem fold_skip {M : Type} [AddCommMonoid M] (G : ℕ → Option M) (own : ℕ) : ∀ (l : List ℕ) (u : M),
    l.foldlM (fun t i => if i = own then some t else (G i).map (t + ·)) u = ((l.filter (· ≠ own)).mapM G).map (u + ·.sum)
  | [], u => by simp
  | i :: l, u => by
    rw [List.foldlM_cons]
    by_cases c : i = own
    · rw [if_pos c, List.filter_cons_of_neg (by simpa)]; exact fold_skip G own l u
    · rw [if_neg c, List.filter_cons_of_pos (by simpa), List.mapM_cons]
      cases G i with
      | none => rfl
      | some x =>
        refine (fold_skip G own l (u + x)).trans ?_
        cases (l.filter (· ≠ own)).mapM G <;> simp [add_assoc]
theorem erase_at {l : List ℕ} (nd : l.Nodup) {own} (ho : own < l.length) :
    l.erase l[own]! = ((List.range' 0 l.length).filter (· ≠ own)).map (l[·]!) := by
  have e : l = (List.range' 0 l.length).map (l[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
  rw [nd.erase_eq_filter]
  conv_lhs => rw [e, List.filter_map]
  refine congrArg _ (List.filter_congr fun i hi => ?_)
  have hi : i < l.length := by simpa using hi
  rw [← e]
  simp [hi, ho, nd.getElem_inj_iff, bne, beq_eq_decide]
/-- The piece of 32 bytes at a place. -/
theorem piece_spec (keys : Slice U8) {i a b : Usize} (ha : a.val = 32 * i.val) (hb : b.val = 32 * (i.val + 1)) (room : b.val ≤ keys.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) keys ⟨a, b⟩ ⦃ s =>
      bytes s.val = ((bytes keys.val).drop (32 * i.val)).take 32 ∧ s.length = 32 ⦄ := by
  step as ⟨s, hs, hl⟩
  refine ⟨?_, by omega⟩
  rw [hs, List.slice, ha, hb, show 32 * (i.val + 1) - 32 * i.val = 32 by omega]
  simp [bytes, List.map_take, List.map_drop]

variable [X : glaze_engine.Ext]
theorem pad_pair_runs {coins : Slice glaze.session.Coin} {n u} (hc : CoinsAre coins.val n u) (key : Slice U8) (hk : key.length = 32)
    (me other : Usize) (id sid) : Runs (pads.pad_pair coins key me other id sid)
      (padOf cshake (bytes key.val) (bytes id.val) (bytes sid.val) me.val other.val n)
      fun v y => CoinsAre v.val n (u + if me.val < other.val then y else -y) := by
  obtain ⟨len, hc⟩ := coins_iff.1 hc
  unfold pads.pad_pair
  refine Runs.step (spec_mono (P₀ := fun p => p.1.val = min me.val other.val ∧ p.2.val = max me.val other.val) ?_ ?_)
  · split <;> simp only [spec_ok] <;> scalar_tac
  rintro ⟨lo, hi⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (Glaze.draw_new_spec (named _ (by simp)) _ (by simp [hk])) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, e1, e2] at hd
  rw [padOf, show Glaze.drawF = fun f n i => draws (oneF f) n i from rfl]
  dsimp only
  rw [draws_mul, Option.map_map]
  generalize stream cshake "glaze/pads" _ = f at hd ⊢
  let add := decide (me < other)
  have main : Runs (pads.pad_pair_loop ⟨0#usize, coins.len⟩ coins me other d) (draws (draws (oneF f) 23) coins.len.val 0) fun r y =>
      y.1.length = n ∧ (∀ x ∈ y.1, x.length = 23) ∧ r.val.length = n ∧
        ∀ k (h : k < r.val.length), Words r.val[k] (u k + signed add (coinAt y.1[k]! 0)) := by
    unfold pads.pad_pair_loop
    refine Runs.draws_loop _ _ (fun xs j s => Mldsa.Gives s.2 f j ∧ (∀ x ∈ xs, x.length = 23) ∧ s.1.val.length = n ∧
      ∀ k (h : k < s.1.val.length), Words s.1.val[k] (u k + if k < xs.length then signed add (coinAt xs[k]! 0) else 0)) _ _ _ 0
      ⟨hd, nofun, len, fun k h => by simpa using hc k h⟩ ?_ ?_
    · rintro k it it' ⟨s, d'⟩ xs j hk e lx ⟨h1, h2, h3, h4⟩
      have hk : k.val < s.val.length := by rw [h3, ← len]; simpa using hk
      simp only [pads.pad_pair_loop.body, e, bind_tc_ok]
      dsimp only at h1 h3 h4
      refine Runs.step (spec_mono (Slice.index_mut_usize_spec s k hk) ?_)
      rintro ⟨c, back⟩ ⟨ec, eb⟩
      simp only [Std.uncurry_apply_pair]
      have old := h4 k hk
      rw [if_neg (by omega), add_zero, ← ec] at old
      rw [← Option.map_id' (x := draws (oneF f) 23 j)]
      refine Runs.map (pad_coin_runs old d' h1 add) ?_
      rintro ⟨c', d''⟩ ⟨ys, j'⟩ drawn ⟨g, new⟩
      refine (spec_ok _).2 ⟨_, rfl, g, ?_, by simpa [eb] using h3, fun i h => ?_⟩
      · exact List.forall_mem_append.2 ⟨h2, List.forall_mem_singleton.2 (Glaze.draws_length drawn)⟩
      · simp only [eb, Slice.set_val_eq, List.getElem_set, List.length_append, List.length_singleton]
        split
        · rename_i same; subst same
          rw [if_pos (by omega), getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_singleton]
          exact new
        · have := h4 i (by simpa [eb] using h)
          by_cases c : i < xs.length
          · rwa [if_pos (by omega), getElem!_pos (xs ++ _) _ (by simp; omega), List.getElem_append_left c, ← getElem!_pos xs i c,
              ← if_pos (c := i < xs.length) c (e := 0) (t := signed add _)]
          · rw [if_neg c] at this; rwa [if_neg (by omega)]
    · rintro it it' ⟨s, d'⟩ xs j e lx ⟨h1, h2, h3, h4⟩
      have lx : xs.length = n := by simpa [len] using lx
      dsimp only at h3 h4
      simp only [pads.pad_pair_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lx, h2, h3, fun k h => by have := h4 k h; rwa [if_pos (by omega)] at this⟩
  rw [show coins.len.val = n by simpa using len] at main
  cases e : draws (draws (oneF f) 23) n 0 <;> rw [e] at main
  · exact main
  refine spec_mono main fun r ⟨h1, h2, h3, h4⟩ => coins_iff.2 ⟨h3, fun k h => ?_⟩
  have := h4 k h
  rw [← coinAt_flatten h2 (by omega)] at this
  convert this using 1
  by_cases c : me.val < other.val <;> simp [signed, add, c]
variable (w : Wide)
include w
theorem pool_id_spec (d : Std.Array U8 64#usize) : pool.pool_id d ⦃ x => bytes x.val = poolId cshake (bytes d.val) ⦄ := by
  unfold pool.pool_id
  simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp)) fun s hs => ?_
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hs
  step with Glaze.key_spec s hs as ⟨k, _, hk, _⟩
  exact hk
omit w in
/-- A write of 32 bytes at place i leaves the other places. -/
theorem put_piece (v t : Bytes) {i n : ℕ} (lv : v.length = 32 * n) (lt : t.length = 32) (hi : i < n) (k : ℕ) :
    ((v.take (32 * i) ++ t ++ v.drop (32 * (i + 1))).drop (32 * k)).take 32 = if k = i then t else (v.drop (32 * k)).take 32 := by
  have front : (v.take (32 * i)).length = 32 * i := by rw [List.length_take]; omega
  split
  · subst k; rw [List.append_assoc, List.drop_left' front, List.take_left' lt]
  rcases Nat.lt_or_gt_of_ne ‹_› with c | c
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
      List.drop_take, List.take_take, min_eq_left (by omega)]
  · rw [List.drop_append, List.drop_of_length_le (by rw [List.length_append]; omega), List.nil_append, List.drop_drop, List.length_append]
    congr 2; omega
/-- The keys by place: the key with each other member, and zeros at the own place. -/
def ByPlace (b : Bytes) (set : List ℕ) (own : ℕ) (pairs : List Bytes) : Prop :=
  b.length = 32 * set.length ∧ ∀ k < set.length, (b.drop (32 * k)).take 32 = if k = own then .replicate 32 0 else pairs[set[k]!]!
theorem by_place_spec (pairs : Slice (Std.Array U8 32#usize)) (set : Slice Usize) (own : Usize) (few : set.length ≤ 128)
    (h : ∀ j ∈ set.val, j.val < pairs.length) :
    pads.by_place pairs set own ⦃ v => ByPlace (bytes v.val) (nats set.val) own.val (strs pairs.val) ⦄ := by
  have big := usize_big; have key := pair_key
  have ln : (nats set.val).length = set.length := by simp [nats]
  unfold pads.by_place pads.by_place_loop
  step as ⟨m, hm⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => v.val.length = 32 * set.length ∧ ∀ k < set.length, ((bytes v.val).drop (32 * k)).take 32 =
    if i ≤ k ∨ k = own.val then .replicate 32 0 else (strs pairs.val)[(nats set.val)[k]!]!) _ _ _ _ (by simp)
    ⟨by simp [hz.1, hm, key], fun k hk => ?_⟩ ?_ ?_
  · rw [if_pos (.inl (by simp)), hz.1, hm, key, bytes, List.map_replicate, List.drop_replicate, List.take_replicate,
      min_eq_left (by simp only [Slice.len_val]; omega)]; rfl
  · rintro i it it' v hi e ⟨lv, hv⟩
    have hi : i.val < set.val.length := by simpa using hi
    simp only [pads.by_place_loop.body, e, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair]
    split
    swap
    · rename_i c
      have : i.val = own.val := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, lv, fun k hk => (hv k hk).trans (if_congr (by omega) rfl rfl)⟩
    rename_i c
    have ne : i.val ≠ own.val := by simpa using c
    step as ⟨a, ha⟩; step as ⟨j, hj⟩; step as ⟨b, hb⟩
    rw [key] at ha hb
    obtain ⟨u, back, eu, lu, hback⟩ := block_mut v (a := a) (b := b) (by omega) (by simp only [Slice.length] at lv; omega)
    simp only [eu, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    have lt := h x (hx ▸ List.getElem_mem hi)
    step as ⟨y, hy⟩
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨t, ht⟩
    have lt' : t.val.length = 32 := by simp [ht]
    refine ⟨_, rfl, by rw [hback t lt']; simp only [Slice.length] at lv ⊢; simp [lt']; omega, fun k hk => ?_⟩
    have := put_piece (bytes v.val) (bytes t.val) (n := set.length) (by rw [bytes_length, lv]) (by rw [bytes_length, lt']) hi k
    rw [hback t lt', ha, hb, hj]
    simp only [bytes, List.map_append, List.map_take, List.map_drop] at this ⊢
    rw [this]
    split
    · subst k
      rw [if_neg (by omega), getElem!_pos (nats set.val) _ (by simpa [nats]), show (nats set.val)[i.val]'(by simpa [nats]) = x.val by simp [nats, hx],
        Glaze.strs_index _ _ lt, ht, hy]
      simp [bytes]
    · exact (hv k hk).trans (if_congr (by omega) rfl rfl)
  · rintro it it' v e ⟨lv, hv⟩
    simp only [pads.by_place_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by rw [bytes_length, lv, ln], fun k hk => (hv k (ln ▸ hk)).trans (if_congr ?_ rfl rfl)⟩
    rw [ln] at hk; simp only [Slice.len_val]; omega
theorem engine_keys_spec (keys : Slice U8) (own : Usize) {n : ℕ} (few : n ≤ 128) (len : keys.length = 32 * n) :
    pads.engine_keys keys own ⦃ v => v.val.length = 32 * n ∧ ∀ j < n, j ≠ own.val → ((bytes v.val).drop (32 * j)).take 32 =
      read (stream cshake "glaze/engine-pair" [((bytes keys.val).drop (32 * j)).take 32]) 0 32 ⦄ := by
  have big := usize_big; have key := pair_key
  unfold pads.engine_keys pads.engine_keys_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  step as ⟨m, hm⟩
  have hm : m.val = n := by rw [hm, key, Slice.len_val, len]; omega
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => v.val.length = 32 * n ∧ ∀ j < i, j ≠ own.val → ((bytes v.val).drop (32 * j)).take 32 =
    read (stream cshake "glaze/engine-pair" [((bytes keys.val).drop (32 * j)).take 32]) 0 32) _ _ _ _ (by simp) ⟨by simp [hz.1, len], nofun⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lv, hv⟩
    simp only [pads.engine_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap
    · rename_i c
      have : i.val = own.val := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, lv, fun j hj ne => hv j (by omega) ne⟩
    step as ⟨a, ha⟩; step as ⟨j, hj⟩; step as ⟨b, hb⟩
    rw [key] at ha hb
    refine spec_bind (piece_spec keys (i := i) ha (by omega) (by omega)) fun s ⟨hs, ls⟩ => ?_
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp [ls])) fun d hd => ?_
    simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, hs] at hd
    obtain ⟨u, back, eu, lu, hback⟩ := block_mut v (a := a) (b := b) (by omega) (by omega)
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, eu, bind_tc_ok, Std.uncurry_apply_pair]
    step with Glaze.fill_spec d u hd as ⟨_, t, lt, ht, _⟩
    have lu : u.length = 32 := lu
    rw [lu] at lt ht
    have front : (bytes (v.val.take a.val)).length = 32 * i.val := by rw [bytes_length, List.length_take]; omega
    refine ⟨_, rfl, by rw [hback t lt]; simp [show t.val.length = 32 from lt]; omega, fun k hk ne => ?_⟩
    rw [hback t lt, bytes_append, bytes_append, List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [← hv k c ne, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      simp only [bytes, List.map_take, List.drop_take, List.take_take]
      rw [min_eq_left (by omega)]
    · rw [List.drop_left' front, List.take_left' (by rw [bytes_length]; exact lt), ht]
  · rintro it it' v e h
    simp only [pads.engine_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
/-- pad adds the pads of all pairs, and it ends just if their draws end. -/
theorem pad_runs {coins : Slice glaze.session.Coin} {n u} (hc : CoinsAre coins.val n u) {keys : Slice U8} {own : Usize}
    {set : Slice Usize} {pairs : List Bytes} (up : (nats set.val).IsChain (· < ·)) (few : set.length ≤ 128) (ho : own.val < set.length)
    (hk : ByPlace (bytes keys.val) (nats set.val) own.val pairs) (id sid) :
    let i := (nats set.val)[own.val]!
    Glaze.Runs (pads.pad coins keys own set id sid) (((nats set.val).erase i).mapM fun j => (fun y => if i < j then y else -y) <$>
      padOf cshake pairs[j]! (bytes id.val) (bytes sid.val) i j n) fun v x => CoinsAre v.val n (u + x.sum) := by
  intro i
  have big := usize_big; have key := pair_key
  have ln : (nats set.val).length = set.len.val := by simp [nats]
  have lk : keys.length = 32 * set.length := by
    rw [Slice.length, ← bytes_length, hk.1, ln]; simp
  let G (k : ℕ) := (fun y => if i < (nats set.val)[k]! then y else -y) <$>
    padOf cshake pairs[(nats set.val)[k]!]! (bytes id.val) (bytes sid.val) i (nats set.val)[k]! n
  have main : Runs (pads.pad coins keys own set id sid) ((List.range' (0#usize).val (set.len.val - (0#usize).val)).foldlM
      (fun t k => if k = own.val then some t else (G k).map (t + ·)) u) fun v t => CoinsAre v.val n t := by
    unfold pads.pad pads.pad_loop
    refine Runs.index_loop _ _ (fun _ (v : Slice _) t => CoinsAre v.val n t) _ _ _ _ _ (by simp) hc ?_ ?_
    · intro k it it' v t _ lt e h
      have lt : k.val < set.val.length := by simpa using lt
      simp only [pads.pad_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      by_cases c : k = own
      · rw [if_neg (by simp [c]), if_pos (by rw [c])]; exact Runs.ok ⟨_, rfl, h⟩
      rw [if_pos (by simpa using fun z => c (UScalar.eq_of_val_eq z)), if_neg fun z => c (UScalar.eq_of_val_eq z)]
      refine Runs.step ?_; step as ⟨a, ha⟩
      refine Runs.step ?_; step as ⟨j, hj⟩
      refine Runs.step ?_; step as ⟨b, hb⟩
      rw [key] at ha hb
      refine Runs.step (spec_mono (piece_spec keys (i := k) ha (by omega) (by simp only [Slice.length] at lk ⊢; omega)) fun s ⟨hs, ls⟩ => ?_)
      refine Runs.step ?_; step as ⟨me, hme⟩
      refine Runs.step ?_; step as ⟨other, hother⟩
      have e1 : i = me.val := by simp [i, nats, hme, show own.val < set.val.length from ho]
      have e2 : (nats set.val)[k.val]! = other.val := by simp [nats, hother, lt]
      rw [hk.2 k (by simpa [nats]), if_neg fun z => c (UScalar.eq_of_val_eq z), e2] at hs
      simp only [G, e2, e1, ← hs, Option.map_eq_map, Option.map_map]
      exact Runs.map (pad_pair_runs h s ls me other id sid) fun r y _ hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · intro it it' v t e h
      simp only [pads.pad_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  rw [fold_skip] at main
  rw [erase_at ((List.isChain_iff_pairwise.1 up).imp ne_of_lt) (by simpa [nats] using ho), List.mapM_map, ln]
  change Runs _ (List.mapM G _) _
  simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at main
  generalize List.mapM G _ = o at main ⊢
  cases o <;> exact main
end Refine.GlazeEngine
