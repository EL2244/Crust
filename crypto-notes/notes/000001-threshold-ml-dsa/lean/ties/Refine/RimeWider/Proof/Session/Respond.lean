import Refine.RimeWider.Proof.Session.Tools
import Refine.AllLive.Proof.Party.Wanted
/-! # Respond -/
noncomputable section
namespace Refine.RimeWider.Session
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list slice_range vec_range vec_range_mut range_get drop_get splice_get replicate_get word_lt)
open AllLive.Tie.Steer (vec_put vec_put' rows_spec copy_spec)

open AllLive.Tie (Rises numAt)
theorem num_two (b : Bytes) (m : ℕ) (h : 2 * m + 2 ≤ b.length) : num b (2 * m) 2 = numAt b m := by
  rw [num, part, List.drop_eq_getElem_cons (i := 2 * m) (by omega), List.drop_eq_getElem_cons (i := 2 * m + 1) (by omega), numAt,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.take_succ_cons, List.take_succ_cons, List.take_zero,
    number_cons, number_cons]
  rfl
theorem wanted_eq (K : ℕ) (b : Bytes) :
    wanted K b = if Rises b K then some ((List.range (b.length / 2)).map (numAt b)) else none := by
  have e : ((List.range (b.length / 2)).map fun m => num b (2 * m) 2) = (List.range (b.length / 2)).map (numAt b) :=
    List.map_congr_left fun m hm => num_two b m (by have := List.mem_range.1 hm; omega)
  unfold wanted
  dsimp only
  rw [e]
  refine if_congr ?_ rfl rfl
  unfold Rises
  by_cases c2 : b.length = 2
  · simp [c2, List.range_succ]
  by_cases c4 : b.length = 4
  · simp [c4, List.range_succ]; omega
  · simp [c2, c4]
variable [rime_wider.Ext] {φ : Fns}
theorem wanted_spec (req : Slice U8) (count : Usize) :
    party.wanted req count ⦃ o => o.map (nats ·.val) = wanted count.val (bytes req.val) ⦄ := by
  have e : party.wanted req count = all_live.party.wanted req count := by
    unfold party.wanted all_live.party.wanted party.wanted_loop all_live.party.wanted_loop party.wanted_loop.body
      all_live.party.wanted_loop.body params.ANSWERS all_live.params.ANSWERS
    rfl
  rw [e, wanted_eq]
  refine spec_mono (AllLive.Tie.wanted_spec req count) fun o ho => ?_
  cases o with
  | none => rw [if_neg ho]; rfl
  | some v => rw [if_pos ho.1, bytes_length, ← ho.2]; rfl
omit [rime_wider.Ext] in
theorem wanted_some {K : ℕ} {b : Bytes} {l : List ℕ} (h : wanted K b = some l) : l.length ≤ 2 ∧ ∀ k ∈ l, k < K := by
  unfold wanted at h
  dsimp only at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  exact ⟨by rw [List.length_map, List.length_range]; omega, c.2.2⟩
omit [rime_wider.Ext] in
/-- The nonce plus c times the share. -/
theorem answer_spec (u : party.Flagged) {f : Flagged} (hu : IsFlagged u f) (k : Usize) (hk : k.val < f.owner.ρ.K) (c : Poly) (hc : Red c)
    (h1 : ∀ j, |chal c j| ≤ 1) (z : alloc.vec.Vec Poly) (hz : z.val.length = 5) :
    party.Signer.response_loop0 ⟨0#usize, 5#usize⟩ u k c z ⦃ u' v => u' = u ∧ v.val.length = 5 ∧ AllRed v.val 5 ∧
      fqs 5 v.val = modq (f.y k.val).1 + scale (chal c) f.x ⦄ := by
  obtain ⟨n1, n2⟩ := hu.nonces.2 _ hk
  obtain ⟨s1, s2, s3⟩ := hu.share
  unfold party.Signer.response_loop0
  refine index_loop _ (fun t (s : alloc.vec.Vec Poly) => s.val.length = 5 ∧ ∀ l < t, Red s.val[l]! ∧ ∀ p : Fin (5 * 256), p.val / 256 = l →
    (((s.val[l]!).val[p.val % 256]!).val : Fq) = (modq (f.y k.val).1 + scale (chal c) f.x) p) _ _ _ z (by simp)
    ⟨hz, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' s hl e ⟨I1, I2⟩
    have hl : l.val < 5 := hl
    unfold party.Signer.response_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index u.nonces k (by rw [hu.nonces.1]; exact hk)) fun w ew => ?_
    subst ew
    refine spec_bind (vec_index _ l (by rw [n1.1]; omega)) fun a ea =>
      spec_bind (lifted_words a (ea ▸ nonce_small hu.owner.2.2 n1 n2 (by omega))) fun a1 ⟨r1, r2⟩ => spec_bind (vec_put s l (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine spec_bind (vec_put (back a1) l (by rw [hb, List.length_set]; omega)) ?_
    rintro ⟨a2, back1⟩ ⟨e2, hb1⟩
    rw [← getElem!_pos (back a1).val l.val, hb, get_set _ _ _ _ (by omega), if_pos rfl] at e2
    subst e2
    refine spec_bind (vec_index u.share l (by omega)) fun a3 e3 => spec_bind (times_challenge_spec c a3 hc h1 (e3 ▸ s2.2 _ hl))
      fun a4 ⟨t1, t2⟩ => spec_bind (add_words a2 a4 r1 t1) fun a5 ⟨f1, f2⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hb1, hb, I1], fun m hm => ?_⟩
    rw [hb1, hb, List.set_set, get_set _ _ _ _ (by omega)]
    split_ifs with d
    · refine ⟨f1, fun p hp => ?_⟩
      have := p.isLt
      rw [f2 _ (by omega), r2 _ (by omega), t2 u.share.val p (by rw [e3, hp, d]), s3, ea, Pi.add_apply, modq, ← coef_fst,
        ← n1.2 _ (by omega), co, hp, d]
    · exact I2 m (by omega)
  · rintro it it' s e ⟨I1, I2⟩
    unfold party.Signer.response_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I1, ⟨I1.ge, fun l hl => (I2 l hl).1⟩,
      funext fun p => (I2 _ (by have := p.isLt; show _ < 5; omega)).2 p rfl⟩
variable (hX : Computes φ) {x : party.Signer} {a : Signer} (h : IsKeyed φ x a)
include hX h
theorem response_spec (u : party.Flagged) {f : Flagged} (hu : IsFlagged u f) (eρ : f.owner.ρ = a.g.ρ) (k : Usize) (hk : k.val < a.g.ρ.K)
    (c : Poly) (hc : Red c) (h1 : ∀ j, |chal c j| ≤ 1) : party.Signer.response x u k c
      ⦃ v => v.val.length = 5 ∧ AllRed v.val 5 ∧ fqs 5 v.val = a.response φ f k.val (chal c) ⦄ := by
  have ⟨_, _, _, _, _, _, hK⟩ := (tame h.group.row.listed).session
  obtain ⟨ev, hq⟩ := hu.set
  have lv : u.signers.val.length = (members f.S).length := by rw [← nats_length, ev]
  generalize hM : (fun j => if j ≠ a.i then (if a.i < j then 1 else -1 : ℤ) • tens 5 (φ.H "mask" [a.key j, f.lb, le 2 k.val] 12800) 0
    else 0) = M
  unfold party.Signer.response party.Signer.response_loop1
  rw [L_val]
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v l5 => spec_bind (wiped_new_spec _ _) fun z ez =>
    spec_bind (answer_spec u hu k (eρ ▸ hk) c hc h1 z (by rw [ez, l5]; rfl)) ?_
  rintro ⟨u', z1⟩ ⟨rfl, z2, z3, z4⟩
  simp only [uncurry_apply_pair]
  refine index_loop _ (fun t (s : alloc.vec.Vec Poly) => s.val.length = 5 ∧ AllRed s.val 5 ∧
    fqs 5 s.val = fqs 5 z1.val + (((members f.S).take t).map M).sum) _ _ _ z1 (by simp) ⟨z2, z3, by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨I1, I2, I3⟩
    rw [vec_len_val, lv] at hm
    unfold party.Signer.response_loop1.body
    simp only [e, bind_tc_ok, lift, L_val, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index u'.signers m (by omega)) fun j ej => ?_
    have ej' : (members f.S)[m.val] = j.val := by
      rw [ej, getElem!_pos u'.signers.val m.val (by omega)]; simp only [← ev, nats, List.getElem_map]
    have jS : j.val ∈ f.S := mem_members.1 (ej' ▸ List.getElem_mem hm)
    have ei := h.party.1
    rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, ← add_assoc, ← I3, ej', List.map_singleton,
      List.sum_singleton, ← hM]
    dsimp only
    split
    · rename_i c0
      have c0 : j.val ≠ a.i := fun e => by scalar_tac
      have c1 : (UScalar.cast .U16 k).val = k.val := by scalar_tac
      refine spec_bind (key_spec h j (mem_parties.2 (eρ ▸ Finset.mem_Icc.1 (hq.2 jS)))) fun key ek => ?_
      step as ⟨n, en⟩
      refine spec_bind (hX.mask _ u'.label _ n (by omega)) fun w ew => ?_
      rw [Same, to_slice_val, ek, hu.label, c1, show n.val = 12800 from en] at ew
      refine spec_bind (add_mask_spec (n := 5) w.deref _ s.slice (by omega) (by rw [deref_val, ← bytes_length, ew, H_length]) I1 I2)
        fun y ⟨y1, y2, y3⟩ => (spec_ok _).2 ⟨_, rfl, y1, y2, ?_⟩
      rw [if_pos c0, ← ew, ← ei]
      simp only [deref_val, decide_eq_true_eq, UScalar.lt_equiv] at y3
      exact y3
    · rename_i c0
      exact (spec_ok _).2 ⟨_, rfl, I1, I2, by rw [if_neg (by scalar_tac), add_zero]⟩
  · rintro it it' s e ⟨I1, I2, I3⟩
    unfold party.Signer.response_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I1, I2, ?_⟩
    rw [I3, z4, vec_len_val, lv, List.take_length, members, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, ← hM,
      Signer.response, ← Finset.filter_ne', Finset.sum_filter]
theorem respond_spec (u : party.Flagged) (f : Flagged) (b : Slice U8) (hu : IsFlagged u f) (hf : Fit φ a f.owner) :
    x.respond u b ⦃ (Gives Same · (a.respond φ f (bytes b.val))) ⦄ := by
  have eK := h.group.row.session.2.2.2.1
  have big := usize_big
  unfold party.Signer.respond Signer.respond party.Signer.respond_loop party.accepted party.accepted_loop
  refine spec_bind (owns_spec h hu.owner) fun y hy => ?_
  by_cases own : a.Owns φ f.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  have eρ := hf own.1
  rw [hy, if_pos own, need_pos own]
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (wanted_spec b _) fun o ho => ?_
  rw [eK] at ho
  rw [← ho]
  cases o with
  | none => exact refuses rfl
  | some list =>
  rw [Option.map_some, must_some]
  obtain ⟨two, below⟩ := wanted_some (l := nats list.val) ho.symm
  generalize el : nats list.val = l at two below ⊢
  have ll : list.val.length = l.length := by rw [← el, nats_length]
  have at' (m : Usize) (hm : m.val < l.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) list m ⦃ k => k.val = l[m.val] ⦄ :=
    spec_mono (vec_index list m (by omega)) fun k hk => by
      rw [hk, getElem!_pos list.val m.val (by omega)]; simp only [← el, nats, List.getElem_map]
  obtain ⟨lb, hb⟩ := hu.bits
  obtain ⟨lp, hp⟩ := hu.picks
  rw [eρ] at lb hb lp hp
  dsimp only
  refine spec_bind (all_loop _ (fun m => ∀ hm : m < l.length, f.bit l[m] = true) _ _ _ (by simp) ?_ ?_) fun all hall => ?_
  · intro m it it' s _ hm e
    have hm : m.val < l.length := by simpa [ll] using hm
    unfold party.accepted_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    have kK := below _ (List.getElem_mem hm)
    refine spec_bind (Pₘ := fun k : Usize => k.val = l[m.val]) (spec_mono (AllLive.Tie.slice_index list.deref m (by rw [deref_val]; omega))
      fun k hk => by rw [hk, deref_val, getElem!_pos list.val m.val (by omega)]; simp only [← el, nats, List.getElem_map]) fun k ek =>
      spec_bind (AllLive.Tie.slice_index _ k (by rw [deref_val]; omega)) fun t et => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [deref_val] at et
    have eb := (hb _ kK).1
    rw [← ek, ← et, ek] at eb
    rw [Bool.and_eq_true, decide_eq_true_eq, forall_prop_of_true hm]
    refine and_congr_right fun _ => ?_
    generalize f.bit _ = w at eb
    cases w
    · exact ⟨fun h => (by rw [h] at eb; cases eb), fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => UScalar.eq_of_val_eq eb⟩
  · intro it it' s e
    simp [party.accepted_loop.body, e]
  have hall : all = true ↔ ∀ k ∈ l, f.bit k = true := by
    rw [hall, eq_self, true_and, show (Slice.len list.deref).val = l.length by simp [ll]]
    refine ⟨fun g k hk => ?_, fun g m _ _ hm => g _ (List.getElem_mem hm)⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hk
    exact g m (Nat.zero_le _) hm hm
  split
  swap
  · rename_i no
    rw [need_neg (mt hall.2 no)]; exact refuses rfl
  rename_i yes
  replace yes := hall.1 yes
  rw [need_pos yes]
  generalize hA : (fun k => (f.pick k).elim [] fun p => packed 23 5 (entry (a.response φ f k p.c))) = A
  step as ⟨len, hlen⟩
  refine spec_bind (Usize.mul_spec (by rw [hlen, vec_len_val]; omega)) fun n hn => ?_
  rw [hlen, vec_len_val, ll] at hn
  step as ⟨out, hout⟩
  have lo : out.val.length = 3680 * l.length := by rw [hout]; simp [hn]
  refine spec_bind (index_loop _ (fun m (s : alloc.vec.Vec U8) => s.val.length = out.val.length ∧
    (bytes s.val).take (3680 * m) = (l.take m).flatMap A) (fun s : alloc.vec.Vec U8 => bytes s.val = l.flatMap A) _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_) fun z hz => (spec_ok _).2 hz
  · rintro m it it' s hm e ⟨ls, done⟩
    rw [vec_len_val, ll] at hm
    unfold party.Signer.respond_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    have kK := below _ (List.getElem_mem hm)
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 ((hb _ kK).2 (yes _ (List.getElem_mem hm)))
    obtain ⟨rel, one⟩ := hp _ kK
    refine spec_bind (at' m hm) fun k ek => spec_bind (vec_index u.picks k (by omega)) fun o eo => ?_
    rw [← ek, ← eo, ek, ep] at rel
    cases rel
    rename_i w rel
    refine spec_bind (at' m hm) fun k1 ek1 => spec_bind (response_spec hX h u hu eρ k1 (by omega) w.c rel.c.1 (rel.c.2 ▸ one p ep))
      fun z ⟨z1, z2, z3⟩ => ?_
    step as ⟨len', hlen'⟩
    refine spec_bind (Usize.mul_spec (by rw [hlen']; omega)) fun off hoff => ?_
    rw [hlen'] at hoff
    refine spec_bind (put_spec z.deref 23#u32 _ off (by decide) (by decide)
      (by rw [deref_val, z1]; exact ⟨z2.1, fun l hl j hj => (z2.2 l hl j hj).trans (by decide)⟩)
      (by rw [deref_val, z1, hoff]; show _ + 32 * 23 * 5 ≤ s.val.length; omega)) fun s' hs' => ?_
    have ea : packed 23 5 (word z.val) = A l[m.val] := by
      rw [← hA]; dsimp only
      rw [ep, Option.elim_some, ← rel.c.2, ← ek1, ← z3, packed_eq]
      exact AllLive.Tie.packed_congr fun i hi => (entry_fqs z2 hi).symm
    have pl : (A l[m.val]).length = 3680 := by rw [← ea, packed_eq, AllLive.Tie.packed_length]
    obtain ⟨w1, -⟩ := hs'
    rw [deref_val, z1, show (23#u32 : U32).val = 23 from rfl, ea, hoff, pl] at w1
    have w1 : bytes s'.val = (bytes s.val).take (3680 * m.val) ++ A l[m.val] ++ (bytes s.val).drop (3680 * m.val + 3680) := w1
    have l1 : ((bytes s.val).take (3680 * m.val) ++ A l[m.val]).length = 3680 * (m.val + 1) := by
      rw [List.length_append, pl, List.length_take, bytes_length]; omega
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · show s'.val.length = _
      rw [← bytes_length, w1, List.length_append, l1, List.length_drop, bytes_length]; omega
    · show (bytes s'.val).take _ = _
      rw [w1, List.take_left' l1, done, List.take_succ_eq_append_getElem hm, List.flatMap_append]; simp
  · rintro it it' s e ⟨ls, done⟩
    unfold party.Signer.respond_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, ll, List.take_length, List.take_of_length_le (by rw [bytes_length]; omega)] at done
    exact ⟨_, rfl, done⟩
end Refine.RimeWider.Session
