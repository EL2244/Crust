import Refine.Rime87.Proof.ShareKeys
/-! # share.rs: Load -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {row : params.Row}

/-! ## The least party that fails -/
section
variable {n : ℕ} {Q : Fin n → Prop} {ι : Type}
theorem least_party {f b : U16} {j : Fin n} (hf : f.val = leastNo Q) (hb : IsParty b j) :
    share.least f b ⦃ r => r.val = leastNo fun k => Q k ∨ k = j ⦄ := by
  have hb : b.val = j.val + 1 := hb
  unfold share.least
  rw [leastNo_or, ← hf, ← hb]
  split_ifs <;> first | exact (spec_ok _).2 rfl | (exfalso; scalar_tac)
/-- The parties that the entries of L below place m name and that fail. -/
def Failing (L : List ι) (who : ι → Fin n → Prop) (bad : ι → Prop) (m : ℕ) (k : Fin n) : Prop := ∃ c ∈ L.take m, who c k ∧ bad c
theorem failing_succ {L : List ι} {who : ι → Fin n → Prop} {bad : ι → Prop} {m : ℕ} (hm : m < L.length) {j : Fin n}
    (hj : ∀ k, who L[m] k ↔ k = j) (k : Fin n) : Failing L who bad (m + 1) k ↔ Failing L who bad m k ∨ (bad L[m] ∧ k = j) := by
  simp only [Failing, List.take_succ_eq_append_getElem hm, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hj]
  rw [and_comm (a := k = j)]
theorem failing_good {L : List ι} {who : ι → Fin n → Prop} {bad : ι → Prop} {m : ℕ} (hm : m < L.length) {j : Fin n}
    (hj : ∀ k, who L[m] k ↔ k = j) (h : ¬ bad L[m]) : leastNo (Failing L who bad (m + 1)) = leastNo (Failing L who bad m) :=
  leastNo_congr fun k => by rw [failing_succ hm hj]; tauto
theorem failing_bad {L : List ι} {who : ι → Fin n → Prop} {bad : ι → Prop} {m : ℕ} (hm : m < L.length) {j : Fin n}
    (hj : ∀ k, who L[m] k ↔ k = j) (h : bad L[m]) :
    leastNo (Failing L who bad (m + 1)) = leastNo fun k => Failing L who bad m k ∨ k = j :=
  leastNo_congr fun k => by rw [failing_succ hm hj]; tauto
theorem failing_all {L : List ι} (who : ι → Fin n → Prop) (bad : ι → Prop) {m : ℕ} (h : m = L.length) :
    Failing L who bad m = fun k => ∃ c ∈ L, who c k ∧ bad c := by unfold Failing; rw [h, List.take_length]
theorem cast16 (m : Usize) (h : m.val < 2 ^ 16) : (UScalar.cast .U16 m).val = m.val := by scalar_tac
theorem from16 (m : U16) : (core.convert.num.FromUsizeU16.from m).val = m.val := by simp
theorem failing_zero (L : List ι) (who : ι → Fin n → Prop) (bad : ι → Prop) : (0#u16).val = leastNo (Failing L who bad 0) :=
  (leastNo_none fun k => by simp [Failing]).symm
end
/-- The mac of a box is its last 64 bytes. -/
theorem mac_of_spec (b : Slice U8) (h : 64 ≤ b.val.length) : share.mac_of b ⦃ r => r.val = b.val.drop (b.val.length - 64) ⦄ := by
  unfold share.mac_of
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, Slice.len_val]
theorem require_least {f : U16} {Q : Party (G φ κ) → Prop} (hf : f.val = leastNo Q) :
    transcript.require f ⦃ r => (unnamed (parties _) Q).elim (r = .Ok ()) fun w => ∃ e, r = .Err e ∧ why e = w ⦄ := by
  unfold transcript.require
  rw [unnamed_least, ← hf]
  split_ifs <;> first | exact (spec_ok _).2 rfl | exact (spec_ok _).2 ⟨_, rfl, rfl⟩ | (exfalso; scalar_tac)

/-! ## What the group lists -/
variable {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P)
  {a b c : U16} {i j : Party (G φ κ)} {C : PieceSet (G φ κ)}
section
include h
theorem HoldsKey.id_at (j : Party (G φ κ)) (m : Usize) (hm : m.val = j.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) g.ids m
      ⦃ v => bytes v.val = digs ((P.ids j).1 :: (P.ids j).2.1) ⦄ := by
  have hl : g.ids.val.length = ρ.n := by simpa [owned] using congrArg List.length h.ids
  have : j.val < ρ.n := j.isLt
  refine spec_mono (vec_index _ m (by omega)) fun v hv => ?_
  rw [hv, ← owned_get, h.ids, hm, getElem!_pos _ _ (by simpa using this)]
  simp [parties, digs]
theorem group_key_id (ha : IsParty a i) (hb : IsParty b j) (hij : j ≠ i) : group.Group.key_id g a b ⦃ s =>
    ∃ x ∈ (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]?, bytes s.val = x.bytes ⦄ := by
  have ha : a.val = i.val + 1 := ha
  have hb : b.val = j.val + 1 := hb
  have := h.group.row.sizes; have := big
  have h1 : i.val < ρ.n := i.isLt
  have h2 : j.val < ρ.n := j.isLt
  have hne : j.val ≠ i.val := fun e => hij (Fin.ext e)
  have e1 : (min i j).val = min i.val j.val := Fin.coe_min ..
  have e2 : (max i j).val = max i.val j.val := Fin.coe_max ..
  have hlt : min i j < max i j := min_lt_max.2 hij.symm
  have hl := (listed_iff.1 (h.listed (min i j))).1
  rw [above_length] at hl
  have hl : (P.ids (min i j)).2.1.length = ρ.n - 1 - (min i j).val := hl
  unfold group.Group.key_id
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have hu' : u.val = max a.val b.val := by simp [hu]
  have hv0 : v.val = min a.val b.val := by simp [hv]
  refine spec_bind (U16.sub_spec (by scalar_tac)) fun w ⟨hw, _⟩ => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  step as ⟨v', hv'⟩
  step as ⟨m, hm⟩
  refine spec_bind (h.id_at (min i j) m (by rw [hm, from16, hv', ← hv]; omega)) fun x hx => ?_
  step as ⟨t', ht'⟩
  have ew : t.val = 64 * ((max i j).val - (min i j).val - 1 + 1) := by rw [ht, from16]; omega
  have lx := of_bytes hx
  rw [digs_length, List.length_cons] at lx
  have hk : (max i j).val - (min i j).val - 1 < (P.ids (min i j)).2.1.length := by omega
  step as ⟨s, s1, s2⟩
  rw [above_idxOf _ _ hlt]
  refine ⟨_, List.getElem?_eq_getElem hk, ?_⟩
  rw [s1, List.slice, bytes_take, bytes_drop, hx, ht', Nat.add_sub_cancel_left, ew]
  exact part_flatMap _ (by simpa using hk)
theorem group_image (hc : IsSet c C.1) : group.Group.image g c ⦃ s => IsVq 8 s.val (P.img C) ⦄ := by
  have hk := List.idxOf_lt_length_of_mem (mem_pieceSets C)
  have hl := h.group.images.length_eq
  unfold group.Group.image
  refine spec_bind (pieces_row (φ := φ) (κ := κ) h.group.row) fun v hv => spec_bind (index_spec _ c) fun m hm => ?_
  rw [deref_val, hv.idxOf hc] at hm
  refine spec_bind (vec_index _ m (by omega)) fun x hx => (spec_ok _).2 ?_
  have := forall₂_get h.group.images hk
  rwa [List.getElem_idxOf, ← hm, ← hx, ← deref_val] at this
omit h in
theorem isVq_eq {n : ℕ} {u v : List Poly} {x y : Vec n Fq} (hu : IsVq n u x) (hv : IsVq n v y) :
    (∀ i < 256 * u.length, coef u i = coef v i) ↔ x = y := by
  obtain ⟨l1, r1, rfl⟩ := hu
  obtain ⟨l2, r2, rfl⟩ := hv
  refine ⟨fun e => funext fun k => by rw [vq, vq, e k (by omega)], fun e k hk => ?_⟩
  have e' : ((coef u k : ℤ) : ZMod q) = (coef v k : ℤ) := congrFun e ⟨k, by omega⟩
  have := (ZMod.intCast_eq_intCast_iff' _ _ q).1 e'
  have b1 := in_iff.1 r1 k hk
  have b2 := in_iff.1 r2 k (by omega)
  rwa [Int.emod_eq_of_lt b1.1 b1.2, Int.emod_eq_of_lt b2.1 b2.2] at this
theorem image_listed_spec {e : arith.Pair} {E : Pair} (he : IsPair (2 ^ 12) e E) (hc : IsSet c C.1) :
    share.image_listed g e c ⦃ r => r = true ↔ image (O.matrix P.rho) E = P.img C ⦄ := by
  unfold share.image_listed
  refine spec_bind (image_spec _ h.group.a e he (by decide)) fun w hw => spec_bind (group_image h hc) fun s hs =>
    spec_mono (equal_spec _ s (by simp [hw.1, hs.1])) fun r hr => ?_
  rw [hr, decide_eq_true_eq]
  exact Iff.trans (by simp) (isVq_eq hw hs)
theorem held_dealer (ha : C ∈ held i) (hc : IsSet c C.1) :
    ∃ j, (∀ k, dealer C = some k ↔ k = j) ∧ sets.dealer c ⦃ r => IsParty r j ⦄ := by
  obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 ha)
  exact ⟨j, fun k => by rw [hj]; simp [eq_comm], dealer_model hc hj⟩
theorem wrong_image_spec (sets : Slice U16) (pieces : Slice arith.Pair) {E : PieceSet (G φ κ) → Pair} (h1 : ArePieces sets.val (held i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 12) e (E C)) pieces.val (held i)) : share.wrong_image g sets pieces ⦃ r => r.val =
      leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ image (O.matrix P.rho) (E C) ≠ P.img C ⦄ := by
  have l1 := h1.length; have l2 := h2.length_eq
  unfold share.wrong_image share.wrong_image_loop
  refine index_loop _ (fun m (f : U16) => f.val = leastNo (Failing (held i) (dealer · = some ·)
    (fun C => image (O.matrix P.rho) (E C) ≠ P.img C) m)) _ _ _ _ (by simp) (failing_zero ..) ?_ ?_
  · intro m it it' f hm e hf
    have hm : m.val < (held i).length := by simpa [l1] using hm
    unfold share.wrong_image_loop.body
    simp only [e, bind_tc_ok]
    obtain ⟨j, hj, hd⟩ := held_dealer h (List.getElem_mem hm) (h1.get hm)
    refine spec_bind (slice_index pieces m (by omega)) fun y hy => spec_bind (slice_index sets m (by omega)) fun c hc =>
      spec_bind (image_listed_spec h (hy ▸ forall₂_get h2 hm) (hc ▸ h1.get hm)) fun b hb => ?_
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [failing_good hm hj (not_not.2 (hb.1 ‹_›)), hf]⟩
    · refine spec_bind (slice_index sets m (by omega)) fun c' hc' => spec_bind (hc' ▸ hd) fun d hd' =>
        spec_bind (least_party hf hd') fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [failing_bad hm hj (mt hb.2 ‹_›), hr]⟩
  · intro it it' f e hf
    unfold share.wrong_image_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [failing_all _ _ (by simpa using l1)] at hf⟩
end

/-! ## Keys -/
theorem key_part {l : List Key} {s : Bytes} {k : ℕ} (hk : k < l.length) (hs : s = ((flat l).drop (32 * k)).take 32) :
    s = (l.getD k 0).bytes := by
  rw [hs, flat, part_flatMap l hk, List.getD_eq_getElem _ _ hk]
theorem other_spec (ha : IsParty a i) (hn : ρ.n ≤ 8) (m : Usize) (k : ℕ) (hk : k < (others i).length) (hm : m.val = 1 + k) :
    share.other a m ⦃ r => IsParty r (others i)[k] ⦄ := by
  have ha : a.val = i.val + 1 := ha
  have e := others_idxOf i _ ((mem_others i _).1 (List.getElem_mem hk))
  rw [(others_nodup i).idxOf_getElem] at e
  have hne : ((others i)[k]).val ≠ i.val := fun u => (mem_others i _).1 (List.getElem_mem hk) (Fin.ext u)
  have hk' : k < ρ.n - 1 := by simpa using hk
  have c := cast16 m (by omega)
  unfold share.other IsParty
  simp only [lift, bind_tc_ok]
  simp only [Fin.lt_def] at e
  generalize ((others i)[k]).val = z at e hne
  split <;> rename_i u <;> rw [UScalar.lt_equiv] at u
  · refine (spec_ok _).2 ?_
    split at e <;> omega
  · refine spec_mono (U16.add_spec (by rw [c]; simp [U16.max_eq]; omega)) fun r hr => ?_
    rw [hr, show (1#u16).val = 1 from rfl]
    split at e <;> omega
theorem pair_keys_spec (ha : IsParty a i) (hn : ρ.n ≤ 8) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l)
    (hl : ρ.n ≤ l.length) (count : Usize) (hc : count.val = ρ.n) : share.pair_keys a secret count
      ⦃ r => r.val.map (fun y => (y.1.val, key y.2)) = (others i).map fun j => (number j, pairKey i l j) ⦄ := by
  have := big
  have h1 : i.val < ρ.n := i.isLt
  have lo : (others i).length = ρ.n - 1 := others_length i
  have ls := of_bytes hs
  rw [flat_length] at ls
  unfold share.pair_keys share.pair_keys_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec (U16 × Array U8 32#usize)) => 1 ≤ m ∧ x.val.map (fun y => (y.1.val, key y.2)) =
    ((others i).take (m - 1)).map fun j => (number j, pairKey i l j)) _ _ _ _ (by simp; omega) (by simp) ?_ ?_
  · rintro m it it' x hm e ⟨h0, hx⟩
    have hk : m.val - 1 < (others i).length := by omega
    have lx : x.val.length = m.val - 1 := by have := congrArg List.length hx; simp at this; omega
    unfold share.pair_keys_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (other_spec ha hn m _ hk (by omega)) fun u hu => ?_
    step as ⟨t, ht⟩
    refine spec_bind (cut_spec _ secret t (by simp; omega)) fun w hw => ?_
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hy, List.map_append, hx, Nat.add_sub_cancel, show m.val = m.val - 1 + 1 by omega, List.take_succ_eq_append_getElem hk,
      List.map_append, Nat.add_sub_cancel]
    refine congrArg (_ ++ [·]) (Prod.ext hu (key_of ?_))
    dsimp only [pairKey]
    rw [(others_nodup i).idxOf_getElem, show 1 + (m.val - 1) = m.val by omega]
    exact key_part (by omega) (by rw [hw, bytes_take, bytes_drop, hs, ht]; rfl)
  · rintro it it' x e ⟨-, hx⟩
    unfold share.pair_keys_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hx⟩
variable [X : rime.Ext] (hX : Computes φ O)
include hX h
theorem own_listed_spec (ha : IsParty a i) (k : Array U8 32#usize) :
    share.own_listed g a k ⦃ r => r = true ↔ keyIdAt O (key k) P.sid i i = (P.ids i).1 ⦄ := by
  have ha' : a.val = i.val + 1 := ha
  unfold share.own_listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (key_id_row hX h.group.row k _ (by rw [to_slice_val, ← dig_bytes, h.sid]) ha ha) fun x hx => ?_
  step as ⟨m, hm⟩
  refine spec_bind (h.id_at i m (by scalar_tac)) fun v hv => ?_
  have lv := of_bytes hv
  rw [digs_length, List.length_cons] at lv
  step as ⟨s, s1, s2⟩
  refine spec_mono (same_spec _ s) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, ← dig_bytes, hx, s1, List.slice_zero_j, bytes_take, hv, digs, List.flatMap_cons]
  erw [List.take_left' (length_B _)]
  exact inj_B
theorem pair_listed_spec (ha : IsParty a i) (hb : IsParty b j) (hij : j ≠ i) (k : Array U8 32#usize) : share.pair_listed g a b k
    ⦃ r => r = true ↔ (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (keyIdAt O (key k) P.sid i j) ⦄ := by
  unfold share.pair_listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (key_id_row hX h.group.row k _ (by rw [to_slice_val, ← dig_bytes, h.sid]) ha hb) fun x hx =>
    spec_bind (group_key_id h ha hb hij) fun s ⟨y, hy, hs⟩ => spec_mono (same_spec _ s) fun r hr => ?_
  rw [hr, decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, ← dig_bytes, hx, hs, inj_B, hy, Option.some.injEq, eq_comm]
theorem unlisted_pair_spec (ha : IsParty a i) (pairs : Slice (U16 × Array U8 32#usize)) {l : List Key}
    (hp : pairs.val.map (fun y => (y.1.val, key y.2)) = (others i).map fun j => (number j, pairKey i l j)) :
    share.unlisted_pair g a pairs ⦃ r => r.val = leastNo fun j => j ≠ i ∧ ¬ PairListed O P i l j ⦄ := by
  have l1 : pairs.val.length = (others i).length := by simpa using congrArg List.length hp
  unfold share.unlisted_pair share.unlisted_pair_loop
  refine index_loop _ (fun m (f : U16) => f.val = leastNo (Failing (others i) (fun j k => k = j)
    (fun j => ¬ PairListed O P i l j) m)) _ _ _ _ (by simp) (failing_zero ..) ?_ ?_
  · intro m it it' f hm e hf
    have hm : m.val < (others i).length := by simpa [l1] using hm
    obtain ⟨⟨u, w⟩, ex, hx⟩ := spec_imp_exists (Slice.index_usize_spec pairs m (by simpa [l1] using hm))
    have := congrArg (·[m.val]?) hp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (show m.val < pairs.val.length by omega), ← hx,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    unfold share.unlisted_pair_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ex]
    refine spec_bind (pair_listed_spec h hX ha this.1 ((mem_others i _).1 (List.getElem_mem hm)) w) fun b hb => ?_
    rw [this.2] at hb
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [failing_good hm (fun _ => Iff.rfl) (not_not.2 (hb.1 ‹_›)), hf]⟩
    · exact spec_bind (least_party hf this.1) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, by rw [failing_bad hm (fun _ => Iff.rfl) (mt hb.2 ‹_›), hr]⟩
  · intro it it' f e hf
    unfold share.unlisted_pair_loop.body
    simp only [e, bind_tc_ok]
    rw [failing_all _ _ (by simpa using l1)] at hf
    exact (spec_ok _).2 ⟨_, rfl, hf.trans (leastNo_congr fun j => by simp)⟩
/-- What Load holds once the keys have passed. -/
structure HasKeys (O : Oracles φ κ) (i : Party (G φ κ)) (l : List Key) (x : share.Share) : Prop where
  (i' : IsParty x.i i) (root : key x.key = (rootAt O l).1) (held : ArePieces x.held.val (held i))
  (pairs : x.pairs.val.map (fun y => (y.1.val, key y.2)) = (others i).map fun j => (number j, pairKey i l j))
  (seeds : bytes x.seeds.val = flat (l.drop ρ.n)) (estimates : x.estimates.val = [])
theorem keyed_spec (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l) (hl : ρ.n ≤ l.length) :
    share.keyed g a secret ⦃ r => if ¬ OwnListed O P i l then Refuses r .nobody else
      (unnamed (parties (G φ κ)) fun j => j ≠ i ∧ ¬ PairListed O P i l j).elim (Gives r (HasKeys O i l)) (Refuses r) ⦄ := by
  have := big; have hr := h.group.row; have := hr.sizes
  have ls := of_bytes hs
  rw [flat_length] at ls
  unfold share.keyed share.unkeyed
  simp only [wipe.Wiped.new, bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (held_row hr ha) fun v hv => spec_bind (keys_row hr) fun n hn => ?_
  step as ⟨t, ht⟩
  step as ⟨s, s1, s2⟩
  step as ⟨w, hw⟩
  rw [hr.seeded, bind_tc_ok, if_neg (by simp)]
  unfold share.boxed_keys share.session_listed
  step as ⟨u, u1, u2⟩
  refine spec_bind (root_keys_row hX hr u (r := l.getD 0 0) (key_part (by omega) (by rw [u1, List.slice_zero_j, bytes_take, hs]; rfl))) ?_
  rintro ⟨k, k'⟩ ⟨hk1, -⟩
  simp only [hr.form, form_ne, bind_tc_ok, formName_open, decide_false, Bool.not_false, if_true]
  refine spec_bind (own_listed_spec h hX ha k) fun b hb => ?_
  replace hb : b = true ↔ OwnListed O P i l := by rwa [hk1] at hb
  split
  swap
  · exact (spec_ok _).2 (by rw [if_pos (mt hb.2 ‹_›)]; exact ⟨_, rfl, rfl⟩)
  simp only [if_neg (not_not.2 (hb.1 ‹_›))]
  refine spec_bind (keys_row hr) fun n' hn' => spec_bind (pair_keys_spec ha (by omega) secret hs hl n' hn') fun y hy =>
    spec_bind (unlisted_pair_spec h hX ha _ (by simpa using hy)) fun f hf => spec_bind (require_least hf) fun r hr' => ?_
  generalize unnamed (parties (G φ κ)) _ = o at hr'
  cases o with
  | none =>
    obtain rfl : r = .Ok () := hr'
    refine try_ok _ _ ((spec_ok _).2 ⟨_, rfl, ha, hk1, hv, hy, ?_, rfl⟩)
    rw [hw, s1, bytes_drop, hs, ht, hn]; exact drop_flatMap ..
  | some z =>
    obtain ⟨e, rfl, he⟩ := hr'
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩

/-! ## Pieces -/
theorem draw_pieces_spec (sets : Slice U16) (seeds : Slice U8) {l : List Key} (h1 : ArePieces sets.val (held i))
    (hs : bytes seeds.val = flat (l.drop ρ.n)) (hl : l.length = ρ.n + (held i).length) : share.draw_pieces g sets seeds ⦃ x =>
      List.Forall₂ (fun e C => IsPair (2 ^ 12) e (pieceOr O P i l C)) x.1.val (held i) ∧
      x.2.val = leastNo fun k => ∃ C ∈ held i, dealer C = some k ∧ drawnAt O P i l C = none ⦄ := by
  have := big; have l1 := h1.length
  have l6 := held_le_six (G := G φ κ) h.group.row.sizes.2.2 i
  have ls := of_bytes hs
  rw [flat_length, List.length_drop] at ls
  unfold share.draw_pieces share.draw_pieces_loop
  refine index_loop _ (fun m (x : alloc.vec.Vec arith.Pair × U16) =>
    List.Forall₂ (fun e C => IsPair (2 ^ 12) e (pieceOr O P i l C)) x.1.val ((held i).take m) ∧
    x.2.val = leastNo (Failing (held i) (dealer · = some ·) (drawnAt O P i l · = none) m)) _ _ _ _ (by simp)
    ⟨by simp, failing_zero ..⟩ ?_ ?_
  · rintro m it it' ⟨x, f⟩ hm e ⟨hx, hf⟩
    have hm : m.val < (held i).length := by simpa [l1] using hm
    have lx : x.val.length = m.val := by simpa [hm.le] using hx.length_eq
    obtain ⟨j, hj, hd⟩ := held_dealer h (List.getElem_mem hm) (h1.get hm)
    unfold share.draw_pieces_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    step as ⟨t3, ht3⟩
    refine spec_bind (slice_part seeds t1 t3 (by omega) (by omega)) fun s hs' => spec_bind (slice_index sets m (by omega)) fun c hc => ?_
    have es : bytes s.val = (seedAt i l (held i)[m.val]).bytes := by
      rw [seedAt, (held_nodup i).idxOf_getElem, List.getD_eq_getElem _ _ (by omega), ← List.getElem_drop (h := by simp; omega),
        ← List.getD_eq_getElem _ 0]
      exact key_part (by simp; omega) (by rw [hs', hs, ht3, ht2, ht1, Nat.add_sub_cancel_left])
    have one : share.held_piece g s c ⦃ y => IsPair (2 ^ 12) y.1 (pieceOr O P i l (held i)[m.val]) ∧
        (y.2 = true ↔ drawnAt O P i l (held i)[m.val] ≠ none) ⦄ := by
      unfold share.held_piece pieceOr drawnAt
      simp only [lift, bind_tc_ok]
      refine spec_bind (piece_at hX h.group.row h.group.piece s _ es (by rw [to_slice_val, ← dig_bytes, h.sid]) (hc ▸ h1.get hm)) fun o ho => ?_
      generalize pieceAt O _ _ _ = y at ho
      cases y with
      | none =>
        obtain rfl : o = none := ho
        exact spec_bind (zero_pair h.group.row.level) fun z hz => (spec_ok _).2 ⟨hz.mono (by omega), by simp⟩
      | some y =>
        obtain ⟨z, rfl, hz⟩ := ho
        exact (spec_ok _).2 ⟨hz, by simp⟩
    refine spec_bind one ?_
    rintro ⟨y, drawn⟩ ⟨y1, y2⟩
    refine spec_bind (Pₘ := fun r : U16 => r.val = leastNo (Failing (held i) (dealer · = some ·) (drawnAt O P i l · = none) (m.val + 1))) ?_
      fun r hr => ?_
    · split
      · exact (spec_ok _).2 (by rw [failing_good hm hj (y2.1 ‹_›)]; exact hf)
      · refine spec_bind (slice_index sets m (by omega)) fun c' hc' => spec_bind (hc' ▸ hd) fun d hd' =>
          spec_mono (least_party hf hd') fun r hr => by rw [failing_bad hm hj (not_not.1 (mt y2.2 ‹_›)), hr]
    step as ⟨x', hx'⟩
    exact ⟨_, rfl, by rw [hx', List.take_succ_eq_append_getElem hm]; exact List.rel_append hx (.cons y1 .nil), hr⟩
  · rintro it it' ⟨x, f⟩ e ⟨hx, hf⟩
    unfold share.draw_pieces_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l1])] at hx, by rwa [failing_all _ _ (by simpa using l1)] at hf⟩
omit hX h in
theorem short_in_all_spec (hr : IsRow row ρ) {x : share.Share} {y : Held (G φ κ)} (hi : IsParty x.i y.i) (h1 : ArePieces x.held.val (held y.i))
    (h2 : List.Forall₂ (fun e C => IsPair (2 ^ 12) e (y.E C)) x.pieces.val (held y.i)) (he : x.estimates.val = []) (all : Slice U16)
    (a1 : ∀ s ∈ all.val, ∃ S : Finset (Fin ρ.n), IsSet s S ∧ S.card = ρ.t) (a2 : ∀ S : Finset (Fin ρ.n), S.card = ρ.t → ∃ s ∈ all.val, IsSet s S) :
    share.short_in_all row x all ⦃ r => r = true ↔
      ∀ S : SignerSet (G φ κ), y.i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf y.E y.i S) = true ⦄ := by
  unfold share.short_in_all share.short_in_all_loop
  refine spec_mono (all_loop _ (fun m => ∀ S : SignerSet (G φ κ), IsSet all.val[m]! S.1 → y.i ∈ S.1 →
    keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf y.E y.i S) = true) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ⟨fun k S hS => ?_, fun k => ?_⟩
  · intro m it it' f _ hm e
    have hm : m.val < all.val.length := by simpa using hm
    obtain ⟨S, hS, hc⟩ := a1 _ (get_mem hm)
    have one : share.short_in row x all.val[m.val]! ⦃ b => b = true ↔
        (y.i ∈ S → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf y.E y.i ⟨S, hc⟩) = true) ⦄ := by
      unfold share.short_in
      refine spec_bind (has_model hS hi) fun b hb => ?_
      split
      · have hy : y.i ∈ S := by simpa [hb] using ‹b = true›
        refine spec_bind (at_row hr _ _) fun t ht => spec_bind (rest_of_scaled he (scaled_raw hr hi h1 h2 (S := ⟨S, hc⟩) hS hy)) fun z hz =>
          spec_mono (short_row hr t ht z hz.1) fun r hr => by rw [hr, hz.2.1]; simp [hy]
      · have hy : y.i ∉ S := by simpa [hb] using ‹¬ b = true›
        simp [hy]
    unfold share.short_in_all_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index all m hm) fun s hs => spec_bind (hs ▸ one) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb]
    refine and_congr_right fun _ => ⟨fun k S' hS' => ?_, fun k => k ⟨S, hc⟩ hS⟩
    obtain rfl : S' = ⟨S, hc⟩ := Subtype.ext (setNo_injective (hS'.symm.trans hS))
    exact k
  · intro it it' f e
    unfold share.short_in_all_loop.body
    simp [e]
  · obtain ⟨s, hs, hs'⟩ := a2 S.1 S.2
    obtain ⟨m, hm, rfl⟩ := mem_get hs
    exact k.2 m (by simp) (by simpa using hm) S hs' hS
  · exact ⟨rfl, fun m _ _ S _ hS => k S hS⟩
theorem load_spec (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l) (hl : l.length = secretLength i) :
    share.load g a secret ⦃ r => Matches r (run O () (load P i l)) (loadBlame O P i l) IsShare ⦄ := by
  have hr := h.group.row; have := hr.sizes
  have hl : l.length = ρ.n + (held i).length := by
    rw [hl, secretLength]; show 1 + (ρ.n - 1) + _ = _; omega
  rw [run_load, loadBlame_eq]
  unfold share.load
  refine spec_bind (keyed_spec h hX ha secret hs (by omega)) fun r k => ?_
  by_cases c1 : OwnListed O P i l
  swap
  · rw [if_pos c1] at k
    obtain ⟨e, rfl, he⟩ := k
    rw [if_neg fun u => c1 u.1, if_pos c1]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  rw [if_neg (not_not.2 c1)] at k ⊢
  have none_iff (Q : Party (G φ κ) → Prop) : unnamed (parties (G φ κ)) Q = none ↔ ∀ j, ¬ Q j := by
    rw [unnamed_least, ← leastNo_eq_zero]; split <;> simp [*]
  cases c2 : unnamed (parties (G φ κ)) fun j => j ≠ i ∧ ¬ PairListed O P i l j with
  | some z =>
    rw [c2] at k
    obtain ⟨e, rfl, he⟩ := k
    rw [if_neg fun u => by rw [(none_iff _).2 fun j y => y.2 (u.2.1 j ((mem_others i j).2 y.1))] at c2; cases c2]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c2] at k
  obtain ⟨x, rfl, k⟩ := k
  have c2 : ∀ j ∈ others i, PairListed O P i l j := fun j hj => by_contra fun y => (none_iff _).1 c2 j ⟨(mem_others i j).1 hj, y⟩
  refine try_ok _ _ (spec_bind (draw_pieces_spec h hX _ _ (by simpa using k.held) (by simpa using k.seeds) hl) ?_)
  rintro ⟨pieces, f⟩ ⟨hp, hf⟩
  refine spec_bind (require_least hf) fun r k1 => ?_
  cases c3 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i l C = none with
  | some z =>
    rw [c3] at k1
    obtain ⟨e, rfl, he⟩ := k1
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j ⟨C, y1, _, y2⟩ => by have := u.2.2.1 C y1; rw [y2] at this; cases this] at c3; cases c3]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c3] at k1
  obtain rfl : r = .Ok () := k1
  have c3 : ∀ C ∈ held i, (drawnAt O P i l C).isSome := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact Option.isSome_iff_ne_none.2 fun y => (none_iff _).1 c3 j ⟨C, hC, hj, y⟩
  refine try_ok _ _ (spec_bind (wrong_image_spec h _ _ (by simpa using k.held) (by simpa using hp)) fun f hf => ?_)
  have same (j : Party (G φ κ)) : (∃ C ∈ held i, dealer C = some j ∧ image (O.matrix P.rho) (pieceOr O P i l C) ≠ P.img C) ↔
      ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C, image (O.matrix P.rho) x.2 ≠ P.img C :=
    exists_congr fun C => and_congr_right fun hC => and_congr_right fun _ => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c3 C hC); simp [pieceOr, hy]
  refine spec_bind (require_least (hf.trans (leastNo_congr same))) fun r k2 => ?_
  cases c4 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C,
      image (O.matrix P.rho) x.2 ≠ P.img C with
  | some z =>
    rw [c4] at k2
    obtain ⟨e, rfl, he⟩ := k2
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j y => let ⟨C, y1, _, y2⟩ := (same j).2 y; y2 (u.2.2.2.1 C y1)] at c4; cases c4]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c4] at k2
  obtain rfl : r = .Ok () := k2
  have c4 : ∀ C ∈ held i, image (O.matrix P.rho) (pieceOr O P i l C) = P.img C := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact by_contra fun y => (none_iff _).1 c4 j ((same j).1 ⟨C, hC, hj, y⟩)
  have est (x : share.Share) : share.estimated g x ⦃ r => r = .Ok x ⦄ := by
    have z (m : Usize) (hm : m.val < 7) : g.row.estimate.index_usize m ⦃ u => u = 0#i64 ⦄ :=
      spec_mono (array_index _ m hm) fun u hu => IScalar.eq_of_val_eq (by
        rw [hu, ← ints_get, hr.estimate]; generalize m.val = t at hm; interval_cases t <;> rfl)
    unfold share.estimated
    refine spec_bind (z _ (by decide)) fun u hu => ?_
    rw [hu, if_neg (by decide)]
    refine spec_bind (z _ (by decide)) fun u hu => ?_
    rw [hu, if_neg (by decide)]; simp
  refine try_ok _ _ (spec_bind (est _) fun r e => ?_)
  subst e
  have hp' : List.Forall₂ (fun e C => IsPair (2 ^ 12) e ((heldAt O P i l).E C)) pieces.val (held i) :=
    List.forall₂_iff_get.2 ⟨hp.length_eq, fun m m1 m2 => by
      simp only [heldAt, List.get_eq_getElem, if_pos (List.getElem_mem m2)]; exact (List.forall₂_iff_get.1 hp).2 m m1 m2⟩
  refine try_ok _ _ (spec_bind (sets_model hr.n (by omega)) fun v ⟨_, v1, v2⟩ => ?_)
  rw [hr.t] at v1 v2
  refine spec_bind (short_in_all_spec hr (x := { x with pieces }) (y := heldAt O P i l) k.i' k.held hp' k.estimates _ (by simpa using v1) (by simpa using v2)) fun b hb => ?_
  simp only [ct.open, bind_tc_ok]
  split
  · rw [if_pos ⟨c1, c2, c3, c4, hb.1 ‹_›⟩]
    refine (spec_ok _).2 ⟨_, rfl, k.i', k.root, k.pairs.trans (List.map_congr_left fun j hj => ?_), k.held, hp', k.estimates, hb.1 ‹_›⟩
    simp only [heldAt, if_pos ((mem_others i j).1 hj)]
  · rw [if_neg fun u => ‹¬ b = true› (hb.2 u.2.2.2.2), if_neg (by exact mt hb.2 ‹_›)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Mldsa87.MaskedForm.Tie
