import Refine.Seed.Witness.FalseKey

/-! # A false part draws a complaint -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open Honest (stateAt postAt)
attribute [local irreducible] rising

/-- A part shifted by δ passes exactly if the check does not see δ. -/
theorem checked_shift {F S U V P : Type} [Field F] {p : _root_.Seed.Setup F S U V P} {τ : _root_.Seed.Session.Types}
    {q : _root_.Seed.Session.Plan p τ} {e : _root_.Seed.Session.Env p τ} {m : _root_.Seed.Session.Member p τ} {i j d D κ ρ a g}
    (h : _root_.Seed.Session.checked q e m i j d κ (some ρ) = some a) (hg : ∀ D, e.weigh (_root_.Seed.Session.runOf q e m) i D = g) (δ) :
    (_root_.Seed.Session.checked q e m i j (D, d.2) κ (some (ρ + δ))).isSome ↔ δ.2 + q.check g δ.1 = 0 := by
  unfold _root_.Seed.Session.checked at h ⊢
  simp only [hg, Option.getD_some] at h ⊢
  have c := (Option.ite_none_right_eq_some.1 h).1
  have c1 : (some (ρ + δ) = none ↔ j ∈ _root_.Seed.Session.nodes q e m i) := ⟨nofun, fun x => nomatch c.1.2 x⟩
  rw [← add_assoc, Prod.snd_add, Prod.fst_add, map_add, c.2, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, x⟩
    have := (Option.ite_none_right_eq_some.1 x).1.2
    rwa [add_add_add_comm, left_eq_add] at this
  · intro x
    exact ⟨_, if_pos ⟨c1, by rw [add_add_add_comm, x, add_zero]⟩⟩

theorem pack_bytes : ∀ l : List ℕ, ∀ v ∈ pack12 l, v < 256
  | [] => nofun
  | [a] => by simp only [pack12, List.mem_cons, List.not_mem_nil, or_false]; omega
  | a :: b :: l => by
    simp only [pack12, List.mem_cons]
    rintro v (h | h | h | h)
    · omega
    · omega
    · omega
    · exact pack_bytes l v h
theorem frame_bytes {x : List ℕ} : (∀ v ∈ Log.frame x, v < 256) ↔ ∀ v ∈ x, v < 256 := by
  simp only [Log.frame, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h v hv => h v (.inr hv), fun h v hv => hv.elim (by omega) (h v)⟩
theorem reply_bytes {head s : List ℕ} {ps : List (List ℕ)} : (∀ v ∈ Log.replyOf head s ps, v < 256) ↔
    (∀ v ∈ head, v < 256) ∧ (∀ v ∈ s, v < 256) ∧ ∀ p ∈ ps, ∀ v ∈ p, v < 256 := by
  simp only [Log.replyOf, List.forall_mem_append, frame_bytes, List.forall_mem_flatMap, and_assoc]
theorem frames_eq {α : Type} (l : List α) {g g' : α → List ℕ} (h : ∀ a ∈ l, (g a).length = (g' a).length) :
    ((l.map g).flatMap Log.frame).length = ((l.map g').flatMap Log.frame).length := by
  rw [List.length_flatMap, List.length_flatMap, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun a ha => by simp [Log.frame, h a ha])

section Run
variable {H : Calls} {st : setup.Setup} {id : ℕ → setup.Identity} {fresh : ℕ → Array U8 32#usize}
  {signer : F → ext.SigningKey} {vk : F → List ℕ} {r : ℕ → session.Member} {bs : Slice (alloc.vec.Vec U8)}
  [varve.Ext] (hs : SetupOk st) (h : Smooth H st id fresh signer vk) (hH : CallsAre H)
include hs h hH

/-- What member j states on dealer i, on any replies that hold a signed post of i. -/
theorem states (sure : Sure H st id) (g : Stage H st id fresh signer 2 r bs) {i j : U16} (hi : Of st i) (hj : Of st j)
    {bs' : Slice (alloc.vec.Vec U8)} (l : bs'.length ≤ st.n.val) (fit : (bs'.val.map fun x => x.length + 5).sum ≤ Usize.max)
    {b s ps} (e : (Log.strings bs')[i.val - 1]? = some (Log.replyOf (Log.headOf H.toCalls 2 b ps) s ps))
    (hp : ps.length = st.n.val) (s1 : Log.Short (Log.headOf H.toCalls 2 b ps)) (s2 : Log.Short s) (s3 : ∀ p ∈ ps, Log.Short p)
    (sg : Log.signedBy H.toCalls (r j.val).keys i.val Log.context
      (Log.bytesOf (Log.idOf H.toCalls (dig (r j.val).context) i.val 2 b ps)) s) {v : Bool}
    (hv : ∀ a (x : _root_.Seed.Session.Inbox (model st) (types st)), x (pt i) = bodyOf H st (π H st id fresh (pt j))
      (σ H st id fresh 2 (pt j)) (pt i) ⟨a, ps.map H.part, b, s, ps[j.val - 1]?, false⟩ →
      ∃ z, _root_.Seed.Session.receive (plan H st st.n.val) (env H st (π H st id fresh (pt j))) (σ H st id fresh 2 (pt j)) x
        (pt i) = some (z, some v)) :
    Says st id r bs' j i (if v then 1#u8 else 2#u8) := by
  have hn := hs.2.1
  obtain ⟨pi, ei⟩ := of_iff hs hH hi
  obtain ⟨pj, ej⟩ := of_iff hs hH hj
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs' j (by omega) fit)
  have hl : (Log.strings bs').length ≤ st.n.val := by rw [Log.strings, List.length_map]; exact l
  have hb : ∀ b ∈ Log.strings bs', ∀ x ∈ b, x < 256 := fun b hb => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
  obtain ⟨-, es', he, hes⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) hl hb rfl
  obtain ⟨qs, hq, trip⟩ := Log.Proof.round_trip H.toCalls st.n.val (r j.val).keys (dig (r j.val).context) 2 j.val
    (Log.strings bs') (by omega) hl hj.1 hj.2 hb
  have got := trip (i.val - 1) b s ps e (.inr hp) s1 s2 s3 (by rw [Nat.sub_add_cancel hi.1]; exact sg)
  rw [Nat.sub_add_cancel hi.1] at got
  obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists (Session.Proof.round H st _ _ _ _ d.slice _ _ hH h.laws (h.ready _ pj)
    (h.keys _ pj) (g.reached _ pj) (g.holds _ pj))
  rw [show nats d.slice.val = _ from hd] at ho
  rw [ej] at eo ho
  have n2 : number (σ H st id fresh 2 (pt j)).last = 2 := rfl
  obtain ho := ho.resolve_left (by
    rintro ⟨_, _, _, _, _, _, _, es'', he', x, hx, z, hz, e1, e2, ne, -⟩
    obtain rfl := Option.some.inj (he.symm.trans he')
    have hnd : (es'.map (·.sender)).Nodup := by
      simpa [← hes, Function.comp_def] using Log.Proof.passed_senders (Log.strings bs') j.val
    exact ne (by rw [List.inj_on_of_nodup_map hnd hx hz (e1.trans e2.symm)]))
  have del : delivered H st (π H st id fresh (pt j)) (σ H st id fresh 2 (pt j)) (r j.val) (Log.delivered (Log.strings bs') j.val) =
      some (Log.inbox (Log.delivered (Log.strings bs') j.val) qs) := by
    rw [delivered, n2, if_neg (by omega), if_neg (by omega), show (π H st id fresh (pt j)).me = j.val from ej,
      show Log.posts _ _ _ _ _ _ _ = _ from hq]
    rfl
  rw [del] at ho
  dsimp only at ho
  rw [(one_plan H st _ _ _ (g.reached _ pj)).1 st.n.val (by rw [n2]; omega)] at ho
  generalize hx : inboxOf H st (π H st id fresh (pt j)) (σ H st id fresh 2 (pt j)) _ = x at ho
  obtain ⟨z, hz⟩ := hv _ x (by rw [← hx, inboxOf, show Log.inbox _ qs (pt i) = _ from got]; rfl)
  obtain ⟨a, ha, ok⟩ := sure.keys (π H st id fresh (pt j))
  rw [h.keys _ pj] at ha
  cases ha
  replace ho := ho.2
  generalize hm : ({ σ H st id fresh 2 (pt j) with last := some .state, held := _ } :
    _root_.Seed.Session.Member (model st) (types st)) = m' at ho
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (sure.reply ok (π H st id fresh (pt j)) m' j.val _)
  rw [hw] at ho
  rcases o with o | _ <;> cases ho
  refine ⟨d, o, r', ed, eo, ?_⟩
  obtain ⟨s', -, es⟩ := Option.map_eq_some_iff.1 hw
  have mem : _root_.Seed.Session.members (env H st (π H st id fresh (pt j))) m' = party st := by
    rw [← hm]; exact members_at (k := 2) le_rfl _ (pt j)
  have key : (octets o)[6 + 49 * (i.val - 1)]? = some (if v then 1 else 2) := by
    rw [← es, Log.replyOf, Log.frame, Log.headOf]
    simp only [partsBytes, bodyBytes, mem, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [show 6 + 49 * (i.val - 1) = 49 * (i.val - 1) + 0 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [List.getElem?_cons_succ]
    have lt : i.val - 1 < (parties st).length := by rw [parties_length]; have := hi.1; have := hi.2; omega
    have at' : (parties st)[i.val - 1] = pt i := by
      have := Params.parties_getElem? hs ((mem_parties hn).2 pi)
      rw [ei, List.getElem?_eq_getElem lt] at this
      exact Option.some.inj this
    rw [rising_eq (parties_rises hn) fun j => mem_parties hn]
    refine (Params.chunk_at (c := 49) (i := 0) (fun a _ => ?_) _ lt (by omega)).trans ?_
    · split <;> simp [bytesOf_length]
    · rw [at', hz]
      rfl
  rw [octets, nats, List.getElem?_map] at key
  obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 key
  rw [hu]
  exact congrArg some (UScalar.eq_of_val_eq (by cases v <;> exact eu))

/-- If the digest of a post reads no head and the weights are 1 and then zeros, a shifted part draws a complaint. -/
theorem refused (sure : Sure H st id) (g : Stage H st id fresh signer 2 r bs) (p1 : ∀ a j b b', H.post a j b = H.post a j b')
    (p2 : ∀ a i d, ∀ c < dealtLen st + 35, (H.weigh a 0 i d (dealtLen st + 35)).getD c 0 = if c = 0 then 1 else 0)
    (p3 : ∀ a b : List ℕ, (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) → a.length ≤ 2 ^ 31 → a.length = b.length →
      H.part a = H.part b) : PartRefused st id r bs := by
  intro i hi
  have hn := hs.2.1
  obtain ⟨pi, ei⟩ := of_iff hs hH hi
  obtain ⟨c1, -, c3, c0⟩ := sizes hs
  obtain ⟨w, hw, wn⟩ : ∃ w ∈ (party st).erase (pt i), w ∉ (following st.f.val (party st) (pt i)).toFinset :=
    exists_mem_notMem_of_card_lt_card ((List.toFinset_card_le _).trans_lt (by
      rw [following_length, card_erase_of_mem pi]; have := hs.1; have := hs.2.2.1; omega))
  obtain ⟨ne, pw⟩ := mem_erase.1 hw
  obtain ⟨w1, w2⟩ := (mem_committee hn).1 pw
  obtain ⟨j, ej⟩ : ∃ j : U16, j.val = w.val :=
    ⟨⟨BitVec.ofNat 16 w.val⟩, by show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega⟩
  have hj : Of st j := ⟨ej ▸ w1, ej ▸ w2⟩
  obtain rfl : pt j = w := by show ((j.val : ℕ) : F) = w; rw [ej, cast_val]
  clear ej
  obtain ⟨-, ej⟩ := of_iff hs hH hj
  set q := plan H st st.n.val
  set e := es H st id fresh
  have out : pt j ∉ _root_.Seed.Session.nodes q (Honest.E e (pt j)) (Honest.dealt q e) (pt i) := by
    rw [_root_.Seed.Session.nodes, Honest.members_of _ _ rfl]
    exact fun c => ((@mem_insert _ (_) ..).1 c).elim (fun c => c0 (c ▸ pw)) wn
  obtain ⟨⟨ct, ρ⟩, e1, e2⟩ := Honest.part_passes (fits hs) h.exact pi pw ne.symm
  obtain ⟨ρ, rfl⟩ : ∃ y, ρ = some y := Option.ne_none_iff_exists'.1 fun c =>
    out ((Option.ite_none_right_eq_some.1 e2).1.1.1 c)
  have lc : ct.length = 1568 := (congrArg List.length (Honest.parts_fst _ _ _ e1)).trans (h.laws.2.1 _ _ (h.laws.1 _).2)
  -- The parts, with the point for j shifted by δ.
  let G (δ) (k : F) : List ℕ := partBytes (if k = pt j then some (ct, some (ρ + δ)) else
    _root_.Seed.Session.parts q (Honest.E e (pt i)) (Honest.dealt q e) k)
  have G0 : (parties st).map (G 0) = pieces H st id fresh 1 (pt i) := List.map_congr_left fun k _ => by
    simp only [G]
    split_ifs with c
    · rw [c, add_zero, ← e1]; rfl
    · rfl
  have len : ∀ δ k, (G δ k).length = (G 0 k).length := fun δ k => by
    simp only [G]
    split_ifs
    · simp only [partBytes, if_pos lc, restBytes, Option.map_some, Option.getD_some, List.length_append, packF_length,
        point_length hs.2.2.2.2]
    · rfl
  obtain ⟨c, s, sg, er⟩ := g.signed hs h (k := 1) (by omega) pi (pt j)
  have ring := g.ring hs h (k := 1) (by omega) pw _ pi _ _ _ s sg
  rw [← holds_context g (by omega) pw] at ring
  have n2 : number (σ H st id fresh (1 + 1) (pt j)).last = 2 := rfl
  rw [n2] at ring er
  rw [if_neg (by omega), ei, ej] at ring
  rw [ei, ← G0] at er
  obtain ⟨-, -, h5⟩ := small hs h (k := 1) (by omega) pi
  have hh := head_small hs h (k := 1) (by omega) pi 2
  rw [← G0] at h5 hh
  set B := body H st id fresh 1 (pt i)
  have heads : ∀ δ, (Log.headOf H.toCalls 2 B ((parties st).map (G δ))).length =
      (Log.headOf H.toCalls 2 B ((parties st).map (G 0))).length := fun δ => by
    simp only [Log.Proof.headOf_eq, List.length_append, Log.Proof.flat_length, List.length_map, List.length_cons]
  have s1 : ∀ δ, Log.Short (Log.headOf H.toCalls 2 B ((parties st).map (G δ))) := fun δ =>
    (heads δ).trans_lt (hh.trans (by norm_num))
  have s2 : Log.Short s := (h.laws.2.2.2.1 _ _ _ _ s sg).trans (by norm_num)
  have s3 : ∀ δ, ∀ p ∈ (parties st).map (G δ), Log.Short p := fun δ p hp => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    exact (len δ k).trans_lt ((h5 _ (List.mem_map_of_mem hk)).trans (by norm_num))
  let ω : Fin (dealtLen st + 35) → F := fun c => if c.val = 0 then 1 else 0
  -- The verdict of j on replies that hold the shifted dealing.
  have verdict : ∀ δ (v : Bool), (v = true ↔ δ.2 + check st ω δ.1 = 0) → ∀ bs' : Slice (alloc.vec.Vec U8),
      bs'.length ≤ st.n.val → (bs'.val.map fun x => x.length + 5).sum ≤ Usize.max → (Log.strings bs')[i.val - 1]? =
        some (Log.replyOf (Log.headOf H.toCalls 2 B ((parties st).map (G δ))) s ((parties st).map (G δ))) →
      Says st id r bs' j i (if v then 1#u8 else 2#u8) := fun δ v hv bs' l fit eb => by
    refine states hs h hH sure g hi hj l fit eb (by rw [List.length_map, parties_length]) (s1 δ) s2 (s3 δ)
      (by rw [Log.idOf, p1 _ _ _ (Log.headOf H.toCalls 2 B (pieces H st id fresh 1 (pt i)))]; exact ring) fun a x hx => ?_
    have mem := members_at (H := H) (st := st) (id := id) (fresh := fresh) (k := 2) le_rfl
    have eb : B = packF (responses (party st) (pt i) ((fun k => H.part (G δ k), (Honest.deal q e (pt i)).2) :
        _root_.Seed.Session.Dealing (F := F) (types st))).flatten := by
      show packF (responses (_root_.Seed.Session.members _ _) (((pt i).val : ℕ) : F) _).flatten = _
      rw [mem, cast_val]
      rfl
    rw [eb, Params.read_deal rfl (by rw [List.length_map, List.length_map, parties_length]) (mem _ _) _
      (Params.digestsOf_map hs H _ fun k hk => by
        simp only [G]
        rw [if_neg fun (c : k = pt j) => hk (c ▸ pw), Params.parts_none _ (by rwa [Honest.members_of _ _ rfl])]
        rfl) fun k hk => if_neg (by
          rw [_root_.Seed.Session.nodes, Honest.members_of _ _ rfl]
          exact fun c => hk (List.mem_cons.2 (((@mem_insert _ (_) ..).1 c).imp_right List.mem_toFinset.1))), List.getElem?_map, ← ej, Params.parties_getElem? hs ((mem_parties hn).2 pw), Option.map_some,
      Option.map_some] at hx
    simp only [G, if_true, Params.partOf_partBytes hs _ lc] at hx
    have ck := checked_shift (D := fun k => H.part (G δ k)) (g := ω) e2 (fun D => funext fun (c : Fin (dealtLen st + 35)) =>
      (p2 _ _ _ c.val c.isLt : _ = ω c)) δ
    rw [← env_eq]
    unfold _root_.Seed.Session.receive
    rw [hx]
    dsimp only
    rw [if_neg (not_not.2 ((Honest.members_of _ _ rfl).ge pi)), if_neg (show ¬ pt i = (Honest.E _ (pt j)).me from ne.symm),
      Option.filter_some,
      if_pos (@decide_eq_true _ (_) (by simp only [Honest.E, if_true]; rfl))]
    exact ⟨_, congrArg (fun b => some (_, some b)) (Bool.eq_iff_iff.2 (ck.trans hv.symm))⟩
  obtain ⟨f1, f2⟩ := g.fits hs h (by omega) (h.ready _ pi).1
  have bl : bs.length = st.n.val := g.length
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans er)
  let δ : _root_.Seed.Session.Point (model st) (types st) := (Session.rowOf st (1 :: List.replicate (dealtLen st) 0), 0)
  have seen : ¬ δ.2 + check st ω δ.1 = 0 := fun c => by
    have pos : 0 < dealtLen st := by unfold dealtLen; omega
    have := congrFun c 0
    simp only [δ, check, ω, _root_.Seed.hankel, zero_add, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.pi_apply, Fin.val_zero, Pi.zero_apply] at this
    rw [sum_eq_single ⟨0, pos⟩ (fun k _ hk => by
      rw [dif_pos (by omega), if_neg fun c => hk (Fin.ext c), zero_mul]) (by simp), dif_pos (by omega), if_pos rfl, one_mul,
      ← vals_getD, show vals (rowAxes st) _ = _ from list_rowOf hs.2.2.2.2 _ (by simp)] at this
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    dsimp only at this
    rw [hk] at this
    exact one_ne_zero this
  have lens : (Log.replyOf (Log.headOf H.toCalls 2 B ((parties st).map (G δ))) s ((parties st).map (G δ))).length =
      b.val.length := by
    rw [← nats_length, eb]
    simp only [Log.replyOf, List.length_append, frames_eq _ fun k _ => len δ k, Log.frame, heads δ, List.length_cons]
  obtain ⟨b1, b2, b3⟩ := reply_bytes.1 (eb ▸ nats_lt b.val)
  have bytes : ∀ v ∈ Log.replyOf (Log.headOf H.toCalls 2 B ((parties st).map (G δ))) s ((parties st).map (G δ)), v < 256 := by
    refine reply_bytes.2 ⟨?_, b2, fun p hp => ?_⟩
    · simp only [Log.headOf, List.forall_mem_append, List.forall_mem_flatMap] at b1 ⊢
      refine ⟨⟨by simpa using b1.1.1, fun p _ v hv => ?_⟩, b1.2⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      exact Fin.isLt _
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      have := b3 _ (List.mem_map_of_mem hk)
      simp only [G] at this ⊢
      split_ifs at this ⊢
      · simp only [partBytes, if_pos lc, List.forall_mem_append] at this ⊢
        exact ⟨this.1, pack_bytes _⟩
      · exact this
  obtain ⟨b', eb'⟩ : ∃ b' : alloc.vec.Vec U8, nats b'.val =
      Log.replyOf (Log.headOf H.toCalls 2 B ((parties st).map (G δ))) s ((parties st).map (G δ)) :=
    ⟨.from (List.map (fun y => ⟨BitVec.ofNat 8 y⟩) _) (by rw [List.length_map, lens]; exact b.property), by
      rw [alloc.vec.Vec.from_val, nats, List.map_map]
      exact (List.map_congr_left fun y hy => Nat.mod_eq_of_lt (bytes y hy)).trans (List.map_id' _)⟩
  have same : b'.length = b.length := (nats_length _).symm.trans ((congrArg _ eb').trans lens)
  have at_j : (parties st)[j.val - 1]? = some (pt j) := ej ▸ Params.parties_getElem? hs ((mem_parties hn).2 pw)
  have form : ∀ δ, G δ (pt j) = ct ++ pack12 (residues (pointList (ρ + δ))) := fun δ => by
    simp only [G, if_true, partBytes, if_pos lc]; rfl
  have shift : Shifted st j b b' := by
    refine ⟨_, s, _, ct, residues (pointList (ρ + 0)), residues (pointList (ρ + δ)), eb, by
      rw [List.getElem?_map, at_j, Option.map_some, form], lc, eb'.trans ?_, by
      rw [Params.residues_length, point_length hs.2.2.2.2], by
      simp only [Params.residues_length, point_length hs.2.2.2.2], fun x hx => ?_⟩
    · congr 1
      · simp only [Log.headOf, List.length_map, List.flatMap_map]
        congr 2
        refine List.flatMap_congr fun k hk => congrArg Log.bytesOf (p3 _ _ ((reply_bytes.1 bytes).2.2 _ (List.mem_map_of_mem hk))
          (b3 _ (List.mem_map_of_mem hk)) ?_ (len δ k))
        exact (len δ k).le.trans ((h5 _ (List.mem_map_of_mem hk)).le.trans (by norm_num))
      · refine List.ext_getElem? fun a => ?_
        obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 at_j
        by_cases c : j.val - 1 = a
        · rw [← c, List.getElem?_set_self (by rwa [List.length_map]), List.getElem?_map, at_j, Option.map_some, form]
        · rw [List.getElem?_set_ne c, List.getElem?_map, List.getElem?_map]
          refine Option.map_congr fun k hk => ?_
          obtain ⟨lt', ek⟩ := List.getElem?_eq_some_iff.1 hk
          have : k ≠ pt j := fun x => c ((List.Nodup.getElem_inj_iff (parties_rises hn).nodup).1 (ea.trans (ek.trans x).symm))
          simp only [G, if_neg this]
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact z.val_lt
  refine ⟨j, hj, fun c => ne (by rw [c]), verdict 0 true (by simp) bs bl.le f2 er, b, hb, b', shift, ?_, fun bs' e' => ?_⟩
  · obtain ⟨z, ez, hz⟩ := spec_imp_exists (Log.Proof.coordinator.1 H.toCalls hH.1 b'.slice)
    rw [ez, hz.2 ⟨_, s, _, (show nats b'.slice.val = _ from eb') ▸ (Log.Proof.whole_means H.toCalls).1 _ _ s _
      (by rw [List.length_map, parties_length]; omega) (s1 δ) s2 (s3 δ)⟩]
  · obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.1 hb
    refine verdict δ false (by simpa using seen) bs' (by rw [Slice.length, e', List.length_set]; exact bl.le) ?_ ?_
    · rw [e', List.map_set, same, ← eq, ← List.getElem_map (fun x : alloc.vec.Vec U8 => x.length + 5) (h := by simpa using lt),
        List.set_getElem_self]
      exact f2
    · rw [Log.strings, e', List.getElem?_map, List.getElem?_set_self lt, Option.map_some, eb']

end Run

/-- A false part draws a complaint. -/
theorem false_part (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    Control n pl 2 fun X st id r bs => @PartRefused X st id r bs := by
  obtain ⟨sk, vk, hh, hk, hs, ha, caller, ls, st, seed, secret, id, hn, hF, sure⟩ := strict_in n n4 n128 pl hp
  letI X := strict sk vk
  obtain ⟨ok, signer, vk', h⟩ := smooth (calls_are hh hk hs) (laws hk hs) (correct hs) big hF
    (sure.lucky fun _ => .repeat _ 0#u8)
  obtain ⟨r, bs, a, g⟩ := stages_at ok h (calls_are hh hk hs).1 2 (by omega)
  refine ⟨X, premises hh hk hs ha, caller, ls, st, seed, secret, id, _, r, bs, hn, hF, a,
    refused ok h (calls_are hh hk hs).1 sure g (fun _ _ _ _ => ?_) (fun _ _ _ c hc => ?_) fun a b ha hb l e => ?_⟩
  · show calls.post _ _ _ = calls.post _ _ _
    simp only [calls, read_ok (show hash.post _ _ _ = Result.ok _ from rfl)]
  · obtain ⟨N, hN⟩ : ∃ N : Usize, N.val = dealtLen st + 35 :=
      ⟨.ofNatCore _ (by have := dealtLen_le ok.2.2.2.2; scalar_tac), rfl⟩
    show (calls.weigh _ _ _ _ _).getD c 0 = _
    simp only [calls, read_ok (show hash.weigh _ _ _ _ _ = Result.ok _ from rfl), ← hN, num_eq, tabled_val, fvs]
    rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hN ▸ hc)]
    simp only [Option.map_some, Option.getD_some, Function.comp]
    split_ifs <;> rfl
  · have la : ∀ x : List ℕ, (∀ y ∈ x, y < 256) → x.length ≤ 2 ^ 31 → (sl x).length = x.length := fun x h1 h2 =>
      (nats_length _).symm.trans (congrArg List.length (sl_val h1 h2))
    show calls.part _ = calls.part _
    simp only [calls, read_ok (show hash.part _ = Result.ok _ from rfl), la a ha l, la b hb (e ▸ l), e]

end Refine.Seed.Witness
