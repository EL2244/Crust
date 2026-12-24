import Refine.Seed.Witness.Machine
import Refine.Seed.Proof.Top

/-! # An honest run of the code

All n parties make a member, and the coordinator delivers each round's replies. After eight rounds each member finishes
with a table under one root and a proof that certifies it. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open Honest (stateAt postAt Gets)
attribute [local irreducible] rising

section Code
variable [varve.Ext] (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
/-- j is the number of a party. -/
def Of (j : U16) : Prop := 1 ≤ j.val ∧ j.val ≤ st.n.val
/-- One round. Each member takes its delivery of the replies bs and gives its reply in bs', which the log takes as whole. -/
def Turn (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) (r' : ℕ → session.Member) (bs' : Slice (alloc.vec.Vec U8)) :
    Prop := bs'.length = st.n.val ∧ (∀ b ∈ bs'.val, log.whole b.slice = ok true) ∧
  ∀ j, Of st j → ∃ d, ∃ b ∈ bs'.val[j.val - 1]?, log.deliver bs j = ok d ∧
    session.Member.step (r j.val) st (id j.val) d.slice = ok (.Ok b, r' j.val)
/-- The members and their replies after k rounds. -/
inductive Ran : ℕ → (ℕ → session.Member) → Slice (alloc.vec.Vec U8) → Prop
  | start {r bs} : bs.val = [] → (∀ j, Of st j → session.Member.new st (id j.val) j (fresh j.val) = ok (r j.val)) → Ran 0 r bs
  | turn {k r bs r' bs'} : Ran k r bs → Turn st id r bs r' bs' → Ran (k + 1) r' bs'
/-- Each member finishes with a table under one root, and with a proof that certifies it. -/
def Done (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop := ∃ root, ∀ j, Of st j → ∃ d x r',
  log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok x, r') ∧
    table.Table.root x.table = ok root ∧ session.certified st root x.proof.slice = ok true
end Code

variable (H : Calls) (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
def owns (j : F) : Key := key (id j.val).own
def seeds (j : F) : Key := H.process j.val (wide (id j.val).secret) (key (fresh j.val)) (dig st.sid)
abbrev π (j : F) := proc (owns id) (seeds H st id fresh) j
abbrev es := envs H st (owns id) (seeds H st id fresh)
abbrev σ (k : ℕ) (j : F) := stateAt (plan H st st.n.val) (es H st id fresh) k j
abbrev y (k : ℕ) (j : F) := postAt (plan H st st.n.val) (es H st id fresh) k j
/-- The body and the parts of the post of i in round k + 1. -/
abbrev body (k : ℕ) (i : F) := bodyBytes H st (π H st id fresh i) (σ H st id fresh (k + 1) i) (y H st id fresh k i).2.1
abbrev pieces (k : ℕ) (i : F) := partsBytes H st (π H st id fresh i) (σ H st id fresh (k + 1) i) (y H st id fresh k i)

/-- What the run needs of its calls: the parties are ready, the keys of the session are made, each signature passes
under the key that its party listed or joined with, each ciphertext of the dealings decapsulates, and ML-DSA gives the
8n signatures of the run. -/
structure Smooth (signer : F → ext.SigningKey) (vk : F → List ℕ) : Prop where
  laws : Laws H
  ready : ∀ j ∈ party st, Ready H st (π H st id fresh j) (id j.val)
  keys : ∀ j ∈ party st, phaseKeys H st (π H st id fresh j) = some (signer j, vk j)
  lasting : ∀ j ∈ party st, ∀ c m r, ∀ s ∈ H.sign (id j.val).signing c m r,
    s.length = 3309 ∧ Log.signedBy H.toCalls st.keys j.val c m s
  phase : ∀ j ∈ party st, ∃ v ∈ H.phaseKey ((vk j).take 2592), ∀ c m r, ∀ s ∈ H.sign (signer j) c m r, H.verify v c m s
  exact : Honest.Exact (plan H st st.n.val) (es H st id fresh)
  signs : ∀ k < 8, ∀ j ∈ party st, (reply H st (π H st id fresh j) (σ H st id fresh (k + 1) j) (id j.val).signing (signer j)
    (y H st id fresh k j)).isSome

variable {H st id fresh} {signer : F → ext.SigningKey} {vk : F → List ℕ}

theorem number_at (k : ℕ) (j : F) : number (σ H st id fresh k j).last = if k ≤ 3 then k else min (k + 2) 10 := by
  rw [Honest.last_at]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | (rw [if_neg (by omega), min_eq_right (by omega)]; rfl)

theorem members_at {k : ℕ} (hk : 2 ≤ k) (i j : F) :
    _root_.Seed.Session.members (env H st (π H st id fresh i)) (σ H st id fresh k j) = party st :=
  env_eq i ▸ Honest.members_of i _ ((Honest.joins_at k j).trans (if_neg (by omega)))
theorem dealers_at {k : ℕ} (hk : 4 ≤ k) (i j : F) :
    _root_.Seed.Session.dealers (env H st (π H st id fresh i)) (σ H st id fresh k j) = party st :=
  env_eq i ▸ Honest.dealers_of i _ ((Honest.counted_at k j).trans (if_neg (by omega)))

theorem missing_at {k : ℕ} (hk : 4 ≤ k) (i j : F) :
    _root_.Seed.Session.missing (env H st (π H st id fresh i)) (σ H st id fresh k j) = ∅ :=
  env_eq i ▸ Honest.missing_of i _ ((Honest.counted_at k j).trans (if_neg (by omega)))

theorem context_eq (nd nd' : ℕ) (e) (m : _root_.Seed.Session.Member (model st) (types st)) :
    _root_.Seed.Session.context (plan H st nd) e m = _root_.Seed.Session.context (plan H st nd') e m := by
  unfold _root_.Seed.Session.context
  split <;> rfl

variable (hs : SetupOk st) (h : Smooth H st id fresh signer vk)
include hs h

theorem next_at {k : ℕ} (hk : k < 8) {j : F} (hj : j ∈ party st) (hr : Reached H st (π H st id fresh j) (σ H st id fresh k j)) {x}
    (g : k ≠ 0 → Gets (es H st id fresh) (y H st id fresh (k - 1)) j (inboxOf H st (π H st id fresh j) (σ H st id fresh k j) x)) :
    next H st (π H st id fresh j) (σ H st id fresh k j) x = some (σ H st id fresh (k + 1) j, y H st id fresh k j) := by
  have e := Honest.rounds (fits hs) h.exact hj k hk g
  rw [env_eq] at e
  by_cases c : k ≤ 3
  · rw [(one_plan H st _ _ x hr).1 st.n.val (by rw [number_at, if_pos c]; omega), e]
  · rw [next, planOf, dealers_at (by omega), (sizes hs).1, e]

theorem vk_eq {j : F} (hj : j ∈ party st) : (es H st id fresh j).vk = vk j ∧ (vk j).length ≤ 5184 := by
  have e := h.keys j hj
  refine ⟨by show ((phaseKeys H st _).map _).getD [] = _; rw [e]; rfl, ?_⟩
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  have := h.laws.2.2.1 _ a ha
  split_ifs at e
  · rw [← show a.2 = vk j from congrArg Prod.snd (Option.some.inj e)]; omega
  · obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
    have := h.laws.2.2.1 _ b hb
    rw [← (Prod.mk.inj e).2, List.length_append]; omega

omit h in
theorem slice_small (z) : (sliceBytes (st := st) st.n.val z).length < 2 ^ 30 := by
  have := width_small hs
  cases z with
  | none => simp [sliceBytes]
  | some z =>
    rw [sliceBytes, Option.map_some, Option.getD_some, packF_length, List.length_take]
    unfold packedLen; omega

omit h in
theorem part_small (z : Option (_root_.Seed.Session.Part (model st) (types st))) (hz : ∀ w ∈ z, w.1.length = 1568) :
    (partBytes z).length < 2 ^ 30 := by
  have := dealtLen_le hs.2.2.2.2
  rcases z with _ | ⟨c, _ | r⟩
  · simp [partBytes]
  all_goals
    have l : c.length = 1568 := hz _ rfl
    rw [partBytes, if_pos l, List.length_append, l, restBytes]
  · simp
  · rw [Option.map_some, Option.getD_some, packF_length, point_length hs.2.2.2.2]; unfold packedLen; omega

/-- The bodies and parts of the run are short. -/
theorem small {k : ℕ} (hk : k < 8) {j : F} (hj : j ∈ party st) : (body H st id fresh k j).length < 2 ^ 30 ∧
    ((pieces H st id fresh k j).length = 0 ∨ (pieces H st id fresh k j).length = st.n.val) ∧
    ∀ p ∈ pieces H st id fresh k j, p.length < 2 ^ 30 := by
  obtain ⟨hn, -, hf, -⟩ := setup_sizes hs
  have hp := hs.2.2.2.2
  interval_cases k
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (H.kemKey _ ++ (es H st id fresh j).vk).length < _
    rw [List.length_append, (h.laws.1 _).1, (vk_eq hs h hj).1]; have := (vk_eq hs h hj).2; omega
  · refine ⟨?_, .inr (List.length_map _ |>.trans parties_length), fun p hp' => ?_⟩
    · show (packF (responses _ _ _).flatten).length < _
      rw [packF_length, responses, ← List.flatMap_def, flatMap_const _ _ 36 fun _ _ => blind_length _, List.length_cons,
        following_length]
      unfold packedLen; omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp'
      exact part_small hs _ fun w hw => (congrArg List.length (Honest.parts_fst i j w hw)).trans
        (h.laws.2.1 _ _ (h.laws.1 _).2)
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (List.flatMap _ _).length < _
    rw [flatMap_const _ _ 49 fun i _ => by split <;> simp [bytesOf_length], rising_length, members_at (by omega), (sizes hs).1]
    omega
  · exact ⟨by show ([] : List ℕ).length < _; simp, .inl rfl, fun _ hp => by cases hp⟩
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (packF _).length < _
    rw [packF_length, coin_length]; decide
  · refine ⟨?_, .inr (List.length_map _ |>.trans parties_length), fun p hp' => ?_⟩
    · show (packF (shownList (_root_.Seed.Session.missing _ _) _)).length < _
      rw [missing_at (by omega), shownList, rising_empty, List.flatMap_nil]
      decide
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp'
      rw [dealers_at (by omega), (sizes hs).1]; exact slice_small hs _
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (sliceBytes _ _).length < _
    rw [dealers_at (by omega), (sizes hs).1]; exact slice_small hs _
  · exact ⟨by show (Log.bytesOf _).length < _; rw [bytesOf_length]; omega, .inl rfl, fun _ hp => by cases hp⟩

omit hs h in
theorem lookup {keys : setup.Keyring} {l : List F} {v : F → mldsa.verify.PublicKey} (h1 : nats keys.parties.val = l.map ZMod.val)
    (h2 : keys.keys.val = l.map v) {j : F} (hj : j ∈ l) (c m s) : Log.signedBy H.toCalls keys j.val c m s = H.verify (v j) c m s := by
  have e : (l.map ZMod.val).idxOf? j.val = some (l.idxOf j) := by
    clear h1 h2
    induction l with
    | nil => cases hj
    | cons a l ih =>
      by_cases c : a = j
      · subst c; simp [List.idxOf?_cons]
      · have : a.val ≠ j.val := fun e => c (ZMod.val_injective 3329 e)
        simp [List.idxOf?_cons, c, this, ih ((List.mem_cons.1 hj).resolve_left (Ne.symm c))]
  rw [Log.signedBy, h1, h2, e, Option.bind_some, List.getElem?_map, List.getElem?_idxOf hj]
  rfl

omit hs h in
variable (H st id fresh) in
/-- The members and replies after k rounds. -/
structure Stage (signer : F → ext.SigningKey) (k : ℕ) (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop where
  reached : ∀ j ∈ party st, Reached H st (π H st id fresh j) (σ H st id fresh k j)
  holds : ∀ j ∈ party st, Holds H st (π H st id fresh j) (σ H st id fresh k j) (r j.val)
  length : bs.length = if k = 0 then 0 else st.n.val
  before : k ≠ 0 → ∀ j ∈ party st, Reached H st (π H st id fresh j) (σ H st id fresh (k - 1) j) ∧
    ∃ x, next H st (π H st id fresh j) (σ H st id fresh (k - 1) j) x = some (σ H st id fresh k j, y H st id fresh (k - 1) j)
  replies : k ≠ 0 → ∀ j ∈ party st, (Log.strings bs)[j.val - 1]? =
    reply H st (π H st id fresh j) (σ H st id fresh k j) (id j.val).signing (signer j) (y H st id fresh (k - 1) j)

variable {r : ℕ → session.Member} {bs : Slice (alloc.vec.Vec U8)} {k : ℕ}

/-- The reply of i is its post under a signature of the key of the step. -/
theorem Stage.signed (g : Stage H st id fresh signer (k + 1) r bs) (hk : k < 8) {i : F} (hi : i ∈ party st) (j : F) :
    let step := number (σ H st id fresh (k + 1) j).last
    ∃ c, ∃ s ∈ H.sign (if step = 1 ∨ step = 10 then (id i.val).signing else signer i) Log.context (Log.bytesOf (Log.idOf H.toCalls
      (contextOf st (y H st id fresh k j).1) i.val step (body H st id fresh k i) (pieces H st id fresh k i))) c,
      (Log.strings bs)[i.val - 1]? = some (Log.replyOf (Log.headOf H.toCalls step (body H st id fresh k i)
        (pieces H st id fresh k i)) s (pieces H st id fresh k i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.signs k hk i hi)
  have e := (g.replies (by omega) i hi).trans hb
  obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 hb
  rw [Honest.last_at (k + 1) j, ← Honest.last_at (k + 1) i, ← Honest.context_at k hk j i, Honest.context_at k hk i i]
  exact ⟨_, s, hs', e⟩

theorem head_small (hk : k < 8) {i : F} (hi : i ∈ party st) (step : ℕ) :
    (Log.headOf H.toCalls step (body H st id fresh k i) (pieces H st id fresh k i)).length < 2 ^ 31 := by
  obtain ⟨a, b, -⟩ := small hs h hk hi
  have := hs.2.1
  rw [Log.Proof.headOf_eq, List.length_append, List.length_append, Log.Proof.flat_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

theorem Stage.fits (g : Stage H st id fresh signer k r bs) (hk : k ≤ 8) (big : 2 ^ 63 ≤ Usize.max) :
    bs.length < 2 ^ 16 ∧ (bs.val.map fun x => x.length + 5).sum ≤ Usize.max := by
  have hn := hs.2.1
  have hl := g.length
  have l : bs.val.length ≤ 128 := by split_ifs at hl <;> simp only [Slice.length] at hl <;> omega
  refine ⟨by simp only [Slice.length]; omega, (List.sum_le_card_nsmul _ (2 ^ 40) fun x hx => ?_).trans (by
    rw [List.length_map, smul_eq_mul]; omega)⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
  obtain _ | k := k
  · simp only [Slice.length, if_true] at hl; omega
  simp only [Slice.length, Nat.succ_ne_zero, if_false] at hl
  have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
  have hi : ((a + 1 : ℕ) : F) ∈ party st := (mem_committee hn).2 (by omega)
  obtain ⟨c, s, h1, e⟩ := g.signed hs h (by omega) hi 0
  rw [ev, Nat.add_sub_cancel, Log.strings, List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some] at e
  have := congrArg List.length (Option.some.inj e)
  have h2 := h.laws.2.2.2.1 _ _ _ _ s h1
  have h3 := head_small hs h (k := k) (by omega) hi (number (σ H st id fresh (k + 1) 0).last)
  obtain ⟨-, h4, h5⟩ := small hs h (k := k) (by omega) hi
  have h6 := frames_length _ (2 ^ 30) fun p hp => (h5 p hp).le
  simp only [nats_length, Log.replyOf, List.length_append, Log.frame, List.length_cons, List.length_nil] at this
  have h7 : (pieces H st id fresh k (a + 1 : ℕ)).length * (2 ^ 30 + 4) ≤ 128 * (2 ^ 30 + 4) := Nat.mul_le_mul_right _ (by omega)
  show bs.val[a].val.length + 5 ≤ _
  omega

/-- What reader j reads of the delivery: the post of each party and no other, with no clash. -/
theorem Stage.reads (g : Stage H st id fresh signer (k + 1) r bs) (hk : k < 8) {j : F} (hj : j ∈ party st) {keys : setup.Keyring}
    (hkeys : ∀ i ∈ party st, ∀ c m r, ∀ s ∈ H.sign (if number (σ H st id fresh (k + 1) j).last = 1 ∨
      number (σ H st id fresh (k + 1) j).last = 10 then (id i.val).signing else signer i) c m r,
      Log.signedBy H.toCalls keys i.val c m s) :
    let d := Log.delivered (Log.strings bs) j.val
    (∀ run i a, ¬ Log.Clash H.toCalls run i d a) ∧ ∃ ps ∈ Log.posts H.toCalls st.n.val keys (contextOf st (y H st id fresh k j).1)
      (number (σ H st id fresh (k + 1) j).last) j.val d, (∀ i ∉ party st, Log.inbox d ps i = none) ∧ ∀ i ∈ party st,
      ∃ a c, ∃ s ∈ H.sign (if number (σ H st id fresh (k + 1) j).last = 1 ∨ number (σ H st id fresh (k + 1) j).last = 10
        then (id i.val).signing else signer i) Log.context (Log.bytesOf a) c, Log.inbox d ps i =
        some ⟨a, (pieces H st id fresh k i).map H.part, body H st id fresh k i, s, (pieces H st id fresh k i)[j.val - 1]?, false⟩ := by
  intro d
  have hn := hs.2.1
  obtain ⟨j1, j2⟩ := (mem_committee hn).1 hj
  have hl : (Log.strings bs).length ≤ st.n.val := by rw [Log.strings, List.length_map]; exact (g.length.trans (if_neg (by omega))).le
  have hb : ∀ b ∈ Log.strings bs, ∀ x ∈ b, x < 256 := fun b hb => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
  obtain ⟨hd, es, he, hes⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) hl hb rfl
  refine ⟨?_, ?_⟩
  · rintro run i a ⟨es', he', x, hx, z, hz, e1, e2, ne, -⟩
    obtain rfl := Option.some.inj (he.symm.trans he')
    have hnd : (es.map (·.sender)).Nodup := by simpa [← hes, Function.comp_def] using Log.Proof.passed_senders (Log.strings bs) j.val
    exact ne (by rw [List.inj_on_of_nodup_map hnd hx hz (e1.trans e2.symm)])
  obtain ⟨ps, hp, trip⟩ := Log.Proof.round_trip H.toCalls st.n.val keys (contextOf st (y H st id fresh k j).1)
    (number (σ H st id fresh (k + 1) j).last) j.val (Log.strings bs) (by omega) hl j1 j2 hb
  refine ⟨ps, hp, fun i hi => Option.eq_none_iff_forall_not_mem.2 fun m hm => hi ((mem_committee hn).2
    (by have := (Log.Proof.posts_mean _ _ _ _ _ _ _ hd ps hp).2.2 i m hm; exact ⟨this.1, this.2.1⟩)), fun i hi => ?_⟩
  obtain ⟨i1, i2⟩ := (mem_committee hn).1 hi
  obtain ⟨c, s, h1, e⟩ := g.signed hs h hk hi j
  obtain ⟨-, h4, h5⟩ := small hs h hk hi
  have := trip (i.val - 1) _ s _ e h4 ((head_small hs h hk hi _).trans (by norm_num))
    ((h.laws.2.2.2.1 _ _ _ _ s h1).trans (by norm_num)) (fun p hp => (h5 p hp).trans (by norm_num))
    (by rw [Nat.sub_add_cancel i1]; exact hkeys i hi _ _ _ s h1)
  rw [Nat.sub_add_cancel i1, cast_val] at this
  exact ⟨_, c, s, h1, this⟩

omit hs h in
theorem holds_context (g : Stage H st id fresh signer (k + 1) r bs) (hk : k < 8) {j : F} (hj : j ∈ party st) :
    dig (r j.val).context = contextOf st (y H st id fresh k j).1 := by
  rw [(g.holds j hj).2.2.1, planOf, context_eq _ st.n.val, ← env_eq, Honest.context_at k hk j j]

/-- The ring under which a member reads the posts of a step accepts their signatures. -/
theorem Stage.ring (g : Stage H st id fresh signer (k + 1) r bs) (hk : k < 7) {j : F} (hj : j ∈ party st) :
    ∀ i ∈ party st, ∀ c m x, ∀ s ∈ H.sign (if number (σ H st id fresh (k + 1) j).last = 1 ∨
      number (σ H st id fresh (k + 1) j).last = 10 then (id i.val).signing else signer i) c m x,
      Log.signedBy H.toCalls (if number (σ H st id fresh (k + 1) j).last = 1 then st.keys else (r j.val).keys) i.val c m s := by
  intro i hi c m x s hs'
  obtain rfl | k0 := Nat.eq_zero_or_pos k
  · exact (h.lasting i hi c m x s hs').2
  have n1 : number (σ H st id fresh (k + 1) j).last ≠ 1 := by rw [number_at]; split_ifs <;> omega
  have n2 : number (σ H st id fresh (k + 1) j).last ≠ 10 := by rw [number_at]; split_ifs <;> omega
  rw [if_neg (not_or.2 ⟨n1, n2⟩)] at hs'
  have : Nonempty mldsa.verify.PublicKey := ⟨(h.phase i hi).choose⟩
  choose! v hv using h.phase
  obtain ⟨r1, r2⟩ := (g.holds j hj).2.2.2.2.2.2.2.2.1
  rw [members_at (by omega), present_total _ _ v fun a ha => by
    rw [Honest.joins_at, if_neg (by omega), Honest.joins, Honest.all_pos _ (mem_rising.1 ha), Option.bind_some,
      (vk_eq hs h (mem_rising.1 ha)).1]
    exact (hv a (mem_rising.1 ha)).1, List.map_map] at r1 r2
  rw [if_neg n1, lookup r1 r2 (mem_rising.2 hi)]
  exact (hv i hi).2 c m x s hs'

/-- A member reads the posts of the round before. -/
theorem Stage.gets (g : Stage H st id fresh signer k r bs) (hk : k < 8) {j : F} (hj : j ∈ party st) :
    let d := Log.delivered (Log.strings bs) j.val
    ¬ Clashes H st (π H st id fresh j) (σ H st id fresh k j) (r j.val) d ∧
    ∃ x ∈ delivered H st (π H st id fresh j) (σ H st id fresh k j) (r j.val) d, k ≠ 0 →
      Gets (es H st id fresh) (y H st id fresh (k - 1)) j (inboxOf H st (π H st id fresh j) (σ H st id fresh k j) x) := by
  intro d
  obtain _ | k := k
  · exact ⟨fun c => by have := c.1; rw [number_at] at this; simp at this, _, rfl, fun c => absurd rfl c⟩
  obtain ⟨clash, ps, hp, off, on⟩ := g.reads hs h (by omega) hj (g.ring hs h (by omega) hj)
  refine ⟨fun ⟨_, _, _, _, _, _, _, c⟩ => clash _ _ _ c, Log.inbox d ps, ?_, fun _ => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [delivered, if_neg (show _ ≠ 0 by rw [number_at]; split_ifs <;> omega), holds_context g (by omega) hj]
    exact Option.mem_map_of_mem _ hp
  · rw [inboxOf, off i hi]; rfl
  · obtain ⟨a, c, s, -, e⟩ := on i hi
    obtain ⟨b1, x, b2⟩ := g.before (by omega) i hi
    obtain ⟨z, hz, z1, z2, z3⟩ := reads_back H st _ _ _ _ _ x _ _ _ a s h.laws (h.ready i hi) (h.ready j hj)
      (by rw [h.keys i hi]; rfl) b1 b2 (g.reached j hj) (by rw [Honest.last_at, Honest.last_at])
      (by rw [Honest.joins_at, Honest.joins_at]) (by rw [Honest.counted_at, Honest.counted_at])
    simp only [proc, cast_val] at hz z2 z3
    refine ⟨z.2.1, by rw [inboxOf, e, Option.bind_some]; exact hz.trans (by rw [← z1, ← z2]), fun ne some => z3
      (fun c => ne (ZMod.val_injective 3329 c).symm) ?_⟩
    obtain rfl | k0 := Nat.eq_zero_or_pos k
    · cases some
    · exact (members_at (by omega) i i).ge hj

variable [varve.Ext] (hH : CallsAre H)
include hH
omit h in
theorem of_iff {j : U16} (hj : Of st j) : pt j ∈ party st ∧ (pt j).val = j.val := by
  have := hs.2.1
  have e : (pt j).val = j.val := val_cast (by have := hj.2; omega)
  exact ⟨(mem_committee this).2 (e ▸ hj), e⟩

/-- The replies of a round are whole. -/
theorem Stage.whole (g : Stage H st id fresh signer (k + 1) r bs) (hk : k < 8) : ∀ b ∈ bs.val, log.whole b.slice = ok true := by
  intro v hv
  have hn := hs.2.1
  have hl := g.length
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hv
  simp only [Slice.length, Nat.succ_ne_zero, if_false] at hl
  have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
  have hi : ((a + 1 : ℕ) : F) ∈ party st := (mem_committee hn).2 (by omega)
  obtain ⟨c, s, h1, e⟩ := g.signed hs h hk hi 0
  rw [ev, Nat.add_sub_cancel, Log.strings, List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some] at e
  obtain ⟨-, h4, h5⟩ := small hs h hk hi
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Log.Proof.coordinator.1 H.toCalls hH.1 bs.val[a].slice)
  rw [ez, hz.2 ⟨_, s, _, (show nats bs.val[a].slice.val = _ from Option.some.inj e) ▸ (Log.Proof.whole_means H.toCalls).1 _ _ s _
    (by omega) ((head_small hs h hk hi _).trans (by norm_num)) ((h.laws.2.2.2.1 _ _ _ _ s h1).trans (by norm_num))
    fun p hp => (h5 p hp).trans (by norm_num)⟩]

/-- One round of the code. -/
theorem Stage.turn (g : Stage H st id fresh signer k r bs) (hk : k < 8) :
    ∃ r' bs', Turn st id r bs r' bs' ∧ Stage H st id fresh signer (k + 1) r' bs' := by
  suffices ∃ r' bs', (bs'.length = st.n.val ∧ ∀ j, Of st j → ∃ d, ∃ b ∈ bs'.val[j.val - 1]?, log.deliver bs j = ok d ∧
      session.Member.step (r j.val) st (id j.val) d.slice = ok (.Ok b, r' j.val)) ∧
      Stage H st id fresh signer (k + 1) r' bs' from
    let ⟨r', bs', t, g'⟩ := this; ⟨r', bs', ⟨t.1, g'.whole hs h hH hk, t.2⟩, g'⟩
  have hn := hs.2.1
  have one : ∀ a : ℕ, ∃ b r', (a : F) ∈ party st → a < 3329 → (∀ (j : U16) d, j.val = a → log.deliver bs j = ok d →
      session.Member.step (r a) st (id a) d.slice = ok (.Ok b, r')) ∧
      Holds H st (π H st id fresh a) (σ H st id fresh (k + 1) a) r' ∧
      some (octets b) = reply H st (π H st id fresh a) (σ H st id fresh (k + 1) a) (id a).signing (signer a) (y H st id fresh k a) ∧
      ∃ x, next H st (π H st id fresh a) (σ H st id fresh k a) x = some (σ H st id fresh (k + 1) a, y H st id fresh k a) := by
    intro a
    by_cases ha : (a : F) ∈ party st ∧ a < 3329
    swap
    · exact ⟨alloc.vec.Vec.new _, r 0, fun a1 a2 => absurd ⟨a1, a2⟩ ha⟩
    have ev := val_cast ha.2
    obtain ⟨f1, f2⟩ := g.fits hs h hk.le (h.ready _ ha.1).1
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs ⟨BitVec.ofNat 16 a⟩ f1 f2)
    have ea : (⟨BitVec.ofNat 16 a⟩ : U16).val = a := by
      show (BitVec.ofNat 16 a).toNat = a; rw [BitVec.toNat_ofNat]; omega
    obtain ⟨nc, x, hx, gx⟩ := g.gets hs h hk ha.1
    have en := next_at hs h hk ha.1 (g.reached _ ha.1) gx
    obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists (Session.Proof.round H st _ _ _ _ d.slice _ _ hH h.laws (h.ready _ ha.1)
      (h.keys _ ha.1) (g.reached _ ha.1) (g.holds _ ha.1))
    rw [show nats d.slice.val = Log.delivered (Log.strings bs) (a : F).val from hd.trans (by rw [ea, ev])] at ho
    rw [ev] at eo
    obtain ho := ho.resolve_left nc
    rw [hx] at ho
    simp only [en] at ho
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.signs k hk _ ha.1)
    obtain ⟨h1, h2⟩ := ho
    rw [hb] at h2
    rcases o with v | _ <;> cases h2
    refine ⟨v, r', fun _ _ => ⟨fun j d' ej e' => ?_, h1, by rw [← ev] at hb ⊢; simpa only [cast_val] using hb.symm, x, en⟩⟩
    obtain rfl : j = ⟨BitVec.ofNat 16 a⟩ := UScalar.eq_of_val_eq (ej.trans ea.symm)
    obtain rfl : d' = d := ((spec_ok (p := (· = d)) _).1 (e' ▸ ed ▸ (spec_ok (p := (· = d)) d).2 rfl))
    exact eo
  choose B R hB using one
  have big := usize_big
  have atj : ∀ j ∈ party st, ((j.val : ℕ) : F) ∈ party st ∧ j.val < 3329 := fun j hj => ⟨by rwa [cast_val], j.val_lt⟩
  have get : ∀ a, 1 ≤ a → a ≤ st.n.val → ((List.range' 1 st.n.val).map B)[a - 1]? = some (B a) := fun a a1 a2 => by
    rw [List.getElem?_map, List.getElem?_range' (by omega), Option.map_some]; congr; omega
  refine ⟨R, .from ((List.range' 1 st.n.val).map B) (by simp; omega), ⟨by simp, fun j hj => ?_⟩, fun j hj => ?_,
    fun j hj => ?_, by simp, fun _ j hj => ?_, fun _ j hj => ?_⟩
  · obtain ⟨p, e⟩ := of_iff hs hH hj
    obtain ⟨f1, f2⟩ := g.fits hs h hk.le (h.ready _ p).1
    obtain ⟨d, ed, -⟩ := spec_imp_exists (Log.Proof.deliver_spec bs j f1 f2)
    exact ⟨d, B j.val, by simpa using get _ hj.1 hj.2, ed, (hB j.val p (e ▸ (pt j).val_lt)).1 j d rfl ed⟩
  · obtain ⟨x, e⟩ := (hB _ (atj j hj).1 (atj j hj).2).2.2.2
    rw [cast_val] at e
    exact .step x (g.reached j hj) e
  · simpa only [cast_val] using (hB _ (atj j hj).1 (atj j hj).2).2.1
  · exact ⟨g.reached j hj, by simpa only [cast_val, Nat.add_sub_cancel] using (hB _ (atj j hj).1 (atj j hj).2).2.2.2⟩
  · obtain ⟨j1, j2⟩ := (mem_committee hn).1 hj
    have := (hB _ (atj j hj).1 (atj j hj).2).2.2.1
    rw [cast_val] at this
    rw [Log.strings, List.getElem?_map, show (Slice.from _ _).val = (List.range' 1 st.n.val).map B by simp, get _ j1 j2]
    exact this

/-- The end: each member finishes with the table of the run. -/
theorem Stage.done (g : Stage H st id fresh signer 8 r bs) : Done st r bs := by
  have hn := hs.2.1
  have sub : (Honest.final (plan H st st.n.val) (es H st id fresh)).dealers ⊆ party st ∧
      (Honest.final (plan H st st.n.val) (es H st id fresh)).listed ⊆ party st := ⟨dom_sub _, dom_sub _⟩
  obtain ⟨root, hroot⟩ : ∃ a, dig a = (plan H st st.n.val).root (Honest.final (plan H st st.n.val) (es H st id fresh)) :=
    ⟨_, Refine.Seed.Proof.Games.dig_digArr _⟩
  refine ⟨root, fun j hj => ?_⟩
  obtain ⟨p, e⟩ := of_iff hs hH hj
  have rd := h.ready _ p
  obtain ⟨f1, f2⟩ := g.fits hs h le_rfl rd.1
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs j f1 f2)
  have n10 : number (σ H st id fresh (7 + 1) (pt j)).last = 10 := by rw [number_at]; rfl
  obtain ⟨-, ps, hp, -, on⟩ := g.reads hs h (k := 7) (by omega) p (keys := st.keys) fun i hi c m x s a => by
    rw [n10, if_pos (.inr rfl)] at a; exact (h.lasting i hi c m x s a).2
  rw [n10, e, ← hd] at hp on
  obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists (Session.Proof.finish H st _ _ _ _ d.slice hH rd (g.reached _ p) (g.holds _ p))
  obtain ⟨z, -, hz, wz⟩ := spec_imp_exists (Log.Proof.read_spec H.toCalls st.n st.keys st.sid 10#u8 j d.slice hH.1 rd.2.2.1
    (by omega))
  replace hp : Log.posts H.toCalls st.n.val st.keys (dig st.sid) 10 j.val (nats d.slice.val) = some ps := hp
  rw [if_pos (show 1 ≤ j.val ∧ j.val ≤ st.n.val from hj), show (10#u8 : U8).val = 10 from rfl, hp] at hz
  rcases z with z | _ <;> cases hz
  rw [show (σ H st id fresh 8 (pt j)).table = some (Honest.final _ _) from rfl] at ho
  simp only [show (π H st id fresh (pt j)).me = j.val from e, hp, planOf, dealers_at (show 4 ≤ 8 by omega), (sizes hs).1] at ho
  rw [if_neg (not_lt.2 ?_)] at ho
  · obtain ⟨x, eo', t1, -, -, pr⟩ := ho
    cases eo'
    obtain ⟨t, ht, tis⟩ : ∃ x ∈ (r (pt j).val).table, TableIs H (Honest.final (plan H st st.n.val) (es H st id fresh)) x :=
      (g.holds _ p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain rfl : x.table = t := Option.some.inj (t1.trans ht)
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (root_is hH hs st.n.val tis sub.1 sub.2)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Ends.certified_spec hH hs rd.2.2.1 root x.proof.slice)
    exact ⟨d, x, _, ed, e ▸ eo, dig_inj (ha.trans hroot.symm) ▸ ea, hc.2 (hroot ▸ pr) ▸ ec⟩
  · refine (sizes hs).2.1.trans ?_
    rw [← List.length_map (f := fun q => (q.sender : F))]
    refine (card_le_card fun i hi => List.mem_toFinset.2 ?_).trans (List.toFinset_card_le _)
    obtain ⟨a, c, s, hs', ei⟩ := on i hi
    rw [if_pos (.inr rfl)] at hs'
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.1 ei
    have mem := List.mem_of_find?_eq_some hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
    simp only [Log.Message.mk.injEq] at eq
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true ⟨eq.2.1, ?_, eq.2.2.1⟩⟩, by simpa using List.find?_some hq⟩
    have l := congrArg List.length eq.2.2.2.1
    rw [(h.lasting i hi _ _ _ s hs').1] at l
    exact (span_length (wz z rfl w hw).2.1).symm.trans ((congrArg List.length (span_eq _ _).symm).trans l)

/-- A smooth run of the code goes through its eight rounds. -/
theorem stages : ∃ r bs, Ran st id fresh 8 r bs ∧ Stage H st id fresh signer 8 r bs := by
  have hn := hs.2.1
  have start : ∀ a : ℕ, ∃ m, ∀ j : U16, j.val = a → a ≤ 128 → session.Member.new st (id a) j (fresh a) = ok m ∧
      Holds H st ⟨a, key (id a).own, H.process a (wide (id a).secret) (key (fresh a)) (dig st.sid)⟩ {} m := fun a => by
    by_cases ha : ∃ j : U16, j.val = a ∧ a ≤ 128
    · obtain ⟨j, rfl, hj⟩ := ha
      obtain ⟨m, e, hm⟩ := spec_imp_exists (Session.Proof.new H st (id j.val) j (fresh j.val) hH hj)
      exact ⟨m, fun j' e' _ => by rw [UScalar.eq_of_val_eq e']; exact ⟨e, hm⟩⟩
    · obtain ⟨m, -⟩ := spec_imp_exists (Session.Proof.new H st (id 0) 0#u16 (fresh 0) hH (by simp))
      exact ⟨m, fun j e a => absurd ⟨j, e, a⟩ ha⟩
  choose r0 h0 using start
  have all : ∀ k ≤ 8, ∃ r bs, Ran st id fresh k r bs ∧ Stage H st id fresh signer k r bs := fun k hk => by
    induction k with
    | zero =>
      refine ⟨r0, (alloc.vec.Vec.new _).slice, .start rfl fun j hj => (h0 _ j rfl (hj.2.trans hn)).1,
        fun _ _ => .start, fun j hj => ?_, rfl, fun c => absurd rfl c, fun c => absurd rfl c⟩
      have := ((mem_committee hn).1 hj).2
      exact (h0 j.val ⟨BitVec.ofNat 16 j.val⟩ (by show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega)
        (by omega)).2
    | succ k ih =>
      obtain ⟨r, bs, a, g⟩ := ih (by omega)
      obtain ⟨r', bs', t, g'⟩ := g.turn hs h hH (by omega)
      exact ⟨r', bs', a.turn t, g'⟩
  exact all 8 le_rfl

/-- A smooth run of the code ends with a certified table at each member. -/
theorem runs : ∃ r bs, Ran st id fresh 8 r bs ∧ Done st r bs :=
  let ⟨r, bs, a, g⟩ := stages hs h hH
  ⟨r, bs, a, g.done hs h hH⟩

end Refine.Seed.Witness
