import Refine.Seed.Witness.Refused
import Refine.Seed.Proof.Bridge.Held

/-! # The controls on signatures and on keys -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open Refine.Seed.Proof (Model.small Model.pt_mem Games.key_keyArr)
attribute [local irreducible] rising

section Stages
variable [varve.Ext] {H : Calls} {st : setup.Setup} {id : ℕ → setup.Identity} {fresh : ℕ → Array U8 32#usize}
  {signer : F → ext.SigningKey} {vk : F → List ℕ}

/-- A smooth run of the code goes through its first k rounds. -/
theorem stages_at (hs : SetupOk st) (h : Smooth H st id fresh signer vk) (hH : CallsAre H) :
    ∀ k ≤ 8, ∃ r bs, Ran st id fresh k r bs ∧ Stage H st id fresh signer k r bs := by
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
  intro k hk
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

/-- What reader k reads of short replies at the step join. -/
theorem joined_of (hH : CallsAre H) (hs : SetupOk st) (hk : Log.KeysOk st.keys) (big : 2 ^ 63 ≤ Usize.max)
    {bs : Slice (alloc.vec.Vec U8)} (hl : bs.val.length ≤ st.n.val) (hb : ∀ b ∈ bs.val, b.val.length ≤ 2 ^ 33) {k : U16}
    (hk' : Of st k) {ps} (hp : Log.posts H.toCalls st.n.val st.keys (dig st.sid) 1 k.val
      (Log.delivered (Log.strings bs) k.val) = some ps) :
    ∃ l, Joined st bs k l ∧ l.map (·.val) = ps.map (·.sender) := by
  have hn := hs.2.1
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs k (by simp only [Slice.length]; omega)
    ((List.sum_le_card_nsmul _ (2 ^ 34) fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have := hb v hv
      show v.val.length + 5 ≤ _
      omega).trans (by rw [List.length_map, smul_eq_mul]; omega)))
  obtain ⟨z, ez, hz, -⟩ := spec_imp_exists (Log.Proof.read_spec H.toCalls st.n st.keys st.sid 1#u8 k d.slice hH.1 hk
    (by omega))
  rw [if_pos (show 1 ≤ k.val ∧ k.val ≤ st.n.val from hk'), show (1#u8 : U8).val = 1 from rfl,
    show nats d.slice.val = _ from hd, hp] at hz
  rcases z with z | _ <;> cases hz
  exact ⟨_, ⟨d, z, ed, ez, rfl⟩, by rw [List.map_map, List.map_map]; rfl⟩

omit [varve.Ext] in
theorem mem_senders {l : List U16} {ps : List Log.Posted} (e : l.map (·.val) = ps.map (·.sender)) {j : U16} :
    j ∈ l ↔ ∃ p ∈ ps, p.sender = j.val := by
  rw [← List.mem_map (f := fun p : Log.Posted => p.sender), ← e, List.mem_map]
  exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨a, h, c⟩ => UScalar.eq_of_val_eq c ▸ h⟩

/-- If a post's digest begins with its sender and a signature passes only on a message that begins as it does, the reply
of one party is dropped in the place of another. -/
theorem signature_refused (hH : CallsAre H) (hs : SetupOk st) (h : Smooth H st id fresh signer vk)
    (hP : ∀ r j b, j < 256 → (Log.bytesOf (H.post r j b)).headD 0 = j)
    (hV : ∀ k c d s, (∀ x ∈ s, x < 256) → s.length ≤ 2 ^ 31 → H.verify k c (Log.bytesOf d) s → s.headD 0 = (Log.bytesOf d).headD 0)
    {r bs} (g : Stage H st id fresh signer (0 + 1) r bs) : SignatureRefused st bs := by
  intro i j k hi hj hk ne
  have hn := hs.2.1
  obtain ⟨pi, ei⟩ := of_iff hs hH hi
  obtain ⟨pj, ej⟩ := of_iff hs hH hj
  have rd := h.ready _ pi
  have hl : bs.val.length = st.n.val := g.length
  -- The reply of each party.
  have each : ∀ a ∈ party st, ∃ body s, (Log.strings bs)[a.val - 1]? = some (Log.replyOf (Log.headOf H.toCalls 1 body []) s []) ∧
      (Log.headOf H.toCalls 1 body []).length < 2 ^ 31 ∧ s.length = 3309 ∧
      Log.signedBy H.toCalls st.keys a.val Log.context (Log.bytesOf (Log.idOf H.toCalls (dig st.sid) a.val 1 body [])) s :=
    fun a ha => by
      obtain ⟨c, s, h1, e⟩ := g.signed hs h (by omega) ha a
      exact ⟨_, s, e, head_small hs h (k := 0) (by omega) ha 1, h.lasting a ha _ _ _ s h1⟩
  have short : ∀ b ∈ bs.val, b.val.length ≤ 2 ^ 33 := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb
    have ev : ((a + 1 : ℕ) : F).val = a + 1 := val_cast (by omega)
    obtain ⟨body, s, e, l1, l2, -⟩ := each _ ((mem_committee hn).2 (by rw [ev]; omega))
    rw [ev, Nat.add_sub_cancel, Log.strings, List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some] at e
    have := congrArg List.length (Option.some.inj e)
    simp only [nats_length, Log.replyOf, List.length_append, Log.frame, List.length_cons, List.length_nil,
      List.flatMap_nil] at this
    omega
  -- A party whose reply stands in its place is read.
  have found : ∀ bs' : Slice (alloc.vec.Vec U8), bs'.val.length = st.n.val → ∃ ps, Log.posts H.toCalls st.n.val st.keys
      (dig st.sid) 1 k.val (Log.delivered (Log.strings bs') k.val) = some ps ∧ ∀ a : U16, Of st a →
      (Log.strings bs')[a.val - 1]? = (Log.strings bs)[a.val - 1]? → ∃ p ∈ ps, p.sender = a.val := fun bs' l' => by
    have hb : ∀ b ∈ Log.strings bs', ∀ x ∈ b, x < 256 := fun b hb => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
    have ll : (Log.strings bs').length ≤ st.n.val := by rw [Log.strings, List.length_map]; exact l'.le
    obtain ⟨hd, -⟩ := Log.Proof.delivered_framed (r := k.val) (by omega : st.n.val < 256) ll hb rfl
    obtain ⟨ps, hp, trip⟩ := Log.Proof.round_trip H.toCalls st.n.val st.keys (dig st.sid) 1 k.val (Log.strings bs')
      (by omega) ll hk.1 hk.2 hb
    refine ⟨ps, hp, fun a ha e => ?_⟩
    obtain ⟨pa, ea⟩ := of_iff hs hH ha
    obtain ⟨body, s, e1, l1, l2, sg⟩ := each _ pa
    rw [ea] at e1 sg
    have := trip (a.val - 1) body s [] (e.trans e1) (.inl rfl) (l1.trans (by norm_num)) (by rw [Log.Short, l2]; norm_num)
      (fun _ hp => by cases hp) (by rwa [Nat.sub_add_cancel ha.1])
    obtain ⟨p, hp', -⟩ := Option.map_eq_some_iff.1 this
    have mem := List.mem_of_find?_eq_some hp'
    have c : (p.sender : F) = (a.val - 1 + 1 : ℕ) := by simpa using List.find?_some hp'
    have := ((Log.Proof.posts_mean _ _ _ _ _ _ _ hd ps hp).2.1 p mem).2.1
    have a2 := ha.2
    refine ⟨p, mem, ?_⟩
    rw [← val_cast (k := p.sender) (by omega), c, Nat.sub_add_cancel ha.1, val_cast (by omega)]
  have i1 := hi.1
  have i2 := hi.2
  have j1 := hj.1
  have j2 := hj.2
  refine ⟨?_, bs.val[i.val - 1]'(by omega), List.getElem?_eq_getElem _, g.whole hs h hH (by omega) _ (List.getElem_mem _),
    fun bs' e' => ?_⟩
  · obtain ⟨ps, hp, f⟩ := found bs hl
    obtain ⟨l, a, b⟩ := joined_of hH hs rd.2.2.1 rd.1 hl.le short hk hp
    exact ⟨l, a, (mem_senders b).2 (f j hj rfl)⟩
  have l' : bs'.val.length = st.n.val := by rw [e', List.length_set, hl]
  have nij : i.val ≠ j.val := fun c => ne (UScalar.eq_of_val_eq c)
  obtain ⟨ps, hp, f⟩ := found bs' l'
  obtain ⟨l, a, b⟩ := joined_of hH hs rd.2.2.1 rd.1 l'.le (fun b hb => by
    rcases List.mem_or_eq_of_mem_set (e' ▸ hb) with c | rfl
    · exact short b c
    · exact short _ (List.getElem_mem _)) hk hp
  refine ⟨l, a, fun c => ?_, (mem_senders b).2 (f i hi (by
    rw [Log.strings, Log.strings, List.getElem?_map, List.getElem?_map, e', List.getElem?_set_ne (by omega)]))⟩
  obtain ⟨p, mem, ep⟩ := (mem_senders b).1 c
  have hb : ∀ b ∈ Log.strings bs', ∀ x ∈ b, x < 256 := fun b hb => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
  obtain ⟨hd, es, he, hes⟩ := Log.Proof.delivered_framed (r := k.val) (by omega : st.n.val < 256)
    (by rw [Log.strings, List.length_map]; exact l'.le) hb rfl
  obtain ⟨e, me, q, hq, eq⟩ := (Log.Proof.marks _ _ _ _ _ _ _ es he ps hp).2.2.2 p mem
  have es' : e.sender = j.val := by rw [← (Log.Proof.accept_some hd hq).1, ← ep, eq]
  have sg : Log.signedBy H.toCalls st.keys e.sender Log.context (Log.bytesOf (H.post (dig st.sid) (e.sender % 256)
      (Log.within (Log.delivered (Log.strings bs') k.val) e.head))) (Log.within (Log.delivered (Log.strings bs') k.val) e.sig) := by
    by_contra n
    rw [Option.mem_def, Log.accept] at hq
    simp only [if_neg fun c : _ ∧ _ ∧ _ => n c.2.2] at hq
    cases hq
  obtain ⟨a', b', e1, e2⟩ := Log.Proof.mem_passed.1 (hes ▸ List.mem_map_of_mem me)
  obtain ⟨body, s, e3, l1, l2, sg'⟩ := each _ pi
  rw [ei] at e3 sg'
  obtain ⟨x, ex, e4⟩ := Option.map_eq_some_iff.1 e2
  simp only [Prod.mk.injEq] at e4
  have ea : a' = j.val - 1 := by omega
  have eb : b' = Log.replyOf (Log.headOf H.toCalls 1 body []) s [] := by
    rw [ea, Log.strings, List.getElem?_map, e', List.getElem?_set_self (by omega), Option.map_some] at e1
    rw [Log.strings, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at e3
    exact (Option.some.inj e1).symm.trans (Option.some.inj e3)
  have pc := Log.Proof.pieces_reply (r := k.val) (parts := []) (l1.trans (by norm_num)) (by rw [Log.Short, l2]; norm_num)
    (fun _ hp => by cases hp) hk.1 b' eb
  rw [ex, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at pc
  have es : Log.within (Log.delivered (Log.strings bs') k.val) e.sig = s := e4.2.2.1.symm.trans pc.2.1
  have sb : ∀ x ∈ s, x < 256 := fun x hx => hd x (List.mem_of_mem_take (List.mem_of_mem_drop (es ▸ hx)))
  have first : ∀ a d, Log.signedBy H.toCalls st.keys a Log.context (Log.bytesOf d) s → s.headD 0 = (Log.bytesOf d).headD 0 :=
    fun a d c => by
      obtain ⟨v, -, hv⟩ := (Option.any_eq_true _ _).1 c
      exact hV v _ d s sb (by omega) hv
  have u := first _ _ (es ▸ sg)
  have w := first _ _ sg'
  rw [hP _ _ _ (Nat.mod_lt _ (by norm_num))] at u
  rw [Log.idOf, hP _ _ _ (Nat.mod_lt _ (by norm_num))] at w
  omega

/-- If the pair of party j under a key that does not begin with j has the pad of the true pair and another mask, such a key
is refused. -/
theorem key_refused {K} (hH : CallsAre H) (hK : KemsAre K) (hS : ∀ r view b, Ends (hash.seed r view b)) (hs : SetupOk st)
    (h : Smooth H st id fresh signer vk)
    (hP : ∀ r u j a s κ n, j < 256 → 42 ≤ n → n ≤ 247 → (κ 0).val ≠ j →
      (∀ c, c + 1 < n → (H.pad r u j a κ n).getD c 0 = (H.pad r u j a (H.key r u j a s) n).getD c 0) ∧
      (H.pad r u j a κ n).getD (n - 1) 0 ≠ (H.pad r u j a (H.key r u j a s) n).getD (n - 1) 0)
    {r bs} (g : Stage H st id fresh signer 8 r bs) : KeyRefused st id r bs := by
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨o, e, ho⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.row_spec st.plan 1#u64 hs.2.2.2.2)
    rw [rowOfView, if_neg (by simp), if_pos (by simpa using hs.2.2.2.2.1)] at ho
    obtain ⟨u, rfl, eu⟩ := Option.map_eq_some_iff.1 ho
    rw [e, UScalar.eq_of_val_eq (i := u) (j := 1#usize) (by simpa using eu)]
  have hn := hs.2.1
  obtain ⟨root, hd⟩ := g.done hs h hH
  obtain ⟨d, z, r', e1, e2, -⟩ := hd j hj
  obtain ⟨pj, ej⟩ := of_iff hs hH hj
  have hx := g.table h hH pj (ej.symm ▸ e2)
  have ht := Bridge.Proof.formed_of (g.reached _ pj) rfl
  have hO : Bridge.CallsAre ⟨H, K, fun a u b => read (hash.seed (da a) (num _ u) (sl b)) key 0⟩ := ⟨hH, hK, fun a u b => by
    simp only [da_eq, num_eq, sl_eq]
    exact reads (hS ..) _ _⟩
  refine ⟨d, z, r', e1, e2, fun view u hu => ?_⟩
  obtain ⟨v, ev, row, field, seed, A, -, B⟩ := opens (x := fun _ => z.table) hO hs ht (fun _ _ => hx) hu
  have ev' : rowOfView st.plan view.val = some (v.val + 1) :=
    ev ▸ (post (Refine.Seed.Proof.Trees.row_spec st.plan view hs.2.2.2.2) hu).symm
  obtain ⟨rw, hrw, -, ck, -⟩ := Bridge.Proof.reads _ st _ _ hO hs ht hx v
  obtain ⟨⟨k, pk, -⟩, -⟩ := A j hj
  have ek : k.val = v.val := by
    have := post (Refine.Seed.Proof.row_places z.table st view hs.2.2.2.2) pk
    rw [ev', Option.bind_some, if_pos (show v.val + 1 ≤ z.table.rows.val.length from (List.getElem?_eq_some_iff.1 hrw).1)] at this
    exact Option.some.inj this
  have same : ∀ i, Of st i → row i.val = rw := fun i hi => by
    obtain ⟨⟨k', pk', hr⟩, -⟩ := A i hi
    obtain rfl : k' = k := Option.some.inj (post (P := (· = some k)) (pk ▸ (spec_ok _).2 rfl) pk')
    exact Option.some.inj (hr.symm.trans (ek ▸ hrw))
  refine ⟨k, rw, ek ▸ hrw, pk, fun i hi => ?_⟩
  obtain ⟨pi, ei⟩ := of_iff hs hH hi
  have i2 := hi.2
  have names := TableRead.names_of hx
  have deal : i ∈ z.table.head.dealers.val := by
    rw [← Model.pt_mem (Model.small hs (TableRead.head_ok hs (Bridge.Proof.made_of ht) names)).1 (by omega),
      TableRead.pts_of names.dealers]
    exact (Honest.dealers_of (q := plan H st st.n.val) (e := es H st id fresh) 0 _ rfl).ge pi
  refine ⟨?_, fun b hb ne => ?_⟩
  · obtain ⟨-, vt, v1, v2⟩ := A i hi
    obtain ⟨y, c, -⟩ := (B j hj).1 i hi
    rw [same i hi] at v2
    rw [same j hj] at c
    refine ⟨vt, _, y, v1, v2, ?_, c⟩
    have := (post (ck view i (field i.val).slice) c).2
    rw [if_pos ev', shows, decodeField, if_pos deal] at this
    by_contra n
    rw [if_neg (show ¬ (field i.val).slice.val.length = 32 from n)] at this
    cases this
  · obtain ⟨o, e, -, ho⟩ := spec_imp_exists (ck view i b)
    rw [if_pos ev', shows, decodeField, if_pos deal, if_pos (show b.val.length = 32 from hb), Option.bind_some, if_neg] at ho
    · rw [e, Option.map_eq_none_iff.1 ho]
    intro p
    have p' := (own_reads (K := K) (sd := fun a u b => read (hash.seed (da a) (num _ u) (sl b)) key 0) hs pi v
      (ks := Bridge.keyOf _ (id (pt i).val) (last H st id fresh) v (pt i)) rfl).1
    have q := (p.2.2 0 (mem_singleton_self _)).trans (p'.2.2 0 (mem_singleton_self _)).symm
    have l1 := pad_ge st.plan (v.val + 1)
    have l2 := pad_le st.plan (v.val + 1)
    obtain ⟨a1, a2⟩ := hP (last H st id fresh).run.1 (v.val + 1) (pt i).val (0 : F).val (key (id (pt i).val).own) (keyAt b.val 0)
      (padLen st.plan (v.val + 1) + 21) (by omega) (by omega) (by omega) (by
        rw [ei]
        refine fun c => ne (Eq.trans ?_ c)
        cases b.val <;> rfl)
    have e1 : ((env H st Bridge.nobody).pad (last H st id fresh).run v (pt i) 0 (keyAt b.val 0)).1 =
        ((env H st Bridge.nobody).pad (last H st id fresh).run v (pt i) 0
          (H.key (last H st id fresh).run.1 (v.val + 1) (pt i).val (0 : F).val (key (id (pt i).val).own))).1 :=
      Prod.ext (funext fun c => a1 _ (by have : c.val < 21 := c.isLt; omega)) (funext fun c => a1 _ (by
        have : c.val < padLen st.plan (v.val + 1) - 21 := c.isLt; omega))
    have e2 : ((env H st Bridge.nobody).pad (last H st id fresh).run v (pt i) 0 (keyAt b.val 0)).2 =
        ((env H st Bridge.nobody).pad (last H st id fresh).run v (pt i) 0
          (H.key (last H st id fresh).run.1 (v.val + 1) (pt i).val (0 : F).val (key (id (pt i).val).own))).2 := by
      simp only [_root_.Seed.Session.tag, Bridge.pads, Bridge.keyOf, if_true] at q
      rw [e1] at q
      exact add_right_cancel q
    have := congrFun e2 (⟨20, by decide⟩ : Fin 21)
    exact a2 (by
      rw [show padLen st.plan (v.val + 1) + 21 - 1 = 21 + (padLen st.plan (v.val + 1) - 21) + 20 by omega]
      exact this)
end Stages

/-! ## The strict stand-ins -/

theorem num_val {ty : UScalarTy} {a : ℕ} (h : ∃ x : UScalar ty, x.val = a) : (num ty a).val = a := Function.invFun_eq h
theorem byte_val {a : ℕ} (h : a < 256) : (num .U8 a).val = a := num_val ⟨unbyte ⟨a, h⟩, rfl⟩
theorem sl_val {l : List ℕ} (hb : ∀ x ∈ l, x < 256) (h : l.length ≤ 2 ^ 31) : nats (sl l).val = l :=
  let ⟨v, e⟩ := Bridge.Proof.Build.octets_of l hb h
  Function.invFun_eq (f := octs) ⟨v.slice, e⟩
theorem head_nats (l : List U8) : (nats l).headD 0 = (l.headD 0#u8).val := by cases l <;> rfl

section Strict
variable {sk : mldsa.sign.SigningKey} {vk : mldsa.verify.PublicKey}

theorem strict_post (r j b) (hj : j < 256) : (Log.bytesOf ((@calls (strict sk vk)).post r j b)).headD 0 = j := by
  letI X := strict sk vk
  simp only [calls, read_ok (show hash.post _ _ _ = ok _ from rfl)]
  exact byte_val hj

theorem strict_verify (k c d s) (hb : ∀ x ∈ s, x < 256) (hl : s.length ≤ 2 ^ 31)
    (h : (@calls (strict sk vk)).verify k c (Log.bytesOf d) s) : s.headD 0 = (Log.bytesOf d).headD 0 := by
  letI X := strict sk vk
  simp only [calls, read_ok (show ext.verify _ _ _ _ = ok _ from rfl), id, decide_eq_true_eq] at h
  rw [← sl_val hb hl, ← sl_val (l := Log.bytesOf d) (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact (d i).isLt) (by rw [bytesOf_length]; omega), head_nats, head_nats, h]

theorem strict_pad (r u j a κ n c) (hj : j < 256) (hn : n ≤ 247) (hc : c < n) :
    ((@calls (strict sk vk)).pad r u j a κ n).getD c 0 = if c + 1 = n ∧ (κ 0).val ≠ j then 2 else if j = 1 then 1 else 0 := by
  letI X := strict sk vk
  have en : (num .Usize n).val = n := num_val ⟨⟨BitVec.ofNat _ n⟩, by
    show (BitVec.ofNat _ n).toNat = n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega)⟩
  have ek : ((ka κ).val.headD 0#u8).val = (κ 0).val := by
    rw [← congrFun (Function.invFun_eq (f := key) ⟨_, Games.key_keyArr κ⟩ : key (ka κ) = κ) 0]
    have := (ka κ).property
    rcases e : (ka κ).val with _ | ⟨x, l⟩
    · simp [e] at this
    · simp [key, e, byte]
  have e1 : (ka κ).val.headD 0#u8 ≠ num .U8 j ↔ (κ 0).val ≠ j := by
    rw [← ek, ← byte_val hj, num_eq]
    exact not_congr ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have e2 : num .U8 j = 1#u8 ↔ j = 1 := ⟨fun e => by rw [← byte_val hj, e]; rfl, fun e =>
    UScalar.eq_of_val_eq (by rw [byte_val hj, e]; rfl)⟩
  simp only [calls, read_ok (show hash.pad _ _ _ _ _ _ = ok _ from rfl), tabled_val, fvs, en, List.map_map,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some,
    Function.comp_apply, e1, e2]
  split_ifs <;> rfl

theorem strict_key (r u j a s) (hj : j < 256) : (((@calls (strict sk vk)).key r u j a s) 0).val = j := by
  letI X := strict sk vk
  simp only [calls, read_ok (show hash.key _ _ _ _ _ = ok _ from rfl)]
  exact byte_val hj
end Strict

variable (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl)
include big n4 n128 hp

/-- A post that stands in another party's place is dropped. -/
theorem false_signature : Control n pl 1 fun X st _ _ bs => @SignatureRefused X st bs := by
  obtain ⟨sk, vk, hh, hk, hs, ha, caller, ls, st, seed, secret, id, hn, hF, sure⟩ := strict_in n n4 n128 pl hp
  letI X := strict sk vk
  have hH := calls_are hh hk hs
  obtain ⟨ok, signer, v, h⟩ := smooth hH (laws hk hs) (correct hs) big hF (sure.lucky fun _ => .repeat _ 0#u8)
  obtain ⟨r, bs, a, g⟩ := stages_at ok h hH.1 1 (by omega)
  exact ⟨X, premises hh hk hs ha, caller, ls, st, seed, secret, id, _, r, bs, hn, hF, a,
    signature_refused hH.1 ok h strict_post strict_verify g⟩

/-- A false key is refused beside the true one. -/
theorem false_key : Control n pl 8 fun X st id r bs => @KeyRefused X st id r bs := by
  obtain ⟨sk, vk, hh, hk, hs, ha, caller, ls, st, seed, secret, id, hn, hF, sure⟩ := strict_in n n4 n128 pl hp
  letI X := strict sk vk
  have hH := calls_are hh hk hs
  obtain ⟨K, hK⟩ := kems hh hk
  obtain ⟨ok, signer, v, h⟩ := smooth hH (laws hk hs) (correct hs) big hF (sure.lucky fun _ => .repeat _ 0#u8)
  obtain ⟨r, bs, a, g⟩ := stages ok h hH.1
  refine ⟨X, premises hh hk hs ha, caller, ls, st, seed, secret, id, _, r, bs, hn, hF, a,
    key_refused hH.1 hK hh.seed ok h (fun r u j a s κ m hj m1 m2 ne => ⟨fun c hc => ?_, ?_⟩) g⟩
  · exact (strict_pad r u j a κ m c hj m2 (by omega)).trans ((if_neg (by omega)).trans
      ((strict_pad r u j a _ m c hj m2 (by omega)).trans (if_neg (by omega))).symm)
  · refine fun e => ?_
    have e1 := (strict_pad (sk := sk) (vk := vk) r u j a κ m (m - 1) hj m2 (by omega)).trans (if_pos ⟨by omega, ne⟩)
    have e2 := (strict_pad (sk := sk) (vk := vk) r u j a (calls.key r u j a s) m (m - 1) hj m2 (by omega)).trans
      (if_neg fun c => c.2 (strict_key r u j a s hj))
    have := e1.symm.trans (e.trans e2)
    split_ifs at this <;> exact absurd this (by decide)

end Refine.Seed.Witness
