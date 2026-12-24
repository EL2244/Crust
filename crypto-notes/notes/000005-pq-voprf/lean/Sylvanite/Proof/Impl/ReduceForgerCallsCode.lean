import Sylvanite.Proof.Impl.ReduceForgerCallsKit
/-! The functions of forger.rs that make keys and serve key, corrupt, upkeep, eval, value and check. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Calls
open Final Cost Scheme Trie Table Privacy
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}

/-- The public key and reference in an answer. -/
def keyIn (m : List Bytes) : Option (Bytes × Bytes) := ((Reply.dec m).to (.key none)).2

theorem keyIn_eq (m : List Bytes) : keyIn m = if (m.getD 1 []).getD 0 0 = 1 ∧ (m.getD 1 []).getD 1 0 = 1
    then some (m.getD 2 [], m.getD 3 []) else none := by
  simp only [keyIn, Reply.to, Reply.dec]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp_all

theorem getD_some {m : List Bytes} (h : ReplyOk m) {i} (hi : i < 4) : m[i]? = some (m.getD i []) := by
  have := h.2.1
  simp [List.getD, List.getElem?_eq_getElem (show i < m.length by omega)]

theorem named_spec (t) (ht : Ok t) (n : U128) (m : RMsg) (h : ReplyOk (ofMsg m)) :
    forger.named t n m ⦃ t' => Ok t' ∧ ∀ y, (lookB t' y).map bv =
      ((lookB t y).map bv).or (if (keyIn (ofMsg m)).map Prod.snd = some y then some (num n.val) else none) ⦄ := by
  unfold forger.named
  rw [keyIn_eq]
  step with has_ok m h as ⟨b, hb⟩
  split
  swap; · simp_all
  step with has_ok m h as ⟨b1, hb1⟩
  split
  swap; · simp_all
  rw [if_pos (by simp_all)]
  step with idx m 3#usize (getD_some h (by simp)) as ⟨v, hv, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hv] at ho
  split
  · rw [clone8, bind_tc_ok]
    step as ⟨w, hw⟩
    apply WP.spec_mono (setB _ _ _ ht)
    rintro t' ⟨h1, h2⟩
    refine ⟨h1, fun y => ?_⟩
    rw [h2, hv]
    by_cases e : y = (ofMsg m).getD 3 []
    · rw [if_pos e, e, ← ho]; simpa using (show bv w = _ from hw)
    · rw [if_neg e, if_neg (by simpa using Ne.symm e)]; simp
  · refine (WP.spec_ok _).2 ⟨ht, fun y => ?_⟩
    by_cases e : y = (ofMsg m).getD 3 []
    · rw [e, ← ho]; simp
    · rw [if_neg (by simpa using Ne.symm e)]; simp

def emptySt (k : forger.Keys) : forger.St :=
  ⟨k, ⟨.Empty, .Empty, .Empty⟩, ⟨0#u128, .Empty, .Empty⟩, ⟨.Empty, .Empty, .Empty, .Empty⟩, none⟩

theorem making_spec (k) (n : U128) : forger.making u k n ⦃ r =>
    if n.val < u.val then ∃ a, r = (.Making k n, .Ask a) ∧ ofMsg a = [[2]]
    else ∃ a, r = (.Ready (emptySt k), .Return a) ∧ ofMsg a = [] ⦄ := by
  unfold forger.making forger.one forger.done
  split
  · simp only [if_pos (show n.val < u.val by scalar_tac)]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp [ofMsg, hw, hv, bytesV]⟩
  · simp only [if_neg (show ¬ n.val < u.val by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩

theorem emptySt_wf {k} (h : KeysWf c k) : StWf K c (emptySt k) := by
  refine ⟨h, ⟨ok_empty, ok_empty, ok_empty, ok_empty, ok_empty, ok_empty, ok_empty, ok_empty, ok_empty⟩,
    ?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [emptySt, lookB]

/-- The tables while the keys are made. -/
structure Making (ks : List (Named ℕ)) (k : forger.Keys) : Prop where
  rep : MadeRep ks k
  given : k.given.val = 0
  live : k.live = .Empty
  labels : k.labels = .Empty

theorem made_spec {β} {k} {n : U128} (h : KeysWf c k) (hn : n.val < u.val) (m : RMsg) (hm : ReplyOk (ofMsg m))
    (Q : β → Prop) (f : forger.Keys → U128 → Result β)
    (hf : ∀ k' n', KeysWf c k' → n'.val = n.val + 1 → (∀ ks r, Making ks k → ks.length = n.val →
      Good (.key none) r → ofMsg m = (Reply.of (.key none) r).enc →
      Making (ks ++ [(r, r.2.map Prod.snd)]) k') → f k' n' ⦃ r => Q r ⦄) :
    (do let names ← forger.named k.names n m
        let v ← layer.num n
        let t ← trie.set k.made v m
        let i ← n + 1#u128
        f { k with made := t, names } i) ⦃ r => Q r ⦄ := by
  step with named_spec _ h.ok.2.1 n m hm as ⟨t1, o1, h1⟩
  step as ⟨v, hv⟩
  step with setB _ _ _ h.ok.1 as ⟨t2, o2, h2⟩
  replace hv : bytesV v.val = num n.val := hv
  rw [hv] at h2
  step as ⟨i, hi⟩
  have nb : n.val + 1 < 2 ^ 128 := by have := u.hBounds; scalar_tac
  refine hf _ _ ⟨⟨o2, o1, h.ok.2.2⟩, h.given, fun b x e => ?_, fun b x e => ?_⟩ hi
    fun ks r mk hl hg he => ⟨⟨by simp; omega, ?_, fun j hj => ?_, fun y => ?_⟩, mk.given, mk.live, mk.labels⟩
  · rw [h2] at e; split at e
    · cases e; exact hm
    · exact h.made _ _ e
  · have := h1 b
    rw [e] at this
    cases e' : lookB k.names b with
    | some z =>
      rw [e'] at this
      have : bv x = bv z := by simpa using this
      have := congrArg List.length this
      rw [bv, bv, len_bytesV, len_bytesV] at this
      exact this.trans (h.names _ _ e')
    | none =>
      rw [e'] at this
      split at this
      · have := congrArg List.length (Option.some.inj this)
        simpa [len_bytesV] using this
      · cases this
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mk.rep.good x hx
    · obtain rfl := List.mem_singleton.1 hx; exact ⟨hg, rfl⟩
  · dsimp only
    rw [h2]
    by_cases e : j = n.val
    · subst e; rw [if_pos rfl, ← hl]; simp [he]
    · rw [if_neg (mt (num_iff hj (by omega)).1 e), mk.rep.entry j hj]
      rcases Nat.lt_or_ge j ks.length with a | a
      · rw [List.getElem?_append_left a]
      · rw [List.getElem?_eq_none a, List.getElem?_eq_none (by simp; omega)]
  · dsimp only
    have : keyIn (ofMsg m) = r.2 := by rw [keyIn, he, Reply.through _ _ hg.2.1]
    rw [h1, mk.rep.names, this, List.map_append]
    unfold List.idxOf?
    rw [List.findIdx?_append, List.length_map, hl]
    cases List.findIdx? (· == some y) (ks.map Prod.snd) with
    | some z => simp
    | none => by_cases e : r.2.map Prod.snd = some y <;> simp [e, List.findIdx?_cons]

theorem label_spec (t) (ht : Ok t) (m : RMsg) (src) (hm : ofMsg m = (srvMsg (.key src)).2)
    (hs : Small (.inr (.key src))) : forger.label t m ⦃ t' fresh => Ok t' ∧
      fresh = !(src.any fun x => (lookB t (num x.1 ++ x.2)).isSome) ∧
      ∀ y, (lookB t' y).isSome ↔ (∃ x ∈ src, y = num x.1 ++ x.2) ∨ (lookB t y).isSome ⦄ := by
  have := umax
  unfold forger.label
  have hl := len_ofMsg m
  rcases src with _ | ⟨j, l⟩
  · rw [hm] at hl
    dsimp only
    rw [if_neg (by simp [srvMsg] at hl; scalar_tac)]
    simp [ht]
  · rw [hm] at hl
    have ll : l.length < 2 ^ 30 := hs.2.1 l (by simp [srvMsg])
    dsimp only
    rw [if_pos (by simp [srvMsg] at hl; scalar_tac)]
    step with idx m 0#usize (b := num j) (by simp [hm, srvMsg]) as ⟨a, ha, la⟩
    step with idx m 1#usize (b := l) (by simp [hm, srvMsg]) as ⟨b, hb, lb⟩
    rw [length_num] at la
    step with join_spec a.deref b.deref (by simp only [dval]; omega) as ⟨k, hk, _⟩
    rw [dval, dval, ha, hb] at hk
    step with member_spec as ⟨o, ho⟩
    step with setB _ _ _ ht as ⟨t', h1, h2⟩
    rw [dval, hk] at ho
    refine ⟨h1, by rw [Option.any_some, ← ho]; cases o <;> rfl, fun y => ?_⟩
    rw [h2, hk]; split <;> simp [*]

theorem next_key_spec {k} (h : KeysWf c k) (fresh) : forger.next_key k fresh ⦃ r => ReplyOk (ofMsg r) ∧
    ofMsg r = (if fresh then (lookB k.made (num k.given.val)).map ofMsg else none).getD (Reply.enc {}) ⦄ := by
  unfold forger.next_key
  split
  · step as ⟨v, hv⟩
    step with getB as ⟨o, ho⟩
    replace hv : bytesV v.val = num k.given.val := hv
    rw [dval, hv] at ho
    rw [← ho]
    split
    · exact WP.spec_mono idle_spec fun r e => ⟨e ▸ replyOk_idle, e⟩
    · rw [forger.copy, clone_vec_eq _ (fun _ => clone8 _)]
      exact (WP.spec_ok _).2 ⟨h.made _ _ ho.symm, rfl⟩
  · exact WP.spec_mono idle_spec fun r e => ⟨e ▸ replyOk_idle, by simp_all⟩

theorem enliven_spec (t) (ht : Ok t) (n : U128) (m : RMsg) (h : ReplyOk (ofMsg m)) :
    forger.enliven t n m ⦃ t' => Ok t' ∧ ∀ y, (lookB t' y).map (Prod.map bv bv) =
      (if y = num n.val then keyIn (ofMsg m) else none).or ((lookB t y).map (Prod.map bv bv)) ⦄ := by
  unfold forger.enliven
  rw [keyIn_eq]
  step with has_ok m h as ⟨b, hb⟩
  split
  swap; · simp_all
  step with has_ok m h as ⟨b1, hb1⟩
  split
  swap; · simp_all
  rw [if_pos (by simp_all)]
  step as ⟨w, hw⟩
  step with idx m 2#usize (getD_some h (by simp)) as ⟨v, hv, _⟩
  rw [clone8, bind_tc_ok]
  step with idx m 3#usize (getD_some h (by simp)) as ⟨v', hv', _⟩
  rw [clone8, bind_tc_ok]
  apply WP.spec_mono (setB _ _ _ ht)
  rintro t' ⟨h1, h2⟩
  refine ⟨h1, fun y => ?_⟩
  rw [h2, show bytesV w.val = num n.val from hw]
  split
  · simp [bv, hv, hv']
  · simp

/-- The step `r` returns reply `a` and is ready again with a state `s'` that keeps `StWf K c`. The reply has the shape
of an answer, and `P` holds of the reply and `s'`. -/
def Done (K : ClientCode cx S L X E ε) (c : ℕ) (r : forger.ForgerPhase × act.Act)
    (P : List Bytes → forger.St → Prop) : Prop :=
  ∃ s' a, r = (.Ready s', .Return a) ∧ StWf K c s' ∧ ReplyOk (ofMsg a) ∧ P (ofMsg a) s'

theorem on_key_spec (h : StWf K c s) (hc : c < 2 ^ 111) (m : RMsg) (src)
    (hm : ofMsg m = (srvMsg (.key src)).2) (hs : Small (.inr (.key src))) :
    forger.on_key s m ⦃ r => Done K (c + 1) r fun a s' => ∀ made f, Rep K made s f →
      ∀ ans, ans = (if src.any (· ∈ f.labels) then ([], none)
        else (made.map Prod.fst).getD f.live.length ([], none)) →
      (Reply.dec a).to (.key src) = ans ∧
        Rep K made s' { f with
          book := S.note f.book (.key src) ans, live := f.live ++ [ans.2], labels := src.toList ++ f.labels } ⦄ := by
  unfold forger.on_key forger.done
  have kw := h.keys
  have := kw.given
  step with label_spec _ kw.ok.2.2.2 m src hm hs as ⟨t, fresh, o1, hf, ht⟩
  step with next_key_spec (c := c) (k := { s.keys with labels := t })
    { kw with ok := ⟨kw.ok.1, kw.ok.2.1, kw.ok.2.2.1, o1⟩ } as ⟨r, ok, hr⟩
  step with enliven_spec _ kw.ok.2.2.1 _ r ok as ⟨lv, o2, hl⟩
  step as ⟨i, hi⟩
  refine ⟨_, _, rfl, { stWf_mono h (Nat.le_succ c) with
    keys := ⟨⟨kw.ok.1, kw.ok.2.1, o2, o1⟩, by dsimp only; omega, kw.made, kw.names⟩ }, ok, fun made f R => ?_⟩
  intro ans hans
  have gl := R.given
  have ha : (Reply.dec (ofMsg r)).to (.key src) = ans := by
    have e : (src.any fun x => (lookB s.keys.labels (num x.1 ++ x.2)).isSome) = src.any (· ∈ f.labels) := by
      rcases src with _ | ⟨j, l⟩
      · rfl
      · exact Bool.eq_iff_iff.2 ((R.labels j (hs.2.2 _ rfl) l).trans decide_eq_true_iff.symm)
    rw [hr, hf, e, hans]
    cases src.any (· ∈ f.labels)
    · rw [R.keys.entry _ (by omega), gl]
      simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, List.getD, List.getElem?_map]
      cases e : made[f.live.length]? with
      | none => rfl
      | some x => exact Reply.through (.key none) _ (R.keys.good x (List.mem_of_getElem? e)).1.2.1
    · rfl
  refine ⟨ha, { R with
    keys := { R.keys with }
    given := by simp [hi, gl]
    booked := by simp [note, R.booked]
    live := fun j hj => ?_
    labels := fun j hj l => ?_ }⟩
  · dsimp only
    rw [hl, R.live j hj, show keyIn (ofMsg r) = ans.2 from congrArg Prod.snd ha, gl]
    by_cases e : j = f.live.length
    · subst e; simp
    · rw [if_neg (mt (num_iff hj (by omega)).1 e)]
      rcases Nat.lt_or_ge j f.live.length with a | a
      · simp [List.getD, List.getElem?_append_left a]
      · simp [List.getD, List.getElem?_eq_none a,
          List.getElem?_eq_none (l := f.live ++ [ans.2]) (i := j) (by simp; omega)]
  · dsimp only
    rw [ht, R.labels j hj, List.mem_append]
    refine or_congr_left ?_
    rcases src with _ | ⟨j', l'⟩
    · simp
    · simp [num_app hj (hs.2.2 _ rfl)]

theorem live_spec (s : forger.St) (i : Slice U8) :
    forger.is_live s i ⦃ b => b = (lookB s.keys.live (bytesV i.val)).isSome ⦄ := by
  unfold forger.is_live
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem relay_spec (s : forger.St) (op : U8) (m : RMsg) {i} (hm : ofMsg m = [num i]) :
    forger.relay s op m ⦃ r => if (lookB s.keys.live (num i)).isSome then
      ∃ a, r = (.Relay s, .Ask a) ∧ ofMsg a = [[op.bv], num i]
      else ∃ a, r = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc {} ⦄ := by
  unfold forger.relay forger.done
  have hl := len_ofMsg m
  rw [hm] at hl
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨v, hv, _⟩
  step with live_spec as ⟨b, hb⟩
  rw [dval, hv] at hb
  rw [← hb]
  split
  · step with Layer.down_spec op m 0#usize (by simp) (by simp at hl; omega) as ⟨a, ha⟩
    exact ⟨_, rfl, by simp [ha, hm]⟩
  · step with idle_spec as ⟨a, ha⟩
    exact ⟨_, rfl, ha⟩

theorem on_corrupt_spec (h : StWf K c s) (m : RMsg) {i} (hm : ofMsg m = [num i]) (hi : i < 2 ^ 128) :
    forger.on_corrupt s m ⦃ r => ∃ s', StWf K c s' ∧ (∀ made f, Rep K made s f →
        ∀ x, Rep K made s' { f with book := S.note f.book (.corrupt i) x }) ∧
      if (lookB s.keys.live (num i)).isSome then
        ∃ a, r = (.Relay s', .Ask a) ∧ ofMsg a = [[3], num i]
      else ∃ a, r = (.Ready s', .Return a) ∧ ofMsg a = Reply.enc {} ⦄ := by
  unfold forger.on_corrupt
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨v, hv, lv⟩
  step with Layer.unnum_spec v.deref (by rw [dval, lv, length_num]) as ⟨n, hn⟩
  rw [dval, hv, unnum_num hi] at hn
  split
  · refine WP.spec_mono (relay_spec _ _ m hm) fun r hr => ⟨s, h, fun made f R x => ?_, hr⟩
    have := R.given; have := R.booked
    simp only [note]; rw [if_neg (by scalar_tac)]; exact R
  rw [clone8, bind_tc_ok]
  step with setB _ _ _ h.ok.1 as ⟨t, h1, h2⟩
  apply WP.spec_mono (relay_spec _ _ m hm)
  intro r hr
  refine ⟨{ s with book := { s.book with corrupt := t } }, { h with ok := ⟨h1, h.ok.2⟩ }, fun made f R x => ?_, hr⟩
  have := R.given; have := R.booked
  simp only [note]; rw [if_pos (by scalar_tac)]
  refine { R with corrupt := fun j hj => ?_ }
  dsimp only
  rw [h2, hv, List.mem_cons, ← R.corrupt j hj]
  by_cases e : j = i
  · simp [e]
  · simp [e, num_iff hj hi]

theorem key_spec (K : ClientCode cx S L X E ε) (m : RMsg) {i t r} (hm : ofMsg m = [num i, t, r]) (ht : t.length < 2 ^ 30)
    (hr : r.length < 2 ^ 30) {β} (f : _ → _ → _ → _ → Result β) (Q : β → Prop)
    (hf : ∀ a b p k, bytesV a.val = t → bytesV b.val = r → bytesV p.val = pairKey i t →
      bytesV k.val = tripleKey (i, t, S.reqId r) → f a b p k ⦃ x => Q x ⦄) :
    (do let v ← alloc.vec.Vec.index_usize m 0#usize
        let v1 ← alloc.vec.Vec.index_usize m 1#usize
        let p ← books.pair v.deref v1.deref
        let v2 ← alloc.vec.Vec.index_usize m 2#usize
        let k ← books.req_id cx p.deref v2.deref
        f v1 v2 p k) ⦃ x => Q x ⦄ := by
  have := umax
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨a, ha, _⟩
  step with idx m 1#usize (b := t) (by simp [hm]) as ⟨b, hb, lb⟩
  step with pair_spec a.deref b.deref (i := i) (by rwa [dval]) (by rw [dval]; omega) as ⟨p, hp, lp⟩
  step with idx m 2#usize (b := r) (by simp [hm]) as ⟨y, hy, ly⟩
  simp only [dval] at hp lp
  step with K.req_id p.deref y.deref (by simp only [Slice.length, dval]; omega) as ⟨k, hk, _⟩
  rw [hb] at hp
  exact hf _ _ _ _ hb hy hp (by rw [show bytesV k.val = _ from hk, bs, bs, dval, dval, hp, hy]; rfl)

theorem answered_spec (h : StWf K c s) (hc : c < 2 ^ 112) (m : RMsg) {i t r} (hm : ofMsg m = [num i, t, r])
    (hi : i < 2 ^ 128) (ht : t.length < 2 ^ 30) (hr : r.length < 2 ^ 30) :
    forger.answered cx s m ⦃ s' => StWf K (c + 1) s' ∧ ∀ made f, Rep K made s f →
      Rep K made s' { f with book := f.book.answer (i, t, S.reqId r) } ⦄ := by
  unfold forger.answered
  simp only [alloc.vec.Vec.index_slice_index]
  refine key_spec K m hm ht hr (fun _ _ p k => _) _ fun _ _ p k _ _ hp hk => ?_
  have ft : Fit i t := ⟨hi, by omega⟩
  step with member_spec as ⟨b, hb⟩
  rw [dval, hk] at hb
  split
  · refine (WP.spec_ok _).2 ⟨stWf_mono h (Nat.le_succ c), fun made f R => ?_⟩
    rw [Book.answer, if_pos ((R.seen (i, t, S.reqId r) ft).1 (by simp_all))]; exact R
  · step with count_spec as ⟨n, hn⟩
    rw [dval, hp] at hn
    have nb : n.val ≤ c := by
      rw [hn]; cases e : lookB s.book.cnt (pairKey i t) with
      | none => simp
      | some x => exact h.cnt _ _ e
    step as ⟨n1, hn1⟩
    step with setB _ _ _ h.ok.2.1 as ⟨t1, o1, h1⟩
    step with setB _ _ _ h.ok.2.2.1 as ⟨t2, o2, h2⟩
    rw [hk] at h1; rw [hp] at h2
    refine ⟨{ stWf_mono h (Nat.le_succ c) with
      ok := ⟨h.ok.1, o1, o2, h.ok.2.2.2⟩, cnt := fun y x e => ?_ }, fun made f R => ?_⟩
    · rw [h2] at e; split at e
      · cases e; omega
      · exact (h.cnt _ _ e).trans (Nat.le_succ c)
    rw [Book.answer, if_neg (mt (R.seen (i, t, S.reqId r) ft).2 (by simp_all))]
    refine { R with seen := fun q hq => ?_, cnt := fun j y hj => ?_ }
    · dsimp only
      rw [h1, List.mem_cons, ← R.seen q hq]
      by_cases e : q = (i, t, S.reqId r)
      · simp [e]
      · simp [e, triple_inj hq (q := (i, t, S.reqId r)) ft]
    · dsimp only
      rw [h2, ← R.cnt j y hj]
      by_cases e : (j, y) = (i, t)
      · cases e; simp [hn1, hn]
      · rw [if_neg (mt (pair_inj hj ft).1 e), if_neg e]; rfl

theorem evaluated_spec (h : StWf K c s) (hc : c < 2 ^ 112) (m : RMsg) {i t r} (hm : ofMsg m = [num i, t, r])
    (hi : i < 2 ^ 128) (ht : t.length < 2 ^ 30) (hr : r.length < 2 ^ 30) (a : RMsg) (ha : ReplyOk (ofMsg a)) :
    forger.evaluated cx s m a ⦃ x => Done K (c + 1) x fun a' s' => a' = ofMsg a ∧ ∀ made f, Rep K made s f →
      Rep K made s' { f with book := S.note f.book (.eval i t r) ((Reply.dec a').to (.eval i t r)) } ⦄ := by
  unfold forger.evaluated forger.done
  step with has_ok a ha as ⟨b, hb⟩
  have e : ((Reply.dec (ofMsg a)).to (.eval i t r)).2.isSome = b := by
    rw [hb]; simp only [Reply.to, Reply.dec]; split <;> simp_all
  split
  · step with answered_spec h hc m hm hi ht hr as ⟨s', h1, h2⟩
    refine ⟨_, _, rfl, h1, ha, rfl, fun made f R => ?_⟩
    simp only [note]; rw [if_pos (e.trans ‹_›)]; exact h2 made f R
  · refine (WP.spec_ok _).2 ⟨_, _, rfl, stWf_mono h (Nat.le_succ c), ha, rfl, fun made f R => ?_⟩
    simp only [note]; rw [if_neg (by rwa [e])]; exact R

theorem repeated_spec (O) (h : StWf K c s) (pk : Slice U8) (m : RMsg) {i t r} (hm : ofMsg m = [num i, t, r])
    (ht : t.length < 2 ^ 30) (hr : r.length < 2 ^ 30) :
    @forger.repeated (Hasher.oracle O) cx s pk m ⦃ o =>
      match (lookB s.cl.replies (tripleKey (i, t, S.reqId r))).map bv with
      | none => o = none
      | some resp => ∃ a x, o = some a ∧ ofMsg a = Reply.enc ⟨[0], x, none, none, false⟩ ∧ ReplyOk (ofMsg a) ∧
          (E.again (bs pk) t r resp).eval O = PMF.pure (0, x) ⦄ := by
  unfold forger.repeated
  simp only [alloc.vec.Vec.index_slice_index]
  refine key_spec K m hm ht hr (fun a b _ k => _) _ fun a b _ k ha hb _ hk => ?_
  step with getB as ⟨o, ho⟩
  rw [dval, hk] at ho
  simp only [← ho]
  split
  · simp
  rename_i resp
  step with K.again O as ⟨ok, hok⟩
  have e := hok (bv resp)
  rw [bs, bs, bs, dval, dval, ha, hb] at e
  have l := h.replies _ _ ho.symm
  split
  · simp only [clone8, bind_tc_ok]
    refine answer_spec _ _ _ _ fun a ea => (WP.spec_ok _).2 ⟨a, _, rfl, ea, ea ▸ replyOk_one ?_ _, ?_⟩
    · rintro _ ⟨⟩; rw [bv, len_bytesV]; exact l.le.trans (by norm_num)
    · rwa [if_pos ‹_›] at e
  · refine answer_spec _ _ _ _ fun a ea => (WP.spec_ok _).2 ⟨a, _, rfl, ea, ea ▸ replyOk_one (by simp) _, ?_⟩
    rwa [if_neg ‹_›] at e

theorem on_eval_spec (O) (h : StWf K c s) (hc : c < 2 ^ 112) (m : RMsg) {i t r} (hm : ofMsg m = [num i, t, r])
    (hi : i < 2 ^ 128) (ht : t.length < 2 ^ 30) (hr : r.length < 2 ^ 30) :
    @forger.on_eval (Hasher.oracle O) cx s m ⦃ x =>
      match (lookB s.keys.live (num i)).map (Prod.map bv bv),
        (lookB s.cl.replies (tripleKey (i, t, S.reqId r))).map bv with
      | none, _ => ∃ a, x = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc {}
      | some _, none => ∃ a, x = (.Evaluated s m, .Ask a) ∧ ofMsg a = [[5], num i, t, r]
      | some k, some resp => ∃ y, (E.again k.1 t r resp).eval O = PMF.pure (0, y) ∧
          Done K (c + 1) x fun a s' => a = Reply.enc ⟨[0], y, none, none, false⟩ ∧ ∀ made f, Rep K made s f →
            Rep K made s' { f with book := S.note f.book (.eval i t r) ((Reply.dec a).to (.eval i t r)) } ⦄ := by
  unfold forger.on_eval forger.done
  have hl := len_ofMsg m
  rw [hm] at hl
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨v, hv, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hv] at ho
  simp only [← ho]
  rcases o with _ | ⟨pk, rf⟩
  · step with idle_spec as ⟨a, ha⟩
    exact ⟨_, rfl, ha⟩
  step with repeated_spec O h _ m hm ht hr as ⟨o1, h1⟩
  cases e : (lookB s.cl.replies (tripleKey (i, t, S.reqId r))).map bv with
  | none =>
    rw [e] at h1; subst h1
    step with Layer.down_spec 5#u8 m 0#usize (by simp) (by simp at hl; omega) as ⟨a, ha⟩
    exact ⟨_, rfl, by simp [ha, hm]⟩
  | some resp =>
    rw [e] at h1
    obtain ⟨a, y, rfl, ea, ok, ev⟩ := h1
    apply WP.spec_mono (evaluated_spec h hc m hm hi ht hr a ok)
    rintro _ ⟨s', a', rfl, w, ok', e', R⟩
    exact ⟨y, by simpa [bs] using ev, s', a', rfl, w, ok', e'.trans ea, R⟩

/-- `S.rand` on the words `ws`. -/
def randAt (f : Fn) (p : Triple) (ws : List Word) : Bytes × Fn :=
  match f.table.get p with
  | some y => (y, f)
  | none => (Hash.bytes ws, { f with table := ⟨p, Hash.bytes ws⟩ :: f.table })

theorem rand_eq (K : ClientCode cx S L X E ε) (p f) : S.rand p f = (wordLaw num(digestWords)).map (randAt f p) := by
  unfold Scheme.rand randAt
  cases e : f.table.get p with
  | some y => rw [ro_of_some _ e, PMF.pure_map]; exact (PMF.map_const ..).symm
  | none => rw [ro_of_none _ e, K.out, ← words_digest, PMF.map_comp, PMF.map_comp]; rfl

theorem value_spec (h : StWf K c s) (k) (w : Slice U64) (hw : w.val.length = num(digestWords)) {p : Triple} (hp : Fit p.1 p.2.1)
    (hk : bytesV k.val = tripleKey p) : forger.value s k w ⦃ s' y => StWf K c s' ∧ s'.keys = s.keys ∧
      y.val.length = num(digestBytes) ∧ ∀ made f, Rep K made s f → bv y = (randAt f.fn p (wordsV w.val)).1 ∧
        Rep K made s' { f with fn := (randAt f.fn p (wordsV w.val)).2 } ⦄ := by
  have := umax
  unfold forger.value books.rand
  simp only [bind_assoc]
  step with getB as ⟨o, ho⟩
  rw [dval, hk] at ho
  cases o with
  | some y =>
    simp only [clone8, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨h, rfl, h.table _ _ ho.symm, fun made f R => ?_⟩
    have := R.table p hp
    rw [← ho] at this
    simp only [randAt, ← this, Option.map_some]
    exact ⟨trivial, R⟩
  | none =>
    simp only [clone8, bind_tc_ok, bind_assoc]
    step with words_to_bytes_spec' w (alloc.vec.Vec.new U8) (by simp [Slice.length, hw]; omega) as ⟨y, hy⟩
    replace hy : bytesV y.val = Hash.bytes (wordsV w.val) := by simpa [bytesV] using hy
    have ly : y.val.length = num(digestBytes) := by rw [← len_bytesV, hy, Hash.length_bytes]; simp [wordsV, hw]
    step with setB _ _ _ h.ok.2.2.2.2.2.1 as ⟨t, o1, h1⟩
    rw [hk] at h1
    refine ⟨{ h with
      ok := ⟨h.ok.1, h.ok.2.1, h.ok.2.2.1, h.ok.2.2.2.1, h.ok.2.2.2.2.1, o1, h.ok.2.2.2.2.2.2⟩
      table := fun b z e => ?_ }, ly, fun made f R => ?_⟩
    · rw [h1] at e; split at e
      · cases e; exact ly
      · exact h.table _ _ e
    have := R.table p hp
    rw [← ho] at this
    simp only [randAt, ← this, Option.map_none]
    refine ⟨hy, { R with table := fun q hq => ?_ }⟩
    dsimp only
    rw [h1]
    by_cases e : q = p
    · subst e; simp [bv, hy]
    · rw [if_neg (mt (triple_inj hq hp).1 e), Log.get_cons_ne e]; exact R.table q hq

theorem on_value_spec (K : ClientCode cx S L X E ε) (O) (s : forger.St) (m : RMsg) {i t x} (hm : ofMsg m = [num i, t, x]) :
    @forger.on_value (Hasher.oracle O) cx s m ⦃ r =>
      match (lookB s.keys.live (num i)).map (Prod.map bv bv) with
      | none => ∃ a, r = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc {}
      | some k => ∃ ok, (L.permit k.2 t x.length).eval O = PMF.pure (0, ok) ∧
        if ok then r = (.Valued s m, .Draw num(digestWords)#usize false)
        else ∃ a, r = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc ⟨[0], none, none, none, false⟩ ⦄ := by
  unfold forger.on_value forger.done params.HW
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨v, hv, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hv] at ho
  simp only [← ho]
  rcases o with _ | ⟨pk, rf⟩
  · step with idle_spec as ⟨a, ha⟩
    exact ⟨_, rfl, ha⟩
  step with idx m 1#usize (b := t) (by simp [hm]) as ⟨b, hb, _⟩
  step with idx m 2#usize (b := x) (by simp [hm]) as ⟨y, hy, ly⟩
  step with K.permit O as ⟨ok, hok⟩
  rw [bs, bs, dval, dval, hb, show y.len.val = x.length by simpa using ly] at hok
  split
  · exact (WP.spec_ok _).2 ⟨ok, hok, by simp [*]⟩
  · exact answer_spec _ _ _ _ fun a ea => (WP.spec_ok _).2 ⟨ok, hok, by rw [if_neg ‹_›]; exact ⟨a, rfl, ea⟩⟩

theorem valued_spec (h : StWf K c s) (m : RMsg) {i t x} (hm : ofMsg m = [num i, t, x]) (hi : i < 2 ^ 128)
    (ht : t.length < 2 ^ 30) (hx : x.length < 2 ^ 30) (w : Slice U64) (hw : w.val.length = num(digestWords)) :
    forger.valued s m w ⦃ r => Done K c r fun a s' => ∀ made f, Rep K made s f →
      a = Reply.enc ⟨[0], some (randAt f.fn (i, t, x) (wordsV w.val)).1, none, none, false⟩ ∧
        Rep K made s' { f with fn := (randAt f.fn (i, t, x) (wordsV w.val)).2 } ⦄ := by
  unfold forger.valued forger.done
  step with point_spec m hm ht hx as ⟨k, hk⟩
  step with value_spec h k w hw (p := (i, t, x)) ⟨hi, by dsimp only; omega⟩ hk as ⟨s', y, h1, _, ly, h2⟩
  refine answer_spec _ _ _ _ fun a ea => (WP.spec_ok _).2 ⟨s', a, rfl, h1, ea ▸ replyOk_one ?_ _,
    fun made f R => ⟨by rw [ea, ← (h2 made f R).1]; rfl, (h2 made f R).2⟩⟩
  rintro _ ⟨⟩; rw [bv, len_bytesV]; omega

theorem tested_spec (O) (h : StWf K c s) (m : RMsg) {i t x y} (hm : ofMsg m = [num i, t, x, y])
    (hi : i < 2 ^ 128) (ht : t.length < 2 ^ 30) (hx : x.length < 2 ^ 30) (w : Slice U64)
    (hw : w.val.length = num(digestWords)) :
    @forger.tested (Hasher.oracle O) cx s m w ⦃ r => Done K c r fun a s' => ∀ made f, Rep K made s f →
      Rep K made s' { f with fn := (randAt f.fn (i, t, x) (wordsV w.val)).2 } ∧
      match (lookB s.keys.live (num i)).map (Prod.map bv bv) with
      | none => a = Reply.enc {}
      | some k => ∃ ok, (L.permit k.2 t x.length).eval O = PMF.pure (0, ok) ∧ a = Reply.enc
          ⟨[0], none, none, none, ok && decide ((randAt f.fn (i, t, x) (wordsV w.val)).1 = y)⟩ ⦄ := by
  unfold forger.tested forger.done
  step with point_spec m hm ht hx as ⟨k, hk⟩
  step with value_spec h k w hw (p := (i, t, x)) ⟨hi, by dsimp only; omega⟩ hk as ⟨s', z, h1, ek, _, h2⟩
  step with idx m 0#usize (b := num i) (by simp [hm]) as ⟨v, hv, _⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hv, ek] at ho
  simp only [← ho]
  rcases o with _ | ⟨pk, rf⟩
  · step with idle_spec as ⟨a, ha⟩
    exact ⟨_, _, rfl, h1, ha ▸ replyOk_idle, fun made f R => ⟨(h2 made f R).2, ha⟩⟩
  step with idx m 1#usize (b := t) (by simp [hm]) as ⟨b, hb, _⟩
  step with idx m 2#usize (b := x) (by simp [hm]) as ⟨x', hx', lx⟩
  step with K.permit O as ⟨ok, hok⟩
  rw [bs, bs, dval, dval, hb, show x'.len.val = x.length by simpa using lx] at hok
  step with idx m 3#usize (b := y) (by simp [hm]) as ⟨y', hy', _⟩
  step as ⟨sm, hsm⟩
  refine answer_spec _ _ _ _ fun a ea => (WP.spec_ok _).2 ⟨s', a, rfl, h1, ea ▸ replyOk_one (by simp) _,
    fun made f R => ⟨(h2 made f R).2, ok, hok, ?_⟩⟩
  rw [ea, ← (h2 made f R).1, ← hy', hsm, dval, dval]
  congr 3
  exact decide_eq_decide.2 ⟨congrArg bytesV, fun e => by
    rw [← toU_bytesV z.val, ← toU_bytesV y'.val]; exact congrArg _ e⟩

end Sylvanite.Impl.Forger.Calls
