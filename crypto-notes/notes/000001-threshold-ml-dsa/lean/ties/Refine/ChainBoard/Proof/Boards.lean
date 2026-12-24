import Refine.ChainBoard.Proof.Moves
import Refine.ChainBoard.Proof.Entries
import Refine.ChainBoard.Proof.Covers

/-! # Entries applied, blocks and boards -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

variable [chain_prepared.Ext] {H : Calls} {c : board.Session}

theorem name_spec (hw : Wide) (hH : CallsAre H) (hc : Formed c) (root : Array U8 48#usize) (cover proof : Slice U8) :
    board.Session.name c root cover proof ⦃ r => match (session H c).name (dig root) (nats cover.val) (nats proof.val) with
      | some s => r.1 = true ∧ Becomes H c r.2 s
      | none => r = (false, c) ⦄ := by
  unfold board.Session.name Session.name
  have e : (session H c).roots.table = c.roots.table.map dig := rfl
  have er : (session H c).rules = rulesOf c.setup.val H := rfl
  rw [e, er]
  cases ht : c.roots.table with
  | none =>
    simp only [deref, bind_tc_ok, lift, Option.map_none]
    refine spec_bind (table_size_spec hw hH.2.1 hc.1.1 root cover) fun o ho => ?_
    rw [show (rulesOf c.setup.val H).tableSize = tableSize c.setup.val H.toDigests from rfl, ← ho]
    cases o with
    | none => exact ret rfl
    | some size =>
      refine spec_bind (table_signed hH hc.1 root proof) fun b hb => ?_
      simp only [Option.map_some, Option.bind_some, ← hb]
      split_ifs
      · refine ret ⟨rfl, hc, rfl, ?_⟩
        simp only [session, roots, sat, Option.map_some, UScalar.cast_val_eq]
        rfl
      · exact ret rfl
  | some table =>
    simp only [deref, bind_tc_ok, Option.map_some]
    step as ⟨b, hb⟩
    have e0 : b = true ↔ nats cover.val = [] := by
      rw [hb]; simp [nats, List.length_eq_zero_iff]
    split_ifs with k1 k2 k3
    · refine spec_bind (keys_signed hH hc.1 table root proof) fun b hb => ?_
      rw [if_pos (hb.2 k2.2)]
      exact ret ⟨rfl, hc, rfl, by simp only [session, roots, ht, Option.map_some]⟩
    · refine spec_bind (keys_signed hH hc.1 table root proof) fun b hb => ?_
      rw [if_neg fun h => k2 ⟨e0.1 k1, hb.1 h⟩]
      exact ret rfl
    · exact absurd (e0.2 k3.1) k1
    · exact ret rfl

theorem apply_spec (hw : Wide) (hH : CallsAre H) (hc : Formed c) (h : U64) (e : board.Entry) :
    board.Session.apply c h e ⦃ r => match (session H c).apply h.val (entry e) with
      | some s => r.1 = true ∧ Becomes H c r.2 s
      | none => r = (false, c) ⦄ := by
  unfold board.Session.apply Session.apply
  refine spec_bind (admits_spec (H := H) hw hc e) fun b hb => ?_
  by_cases k1 : b = true
  swap
  · rw [if_neg k1, if_neg fun x => k1 (hb.2 x.1)]
    exact ret rfl
  rw [if_pos k1]
  simp only [deref, bind_tc_ok]
  refine spec_bind (authentic_spec hH hc.1 e) fun b' hb' => ?_
  by_cases k2 : b' = true
  swap
  · rw [if_neg k2, if_neg fun x => k2 (hb'.2 x.2)]
    exact ret rfl
  rw [if_pos k2, if_pos ⟨hb.1 k1, hb'.1 k2⟩]
  have listed := (hb.1 k1).1
  have done : ∀ {m : Result board.Session} {o : Option Session},
      m ⦃ c' => Formed c' ∧ c'.setup = c.setup ∧ some (session H c') = o ⦄ →
      (do let c' ← m; ok (true, c')) ⦃ r => match o with
        | some s => r.1 = true ∧ Becomes H c r.2 s
        | none => r = (false, c) ⦄ :=
    fun hm => spec_bind hm fun c' ⟨a, b, e⟩ => ret (by subst e; exact ⟨rfl, a, b, rfl⟩)
  cases e with
  | Post r j p s =>
    obtain ⟨-, -, h1, h2, -⟩ := listed _ rfl
    have h2 : j.val ≤ c.setup.val.n.val := h2
    have h1 : 1 ≤ j.val := h1
    have l1 : c.steps.val.length = c.setup.val.n.val := hc.2.1
    have l2 : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
    have w := wide_val j
    simp only [lift, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨i', hi'⟩
    step as ⟨_, back', _, hback'⟩
    simp only [entry, Session.put]
    refine ⟨⟨hc.1, by simpa [hback'] using l1, by simpa [hback] using l2, hc.2.2.2⟩, rfl, ?_⟩
    simp only [session, hback, hback', alloc.vec.Vec.set_val_eq]
    rw [places_set (by omega), show i.val + 1 = j.val by omega]
    congr 1
    · funext x
      by_cases k : x = j.val
      · subst k
        simp [nats, show j.val ≠ 0 by omega, show j.val - 1 = i'.val by omega, List.getD_eq_getElem?_getD,
          show i'.val < c.steps.val.length by omega, post]
      · rw [Function.update_of_ne k]
        split_ifs with z
        · rfl
        · simp [nats, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show i'.val ≠ x - 1 by omega)]
    · simp [place]
  | Heads r j hd pt s => obtain ⟨-, -, h1, h2, -⟩ := listed _ rfl; exact done (heads_spec hw hc r j hd pt (nats s.val) h.val h1 h2)
  | Show r j z d s => obtain ⟨-, -, h1, h2, -⟩ := listed _ rfl; exact done (show_spec hc r j z d (nats s.val) h.val h1 h2)
  | Bundles r j bs s => obtain ⟨-, -, h1, h2, -⟩ := listed _ rfl; exact done (bundles_spec hc r j bs (nats s.val) h.val h1 h2)
  | Root r cv p =>
    simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, entry, Session.put]
    refine spec_bind (name_spec hw hH hc r cv p) ?_
    rintro ⟨b2, d⟩ hd
    cases hn : (session H c).name (dig r) (nats cv.val) (nats p.val) with
    | none =>
      rw [hn] at hd
      cases hd
      exact ret rfl
    | some s =>
      rw [hn] at hd
      obtain ⟨rfl, hf, hs, rfl⟩ := hd
      simp only [uncurry_apply_pair, if_true, Option.map_some]
      exact spec_bind (next_spec (H := H) hf h) fun c' k => ret ⟨rfl, k.1, k.2.1.trans hs, k.2.2⟩

omit [chain_prepared.Ext] in
theorem size_pos (e : Entry) : 0 < e.size := by cases e <;> simp only [Entry.size] <;> omega

/-- One pass over the pool. -/
theorem take_spec (hw : Wide) (hH : CallsAre H) (hc : Formed c) (h : U64) (pool : Slice board.Entry) (kind : Bool)
    (room : Usize) (taken : alloc.vec.Vec board.Entry) (used : Usize) (hr : room.val < 2 ^ 63)
    (hp : ∀ e ∈ pool.val, (entry e).size < 2 ^ 63) (hu : used.val < 2 ^ 63) :
    board.Session.take c h pool kind room taken used ⦃ r => Formed r.2.1 ∧ r.1.val < 2 ^ 63 ∧
      (session H r.2.1, r.2.2.val.map entry, r.1.val) =
        ((pool.val.map entry).filter (·.place.isNone == kind)).foldl (Session.take h.val room.val)
          (session H c, taken.val.map entry, used.val) ⦄ := by
  have ent := consts.2.2.2.2.2.2.2.2.2.2.2
  unfold board.Session.take board.Session.take_loop
  refine index_loop _ (fun k (x : board.Session × alloc.vec.Vec board.Entry × Usize) => Formed x.1 ∧ x.2.2.val < 2 ^ 63 ∧
    (session H x.1, x.2.1.val.map entry, x.2.2.val) =
      (((pool.val.take k).map entry).filter (·.place.isNone == kind)).foldl (Session.take h.val room.val)
        (session H c, taken.val.map entry, used.val)) _ _ _ _ (by simp) ⟨hc, hu, by simp⟩ ?_ ?_
  · rintro i it it' ⟨d, tk, u⟩ hi e ⟨hd, hu, hx⟩
    have hi : i.val < pool.val.length := by simpa using hi
    dsimp only at hd hu hx ⊢
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.filter_append,
      List.foldl_append, ← hx]
    have idx : Slice.index_usize pool i = ok pool.val[i.val] := by
      obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec pool i hi); exact e
    generalize hq : pool.val[i.val] = q at idx
    have hs : (entry q).size < 2 ^ 63 := hp q (hq ▸ List.getElem_mem hi)
    unfold board.Session.take_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, idx, entry_clone]
    refine spec_bind (place_spec q) fun o ho => ?_
    have eo : core.option.Option.is_none o = (entry q).place.isNone := by rw [← ho]; simp
    rw [eo]
    by_cases k : (entry q).place.isNone = kind
    swap
    · rw [if_neg k]
      exact ret ⟨_, rfl, hd, hu, by simp [k]⟩
    rw [if_pos k]
    simp only [List.map_cons, List.map_nil, List.filter_cons, k, beq_self_eq_true, if_true, List.filter_nil,
      List.foldl_cons, List.foldl_nil, Session.take, List.length_map]
    refine spec_bind (size_spec hw q (by omega)) fun z hz => ?_
    have go : tk.val.length < 1024 → (u.val = 0 ∨ u.val + z.val ≤ room.val) → (do
        let (b1, d1) ← board.Session.apply d h q
        if b1 then do
          let u1 ← u + z
          let tk1 ← alloc.vec.Vec.push tk q
          ok (cont (it', d1, tk1, u1))
        else ok (cont (it', d1, tk, u)) : Result (ControlFlow _ (Usize × board.Session × alloc.vec.Vec board.Entry))) ⦃ r =>
        ∃ x : board.Session × alloc.vec.Vec board.Entry × Usize, r = cont (it', x) ∧ Formed x.1 ∧ x.2.2.val < 2 ^ 63 ∧
          (session H x.1, x.2.1.val.map entry, x.2.2.val) = (((session H d).apply h.val (entry q)).map fun s =>
            (s, tk.val.map entry ++ [entry q], u.val + (entry q).size)).getD (session H d, tk.val.map entry, u.val) ⦄ := by
      intro l1 l2
      refine spec_bind (apply_spec hw hH hd h q) ?_
      rintro ⟨b1, d1⟩ ha
      cases hn : (session H d).apply h.val (entry q) with
      | none =>
        rw [hn] at ha
        cases ha
        exact ret ⟨_, rfl, hd, hu, rfl⟩
      | some s =>
        rw [hn] at ha
        obtain ⟨rfl, hf, -, rfl⟩ := ha
        simp only [uncurry_apply_pair, if_true]
        refine spec_bind (uadd hw (by omega)) fun u1 h1 => ?_
        have big := usize_big
        step as ⟨tk1, ht⟩
        exact ⟨_, rfl, hf, by dsimp only; omega, by simp [ht, h1, hz]⟩
    rw [← hz]
    by_cases k1 : tk.val.length < 1024
    swap
    · rw [if_neg (by scalar_tac), if_neg fun x => k1 x.1]
      exact ret ⟨_, rfl, hd, hu, rfl⟩
    rw [if_pos (by scalar_tac)]
    by_cases k2 : u.val = 0
    · rw [if_pos (by scalar_tac), if_pos ⟨k1, .inl k2⟩, hz]
      exact go k1 (.inl k2)
    rw [if_neg (by scalar_tac)]
    refine spec_bind (uadd hw (by omega)) fun i2 h2 => ?_
    by_cases k3 : u.val + z.val ≤ room.val
    · rw [if_pos (by scalar_tac), if_pos ⟨k1, .inr k3⟩, hz]
      exact go k1 (.inr k3)
    · rw [if_neg (by scalar_tac), if_neg fun x => x.2.elim k2 k3]
      exact ret ⟨_, rfl, hd, hu, rfl⟩
  · rintro it it' ⟨d, tk, u⟩ e ⟨hd, hu, hx⟩
    unfold board.Session.take_loop.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, hd, hu, by simpa using hx⟩

theorem fill_spec (hw : Wide) (hH : CallsAre H) (hc : Formed c) (h : U64) (pool : Slice board.Entry) (room : Usize)
    (hr : room.val < 2 ^ 63) (hp : ∀ e ∈ pool.val, (entry e).size < 2 ^ 63) : board.Session.fill c h pool room ⦃ v =>
      v.val.map entry = (session H c).fill h.val (pool.val.map entry) room.val ⦄ := by
  unfold board.Session.fill Session.fill
  refine spec_bind (take_spec hw hH hc h pool true room _ _ hr hp (by simp)) ?_
  rintro ⟨u, d, tk⟩ ⟨hd, hu, hx⟩
  refine spec_bind (take_spec hw hH hd h pool false room tk u hr hp hu) ?_
  rintro ⟨u', d', tk'⟩ ⟨-, -, hy⟩
  refine ret ?_
  rw [List.foldl_append]
  have e1 : (fun e : Entry => e.place.isNone == true) = fun e => e.place.isNone := by simp
  have e2 : (fun e : Entry => e.place.isNone == false) = fun e => e.place.isSome := by funext e; cases e.place <;> rfl
  rw [e1] at hx
  rw [e2] at hy
  exact (congrArg (·.2.1) (hy.trans (congrArg (List.foldl _ · _) hx)))

omit [chain_prepared.Ext] in
theorem session_clone (c : board.Session) : board.Session.Insts.CoreCloneClone.clone c = ok c := by
  have v1 : alloc.vec.CloneVec.clone (core.option.Option.Insts.CoreCloneClone board.Place.Insts.CoreCloneClone) c.posts =
      ok c.posts := by
    obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.option.Option.Insts.CoreCloneClone
      board.Place.Insts.CoreCloneClone).clone) (s := c.posts.slice) fun x _ => place_clone x)
    simp [alloc.vec.CloneVec.clone, e]
  unfold board.Session.Insts.CoreCloneClone.clone
  simp only [vec_clone, v1, lift, bind_tc_ok, alloc.sync.Arc.Insts.CoreCloneClone.clone,
    board.Stage.Insts.CoreCloneClone.clone, board.Roots.Insts.CoreCloneClone.clone]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _ | _⟩ := c <;>
    simp [core.option.Option.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreCloneClone.clone]

omit [chain_prepared.Ext] in
theorem apply_since {s s' : Session} {h e} (k : s.apply h e = some s') : s'.since = s.since ∨ s'.since = h := by
  unfold Session.apply at k
  split_ifs at k
  cases e <;> simp only [Session.put, Option.some.injEq, Option.map_eq_some_iff] at k
  any_goals (subst k; exact .inl rfl)
  obtain ⟨_, -, rfl⟩ := k
  exact .inr rfl

theorem block_spec (hw : Wide) (hH : CallsAre H) (hc : Formed c) (w h : U64) (es : Slice board.Entry)
    (h1 : c.since.val + w.val < 2 ^ 64) (h2 : h.val + w.val < 2 ^ 64) : board.Session.block c w h es ⦃ o =>
      o.map (session H) = (session H c).block w.val h.val (es.val.map entry) ∧
      ∀ c' ∈ o, Formed c' ∧ c'.setup = c.setup ⦄ := by
  unfold board.Session.block board.Session.block_loop Session.block
  simp only [session_clone, bind_tc_ok]
  refine cut (fun x : board.Session × Bool => Formed x.1 ∧ x.1.setup = c.setup ∧ x.1.since.val + w.val < 2 ^ 64 ∧
    (if x.2 then some (session H x.1) else none) =
      (es.val.map entry).foldlM (fun s e => Session.apply s h.val e) { session H c with closed := none }) ?_ ?_
  · refine index_loop _ (fun k (x : board.Session × Bool) => Formed x.1 ∧ x.1.setup = c.setup ∧
      x.1.since.val + w.val < 2 ^ 64 ∧ (if x.2 then some (session H x.1) else none) =
        ((es.val.take k).map entry).foldlM (fun s e => Session.apply s h.val e) { session H c with closed := none })
      _ _ _ _ (by simp) ⟨⟨hc.1, hc.2.1, hc.2.2.1, by simp⟩, rfl, h1, rfl⟩ ?_ ?_
    · rintro i it it' ⟨d, valid⟩ hi e ⟨hd, hs, hn, hx⟩
      have hi : i.val < es.val.length := by simpa using hi
      dsimp only at hd hs hn hx ⊢
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.foldlM_append, ← hx]
      unfold board.Session.block_loop.body
      simp only [e, bind_tc_ok]
      cases valid
      · exact ret ⟨_, rfl, hd, hs, hn, rfl⟩
      simp only [if_true]
      step as ⟨q, hq⟩
      refine spec_bind (apply_spec hw hH hd h q) ?_
      rintro ⟨b1, d1⟩ ha
      simp only [← hq, List.map_cons, List.map_nil, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
        List.foldlM_nil, uncurry_apply_pair]
      cases hn' : (session H d).apply h.val (entry q) with
      | none =>
        rw [hn'] at ha
        cases ha
        exact ret ⟨_, rfl, hd, hs, hn, rfl⟩
      | some s =>
        rw [hn'] at ha
        obtain ⟨rfl, hf, hs', rfl⟩ := ha
        have : d1.since.val = d.since.val ∨ d1.since.val = h.val := apply_since hn'
        exact ret ⟨_, rfl, hf, hs'.trans hs, by dsimp only; omega, rfl⟩
    · rintro it it' ⟨d, valid⟩ e ⟨hd, hs, hn, hx⟩
      unfold board.Session.block_loop.body
      simp only [e, bind_tc_ok]
      exact ret ⟨_, rfl, hd, hs, hn, by simpa using hx⟩
  · rintro ⟨d, valid⟩ ⟨hd, hs, hn, hx⟩
    rw [← hx]
    cases valid
    · exact ret ⟨rfl, by simp⟩
    · simp only [uncurry_apply_pair, if_true]
      refine spec_bind (advance_spec (H := H) hw hd w h hn) fun c' k => ret ⟨by rw [Option.map_some, k.2.2]; rfl, ?_⟩
      rintro _ ⟨⟩
      exact ⟨k.1, k.2.1.trans hs⟩

theorem sessions_claim : Sessions := fun hw _ hH =>
  ⟨fun st h hs => open_spec st h hs, fun _ hc => ⟨done_spec, listed_spec hc, post_spec, bound_set hw hc,
    admits_spec hw hc, awaits_spec hw hc, apply_spec hw hH hc, advance_spec hw hc,
    fun h pool room => fill_spec hw hH hc h pool room⟩⟩

omit [chain_prepared.Ext] in
theorem board_next (b : board.Board) : board.Board.next b ⦃ r => roots r = (boardOf H b).next ⦄ := by
  unfold board.Board.next
  cases e : b.session with
  | none => exact spec_mono roots_default fun r h => by simp [h, boardOf, Board.next, e]
  | some c => exact ret (by simp [boardOf, Board.next, e, session])

theorem boards_claim : Boards := by
  intro hw H hH b hb
  refine ⟨board_next b, fun w h last opens r ho h1 h2 => ?_⟩
  have empty : ∀ x : Bool, (x = true ↔ r.entries.val.length = 0) → (x = true ↔ (record r).entries = []) :=
    fun x k => by simp [k, record]
  have last_test : ∀ (o : Option board.Session) (s : Option Session), o.map (session H) = s →
      (∀ c' ∈ o, Formed c' ∧ some c'.setup = opens.or (b.session.map (·.setup))) →
      (do
        let d ← board.Roots.Insts.CoreDefaultDefault.default
        let y ← board.Roots.Insts.CoreCmpPartialEqRoots.eq r.next d
        core.bool.Bool.then_some y ({ b with session := o } : board.Board)) ⦃ x =>
        x.map (boardOf H) = (if (record r).next = {} then some ⟨(boardOf H b).running, s⟩ else none) ∧
        ∀ b' ∈ x, ∀ c' ∈ b'.session, Formed c' ∧ some c'.setup = opens.or (b.session.map (·.setup)) ⦄ := by
    intro o s e k
    refine spec_bind roots_default fun d hd => spec_bind (roots_eq _ _) fun y hy => ret ?_
    rw [hd] at hy
    change y = true ↔ (record r).next = {} at hy
    by_cases g : y = true
    · rw [if_pos g, if_pos (hy.1 g)]
      exact ⟨by simp [boardOf, e], by rintro _ ⟨⟩; exact k⟩
    · rw [if_neg g, if_neg (mt hy.2 g)]
      exact ⟨rfl, by simp⟩
  unfold board.Board.step Board.step
  cases last
  · simp only [Bool.false_eq_true, if_false]
    cases hs : b.session with
    | none =>
      have e : (boardOf H b).session = none := by simp [boardOf, hs]
      simp only [e]
      step as ⟨x, hx⟩
      have hx := empty x (by simp [hx])
      by_cases k : x = true
      · rw [if_pos k, if_pos (hx.1 k)]
        cases opens with
        | none => simpa [hs] using last_test none none rfl (by simp)
        | some st =>
          simp only [bind_assoc, bind_tc_ok]
          refine spec_bind (open_spec (H := H) st h (ho _ rfl)) fun c hc => ?_
          simpa [hs] using last_test (some c) _ (by rw [Option.map_some, hc.2.2]) (by rintro _ ⟨⟩; simp [hc.1, hc.2.1])
      · rw [if_neg k, if_neg (mt hx.2 k)]
        exact ret (by simp)
    | some c =>
      have e : (boardOf H b).session = some (session H c) := by simp [boardOf, hs]
      simp only [e]
      refine spec_bind (block_spec hw hH (hb c hs) w h _ (h2 c hs) h1) fun o ⟨ho1, ho2⟩ => ?_
      rw [show (record r).entries = r.entries.val.map entry from rfl, ← deref_val, ← ho1]
      cases o with
      | none => simp
      | some d =>
        simp only [branch_some, bind_tc_ok]
        cases opens with
        | none =>
          simpa [hs] using last_test (some d) _ rfl (by rintro _ ⟨⟩; simp [hs, ho2 _ rfl])
        | some st =>
          refine spec_bind (open_spec (H := H) st h (ho _ rfl)) fun c hc => ?_
          simpa [hs] using last_test (some c) _ (by rw [Option.map_some, hc.2.2]) (by rintro _ ⟨⟩; simp [hc.1, hc.2.1])
  · simp only [if_true]
    step as ⟨x, hx⟩
    have hx := empty x (by simp [hx])
    refine cut (fun y => y = true ↔ (record r).entries = [] ∧ (record r).next = (boardOf H b).next) ?_ fun y hy => ret ?_
    · split_ifs with k
      · refine spec_bind (board_next (H := H) b) fun n hn => spec_mono (roots_eq _ _) fun y hy => ?_
        rw [hy, hn, and_iff_right (hx.1 k)]; rfl
      · exact ret (by simp [mt hx.2 k])
    · by_cases g : y = true
      · rw [if_pos g, if_pos (hy.1 g)]
        exact ⟨rfl, by rintro _ ⟨⟩; simp⟩
      · rw [if_neg g, if_neg (mt hy.2 g)]
        exact ⟨rfl, by simp⟩

omit [chain_prepared.Ext] in
theorem fold_since {h : ℕ} {es : List Entry} {s s' : Session} (k : es.foldlM (fun s e => Session.apply s h e) s = some s') :
    s'.since = s.since ∨ s'.since = h := by
  induction es generalizing s with
  | nil => cases k; exact .inl rfl
  | cons e es ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨x, k1, k2⟩ := k
    have := apply_since k1
    have := ih k2
    omega

omit [chain_prepared.Ext] in
theorem block_since {w h : ℕ} {es : List Entry} {s s' : Session} (k : s.block w h es = some s') :
    s'.since = s.since ∨ s'.since = h := by
  simp only [Session.block, Option.map_eq_some_iff] at k
  obtain ⟨x, k, rfl⟩ := k
  have a : x.since = s.since ∨ x.since = h := fold_since (s := { s with closed := none }) k
  have : (x.advance w h).since = x.since ∨ (x.advance w h).since = h := by
    unfold Session.advance
    split_ifs <;> first | exact .inl rfl | (split <;> exact .inr rfl)
  omega

theorem carried : Carried := by
  intro hw H hH w h₀ E height before st r b hb hst hE hh first next room
  have step := fun b hb => (boards_claim hw H hH b hb).2
  have open' : ∃ c, (b 0).session = some c ∧ Formed c ∧ c.setup = st ∧
      session H c = Session.start (rulesOf st.val H) h₀ := by
    have := step before (fun c k => (hb c k).1) w (height 0) false (some st) (r 0) (by rintro _ ⟨⟩; exact hst)
      (by rw [hh 0 (by omega)]; omega) fun c k => by have := (hb c k).2; omega
    rw [first, spec_ok] at this
    obtain ⟨e, f⟩ := this
    simp only [Board.step, Bool.false_eq_true, if_false, Option.map_some, Option.some_or] at e
    rw [if_pos (by by_contra n; rw [if_neg n] at e; cases e)] at e
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e.symm
    obtain ⟨c, k1, k2⟩ := Option.map_eq_some_iff.1 (congrArg Board.session e).symm
    obtain ⟨g1, g2⟩ := f _ rfl c k1
    exact ⟨c, k1, g1, by simpa using g2, by rw [k2, hh 0 (by omega)]; rfl⟩
  have later : ∀ k < E, ∀ c, (b k).session = some c → Formed c → c.since.val ≤ h₀ + k →
      ∃ c', (b (k + 1)).session = some c' ∧ Formed c' ∧ c'.setup = c.setup ∧ c'.since.val ≤ h₀ + (k + 1) ∧
        (session H c).block w.val (h₀ + k + 1) (record (r (k + 1))).entries = some (session H c') := by
    intro k hk c e hc hs
    have := step (b k) (by rw [e]; rintro _ ⟨⟩; exact hc) w (height (k + 1)) false none (r (k + 1)) (by simp)
      (by rw [hh _ (by omega)]; omega) (by rw [e]; rintro _ ⟨⟩; omega)
    rw [next k hk, spec_ok] at this
    obtain ⟨e', f⟩ := this
    simp only [Board.step, Bool.false_eq_true, if_false, Option.map_some, Option.map_none, Option.none_or, boardOf, e,
      hh _ (show k + 1 ≤ E by omega), Option.map_map] at e'
    split_ifs at e'
    obtain ⟨s, k0, e'⟩ := Option.map_eq_some_iff.1 e'.symm
    obtain ⟨c', k1, k2⟩ := Option.map_eq_some_iff.1 (congrArg Board.session e').symm
    obtain ⟨g1, g2⟩ := f _ rfl c' k1
    have : c'.since.val = c.since.val ∨ c'.since.val = h₀ + (k + 1) := block_since (k2 ▸ k0)
    exact ⟨c', k1, g1, by simpa [e] using g2, by omega, k2 ▸ k0⟩
  have all : ∀ k ≤ E, ∃ c, (b k).session = some c ∧ Formed c ∧ c.setup = st ∧ c.since.val ≤ h₀ + k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨c, a1, a2, a3, a4⟩ := open'
      exact fun _ => ⟨c, a1, a2, a3, (congrArg Session.since a4).le⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, a1, a2, a3, a4⟩ := ih (by omega)
      obtain ⟨c', b1, b2, b3, b4, -⟩ := later k (by omega) c a1 a2 a4
      exact ⟨c', b1, b2, b3.trans a3, b4⟩
  obtain ⟨c0, a1, -, -, a4⟩ := open'
  have get : ∀ k c, (b k).session = some c → (b k).session.getD c0 = c := fun k c e => by rw [e]; rfl
  refine ⟨fun k => (b k).session.getD c0, fun k hk => ?_, rules_fit hst.1 H, by simp only [get 0 c0 a1, a4], fun k hk => ?_, ?_⟩
  · obtain ⟨c, e, f, g, -⟩ := all k hk
    simp only [get k c e]
    exact ⟨e, f, g⟩
  · obtain ⟨c, e, f, -, g⟩ := all k hk.le
    obtain ⟨c', e', -, -, -, m⟩ := later k hk c e f g
    simp only [get k c e, get _ c' e', m]
  · obtain ⟨c, e, -⟩ := all E le_rfl
    simp only [get E c e]
    exact room c e

end Refine.ChainBoard.Proof
