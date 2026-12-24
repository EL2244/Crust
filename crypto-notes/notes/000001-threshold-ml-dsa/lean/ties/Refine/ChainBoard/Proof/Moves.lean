import Refine.ChainBoard.Proof.Tests

/-! # The calls that change a session -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

variable {H : Calls} {c : board.Session}

theorem places_ext {l : List (Option board.Place)} {f : ℕ → Option Place} (h0 : ∀ j, j = 0 ∨ l.length < j → f j = none)
    (h : ∀ i (hi : i < l.length), l[i].map place = f (i + 1)) : places l = f := by
  funext j
  by_cases k : j = 0 ∨ l.length < j
  · rw [places_out k, h0 j k]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [places_at (by omega), h]

theorem places_set {l : List (Option board.Place)} {i : ℕ} (hi : i < l.length) (o : Option board.Place) :
    places (l.set i o) = Function.update (places l) (i + 1) (o.map place) := by
  refine places_ext (fun j hj => ?_) fun k hk => ?_
  · rw [List.length_set] at hj
    rw [Function.update_of_ne (by omega), places_out hj]
  · rw [List.length_set] at hk
    by_cases e : k = i
    · subst e; simp
    · rw [Function.update_of_ne (by omega), places_at hk, List.getElem_set_ne (Ne.symm e)]

theorem places_none (n : ℕ) : places (List.replicate n none) = fun _ => none :=
  places_ext (fun _ _ => rfl) fun _ _ => by simp

theorem place_clone (o : Option board.Place) :
    (core.option.Option.Insts.CoreCloneClone board.Place.Insts.CoreCloneClone).clone o = ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone, board.Place.Insts.CoreCloneClone.clone]

theorem roots_default : board.Roots.Insts.CoreDefaultDefault.default ⦃ r => roots r = {} ⦄ := by
  unfold board.Roots.Insts.CoreDefaultDefault.default
  step*
  simp only [roots, *, Option.map_none]
  rfl

theorem open_spec (st : alloc.sync.Arc varve.setup.Setup) (h : U64) (hs : SetUp st.val) :
    board.Session.open st h ⦃ c => Formed c ∧ c.setup = st ∧ session H c = Session.start (rulesOf st.val H) h.val ⦄ := by
  obtain ⟨h4, h128, -⟩ := hs.1
  unfold board.Session.open
  simp only [deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv⟩
  step with alloc.vec.from_elem_spec as ⟨v1, hv1⟩
  · exact place_clone none
  refine spec_bind roots_default fun r hr => ret ⟨⟨hs, by simp [hv], by simp [hv1], by simp⟩, rfl, ?_⟩
  have e : parties x = Icc 1 st.val.n.val := by
    ext j
    have m : U128.rMax = 2 ^ 128 - 1 := by simp [U128.rMax]
    simp only [mem_parties, hx, m, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, mem_Icc, decide_eq_true_eq]
    omega
  simp only [session, Session.start, hr, hv, hv1, e, places_none, parties_zero, Option.map_none, stage]
  congr 1
  funext j
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  intro _; split <;> rfl

theorem sat (x : U16) : (core.num.U16.saturating_add x 1#u16).val = succ x.val := by
  have e : UScalar.max .U16 = 65535 := by simp [U16.max, U16.numBits]
  show (BitVec.ofNat 16 (min (UScalar.max .U16) (x.val + 1))).toNat = _
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), succ, min_comm]

theorem next_spec (hc : Formed c) (h : U64) :
    board.Session.next c h ⦃ c' => Becomes H c c' ((session H c).next h.val) ⦄ := by
  unfold board.Session.next
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.fill.spec _ _ _ (by rw [place_clone]; exact ret rfl)) fun s ⟨h1, h2⟩ => ?_
  refine ret ⟨⟨hc.1, hc.2.1, h1.trans hc.2.2.1, hc.2.2.2⟩, rfl, ?_⟩
  simp only [session, Spec.Session.next, sat, parties_zero, stage, vec_mk_val, h2, places_none]

/-- A loop that writes each place from its own value. -/
theorem rewrite_loop (body : Span × alloc.vec.Vec (Option board.Place) → Result (ControlFlow _ _))
    (v : alloc.vec.Vec (Option board.Place)) (f : ℕ → Place → Place)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec (Option board.Place)) (hi : i.val < x.val.length),
      i.val < v.val.length → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ o, o.map place = (x.val[i.val].map place).map (f (i.val + 1)) ∧ r = cont (it', x.set i o) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => r.length = v.length ∧
      places r.val = fun j => (places v.val j).map (f j) ⦄ := by
  refine index_loop body (fun k x => x.val.length = v.val.length ∧
    places x.val = fun j => if j ≤ k then (places v.val j).map (f j) else places v.val j) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨rfl, funext fun j => ?_⟩
    split_ifs with k
    · rw [places_out (.inl (by simpa using k))]; rfl
    · rfl
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    refine spec_mono (hs i it it' x (by omega) hi e) ?_
    rintro _ ⟨o, ho, rfl⟩
    refine ⟨_, rfl, by simp [h1], ?_⟩
    rw [alloc.vec.Vec.set_val_eq, places_set (by omega), ho, ← places_at, h2]
    funext j
    by_cases k : j = i.val + 1
    · subst k; simp
    · rw [Function.update_of_ne k]
      have : j ≤ i.val ↔ j ≤ i.val + 1 := by omega
      simp only [this]
  · rintro it it' x e ⟨h1, h2⟩
    refine spec_mono (hd it it' x e) fun _ h => ⟨x, h, h1, h2.trans (funext fun j => ?_)⟩
    split_ifs with k
    · rfl
    · rw [places_out (.inr (by simpa using k))]; rfl

theorem meets {x y : U128} {j : ℕ} (h : parties y = {j}) : (x &&& y != 0#u128) = true ↔ j ∈ parties x := by
  rw [bne_iff_ne, Ne, apart h, not_not]

theorem added {x y : U128} {j : ℕ} (h : parties y = {j}) : parties (x ||| y) = insert j (parties x) := by
  rw [parties_or, h, union_comm, insert_eq]

theorem read_spec (o : Option board.Place) {s r : U128} {i j : ℕ} (hs : parties s = {i}) (hr : parties r = {j})
    (heads lacks : U128) : board.read o s r heads lacks ⦃ o' => o'.map place = (o.map place).map fun a => { a with
      heads := if i ∈ parties heads then insert j a.heads else a.heads
      owed := if i ∈ parties lacks then insert j a.owed else a.owed } ⦄ := by
  unfold board.read
  cases o with
  | none => simp
  | some a =>
    simp only [branch_some, bind_tc_ok, lift, meets hs]
    split_ifs <;> simp [place, added hr, *]

theorem read_late_spec (o : Option board.Place) {s r : U128} {i j : ℕ} (hs : parties s = {i}) (hr : parties r = {j})
    (bundles : U128) : board.read_late o s r bundles ⦃ o' => o'.map place = (o.map place).map fun a =>
      { a with bundles := if i ∈ parties bundles then insert j a.bundles else a.bundles } ⦄ := by
  unfold board.read_late
  cases o with
  | none => simp
  | some a =>
    simp only [branch_some, bind_tc_ok, lift, meets hs]
    split_ifs <;> simp [place, added hr, *]

theorem heads_spec (hw : Wide) (hc : Formed c) (r j : U16) (hd pt : U128) (sig) (h : ℕ) (h1 : 1 ≤ j.val)
    (h2 : j.val ≤ c.setup.val.n.val) : board.Session.heads c j hd pt ⦃ c' => Formed c' ∧ c'.setup = c.setup ∧
      some (session H c') = (session H c).put h (.heads r.val j.val (parties hd) (parties pt) sig) ⦄ := by
  have n128 := Formed.n128 hc
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  unfold board.Session.heads board.Session.heads_loop
  refine spec_bind (bound_set (H := H) hw hc) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (only_parties j h1 (by omega)) fun y hy => ?_
  refine spec_bind (rewrite_loop _ c.posts (fun i a => { a with
      heads := if i ∈ parties hd then insert j.val a.heads else a.heads
      owed := if i ∈ parties (b &&& ~~~pt) then insert j.val a.owed else a.owed }) ?_ ?_) fun v ⟨l, hv⟩ => ?_
  · intro i it it' x hi hi' e
    unfold board.Session.heads_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine only_at i (by omega) _ _ fun s hs => spec_bind (only_parties j h1 (by omega)) fun y' hy' => ?_
    refine spec_bind (read_spec o hs hy' _ _) fun o' ho' => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨o', by rw [ho', ho], by rw [hb]⟩
  · intro it it' x e
    unfold board.Session.heads_loop.body
    simp [e]
  · refine ret ⟨⟨hc.1, hc.2.1, l.trans hc.2.2.1, hc.2.2.2⟩, rfl, ?_⟩
    have e : parties (b &&& ~~~pt) = (session H c).bound \ parties pt := by
      rw [parties_and, parties_not, ← hb]
      ext i; simp only [mem_inter, mem_sdiff]
      exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, parties_sub _ k.1, k.2⟩⟩
    rw [e] at hv
    simp only [Session.put, Option.some.injEq]
    simp only [session, hv, added hy]

theorem bundles_spec (hc : Formed c) (r j : U16) (bs : U128) (sig) (h : ℕ) (h1 : 1 ≤ j.val)
    (h2 : j.val ≤ c.setup.val.n.val) : board.Session.bundles c j bs ⦃ c' => Formed c' ∧ c'.setup = c.setup ∧
      some (session H c') = (session H c).put h (.bundles r.val j.val (parties bs) sig) ⦄ := by
  have n128 := Formed.n128 hc
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  unfold board.Session.bundles board.Session.bundles_loop
  refine spec_bind (only_parties j h1 (by omega)) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (rewrite_loop _ c.posts (fun i a =>
      { a with bundles := if i ∈ parties bs then insert j.val a.bundles else a.bundles }) ?_ ?_) fun v ⟨l, hv⟩ => ?_
  · intro i it it' x hi hi' e
    unfold board.Session.bundles_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine only_at i (by omega) _ _ fun s hs => spec_bind (only_parties j h1 (by omega)) fun y' hy' => ?_
    refine spec_bind (read_late_spec o hs hy' _) fun o' ho' => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨o', by rw [ho', ho], by rw [hb]⟩
  · intro it it' x e
    unfold board.Session.bundles_loop.body
    simp [e]
  · refine ret ⟨⟨hc.1, hc.2.1, l.trans hc.2.2.1, hc.2.2.2⟩, rfl, ?_⟩
    simp only [session, Session.put, hv, added hy]

theorem show_spec (hc : Formed c) (r j : U16) (z : U32) (d sig) (h : ℕ) (h1 : 1 ≤ j.val)
    (h2 : j.val ≤ c.setup.val.n.val) : board.Session.show c j z d ⦃ c' => Formed c' ∧ c'.setup = c.setup ∧
      some (session H c') = (session H c).put h (.shows r.val j.val z.val (dig d) sig) ⦄ := by
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  have w := wide_val j
  unfold board.Session.show
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  have ej : j.val = i.val + 1 := by omega
  have p : places c.posts.val j.val = o.map place := by rw [ej, places_at (by omega), ho]
  cases o with
  | none =>
    refine ret ⟨hc, rfl, ?_⟩
    have : Function.update (places c.posts.val) j.val none = places c.posts.val := by
      rw [Function.update_eq_self_iff, p]; rfl
    simp only [session, Session.put, p, Option.map_none, this]
  | some a =>
    step as ⟨i3, h3⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨⟨hc.1, hc.2.1, by simpa [hb] using len, hc.2.2.2⟩, ?_⟩
    simp only [session, Session.put, p, hb, alloc.vec.Vec.set_val_eq]
    rw [places_set (by omega), show i3.val + 1 = j.val by omega]
    rfl

theorem among_spec (v : Slice (Option board.Place)) (hv : v.val.length ≤ 128) (x : U128) :
    board.among v x ⦃ r => r.length = v.length ∧ places r.val = among (places v.val) (parties x) ⦄ := by
  unfold board.among board.among_loop
  refine index_loop _ (fun k r => r.val.length = k ∧
    ∀ i (hi : i < r.val.length), r.val[i].map place = among (places v.val) (parties x) (i + 1)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    have push : ∀ o : Option board.Place, o.map place = among (places v.val) (parties x) (i.val + 1) →
        ∀ r' : alloc.vec.Vec (Option board.Place), r'.val = r.val ++ [o] → r'.val.length = i.val + 1 ∧
          ∀ k (hk : k < r'.val.length), r'.val[k].map place = among (places v.val) (parties x) (k + 1) := by
      intro o ho r' e'
      refine ⟨by simp [e', h1], fun k hk => ?_⟩
      simp only [e'] at hk ⊢
      rw [List.length_append, List.length_singleton] at hk
      by_cases c : k < r.val.length
      · rw [List.getElem_append_left c, h2]
      · obtain rfl : k = i.val := by omega
        rw [List.getElem_append_right (by omega), ← ho]; simp
    unfold board.among_loop.body
    simp only [e, bind_tc_ok]
    refine only_at i (by omega) _ _ fun s hs => ?_
    simp only [lift, bind_tc_ok, meets hs]
    split_ifs with k
    · step as ⟨o, ho⟩
      step as ⟨r', hr⟩
      exact ⟨_, rfl, push o (by rw [among, if_pos k, places_at hi, ho]) r' hr⟩
    · step as ⟨r', hr⟩
      exact ⟨_, rfl, push none (by rw [among, if_neg k]; rfl) r' hr⟩
  · rintro it it' r e ⟨h1, h2⟩
    unfold board.among_loop.body
    simp only [e, bind_tc_ok]
    have h1 : r.val.length = v.val.length := by simpa using h1
    refine ret ⟨_, rfl, h1, places_ext (fun j hj => ?_) h2⟩
    rw [among, places_out (h1 ▸ hj)]; simp

theorem ends_spec (hw : Wide) (hc : Formed c) (late : Bool) (L : Prop) (hl : late = true ↔ L) :
    board.Session.ends c late ⦃ b => b = true ↔ (session H c).Ends L ⦄ := by
  unfold board.Session.ends Session.Ends
  refine spec_bind (those_spec (H := H) hw hc .Any) fun sd hs => ?_
  change parties sd = (session H c).senders at hs
  have e : (session H c).stage = stage c.stage := rfl
  have er : (session H c).readers = parties c.readers := rfl
  have ep : (session H c).participants = parties c.participants := rfl
  simp only [lift, bind_tc_ok, e, er, ep, ← hs, ← hl, outside, deref]
  cases c.stage <;> simp only [stage]
  · refine spec_bind (held_spec (H := H) sd) fun b hb => ?_
    split_ifs with k1 k2
    · exact ret (by simp [hb.1 k1, k2])
    · exact ret (by simpa [hb.1 k1, k2] using ⟨congrArg parties, parties_inj⟩)
    · exact ret (by simp [mt hb.2 k1])
  · refine spec_bind (those_spec (H := H) hw hc .Parted) fun p hp => spec_bind (count_spec p) fun i hi => ?_
    change parties p = (session H c).parted at hp
    have ef : (session H c).rules.f = c.setup.val.f.val := rfl
    simp only [← hp, ← hi, ef, UScalar.le_equiv]
    split_ifs with k1 k2 k3
    · exact ret (by simp [k1])
    · exact ret (by simp [k2])
    · refine spec_bind (those_spec (H := H) hw hc .HeadLacks) fun x hx => ret ?_
      simp only [test] at hx
      simp only [k1, k2, k3, ← hx, eq_zero_iff, decide_eq_true_eq, Bool.false_eq_true, false_or, true_and]
    · exact ret (by simp only [k1, k2, k3, Bool.false_eq_true, false_or, false_and])
  · split_ifs with k1
    · exact ret (by simp [k1])
    · refine spec_bind (those_spec (H := H) hw hc .Unshown) fun x hx => ret ?_
      simp only [test] at hx
      simp only [k1, ← hx, eq_zero_iff, decide_eq_true_eq, Bool.false_eq_true, false_or]
  · split_ifs with k1 k2
    · exact ret (by simp [k1])
    · exact ret (by simp [k2])
    · refine spec_bind (those_spec (H := H) hw hc .BundleLacks) fun x hx => ret ?_
      simp only [test] at hx
      simp only [k1, k2, ← hx, eq_zero_iff, decide_eq_true_eq, Bool.false_eq_true, false_or]

/-- The close of a round, as it stands in advance. -/
theorem close_spec (hw : Wide) (hc : Formed c) (h : U64) :
    (do
      let count ← board.Session.those c .Counts
      let v ← board.among (alloc.vec.Vec.deref c.posts) count
      let a ← alloc.sync.Arc.new v
      let i1 ← if c.round = 1#u16 then ok count else ok c.participants
      board.Session.next { c with participants := i1, closed := some a } h) ⦃ c' =>
      Becomes H c c' ((session H c).close h.val) ⦄ := by
  have n128 := Formed.n128 hc
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  refine spec_bind (those_spec (H := H) hw hc .Counts) fun x hx => ?_
  refine spec_bind (among_spec _ (by simp; omega) x) fun v ⟨l, hv⟩ => ?_
  simp only [alloc.sync.Arc.new, bind_tc_ok]
  refine cut (fun y => parties y = if c.round.val = 1 then parties x else parties c.participants) ?_ fun y hy => ?_
  · simp only [nums]
    split_ifs <;> exact ret rfl
  refine spec_mono (next_spec (H := H) (c := { c with participants := y, closed := some ⟨v⟩ })
    ⟨hc.1, hc.2.1, hc.2.2.1, by simpa using l.trans (by simpa using len)⟩ h) fun c' k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩
  simp only [test] at hx
  simp only [Session.close, ← hx]
  simp only [session, hy, hv, Option.map_some, deref_val]
  congr

theorem settle_spec (hw : Wide) (hc : Formed c) (late : Bool) (w h : ℕ) (hl : late = true ↔ c.since.val + w ≤ h) :
    board.Session.settle c late ⦃ r => Formed r.2 ∧ r.2.setup = c.setup ∧ (session H c).advance w h = match r.1 with
      | .Wait => session H r.2
      | .Enter g => (session H r.2).enter (stage g) h
      | .Close => (session H r.2).close h ⦄ := by
  have n128 := Formed.n128 hc
  have len : c.posts.val.length = c.setup.val.n.val := hc.2.2.1
  unfold board.Session.settle Session.advance
  refine spec_bind (ends_spec (H := H) hw hc _ ((session H c).since + w ≤ h) hl) fun b hb => ?_
  have e : (session H c).stage = stage c.stage := rfl
  rw [e]
  by_cases k : b = true
  · rw [if_pos k, if_pos (hb.1 k)]
    split <;> rename_i g
    · exact ret ⟨hc, rfl, by rw [g]; rfl⟩
    · refine spec_bind (those_spec (H := H) hw hc .Stands) fun x hx => ?_
      refine spec_bind (among_spec _ (by simp; omega) x) fun v ⟨l, hv⟩ => ?_
      have hd : Formed { c with posts := v } := ⟨hc.1, hc.2.1, l.trans (by simpa using len), hc.2.2.2⟩
      have ed : session H { c with posts := v } = (session H c).standing := by
        simp only [test] at hx
        simp only [Session.standing, ← hx]
        simp only [session, hv, deref_val]
      refine spec_bind (those_spec (H := H) hw hd .Owes) fun y hy => ?_
      rw [ed] at hy
      change parties y = (session H c).standing.owing at hy
      by_cases k1 : parties y = ∅
      · rw [if_neg (mt (bne_zero_iff y).1 (not_not.2 k1))]
        exact ret ⟨hd, rfl, by simp only [ed]; rw [g]; exact if_pos (hy ▸ k1)⟩
      · rw [if_pos ((bne_zero_iff y).2 k1)]
        exact ret ⟨hd, rfl, by simp only [ed]; rw [g]; exact if_neg (hy ▸ k1)⟩
    · refine spec_bind (those_spec (H := H) hw hc .Shown) fun y hy => ?_
      change parties y = (session H c).shown at hy
      by_cases k1 : parties y = ∅
      · rw [if_neg (mt (bne_zero_iff y).1 (not_not.2 k1))]
        exact ret ⟨hc, rfl, by rw [g]; exact if_pos (hy ▸ k1)⟩
      · rw [if_pos ((bne_zero_iff y).2 k1)]
        exact ret ⟨hc, rfl, by rw [g]; exact if_neg (hy ▸ k1)⟩
    · exact ret ⟨hc, rfl, by rw [g]; rfl⟩
  · rw [if_neg k, if_neg (mt hb.2 k)]
    exact ret ⟨hc, rfl, rfl⟩

theorem advance_spec (hw : Wide) (hc : Formed c) (w h : U64) (hs : c.since.val + w.val < 2 ^ 64) :
    board.Session.advance c w h ⦃ c' => Becomes H c c' ((session H c).advance w.val h.val) ⦄ := by
  unfold board.Session.advance
  step as ⟨i, hi⟩
  refine spec_bind (settle_spec (H := H) hw hc _ w.val h.val (by simp only [decide_eq_true_eq]; scalar_tac)) ?_
  rintro ⟨n, d⟩ ⟨hd, e, r⟩
  rw [r]
  cases n
  · exact ret ⟨hd, e, rfl⟩
  · exact ret ⟨hd, e, by simp only [session, Session.enter, parties_zero]⟩
  · exact spec_mono (close_spec (H := H) hw hd h) fun c' k => ⟨k.1, k.2.1.trans e, k.2.2⟩

end Refine.ChainBoard.Proof
