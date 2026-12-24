import Refine.ChainDesk.Proof.Lookups
/-! # Entries and signatures on roots -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}

namespace Gates

theorem vouches_spec (step : U8) : desk.gate.vouches step ⦃ b => b = true ↔ Vouches step.val ⦄ := by
  unfold desk.gate.vouches Vouches
  simp only [ChainBoard.Proof.sums, ChainBoard.Proof.casts, lift, bind_tc_ok, ChainBoard.Proof.u8_eq]
  split_ifs <;> simp [*]

theorem listed_spec (w : Words64) (hH : CallsAre H) {st} (hs : ChainBoard.SetUp st) (step : U8) (j : U16) (signed : Slice U8)
    (h : Short signed) : desk.gate.listed st step j signed ⦃ b =>
      b = true ↔ Listed H.toCalls st step.val j.val (bytes signed.val) ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have h : signed.length < 2 ^ 32 := h
  have hn := hs.1.2.1
  unfold desk.gate.listed Listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (Refine.Seed.Log.Proof.entry_spec j signed _ _ (by simp [-Slice.length]; omega)) fun one ho => ?_
  refine spec_bind (Refine.Seed.Log.Proof.read_spec H.toCalls st.n st.keys st.sid step j _ hH.1 hs.2 (by omega)) fun r hr => ?_
  have e : Rust.nats (alloc.vec.Vec.deref one).val = j.val % 256 :: (nums (bytes signed.val) ++ Refine.Seed.Log.frame []) := by
    rw [nums_bytes]; simpa [Rust.nats, Std.Array.empty] using ho
  have hr := hr.1
  rw [e] at hr
  generalize Refine.Seed.Log.posts H.toCalls st.n.val st.keys (dig st.sid) step.val j.val _ = z at hr ⊢
  cases r with
  | Ok v =>
    have l : alloc.vec.Vec.len v = 1#usize ↔ v.val.length = 1 := by rw [UScalar.eq_equiv]; simp
    split_ifs at hr with q
    · cases z with
      | none => cases hr
      | some y =>
        have : v.val.map Refine.Seed.Log.posted = y := Sum.inl.inj hr
        simp [l, q, ← this]
    · cases hr
  | Err x =>
    split_ifs at hr with q
    · cases z with
      | none => simp
      | some y => cases hr
    · exact ret ⟨nofun, fun z => absurd ⟨z.1, z.2.1⟩ q⟩

theorem same_place_spec (a b : board.Entry) :
    desk.gate.same_place a b ⦃ y => y = true ↔ (entry a).place = (entry b).place ⦄ := by
  unfold desk.gate.same_place
  refine spec_bind (ChainBoard.Proof.place_spec a) fun x hx => ?_
  refine spec_bind (ChainBoard.Proof.place_spec b) fun y hy => ?_
  rw [← hx, ← hy]
  clear hx hy
  rcases x with _ | ⟨r, s, j⟩ <;> rcases y with _ | ⟨r', s', j'⟩
  · simp
  · simp
  · simp
  · simp only [uncurry_apply_pair, ChainBoard.Proof.stage_eq, bind_tc_ok, UScalar.eq_equiv]
    split_ifs <;> simp_all

theorem foldl_or {T : Type} (q : T → Bool) (l : List T) (b : Bool) : l.foldl (fun a x => a || q x) b = (b || l.any q) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.or_assoc]

theorem pooled_spec (pool : Slice board.Entry) (e : board.Entry) :
    desk.gate.pooled pool e ⦃ b => b = true ↔ ∃ x ∈ pool.val, (entry x).place = (entry e).place ⦄ := by
  unfold desk.gate.pooled desk.gate.pooled_loop
  refine index_fold _ id (fun a y => a || decide ((entry y.1).place = (entry e).place)) (fun _ _ => True) _ pool.val _
    (by simp) _ trivial ?_ ?_
  · intro i it it' x hi h _
    simp only [desk.gate.pooled_loop.body, h, bind_tc_ok]
    cases x
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨t, ht⟩
      refine spec_bind (same_place_spec t e) fun y hy => ?_
      have : y = decide ((entry pool.val[i.val]).place = (entry e).place) := by rw [← ht, Bool.eq_iff_iff]; simpa using hy
      simp [this]
    · simp
  · intro it it' x h hx _
    rw [foldl_zipIdx (fun a y => a || decide ((entry y).place = (entry e).place)), foldl_or] at hx
    simp only [desk.gate.pooled_loop.body, h, bind_tc_ok]
    exact ret ⟨_, rfl, by rw [show x = _ from hx]; simp⟩

theorem same_body_spec (signed : Slice U8) (own : Option (Slice U8)) : desk.gate.same_body signed own ⦃ b =>
    b = true ↔ ∀ y, Body (bytes signed.val) y ↔ ∃ x ∈ own.map (bytes ·.val), Body x y ⦄ := by
  unfold desk.gate.same_body
  have first : (match own with
      | none => ok none
      | some own1 => do let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref own1; posts.body s :
        Result (Option (Slice U8))) ⦃ r => ∀ y, r.map (fun x => Rust.nats x.val) = some y ↔
          ∃ x ∈ own.map (bytes ·.val), Body x y ⦄ := by
    cases own with
    | none => simp
    | some x =>
      simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok]
      exact spec_mono (ChainBoard.Proof.Posts.body_spec x) fun r hr y => by simpa [Body] using hr y
  refine spec_bind first fun root hr => ?_
  refine spec_bind (ChainBoard.Proof.Posts.body_spec signed) fun r hs => ?_
  have hs : ∀ y, r.map (fun x => Rust.nats x.val) = some y ↔ Body (bytes signed.val) y := fun y => by simpa [Body] using hs y
  have e : (∀ y, Body (bytes signed.val) y ↔ ∃ x ∈ own.map (bytes ·.val), Body x y) ↔
      r.map (fun x => Rust.nats x.val) = root.map fun x => Rust.nats x.val := by
    simp only [← hs, ← hr]
    exact ⟨Option.ext, fun e y => by rw [e]⟩
  rw [e]
  cases r <;> cases root
  · simp
  · simp
  · simp
  · dsimp only
    rw [Rust.slice_eq]
    exact ret (by
      simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq, Rust.nats]
      exact (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff.symm)

theorem is_party_spec (hP : Peers c o) (names : Slice P) (j : U16) (p : P) :
    desk.gate.is_party o names j p ⦃ b => b = true ↔ 1 ≤ j.val ∧ names.val[j.val - 1]? = some p ⦄ := by
  have w := ChainBoard.Proof.wide_val j
  unfold desk.gate.is_party
  simp only [lift, bind_tc_ok]
  split_ifs with h1 h2
  · have h1 : 1 ≤ j.val := by scalar_tac
    have h2 : j.val ≤ names.val.length := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    have e : i.val = j.val - 1 := by omega
    rw [hP.eq]
    have : names.val[j.val - 1]? = some t := by rw [← e, ht]; simp
    simp [h1, this]
  · have h2 : names.val.length < j.val := by scalar_tac
    exact ret ⟨nofun, fun z => by rw [List.getElem?_eq_none (by omega)] at z; cases z.2⟩
  · exact ret ⟨nofun, fun z => by scalar_tac⟩

theorem consts : desk.gate.VOUCH.val = 0 ∧ desk.gate.ENTRY.val = 1 ∧ desk.gate.ROOT.val = 2 := by
  simp [desk.gate.VOUCH, desk.gate.ENTRY, desk.gate.ROOT]
abbrev byStep (k : U8 × U16) : ℕ ×ₗ ℕ := toLex (k.1.val, k.2.val)
theorem reads_step : ChainStreams.Reads (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdU16) byStep :=
  reads_pair reads_u8 reads_u16

variable {g : desk.gate.Gate P}

theorem spent_spec (hP : Peers c o) (h : Rises (toGate g).tried) (p : P) (k : U8) (now : U64) :
    desk.gate.Gate.spent c o g p k now ⦃ b => b = true ↔ (toGate g).Spent p k.val now.val ⦄ := by
  unfold desk.gate.Gate.spent Gate.Spent
  rw [hP.clone, bind_tc_ok, get_eq _ _ hP.toLawful.byLane (g := fun x : U64 => x.val) h, bind_tc_ok]
  have := look_read (f := byLane) (g := fun x : U64 => x.val) (m := g.tried) (p, k)
  rw [show look (toGate g).tried (toLex (p, k.val)) = _ from this]
  cases found byLane g.tried (p, k) <;> simp [UScalar.eq_equiv]

theorem spend_eq (hP : Peers c o) (h : Rises (toGate g).tried) (p : P) (k : U8) (now : U64) : ∃ old m,
    BTreeMap.insert core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd o core.cmp.OrdU8) g.tried (p, k) now = ok (old, m) ∧
      toGate { g with tried := m } = (toGate g).spend p k.val now.val := by
  obtain ⟨old, m, e, hm⟩ := insert_eq core.core.clone.CloneGlobal hP.toLawful.byLane (g := fun x : U64 => x.val) h (p, k) now
  exact ⟨old, m, e, by simp only [toGate, Gate.spend, hm]; rfl⟩
theorem own_eq (h : Rises (toGate g).vouches) (step : U8) (j : U16) (b : Slice U8) : ∃ old m,
    BTreeMap.insert core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdU16) g.vouches (step, j) b =
      ok (old, m) ∧ toGate { g with vouches := m } = (toGate g).own step.val j.val (bytes b.val) := by
  obtain ⟨old, m, e, hm⟩ := insert_eq core.core.clone.CloneGlobal reads_step (g := fun x : Slice U8 => bytes x.val) h (step, j) b
  exact ⟨old, m, e, congrArg (fun v => (⟨v, _⟩ : Spec.Gate P)) hm⟩

/-- The gate reads as t, whose keys rise. -/
def Stays (g' : desk.gate.Gate P) (t : Spec.Gate P) : Prop := toGate g' = t ∧ Rises t.vouches ∧ Rises t.tried

theorem fits_digest {st} {p q : ChainBoard.Spec.Post} {b} (h1 : p.step = q.step) (h2 : p.size = q.size) :
    ChainBoard.Spec.Fits st p b ↔ ChainBoard.Spec.Fits st q b := by
  unfold ChainBoard.Spec.Fits; rw [h1, h2]

theorem test_spec (w : Words64) (hH : CallsAre H) (hP : Peers c o) (h1 : Rises (toGate g).vouches) (h2 : Rises (toGate g).tried)
    {st} (hs : ChainBoard.SetUp st) (p : P) (j : U16) (b : Slice U8) (hb : Short b) (now : U64) :
    let step := (nums (bytes b.val)).getD 4 0
    let y : Spec.Gate P × Bool :=
      if Vouches step ∧ look (toGate g).vouches (toLex (step, j.val)) = none ∧ ¬ (toGate g).Spent p 0 now.val ∧
          ChainBoard.Spec.Fits st ⟨step, (bytes b.val).length, 0⟩ (nums (bytes b.val)) then
        if Listed H.toCalls st step j.val (bytes b.val) then ((toGate g).own step j.val (bytes b.val), true)
        else ((toGate g).spend p 0 now.val, false)
      else (toGate g, false)
    desk.gate.Gate.test c o g st p j b now ⦃ r => Stays r.2 y.1 ∧ r.1 = y.2 ⦄ := by
  intro step y
  have hb' : b.val.length < 2 ^ 32 := hb
  have same : Stays g (toGate g) := ⟨rfl, h1, h2⟩
  unfold desk.gate.Gate.test
  simp only [bytes.bytes.Bytes.len, bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, lift]
  have first : (if Slice.len b > 4#usize then Slice.index_usize b 4#usize else ok 0#u8) ⦃ k => k.val = step ⦄ := by
    split_ifs with q
    · have q : 4 < b.val.length := by scalar_tac
      step as ⟨t, ht⟩
      simp [step, Rust.nats, ht, q]
    · have q : b.val.length ≤ 4 := by scalar_tac
      simp [step, Rust.nats, List.getElem?_eq_none q]
  refine spec_bind first fun k hk => ?_
  refine spec_bind (vouches_spec k) fun v hv => ?_
  rw [hk] at hv
  cases v
  · exact ret (by simp only [y]; rw [if_neg fun z => Bool.false_ne_true (hv.2 z.1)]; exact ⟨same, rfl⟩)
  rw [if_pos rfl, contains_eq _ _ reads_step (g := fun x : Slice U8 => bytes x.val) h1, bind_tc_ok]
  have el : look (ChainStreams.read byStep (fun x : Slice U8 => bytes x.val) g.vouches) (byStep (k, j)) =
      look (toGate g).vouches (toLex (step, j.val)) := by rw [← hk]; rfl
  rw [el]
  cases hl : look (toGate g).vouches (toLex (step, j.val)) with
  | some z => exact ret (by simp only [y]; rw [if_neg fun z => by simp [hl] at z]; exact ⟨same, rfl⟩)
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    refine spec_bind (spent_spec hP h2 p _ now) fun s hsp => ?_
    rw [consts.1] at hsp
    cases s
    on_goal 2 => exact ret (by simp only [y]; rw [if_neg fun z => z.2.2.1 (hsp.1 rfl)]; exact ⟨same, rfl⟩)
    simp only [Bool.false_eq_true, if_false]
    refine spec_bind (ChainBoard.Proof.Posts.fits_spec w st _ b hs.1) fun f hf => ?_
    have sz : (UScalar.cast .U32 (Slice.len b)).val = (bytes b.val).length := by
      simp only [UScalar.cast_val_eq]; simp; omega
    rw [fits_digest (q := ⟨step, (bytes b.val).length, 0⟩) hk sz, ← nums_bytes] at hf
    cases f
    · exact ret (by simp only [y]; rw [if_neg fun z => Bool.false_ne_true (hf.2 z.2.2.2)]; exact ⟨same, rfl⟩)
    have all : Vouches step ∧ look (toGate g).vouches (toLex (step, j.val)) = none ∧ ¬ (toGate g).Spent p 0 now.val ∧
        ChainBoard.Spec.Fits st ⟨step, (bytes b.val).length, 0⟩ (nums (bytes b.val)) :=
      ⟨hv.1 rfl, hl, fun z => Bool.false_ne_true (hsp.2 z), hf.1 rfl⟩
    rw [if_pos rfl]
    refine spec_bind (listed_spec w hH hs k j b hb) fun l hl' => ?_
    rw [hk] at hl'
    cases l
    · obtain ⟨old, m, e, hm⟩ := spend_eq hP h2 p desk.gate.VOUCH now
      rw [consts.1] at hm
      simp only [Bool.false_eq_true, if_false, hP.clone, bind_tc_ok, e, uncurry_apply_pair, y]
      rw [if_pos all, if_neg fun z => Bool.false_ne_true (hl'.2 z)]
      exact ret ⟨⟨hm, h1, h2.put ..⟩, rfl⟩
    · obtain ⟨old, m, e, hm⟩ := own_eq h1 k j b
      rw [hk] at hm
      simp only [if_true, bind_tc_ok, e, uncurry_apply_pair, y]
      rw [if_pos all, if_pos (hl'.1 rfl)]
      exact ret ⟨⟨hm, h1.put .., h2⟩, rfl⟩

theorem vouch_spec (w : Words64) (hH : CallsAre H) (hP : Peers c o) (h1 : Rises (toGate g).vouches) (h2 : Rises (toGate g).tried)
    (ch : desk.Chain P) (p : P) (b : Slice U8) (now : U64) (hc : Known ch) (hb : Short b) :
    desk.gate.Gate.vouch c o g ch p b now ⦃ r =>
      Stays r.2 ((toGate g).vouch H.toCalls (toChain H ch) p (bytes b.val) now.val).1 ∧
      r.1 = ((toGate g).vouch H.toCalls (toChain H ch) p (bytes b.val) now.val).2 ⦄ := by
  have same : Stays g (toGate g) := ⟨rfl, h1, h2⟩
  unfold desk.gate.Gate.vouch Gate.vouch
  cases hx : ch.session with
  | none => simp only [toChain, hx, Option.map_none]; exact ret ⟨same, rfl⟩
  | some x =>
    simp only [deref, bind_tc_ok]
    refine spec_bind (place_spec hP _ p (by simpa using hc.lists.1)) fun j hj => ?_
    have hj : j.map (·.val) = place (toChain H ch).names p := by simpa [toChain] using hj
    rw [← hj]
    simp only [toChain, hx, Option.map_some]
    cases j with
    | none => exact ret ⟨same, rfl⟩
    | some j => exact test_spec w hH hP h1 h2 (hc.session x hx).1 p j b hb now

theorem admits_spec (w : Words64) (hP : Peers c o) (h2 : Rises (toGate g).tried) (ch : desk.Chain P)
    (pool : Slice board.Entry) (p : P) (e : board.Entry) (now : U64) (hc : Known ch) :
    desk.gate.Gate.admits c o g ch pool p e now ⦃ b =>
      b = true ↔ (toGate g).Admits (toChain H ch) (pool.val.map entry) p (entry e) now.val ⦄ := by
  unfold desk.gate.Gate.admits Gate.Admits
  cases hx : ch.session with
  | none => simp [toChain, hx]
  | some x =>
    simp only [deref, bind_tc_ok]
    have sg : desk.gate.signer o (alloc.vec.Vec.deref ch.names.val) e p ⦃ r => ∀ z : ℕ → Prop, (r.1 = true ∧ z r.2.val ↔
        match (entry e).place with
        | some y => 1 ≤ y.2.2 ∧ (toChain H ch).names[y.2.2 - 1]? = some p ∧ z 1
        | none => p ∈ (toChain H ch).names ∧ z 2) ⦄ := by
      unfold desk.gate.signer
      refine spec_bind (ChainBoard.Proof.place_spec e) fun y hy => ?_
      rw [← hy]
      rcases y with _ | ⟨r, s, j⟩
      · refine spec_bind (place_spec hP _ p (by simpa using hc.lists.1)) fun k hk => ret fun z => ?_
        have : k.isSome ↔ p ∈ (toChain H ch).names := by
          rw [← place_isSome, show place (toChain H ch).names p = k.map (·.val) by simpa [toChain] using hk.symm]; simp
        simp [← this, consts.2.2]
      · simp only [uncurry_apply_pair]
        refine spec_bind (is_party_spec hP _ j p) fun b hb => ret fun z => ?_
        simp [hb, consts.2.1, toChain, and_assoc]
    refine spec_bind sg fun ⟨s, k⟩ hs => ?_
    have hs := hs fun n => ¬ (toGate g).Spent p n now.val
    simp only [uncurry_apply_pair, toChain, hx, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left'] at hs ⊢
    refine spec_mono (P₀ := fun b : Bool => b = true ↔ ((session H x).Ahead (entry e) ∨ (session H x).Admits (entry e)) ∧
      (∀ y ∈ pool.val.map entry, y.place ≠ (entry e).place) ∧ s = true ∧ ¬ (toGate g).Spent p k.val now.val) ?_
      fun b hb => hb.trans (and_congr_right' (and_congr_right' hs))
    cases s
    · simp
    rw [if_pos rfl]
    refine spec_bind (ChainBoard.Proof.awaits_spec (H := H) w (hc.session x hx) e) fun a ha => ?_
    rw [← ha]
    cases a
    · simp
    rw [if_pos rfl]
    refine spec_bind (pooled_spec pool e) fun q hq => ?_
    have hq : (∀ y ∈ pool.val.map entry, y.place ≠ (entry e).place) ↔ ¬ q = true := by rw [hq]; simp
    rw [hq]
    cases q
    · simp only [Bool.false_eq_true, if_false]
      exact spec_bind (spent_spec hP h2 p k now) fun t ht => ret (by rw [← ht]; simp)
    · simp

theorem judge_spec (hH : CallsAre H) (hP : Peers c o) (h1 : Rises (toGate g).vouches) (h2 : Rises (toGate g).tried)
    (x : board.Session) (p : P) (e : board.Entry) (now : U64) (hx : Formed x) :
    desk.gate.Gate.judge c o g x p e now ⦃ r => Stays r.2 ((toGate g).judge (session H x) p (entry e) now.val).1 ∧
      toVerdict r.1 = ((toGate g).judge (session H x) p (entry e) now.val).2 ⦄ := by
  unfold desk.gate.Gate.judge Gate.judge
  refine spec_bind (ChainBoard.Proof.place_spec e) fun y hy => ?_
  rw [← hy]
  cases y with
  | none =>
    obtain ⟨old, m, e', hm⟩ := spend_eq hP h2 p desk.gate.ROOT now
    rw [consts.2.2] at hm
    simp only [core.option.Option.is_none, Option.isNone_none, if_true, hP.clone, bind_tc_ok, e', uncurry_apply_pair,
      Option.map_none]
    exact ret ⟨⟨hm, h1, h2.put ..⟩, rfl⟩
  | some y =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, deref, bind_tc_ok,
      Option.map_some, reduceCtorEq]
    refine spec_bind (ChainBoard.Proof.authentic_spec hH hx.1 e) fun a ha => ?_
    have ha : a = true ↔ (session H x).rules.Authentic (entry e) := ha
    cases a
    · obtain ⟨old, m, e', hm⟩ := spend_eq hP h2 p desk.gate.ENTRY now
      rw [consts.2.1] at hm
      simp only [Bool.false_eq_true, if_false, hP.clone, bind_tc_ok, e', uncurry_apply_pair]
      rw [if_neg fun z => Bool.false_ne_true (ha.2 z)]
      exact ret ⟨⟨hm, h1, h2.put ..⟩, rfl⟩
    · rw [if_pos rfl, if_pos (ha.1 rfl)]
      exact ret ⟨⟨rfl, h1, h2⟩, rfl⟩

theorem foldl_collect {T R : Type} (q : T → Bool) (f : T → R) (l : List T) (r : List R) :
    l.foldl (fun a x => if q x then a ++ [f x] else a) r = r ++ (l.filter q).map f := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; by_cases e : q x <;> simp [e]

theorem quorum_spec (w : Words64) (hl : (toGate g).vouches.length < 2 ^ 60) (step : U8) (own : Option (Slice U8)) (t : Usize) :
    desk.gate.Gate.quorum c o g step own t ⦃ r => r.map toHeld = (toGate g).quorum step.val (own.map (bytes ·.val)) t.val ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have hl : g.vouches.items.length < 2 ^ 60 := by simpa [toGate] using hl
  let q (x : (U8 × U16) × Slice U8) : Bool :=
    decide (x.1.1.val = step.val ∧ ∀ y, Body (bytes x.2.val) y ↔ ∃ z ∈ own.map (bytes ·.val), Body z y)
  have inner : desk.gate.Gate.quorum_loop ⟨g.vouches.items⟩ step own (alloc.vec.Vec.new _) ⦃ v =>
      toHeld v = (g.vouches.items.filter q).map fun x => (x.1.2.val, bytes x.2.val, []) ⦄ := by
    unfold desk.gate.Gate.quorum_loop
    refine iter_fold _ toHeld (fun a x => if q x then a ++ [(x.1.2.val, bytes x.2.val, [])] else a)
      (fun n v => v.val.length ≤ n) _ _ _ (by simp) ?_ ?_
    · rintro ⟨⟨k, j⟩, b⟩ l v n - hn hv
      simp only [desk.gate.Gate.quorum_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair,
        bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bytes.bytes.Bytes.Insts.CoreCloneClone.clone,
        bytes.bytes.Bytes.new]
      by_cases e : k = step
      · rw [if_pos e]
        refine spec_bind (same_body_spec b own) fun s hs => ?_
        have : q ((k, j), b) = s := by rw [Bool.eq_iff_iff, hs]; simp only [q, e, decide_eq_true_eq, true_and]
        rw [this]
        cases s
        · exact ret ⟨_, rfl, rfl, by omega⟩
        · simp only [if_true]
          step as ⟨v', hv'⟩
          exact ⟨_, rfl, by simp [toHeld, hv'], by simp [hv', hv]⟩
      · have : q ((k, j), b) = false := decide_eq_false fun z => e (UScalar.eq_of_val_eq z.1)
        rw [if_neg e, this]
        exact ret ⟨_, rfl, rfl, by omega⟩
    · intro v hv _
      rw [foldl_collect] at hv
      simp only [desk.gate.Gate.quorum_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
      exact ret ⟨_, rfl, by simpa [toHeld] using hv⟩
  unfold desk.gate.Gate.quorum Gate.quorum
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind inner fun v hv => ?_
  have e : ((toGate g).vouches.filter fun x => decide ((ofLex x.1).1 = step.val ∧
      ∀ y, Body x.2 y ↔ ∃ z ∈ own.map (bytes ·.val), Body z y)) =
      (g.vouches.items.filter q).map fun x => (byStep x.1, bytes x.2.val) := by
    simp only [toGate, ChainStreams.read, List.filter_map]; rfl
  have len : alloc.vec.Vec.len v < t ↔ (g.vouches.items.filter q).length < t.val := by
    have := congrArg List.length hv
    simp only [toHeld, List.length_map] at this
    rw [UScalar.lt_equiv, ← this]; simp
  simp only [e, len, List.length_map, List.map_map]
  split_ifs
  · simp
  · exact ret (congrArg some hv)
end Gates

theorem gates (w : Words64) (hH : CallsAre H) (hP : Peers c o) : Gates H c o :=
  ⟨Gates.vouches_spec, fun _ step j signed hs h => Gates.listed_spec w hH hs step j signed h, Gates.pooled_spec,
    by simp [desk.gate.Gate.new, BTreeMapKVGlobal.new, toGate], fun g h1 h2 hl =>
    ⟨by simp [desk.gate.Gate.clear, BTreeMap.clear, toGate],
      fun step j b => by
        obtain ⟨old, m, e, hm⟩ := Gates.own_eq h1 step j b
        simp only [desk.gate.Gate.own, e, bind_tc_ok, uncurry_apply_pair]
        exact ret ⟨hm, h1.put .., h2⟩,
      fun ch p b now hc hb => Gates.vouch_spec w hH hP h1 h2 ch p b now hc hb,
      fun ch pool p e now hc => Gates.admits_spec w hP h2 ch pool p e now hc,
      fun x p e now hx => Gates.judge_spec hH hP h1 h2 x p e now hx, Gates.quorum_spec w hl⟩⟩
end Refine.ChainDesk
