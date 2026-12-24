import Refine.Nunatak.Proof.Dealer.Forms
import Refine.Nunatak.Proof.Dealer.SidesDraw
import Refine.Nunatak.Proof.Adder
/-! # The dealing of both sides -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt maskAt prodAt)
open nunatak.adder (Planes Draw Shares)
open _root_.Nunatak.Engine.Adder (dealt local₁ local₂)

/-- The slots that a signer reads: the dealt ones and the masks of the binary steps. -/
def Used (S : Adder.Shape) (l : Slot S.n) : Prop := Nunatak.Adder.Dealt S l ∨ ∃ i, l = .mask i ∧ 3 ≤ i.val ∧ i.val < S.b
theorem dealt_plane (side : Side) (l : Slot side.n) (h : Nunatak.Adder.Dealt side.shape l) :
    (dealtPlane side l).isSome ∧ (planeA side l).isSome := by
  cases l with
  | carry i => exact ⟨congrArg Option.isSome (if_pos h), congrArg Option.isSome (if_pos h)⟩
  | first j => exact ⟨rfl, rfl⟩
  | mask i => exact h.elim
  | prod i => exact ⟨congrArg Option.isSome (if_pos h), congrArg Option.isSome (if_pos h)⟩
theorem used_plane (side : Side) (l : Slot side.n) (h : Used side.shape l) : (planeA side l).isSome := by
  rcases h with h | ⟨i, rfl, h⟩
  exacts [(dealt_plane side l h).2, congrArg Option.isSome (if_pos h)]
section Side
variable {side : nunatak.adder.Side} {words : ℕ}
/-- Local values that agree in the index and at the slots that are read are held by the same halves. -/
theorem holdsLocal_congr {L L' : ℕ → Local (shape side).n} {x} (h : HoldsLocal side words L x)
    (e : ∀ c < 64 * words, (L' c).own = (L c).own ∧ ∀ l, Used (shape side) l → (L' c).half l = (L c).half l) :
    HoldsLocal side words L' x := by
  have b := shape_bounds side
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h
  refine ⟨a₁, a₂, a₃, a₄, fun c hc => ?_⟩
  obtain ⟨u, v, w⟩ := a₅ c hc
  obtain ⟨e₁, e₂⟩ := e c hc
  refine ⟨fun i hi => ?_, fun j => (v j).trans (e₂ _ (.inl ?_)).symm, fun i h₁ h₂ => ?_⟩
  · rw [u i hi, Local.a, Local.a, e₁, carryAt, carryAt]
    split
    · rename_i y; rw [e₂ (.carry ⟨i, y.2⟩) (.inl y.1)]
    · rfl
  · show j.val < Adder.firstCount _
    rw [b.2.2.2]; exact j.2
  · have lt : i < (shape side).n := by omega
    rw [(w i h₁ h₂).1, (w i h₁ h₂).2, maskAt, maskAt, prodAt, prodAt, dif_pos lt, dif_pos lt, dif_pos lt, dif_pos lt,
      e₂ (.mask ⟨i, lt⟩) (.inr ⟨_, rfl, h₁, h₂⟩), e₂ (.prod ⟨i, lt⟩) (.inl ⟨b.2.2.2 ▸ h₁, h₂⟩)]
    exact ⟨rfl, rfl⟩
theorem carry_bit {P : Planes} {n c : ℕ} {f : Slot n → Bit} (z : Blank P 1) (hw : P.words.val = words) (hc : c < 64 * words)
    (e : ∀ i : Fin n, 0 < i.val → bitAt P i.val c = f (.carry i)) {i : ℕ} (hi : i < n) : bitAt P i c = carryAt f i := by
  unfold carryAt
  split
  · rename_i y; exact e ⟨i, hi⟩ y.1
  · obtain rfl : i = 0 := by omega
    rw [bitAt_wd, z.wd Nat.one_pos (by omega), bit_zero]
theorem side_ok {iA iB : ℕ → ℕ} {ia ib m : Planes} {d : Draw} {x : nunatak.adder.Dealt} {hA hB H : ℕ → Slot (shape side).n → Bit}
    (hw : words < 2 ^ 20) (ha : Sliced ia (shape side).n words iA) (hb : Sliced ib (shape side).n words iB)
    (hd : DrawOk side words d) (hm : Shaped m (shape side).b words) (hx : DealtOk side words x)
    (ex : ∀ c < 64 * words, dealtAt x c = (Adder.run (shape side) (iA c) (iB c) 0 (seedA d c) (seedB m c)).dealer)
    (a : ∀ c < 64 * words, ∀ l, Used (shape side) l → seedA d c l = hA c l)
    (b : ∀ c < 64 * words, ∀ i : Fin (shape side).n, 3 ≤ i.val → i.val < (shape side).b → bitAt m i.val c = hB c (.mask i))
    (eH : ∀ c < 64 * words, H c = dealt (shape side) (iA c) (iB c) (hA c) (hB c)) :
    SideOk side words iA iB (fun c => local₁ (iA c) (hA c))
      (fun c => local₂ (iB c) (hB c) (dealt (shape side) (iA c) (iB c) (hA c) (hB c))) H ⟨side, ia, ib, d, m, x⟩ := by
  have bd := shape_bounds side
  have e (c) (hc : c < 64 * words) : dealtAt x c = dealt (shape side) (iA c) (iB c) (hA c) (hB c) := by
    rw [ex c hc]
    funext l
    simp only [Adder.run, dealt]
    split
    · rename_i y
      rw [a c hc l (.inl y)]
      cases l with
      | prod i =>
        have h₁ : 3 ≤ i.val := bd.2.2.2 ▸ y.1
        simp only [Adder.dealtValue, maskAt, dif_pos i.2]
        rw [a c hc _ (.inr ⟨_, rfl, h₁, y.2⟩), ← b c hc i h₁ y.2]; rfl
      | _ => rfl
    · rfl
  refine ⟨rfl, ⟨ha, hb⟩, ⟨hd, hm, hx⟩, fun c hc => (e c hc).trans (eH c hc).symm, ?_, ?_, fun c hc i hi => ⟨ha.2 i hi c hc,
    carry_bit hd.2.2.2.2 hd.1.1 hc (fun j hj => a c hc (.carry j) (.inl hj)) hi, hb.2 i hi c hc,
    carry_bit hx.2.2.2.1 hx.1.1 hc (fun j _ => congrFun (e c hc) (.carry j)) hi⟩⟩
  · exact spec_mono (shares_first_spec side words iA ia d hw ha hd) fun s h =>
      holdsLocal_congr h.1 fun c hc => ⟨rfl, fun l hl => (a c hc l hl).symm⟩
  · refine spec_mono (shares_second_spec side words iB ib x m hw hb hx hm) fun s h =>
      holdsLocal_congr h.1 fun c hc => ⟨rfl, fun l hl => ?_⟩
    cases l with
    | mask i => rcases hl with y | ⟨_, y, u, v⟩; exacts [y.elim, by cases y; exact (b c hc i u v).symm]
    | carry i => exact (congrFun (e c hc) (.carry i)).symm
    | first i => exact (congrFun (e c hc) (.first i)).symm
    | prod i => exact (congrFun (e c hc) (.prod i)).symm
end Side
theorem item_lt (side : Side) {items c : ℕ} (few : items ≤ 64) (hc : c < 64 * (itemWords side * items)) :
    (split side c).1.val < items := by
  have p : 0 < side.coords := by cases side <;> decide
  rw [← mul_assoc, ← coords_eq, mul_comm, ← Nat.div_lt_iff_lt_mul p] at hc
  exact (toCap_val (by omega)).trans_lt hc

variable [nunatak.Ext] {ka kb : Arr 32#usize} {sid : Arr 64#usize} {s : Sid} {seedA seedB : Seeds} {r : nunatak.engine.Plan}
  {rq : Request} {A : Mat}
theorem dealing_nonce (a : Keyed ka sid s seedA) (b : Keyed kb sid s seedB) {ia ib} (n : Usize) (en : n.val = rq.plan.fresh)
    (pos : 0 < n.val) (few : n.val ≤ 64) (ha : Sliced ia 19 (20 * n.val) fun c => (coords A rq s seedA seedB .nonce c).1)
    (hb : Sliced ib 19 (20 * n.val) fun c => (coords A rq s seedA seedB .nonce c).2.1) :
    nunatak.engine.dealing .Nonce ka kb sid ia ib n ⦃ e => SideOk .Nonce (20 * n.val)
      (fun c => (coords A rq s seedA seedB .nonce c).1) (fun c => (coords A rq s seedA seedB .nonce c).2.1)
      (locals A rq s seedA seedB 0 .nonce) (locals A rq s seedA seedB 1 .nonce)
      (flat .nonce (dealtHalves A rq s seedA seedB .nonce)) e ⦄ := by
  unfold nunatak.engine.dealing
  have h₁ := first_draws_spec a .nonce n pos few; have h₂ := second_masks_spec b .nonce n pos few
  simp only [rs] at h₁ h₂
  step with h₁ as ⟨d, hd, ed⟩
  step with h₂ as ⟨m, hm, em⟩
  step with deal_spec .Nonce (20 * n.val) _ _ ia ib d m (by omega) ha hb hd hm as ⟨x, hx, ex⟩
  exact side_ok (side := .Nonce) (by omega) ha hb hd hm hx (fun c hc => ex c hc 0)
    (fun c hc l hl => ed c hc l (used_plane .nonce l hl)) (fun c hc i u v => em c hc (.mask i) (by simpa [planeB] using ⟨u, v⟩))
    fun c hc => funext fun l => congrFun (if_pos ((item_lt .nonce few hc).trans_eq en)) l
theorem dealing_commit (a : Keyed ka sid s seedA) (b : Keyed kb sid s seedB) {ia ib} (n : Usize)
    (en : n.val = rq.plan.attempts.length) (pos : 0 < n.val) (few : n.val ≤ 64)
    (ha : Sliced ia 18 (24 * n.val) fun c => (coords A rq s seedA seedB .commit c).1)
    (hb : Sliced ib 18 (24 * n.val) fun c => (coords A rq s seedA seedB .commit c).2.1) :
    nunatak.engine.dealing .Commit ka kb sid ia ib n ⦃ e => SideOk .Commit (24 * n.val)
      (fun c => (coords A rq s seedA seedB .commit c).1) (fun c => (coords A rq s seedA seedB .commit c).2.1)
      (locals A rq s seedA seedB 0 .commit) (locals A rq s seedA seedB 1 .commit)
      (flat .commit (dealtHalves A rq s seedA seedB .commit)) e ⦄ := by
  unfold nunatak.engine.dealing
  have h₁ := first_draws_spec a .commit n pos few; have h₂ := second_masks_spec b .commit n pos few
  simp only [rs] at h₁ h₂
  step with h₁ as ⟨d, hd, ed⟩
  step with h₂ as ⟨m, hm, em⟩
  step with deal_spec .Commit (24 * n.val) _ _ ia ib d m (by omega) ha hb hd hm as ⟨x, hx, ex⟩
  exact side_ok (side := .Commit) (by omega) ha hb hd hm hx (fun c hc => ex c hc 0)
    (fun c hc l hl => ed c hc l (used_plane .commit l hl)) (fun c hc i u v => em c hc (.mask i) (by simpa [planeB] using ⟨u, v⟩))
    fun c hc => funext fun l => congrFun (if_pos ((item_lt .commit few hc).trans_eq en)) l
theorem nonce_dealing_spec (a : Keyed ka sid s seedA) (b : Keyed kb sid s seedB) (h : IsPlan r rq.plan) (ok : rq.plan.Ok) :
    nunatak.engine.nonce_dealing ka kb sid r ⦃ o => (o.isSome ↔ 0 < rq.plan.fresh) ∧ ∀ e ∈ o, SideOk .Nonce (20 * rq.plan.fresh)
      (fun c => (coords A rq s seedA seedB .nonce c).1) (fun c => (coords A rq s seedA seedB .nonce c).2.1)
      (locals A rq s seedA seedB 0 .nonce) (locals A rq s seedA seedB 1 .nonce)
      (flat .nonce (dealtHalves A rq s seedA seedB .nonce)) e ⦄ := by
  have e := h.fresh
  have f : rq.plan.fresh ≤ 64 := ok.1
  unfold nunatak.engine.nonce_dealing
  split
  · rename_i z
    have : rq.plan.fresh = 0 := by rw [← e, z]; rfl
    simp [this]
  · rename_i z
    have pos : 0 < r.fresh.val := Nat.pos_of_ne_zero fun y => z (UScalar.eq_of_val_eq y)
    step with nonce_indices_spec a h ok false as ⟨ia, ha⟩
    step with nonce_indices_spec b h ok false as ⟨ib, hb⟩
    step with dealing_nonce (A := A) a b r.fresh e pos (by omega) (e ▸ ha) (e ▸ hb) as ⟨d, hd⟩
    exact ⟨by simpa using e ▸ pos, fun x hx => by cases hx; exact e ▸ hd⟩
omit [nunatak.Ext] in
theorem requestBytes_length (tr : Arr 64#usize) (ok : rq.plan.Ok) : (requestBytes (bytes tr.val) rq).length < 2 ^ 20 := by
  have h₁ := ok.2.1; have h₂ := ok.2.2.1
  have : (rq.plan.old.flatMap fun o => b64Bytes o.1 ++ le 4 o.2.val).length = 68 * rq.plan.old.length := by
    simp [List.length_flatMap, b64Bytes_length, le_length, mul_comm]
  simp only [requestBytes, planBytes, List.length_append, List.length_cons, this, b32Bytes_length, bytes_length,
    List.length_map, show (lab "request").length = 15 by decide, show tr.val.length = 64 from tr.property]
  unfold Engine.cap at h₁ h₂; omega
/-- Bytes that are no request with its tags. -/
theorem deal_new_malformed (keys) (x : Slice U8) (short : x.val.length < 2 ^ 30)
    (h : ∀ (rq : Request) (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup → t.length = 64 →
      bytes x.val ≠ requestBytes (bytes keys.tr.val) rq ++ t) :
    nunatak.engine.Deal.new keys x ⦃ o => o = .Err .Malformed ⦄ := by
  have rt : nunatak.engine.REQUEST_TAG = 32#usize := by simp [global_simps]
  unfold nunatak.engine.Deal.new
  rw [rt]
  step as ⟨i, ei⟩
  split
  · exact (spec_ok _).2 rfl
  rename_i long
  step as ⟨j, ej⟩
  step as ⟨n, en⟩
  step as ⟨u, v, _, _, eu, ev⟩
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (forms.readRequest keys.tr u (by rw [eu, List.length_take]; omega))
  rcases o with _ | ⟨r, n₁, n₂⟩
  · simp [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · obtain ⟨rq, ip, ok, -, -, e⟩ := ho
    refine absurd ?_ (h rq (bytes v.val) ok ip.once (by simp [ev]; scalar_tac))
    rw [← e, ← bytes_append, eu, ev, List.take_append_drop]
/-- The request and its tags, up to the test of the dealer. -/
theorem deal_new_read (keys) (x : Slice U8) (ok : rq.plan.Ok) (once : rq.plan.old.Nodup) {t : Bytes} (ht : t.length = 64)
    (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t) : ∃ (r : nunatak.engine.Plan) (u v : Slice U8),
      IsPlan r rq.plan ∧ bytes u.val = requestBytes (bytes keys.tr.val) rq ∧ bytes v.val = t ∧
      nunatak.engine.Deal.new keys x = if (r.roles.dealer != keys.party) = true then .ok (.Err .Order) else (do
        let sid ← nunatak.hash.sid u
        let ka ← Array.index_usize keys.pair r.roles.second
        let kb ← Array.index_usize keys.pair r.roles.first
        let a ← nunatak.engine.request_tag ka sid true
        let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := 32#usize }
        let one ← nunatak.engine.equal a.to_slice s1
        let a1 ← nunatak.engine.request_tag kb sid false
        let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := 32#usize }
        let two ← nunatak.engine.equal a1.to_slice s3
        if (one && two) = true then do
          let nonce ← nunatak.engine.nonce_dealing ka kb sid r
          let ia ← nunatak.engine.commit_indices ka sid keys.a r none
          let ib ← nunatak.engine.commit_indices kb sid keys.a r none
          let commit ← nunatak.engine.dealing .Commit ka kb sid ia ib r.attempts.len
          .ok (.Ok ⟨r, sid, ka, kb, nonce, commit⟩)
        else .ok (.Err .Mac)) := by
  have rt : nunatak.engine.REQUEST_TAG = 32#usize := by simp [global_simps]
  have short := requestBytes_length keys.tr ok
  have lx : x.val.length = (requestBytes (bytes keys.tr.val) rq).length + 64 := by
    rw [← bytes_length, hx, List.length_append, ht]
  obtain ⟨i, ei, vi⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := 32#usize) (by scalar_tac))
  obtain ⟨n, en, vn⟩ := spec_imp_exists (Usize.sub_spec (x := x.len) (y := i) (by scalar_tac))
  obtain ⟨⟨u, v⟩, es, -, -, eu, ev⟩ := spec_imp_exists (core.slice.Slice.split_at.spec x n (by scalar_tac))
  have vn' : n.val = (requestBytes (bytes keys.tr.val) rq).length := by scalar_tac
  have parts := List.append_inj (s₁ := bytes u.val) (t₁ := bytes v.val)
    (by rw [← hx, ← bytes_append, eu, ev, List.take_append_drop]) (by simp [eu, ← vn']; scalar_tac)
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (forms.readRequest keys.tr u (by rw [← bytes_length, parts.1]; omega))
  rcases o with _ | ⟨r, n₁, n₂⟩
  · exact absurd parts.1 (ho rq ok once)
  obtain ⟨rq', h, ok', -, -, e⟩ := ho
  obtain rfl := requestBytes_inj ok ok' (parts.1.symm.trans e)
  refine ⟨r, u, v, h, parts.1, parts.2, ?_⟩
  unfold nunatak.engine.Deal.new
  simp only [rt, ei, bind_tc_ok, if_neg (show ¬ x.len < i by scalar_tac), en, es, eo, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, nunatak.Roles.a, nunatak.Roles.b, Std.lift, ct.open]
  show nunatak.engine.read_request keys.tr u >>= _ = _
  rw [eo]
  simp only [bind_tc_ok]
  rfl
theorem deal_new_other (keys) (x : Slice U8) (ok : rq.plan.Ok) (once : rq.plan.old.Nodup) {t : Bytes} (ht : t.length = 64)
    (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t) (other : keys.party.val ≠ (rq.plan.roles 0).val) :
    nunatak.engine.Deal.new keys x ⦃ o => o = .Err .Order ⦄ := by
  obtain ⟨r, u, v, h, -, -, e⟩ := deal_new_read keys x ok once ht hx
  rw [e, if_pos (by simpa using fun y => other (y.symm.trans h.roles.1))]
  exact (spec_ok _).2 rfl
theorem deal_new_tags (keys) (x : Slice U8) {g} (ok : rq.plan.Ok) (once : rq.plan.old.Nodup)
    (me : keys.party.val = (rq.plan.roles 0).val)
    (a : Seeded (bytes (keys.pair.val[(rq.plan.roles 2).val]!).val) seedA)
    (b : Seeded (bytes (keys.pair.val[(rq.plan.roles 1).val]!).val) seedB) (G : Answers (bytes keys.tr.val) rq.plan g) {t : Bytes}
    (ht : t.length = 64) (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t)
    (hm : t = tagsOn seedA seedB (g (.sid rq)) → IsMat keys.a A) : nunatak.engine.Deal.new keys x ⦃ o =>
      if t = tagsOn seedA seedB (g (.sid rq)) then ∃ d, o = .Ok d ∧ IsDeal A rq (g (.sid rq)) seedA seedB d
      else o = .Err .Mac ⦄ := by
  obtain ⟨r, u, v, h, eu, ev, e⟩ := deal_new_read keys x ok once ht hx
  rw [e, if_neg (by simpa using h.roles.1.trans me.symm)]
  step with G.sid u rq.n₁ rq.n₂ eu as ⟨sid, es⟩
  have l₁ := (rq.plan.roles 1).2; have l₂ := (rq.plan.roles 2).2
  have r₁ := h.roles.2.1; have r₂ := h.roles.2.2
  have lv : v.val.length = 64 := by rw [← bytes_length, ev, ht]
  step as ⟨ka, ea⟩
  step as ⟨kb, eb⟩
  have Ka : Keyed ka sid (g (.sid rq)) seedA := ⟨es, by
    rw [← r₂, getElem!_pos _ _ (by simp; omega)] at a; exact ea ▸ a⟩
  have Kb : Keyed kb sid (g (.sid rq)) seedB := ⟨es, by
    rw [← r₁, getElem!_pos _ _ (by simp; omega)] at b; exact eb ▸ b⟩
  step with request_tag_spec Ka true as ⟨t₁, e₁⟩
  step as ⟨v₁, ev₁⟩
  step with equal_iff t₁.to_slice v₁ as ⟨one, h₁⟩
  step with request_tag_spec Kb false as ⟨t₂, e₂⟩
  step as ⟨v₂, ev₂⟩
  step with equal_iff t₂.to_slice v₂ as ⟨two, h₂⟩
  have w₁ : v₁.val = v.val.take 32 := by simpa using ev₁
  have w₂ : v₂.val = v.val.drop 32 := by simpa using ev₂
  have same : (one && two) = true ↔ t = tagsOn seedA seedB (g (.sid rq)) := by
    rw [Bool.and_eq_true, h₁, h₂, w₁, w₂, tagsOn, ← ev, ← show _ = b32Bytes ((seedA _).requestTag 0) from e₁,
      ← show _ = b32Bytes ((seedB _).requestTag 1) from e₂, ← bytes_append, bytes_inj]
    simp only [Array.val_to_slice]
    refine ⟨fun y => by rw [y.1, y.2, List.take_append_drop], fun y => ?_⟩
    rw [y]; simp
  by_cases y : (one && two) = true
  swap
  · rw [if_neg y]; exact (spec_ok _).2 (by rw [if_neg (mt same.2 y)])
  rw [if_pos y]
  simp only [if_pos (same.1 y)]
  replace hm := hm (same.1 y)
  have l : r.attempts.len.val = rq.plan.attempts.length := by simpa using h.lengths.2
  have f : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  step with nonce_dealing_spec (A := A) Ka Kb h ok as ⟨n, hn₁, hn₂⟩
  step with commit_indices_own Ka h ok hm 0 (by decide) as ⟨ia, ha⟩
  step with commit_indices_own Kb h ok hm 1 (by decide) as ⟨ib, hb⟩
  step with dealing_commit (A := A) Ka Kb r.attempts.len l (l ▸ List.length_pos_iff.2 ok.2.2.2.1) (by omega) (l ▸ ha) (l ▸ hb)
    as ⟨d, hd⟩
  exact ⟨_, rfl, h, ⟨Ka, Kb⟩, ⟨hn₁, hn₂⟩, l ▸ hd⟩
theorem deal_new_spec (keys) (x : Slice U8) {keyA keyB g} (H : Asked keys rq A keyA keyB seedA seedB g) {t : Bytes}
    (ht : t.length = 64) (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t) : nunatak.engine.Deal.new keys x ⦃ o =>
      if t = tagsOn seedA seedB (g (.sid rq)) then ∃ d, o = .Ok d ∧ IsDeal A rq (g (.sid rq)) seedA seedB d
      else o = .Err .Mac ⦄ :=
  deal_new_tags keys x H.plan H.once H.party H.a.seed H.b.seed H.oracles ht hx fun _ => H.mat
theorem deal_new_untagged (keys) (x : Slice U8) {g} (ok : rq.plan.Ok) (once : rq.plan.old.Nodup)
    (me : keys.party.val = (rq.plan.roles 0).val)
    (a : Seeded (bytes (keys.pair.val[(rq.plan.roles 2).val]!).val) seedA)
    (b : Seeded (bytes (keys.pair.val[(rq.plan.roles 1).val]!).val) seedB) (G : Answers (bytes keys.tr.val) rq.plan g) {t : Bytes}
    (ht : t.length = 64) (hx : bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t)
    (d : t ≠ tagsOn seedA seedB (g (.sid rq))) : nunatak.engine.Deal.new keys x ⦃ o => o = .Err .Mac ⦄ :=
  spec_mono (deal_new_tags (A := default) keys x ok once me a b G ht hx fun e => absurd e d) fun o h => by rwa [if_neg d] at h
omit [nunatak.Ext] in
theorem dealtBytes_length (side : Side) {items d} (h : DealtOk (rs side) (itemWords side * items) d) :
    (dealtBytes (rs side) d).length = sideLen side items := by
  have b := shape_bounds (rs side)
  simp only [dealtBytes, List.length_append, planeBytes_length (first := 1) (count := (shape (rs side)).n - 1) h.1 (by omega),
    planeBytes_length (first := 0) (count := 4) h.2.1 le_rfl,
    planeBytes_length (first := 3) (count := (shape (rs side)).b - 3) h.2.2.1 (by omega)]
  cases side <;> simp only [rs, shape, itemWords, sideLen, Side.n, Side.b, Side.coords] <;> omega
omit [nunatak.Ext] in
/-- The bytes of a side's dealt planes, wherever they stand, read as its halves. -/
theorem sideOf_dealt (side : Side) {items d} (few : items ≤ 64) (h : DealtOk (rs side) (itemWords side * items) d)
    (H : Halves side) (e : ∀ c < 64 * (itemWords side * items), dealtAt d c = flat side H c)
    (z : ∀ k c l, ¬ (k.val < items ∧ (dealtPlane side l).isSome) → H k c l = 0) (u v : Bytes) :
    sideOf side items (u ++ dealtBytes (rs side) d ++ v) u.length = H := by
  funext k c l
  unfold sideOf
  split
  · rename_i y
    cases o : dealtPlane side l with
    | none => exact (z k c l (by simp [o])).symm
    | some P =>
      have hc : k.val * side.coords + c.val < 64 * (itemWords side * items) := by
        have : (k.val + 1) * side.coords ≤ items * side.coords := Nat.mul_le_mul_right _ y
        have := c.2
        rw [← mul_assoc, ← coords_eq]; nlinarith
      have lt : P < side.n + side.b := by
        have b := shape_bounds (rs side); obtain ⟨en, eb⟩ := rs_shape side
        rw [en, eb] at b
        cases l with
        | carry i => have := i.2; simp only [dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq] at o; omega
        | first j => have := j.2; simp only [dealtPlane, Option.some.injEq] at o; omega
        | mask i => cases o
        | prod i => simp only [dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq] at o; omega
      have at' : (P * items + k.val) * side.coords + c.val =
          64 * (itemWords side * items) * P + (k.val * side.coords + c.val) := by
        rw [← mul_assoc, ← coords_eq]; ring
      have big : 64 * (itemWords side * items) * P + (k.val * side.coords + c.val) < 8 * (dealtBytes (rs side) d).length := by
        have : (P + 1) * (64 * (itemWords side * items)) ≤ (side.n + side.b) * _ := Nat.mul_le_mul_right _ lt
        have w : 8 * sideLen side items = (side.n + side.b) * (64 * (itemWords side * items)) := by
          cases side <;> simp only [itemWords, sideLen, Side.n, Side.b, Side.coords] <;> omega
        rw [dealtBytes_length side h, w]; nlinarith
      show bitIn _ _ = _
      rw [add_assoc, List.append_assoc, bitIn_right, at', bitIn_left big, dealt_bit h l o hc, e _ hc, flat,
        split_add side (by omega) c.2, show toCap k.val = k from Fin.ext (toCap_val k.2)]
  · rename_i y; exact (z k c l fun w => y w.1).symm
omit [nunatak.Ext] in
theorem dealtHalves_zero (side : Side) (k c l) (h : ¬ (k.val < rq.plan.items side ∧ (dealtPlane side l).isSome)) :
    dealtHalves A rq s seedA seedB side k c l = 0 := by
  by_cases y : k.val < rq.plan.items side
  · exact (congrFun (if_pos y) l).trans (if_neg fun d => h ⟨y, (dealt_plane side l d).1⟩)
  · exact congrFun (if_neg y) l
omit [nunatak.Ext] in
theorem dealt_size_spec {side words iA iB L₁ L₂ H e} (h : SideOk side words iA iB L₁ L₂ H e) (hw : words < 2 ^ 20) :
    nunatak.engine.dealt_size (some e) ⦃ n => n.val = 8 * dealtCount side * words ⦄ := by
  have := Nunatak.dealt_bytes_spec e.side e.ia.words (h.index.1.1.1 ▸ hw)
  rwa [h.index.1.1.1, show dealtCount e.side = dealtCount side by rw [h.kind]] at this
theorem dealt_bytes_spec {d} (ok : rq.plan.Ok) (h : IsDeal A rq s seedA seedB d) :
    nunatak.engine.dealt_bytes d.nonce d.commit ⦃ y => y.val.val.length = dealtLen rq.plan ∧ dealtOf rq.plan (bytes y.val.val) =
      (dealtHalves A rq s seedA seedB .nonce, dealtHalves A rq s seedA seedB .commit) ⦄ := by
  have f : rq.plan.fresh ≤ 64 := ok.1
  have f' : rq.plan.attempts.length ≤ 64 := ok.2.2.1
  have hc := h.commit.shapes.2.2
  have lc := dealtBytes_length .commit hc
  have C := sideOf_dealt .commit f' hc _ h.commit.halves (dealtHalves_zero .commit)
  have m : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have zc := dealt_size_spec h.commit (by omega)
  unfold nunatak.engine.dealt_bytes
  cases o : d.nonce with
  | none =>
    have z : rq.plan.fresh = 0 := by have := h.nonce.1; rw [o] at this; simpa using this
    rw [show nunatak.engine.dealt_size none = Result.ok 0#usize from rfl, bind_tc_ok]
    step with zc as ⟨n₂, e₂⟩
    step as ⟨cp, _⟩
    step with dealt_encode_spec .Commit _ _ (.with_capacity U8 cp) hc (by simp [dealtCount, shape]; omega) as ⟨y, e⟩
    step as ⟨w, ew⟩
    rw [ew]
    have e' : bytes y.val = [] ++ dealtBytes (rs .commit) d.commit.dealt ++ [] := by simpa [rs] using e
    have s₀ : sideLen .nonce rq.plan.fresh = 0 := by simp [sideLen, z]
    refine ⟨by rw [← bytes_length, e', dealtLen, s₀]; simpa using lc, Prod.ext ?_ (by rw [e', dealtOf, s₀]; exact C [] [])⟩
    funext k c l
    exact (if_neg (by omega)).trans (dealtHalves_zero .nonce k c l (by simp [Plan.items, z])).symm
  | some n =>
    have hn := h.nonce.2 n o
    have ln := dealtBytes_length .nonce hn.shapes.2.2
    step with dealt_size_spec hn (by omega) as ⟨n₁, e₁⟩
    step with zc as ⟨n₂, e₂⟩
    simp only [dealtCount, shape] at e₁ e₂
    step as ⟨cp, _⟩
    step with dealt_encode_spec .Nonce _ _ (.with_capacity U8 cp) hn.shapes.2.2 (by simp [dealtCount, shape]; omega) as ⟨u, eu⟩
    have eu' : bytes u.val = dealtBytes (rs .nonce) n.dealt := by simpa [rs] using eu
    have lu : u.val.length = sideLen .nonce rq.plan.fresh := by rw [← bytes_length, eu', ln]
    step with dealt_encode_spec .Commit _ _ u hc
      (by simp only [lu, sideLen, dealtCount, shape, Side.n, Side.b, Side.coords]; omega) as ⟨y, e⟩
    step as ⟨w, ew⟩
    rw [ew]
    rw [eu'] at e
    refine ⟨by rw [← bytes_length, e, List.length_append, ln]; exact congrArg _ lc, Prod.ext ?_ ?_⟩
    · rw [e]; exact sideOf_dealt .nonce f hn.shapes.2.2 _ hn.halves (dealtHalves_zero .nonce) [] _
    · rw [e, dealtOf, ← ln, ← List.append_nil (_ ++ _)]; exact C _ []
theorem views_spec {d} (h : IsDeal A rq s seedA seedB d) :
    nunatak.engine.Deal.views d ⦃ v => IsViews A rq s seedA seedB v ⦄ := by
  unfold nunatak.engine.Deal.views nunatak.engine.nonce_shares
  simp only [core.option.Option.as_ref, bind_tc_ok]
  have p := h.nonce.1
  have k₁ := h.commit.first; have k₂ := h.commit.second
  cases o : d.nonce with
  | none =>
    rw [o] at p
    simp only [bind_tc_ok]
    step with k₁ as ⟨c₁, h₁⟩
    step with k₂ as ⟨c₂, h₂⟩
    exact ⟨⟨p, by simp, h₁⟩, p, by simp, h₂⟩
  | some n =>
    rw [o] at p
    have hn := h.nonce.2 n o
    have j₁ := hn.first; have j₂ := hn.second
    simp only [bind_assoc_eq, bind_tc_ok]
    step with j₁ as ⟨n₁, g₁⟩
    step with j₂ as ⟨n₂, g₂⟩
    step with k₁ as ⟨c₁, h₁⟩
    step with k₂ as ⟨c₂, h₂⟩
    exact ⟨⟨p, fun x e => by cases e; exact g₁, h₁⟩, p, fun x e => by cases e; exact g₂, h₂⟩

end Refine.Nunatak.Engine
