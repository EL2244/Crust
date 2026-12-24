import Refine.RimeWider.Proof.Desk.Early
import Refine.AllLive.Proof.Coordinator.Flagged
import Common.Tools.Challenge
/-! # The attempts that all signers accept, and the request -/
noncomputable section
namespace Refine.RimeWider.Desks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (fill_list slice_index vec_index)

theorem keep_spec (all bits : Slice U8) (h : all.val.length ≤ bits.val.length) : coordinator.keep all bits ⦃ y =>
    y.val.length = all.val.length ∧ ∀ k < all.val.length, (y.val[k]!).val = (all.val[k]!).val &&& (bits.val[k]!).val ⦄ := by
  unfold coordinator.keep coordinator.keep_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u.val = (all.val[j]!).val &&& (bits.val[j]!).val) _ _ all (by simp)
    (by simp) ?_ ?_) fun y h => ⟨h.1, fun k hk => h.2.1 k (Nat.zero_le _) (by simpa using hk)⟩
  · intro i it it' s _ hi e hl _ h2
    unfold coordinator.keep_loop.body
    simp only [e, bind_tc_ok, Std.lift, uncurry_apply_pair]
    have hi' : i.val < all.val.length := by simpa using hi
    refine spec_bind (slice_index bits i (by omega)) fun a ha => spec_bind (slice_index s i (by omega)) fun b hb => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, b &&& a, by rw [UScalar.val_and, ha, hb, h2 _ (.inr le_rfl)], by rw [hs']; simp, rfl⟩
  · intro it it' s e
    simp [coordinator.keep_loop.body, e]
/-- Each value of the list accepts attempt k. -/
def allOf (v : List Bytes) (k : ℕ) : Bool := v.all fun b => (b.getD (k / 8) 0).val.testBit (k % 8)
theorem common_spec (signers : Slice U16) (vs : Values) (count : Usize) {S : Parties} (hs : nats signers.val = members S)
    (h0 : 0 ∉ members S) (hl : vs.val.length = (members S).length) (hK : count.val < 2 ^ 16) :
    coordinator.common signers vs count ⦃ all first =>
      first.val = ((members S).find? fun i => ¬ ∃ f, valueOf S (owned vs.val) i = bitBytes count.val f).getD 0 ∧
      all.val.length = count.val ∧ (first.val = 0 → ∀ k < count.val, (all.val[k]!).val = (allOf (owned vs.val) k).toNat) ⦄ := by
  unfold coordinator.common coordinator.common_loop
  step as ⟨ones, hones⟩
  refine index_loop _ (fun n (s : alloc.vec.Vec U8 × U16) => s.1.val.length = count.val ∧
    s.2.val = firstN (members S) (fun i => ¬ ∃ f, valueOf S (owned vs.val) i = bitBytes count.val f) n ∧
    (s.2.val = 0 → ∀ k < count.val, (s.1.val[k]!).val = (allOf ((owned vs.val).take n) k).toNat)) _ _ _ _ (by simp)
    ⟨by rw [hones]; simp, rfl, fun _ k hk => ?_⟩ ?_ ?_
  · show (ones.val[k]!).val = _
    rw [hones, getElem!_pos (List.replicate _ _) k (by rw [List.length_replicate]; exact hk), List.getElem_replicate]; rfl
  · rintro j it it' ⟨all, first⟩ hj e ⟨l, f, b⟩
    have hj : j.val < vs.val.length := by simpa using hj
    have hm : j.val < (members S).length := hl ▸ hj
    dsimp only at l f b
    unfold coordinator.common_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨v, hv⟩
    have ev : bytes v.deref.val = valueOf S (owned vs.val) (members S)[j.val] := by
      rw [deref_val, valueOf_get S _ hm, owned_get _ hj, hv]
    refine spec_bind (take_bits_spec v.deref count hK) fun o ⟨o1, o2⟩ => ?_
    cases o with
    | none =>
      have bad : ¬ ∃ f, valueOf S (owned vs.val) (members S)[j.val] = bitBytes count.val f := fun k => by
        rw [← ev] at k; exact absurd (o1.2 k) (by simp)
      have nz : (members S)[j.val] ≠ 0 := fun k => h0 (k ▸ List.getElem_mem hm)
      refine note_spec signers hs first j hm (fun f => cont (it', all, f)) fun y hy => ⟨_, rfl, l, ?_, fun z => ?_⟩
      · rw [firstN_succ h0 _ hm, ← f, if_pos (decide_eq_true bad)]; exact hy
      · exact absurd z (by show y.val ≠ 0; rw [hy]; split <;> omega)
    | some bits =>
      obtain ⟨lb, vb⟩ := o2 bits rfl
      have good := ev ▸ o1.1 rfl
      refine spec_bind (keep_spec _ _ (by rw [deref_val]; exact (l.trans lb.symm).le)) fun y ⟨y1, y2⟩ =>
        (spec_ok _).2 ⟨_, rfl, y1.trans l, ?_, fun z k hk => ?_⟩
      · rw [firstN_succ h0 _ hm, ← f, decide_eq_false (not_not.2 good)]
        show first.val = if _ then 0 else _; split <;> omega
      · refine (y2 k (hk.trans_eq l.symm)).trans ?_
        show (all.val[k]!).val &&& _ = _
        rw [b z k hk, deref_val, vb k hk, take_succ_owned _ hj, allOf, allOf, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          deref_val, hv]
        generalize List.all _ _ = s; generalize Nat.testBit _ _ = t
        cases s <;> cases t <;> rfl
  · rintro it it' ⟨all, first⟩ e ⟨l, f, b⟩
    unfold coordinator.common_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by rw [← firstN_all _ _ (n := vs.len.val) (by simp [hl])]; exact f, l, fun z k hk => ?_⟩
    have := b z k hk
    rwa [List.take_of_length_le (by simp [owned_length])] at this

/-- The first two attempts below n that pass acc and have a pick. -/
def askedBelow (acc : ℕ → Bool) (pick : ℕ → Option Picked) (n : ℕ) : List (ℕ × Picked) :=
  (((List.range n).filter acc).filterMap fun k => (pick k).map (k, ·)).take 2
theorem asked_same {acc : ℕ → Bool} {pick : ℕ → Option Picked} {n : ℕ}
    (h : acc n = false ∨ pick n = none ∨ (askedBelow acc pick n).length = 2) : askedBelow acc pick (n + 1) = askedBelow acc pick n := by
  simp only [askedBelow, List.range_succ, List.filter_append, List.filterMap_append] at h ⊢
  rcases h with h | h | h
  · simp [h]
  · cases a : acc n <;> simp [h, a]
  · exact List.take_append_of_le_length (by rw [List.length_take] at h; omega)
theorem asked_grow {acc : ℕ → Bool} {pick : ℕ → Option Picked} {n : ℕ} {p : Picked} (ha : acc n = true) (hp : pick n = some p)
    (h : (askedBelow acc pick n).length < 2) : askedBelow acc pick (n + 1) = askedBelow acc pick n ++ [(n, p)] := by
  have short : (((List.range n).filter acc).filterMap fun k => (pick k).map (k, ·)).length < 2 := by
    simp only [askedBelow, List.length_take] at h; omega
  simp only [askedBelow, List.range_succ, List.filter_append, List.filterMap_append]
  rw [List.filter_cons_of_pos ha, List.filter_nil, List.filterMap_cons_some (b := (n, p)) (by rw [hp]; rfl), List.filterMap_nil,
    List.take_of_length_le short.le, List.take_of_length_le (by rw [List.length_append, List.length_singleton]; omega)]

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {y : group.Group} {g : Group} (hg : IsGroup φ y g)
  {x : coordinator.Session} {d : Desk} (hs : IsDesk x d) (fit : d.gid = g.gid φ → d.ρ = g.ρ)
include hX hg hs
theorem flagged_loop_spec (eρ : d.ρ = g.ρ) (st : d.stage = 3) (all : alloc.vec.Vec U8) (acc : ℕ → Bool) (hl : all.val.length = g.ρ.K)
    (hall : ∀ k < g.ρ.K, (all.val[k]!).val = (acc k).toNat) :
    coordinator.Session.flagged_loop ⟨0#usize, all.len⟩ x.signers x.sum x.mu x.seeds x.picks x.passed y.row.form y.row.t y.row.n y.row.f
      y.row.family y.row.grid y.row.piece y.row.noise y.row.estimates y.row.test y.row.variance y.row.bits y.row.hidden y.row.attempts
      y.row.proved y.gid y.pk y.key y.fraction y.salt y.head y.origin y.digests y.holders y.low y.steer y.nonce y.pad y.trials all
      (alloc.vec.Vec.new U8) ⦃ picks passed request =>
      let asked := askedBelow acc (fun k => g.steer φ d.mu (g.opened φ d.S d.sum d.seeds k)) g.ρ.K
      List.Forall₂ IsPick picks.val (asked.map (·.2)) ∧ passed.val = ((List.range g.ρ.K).filter acc).length ∧
        bytes request.val = asked.flatMap (le 2 ·.1) ⦄ := by
  have ⟨_, _, _, _, _, _, k210⟩ := (tame hg.row.listed).session
  have big := usize_big
  obtain ⟨e1, e2⟩ := hs.early (by omega)
  have p0 : x.picks.val = [] := List.forall₂_nil_right_iff.1 (e1 ▸ hs.picks.1)
  generalize hpick : (fun k => g.steer φ d.mu (g.opened φ d.S d.sum d.seeds k)) = pick
  let I (n : ℕ) (s : alloc.vec.Vec all_live.steer.Pick × U64 × alloc.vec.Vec U8) :=
    List.Forall₂ IsPick s.1.val ((askedBelow acc pick n).map (·.2)) ∧ s.2.1.val = ((List.range n).filter acc).length ∧
      bytes s.2.2.val = (askedBelow acc pick n).flatMap (le 2 ·.1)
  unfold coordinator.Session.flagged_loop
  refine index_loop _ I (I g.ρ.K) _ _ _ (by simp) ⟨by rw [p0]; exact .nil, hs.counts.1.trans e2, rfl⟩ ?_ ?_
  · rintro k it it' ⟨picks, passed, req⟩ hk e ⟨i2, i3, i4⟩
    have hk : k.val < g.ρ.K := by simpa [hl] using hk
    dsimp only at i2 i3 i4
    have lp : picks.val.length = (askedBelow acc pick k.val).length := by rw [i2.length_eq, List.length_map]
    have two : (askedBelow acc pick k.val).length ≤ 2 := List.length_take_le ..
    have few : passed.val ≤ k.val := i3 ▸ (List.length_filter_le ..).trans (by simp)
    have lr : req.val.length ≤ 4 := by
      rw [← bytes_length, i4, List.length_flatMap]
      simp only [le_length, List.map_const', List.sum_replicate, smul_eq_mul]; omega
    unfold coordinator.Session.flagged_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) all k ⦃ b => b.val = (acc k.val).toNat ⦄ :=
      spec_mono (vec_index all k (hk.trans_eq hl.symm)) fun b hb => hb ▸ hall _ hk
    refine spec_bind idx fun b hb => ?_
    have wide : (core.convert.num.FromU64U8.from b).val = b.val := by simp
    have b1 : b.val ≤ 1 := hb ▸ Bool.toNat_le _
    refine spec_bind (U64.add_spec (by rw [wide]; simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega)) fun n hn =>
      spec_bind idx fun b' hb' => ?_
    have cnt : n.val = ((List.range (k.val + 1)).filter acc).length := by
      rw [hn, wide, hb, i3, List.range_succ, List.filter_append, List.length_append]
      cases h : acc k.val <;> simp [h]
    have skip (h : acc k.val = false ∨ pick k.val = none ∨ (askedBelow acc pick k.val).length = 2) :
        ∃ s', (cont (it', picks, n, req) : ControlFlow _ (alloc.vec.Vec all_live.steer.Pick × U64 × alloc.vec.Vec U8)) = cont (it', s') ∧
          I (k.val + 1) s' := ⟨_, rfl, asked_same h ▸ i2, cnt, asked_same h ▸ i4⟩
    split
    swap
    · rename_i no
      refine (spec_ok _).2 (skip (.inl ?_))
      cases h : acc k.val
      · rfl
      · exact absurd (UScalar.eq_of_val_eq (by rw [hb', h]; rfl)) no
    rename_i yes
    have ha : acc k.val = true := by
      rw [yes] at hb'
      cases h : acc k.val
      · rw [h] at hb'; cases hb'
      · rfl
    have ans : params.ANSWERS.val = 2 := by unfold params.ANSWERS; rfl
    split
    swap
    · rename_i full
      have : ¬ picks.len.val < params.ANSWERS.val := full
      rw [vec_len_val, ans, lp] at this
      exact (spec_ok _).2 (skip (.inr (.inr (by omega))))
    rename_i room
    replace room : picks.len.val < params.ANSWERS.val := room
    rw [vec_len_val, ans, lp] at room
    refine spec_bind (open_spec hX hg (eρ ▸ hs.set.2.2) _ (by rw [deref_val]; exact hs.set.2.1) x.sum.deref x.seeds.deref k 1#usize
      (by rw [deref_val, ← bytes_length, hs.sum.1, hs.sum.2, eρ]; rfl)
      (by rw [deref_val, ← bytes_length, hs.seeds.1, hs.seeds.2 st.ge, eρ]) hk) fun w ⟨w1, w2, w3⟩ => ?_
    have w3 := w3 0 Nat.one_pos
    rw [mul_zero, List.drop_zero, deref_val, deref_val, hs.sum.1, hs.seeds.1, add_zero] at w3
    refine spec_bind (steer_spec hX hg x.mu w.deref (by rw [deref_val]; exact w1) (by rw [deref_val]; exact w2)) fun o ho => ?_
    rw [deref_val, w3, hs.mu] at ho
    replace ho : Option.Rel IsPick o (pick k.val) := hpick ▸ ho
    generalize hp : pick k.val = t at ho
    cases ho with
    | none => exact (spec_ok _).2 (skip (.inr (.inl hp)))
    | some is =>
      have grow := asked_grow ha hp room
      have cast := AllLive.Tie.narrow16 k (by omega)
      step as ⟨v, hv⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun req' hreq => (spec_ok _).2 ⟨_, rfl, ?_, cnt, ?_⟩
      · show List.Forall₂ _ v.val _
        rw [hv, grow, List.map_append]; exact List.rel_append i2 (.cons is .nil)
      · show bytes req'.val = _
        rw [hreq, bytes_append, i4, grow, to_slice_val, u16_to_le, cast]; simp
  · rintro it it' ⟨picks, passed, req⟩ e h
    unfold coordinator.Session.flagged_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hl] using h⟩
include fit
theorem flagged_spec (vs : Values) :
    x.flagged y vs ⦃ r x' => Moves (Option.Rel Same) IsDesk d (d.flagged φ g (owned vs.val)) r x' ⦄ := by
  have ⟨_, _, _, _, _, _, k210⟩ := (tame hg.row.listed).session
  have eK := hg.row.session.2.2.2.1
  unfold coordinator.Session.flagged Desk.flagged
  rw [owned_length, show vs.val.length = vs.len.val by simp]
  rcases gate hs hg 3#u8 vs.len with ⟨e, a, b, gid, st, lv⟩ | ⟨e, a | ⟨a, b⟩⟩
  rotate_left
  · erw [e]; simp only [a, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  · erw [e]; simp only [a, b, try_ok, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err hs
  erw [e]
  have hq := hs.set.2.2
  have h0 := zero_not_mem hq
  have lv : vs.val.length = (members d.S).length := by rw [members_length, ← lv]; simp
  simp only [a, b, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (silent_spec vs) fun r hr' => ?_
  by_cases no : [] ∈ owned vs.val
  · simp only [hr', if_pos no, try_err, passed_on, bind_tc_ok, spec_ok, silent_heard _ no, err_bind]; exact moves_err hs
  simp only [hr', if_neg no, try_ok, bind_tc_ok]
  refine spec_bind (common_spec _ vs _ (by rw [deref_val]; exact hs.set.2.1) h0 lv (by omega)) ?_
  rintro ⟨all, j⟩ ⟨hj, la, hall⟩
  rw [eK] at hj la hall
  simp only [uncurry_apply_pair, heard, need_pos no, ok_bind]
  rcases blame_cases (P := fun i => ∃ f, valueOf d.S (owned vs.val) i = bitBytes g.ρ.K f) h0 (by simp) hj with ⟨a, b, -⟩ | ⟨a, b⟩
  swap
  · simp only [require_some a, b, try_err, passed_on, bind_tc_ok, spec_ok, err_bind]; exact moves_err (e := .Party j) hs
  simp only [require_zero a, b, try_ok, bind_tc_ok, ok_bind]
  refine spec_bind (flagged_loop_spec hX hg hs (fit gid) st all _ la (hall a)) ?_
  rintro ⟨picks, passed, req⟩ ⟨i2, i3, i4⟩
  have same : (fun k => decide (∀ b ∈ owned vs.val, (b.getD (k / 8) 0).val.testBit (k % 8))) = allOf (owned vs.val) :=
    funext fun k => Bool.eq_iff_iff.2 (by simp [allOf])
  rw [same]
  show _ ⦃ (r : Res (Option (alloc.vec.Vec U8)) × coordinator.Session) => Moves (Option.Rel Same) IsDesk d (.ok (
    if askedBelow _ _ _ = [] then none else some ((askedBelow _ _ _).flatMap (le 2 ·.1)),
    { d with stage := 4, picks := (askedBelow _ _ _).map (·.2), passed := _ })) r.1 r.2 ⦄
  have sound : ∀ p ∈ (askedBelow (allOf (owned vs.val)) (fun k => g.steer φ d.mu (g.opened φ d.S d.sum d.seeds k)) g.ρ.K).map (·.2),
      (∀ j, |p.c j| ≤ 1) ∧ p.ct.length = 48 := by
    intro p hp
    obtain ⟨⟨k, p'⟩, hk, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k', -, hk⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hk)
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 hk
    cases e
    obtain ⟨⟨o, ho⟩, -, l⟩ := steer_some hu
    exact ⟨fun j => ho ▸ sampleInBall_abs o j, l⟩
  have two : ((askedBelow (allOf (owned vs.val)) (fun k => g.steer φ d.mu (g.opened φ d.S d.sum d.seeds k)) g.ρ.K).map (·.2)).length ≤ 2 := by
    rw [List.length_map]; exact List.length_take_le ..
  generalize askedBelow _ _ _ = asked at *
  have desk : IsDesk { x with stage := 4#u8, picks := picks, passed := passed }
      { d with stage := 4, picks := asked.map (·.2), passed := ((List.range g.ρ.K).filter (allOf (owned vs.val))).length } :=
    ⟨hs.gid, rfl, hs.set, hs.digests, hs.sum, hs.mu, ⟨hs.seeds.1, fun _ => hs.seeds.2 st.ge⟩, ⟨i2, two, sound⟩,
      fun h => absurd h (by show ¬ 4 ≤ 3; omega), i3, hs.counts.2⟩
  have empty : req.val = [] ↔ asked = [] := by
    rw [← bytes_inj, i4]
    cases asked <;> simp [le_succ]
  simp only [uncurry_apply_pair]
  step as ⟨b, hb⟩
  split <;> rename_i c' <;> rw [spec_ok]
  · rw [if_pos (empty.1 (by simpa [hb] using c'))]; exact moves_ok .none desk
  · rw [if_neg fun h => c' (by simpa [hb] using empty.2 h)]; exact moves_ok (.some i4) desk
end Refine.RimeWider.Desks
