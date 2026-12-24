import Refine.Seed.Proof.Batch.Result
import Refine.Seed.Proof.Keys

/-! # The squares, the decision and what follows it -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
attribute [local irreducible] keysWidth ranks squaresList

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (votes decoded follow listOf Slot)

/-! ## Sizes and bytes -/

theorem width_le' (hs : SetupOk st) : width st ≤ 2 ^ 28 ∧ keys st * 8224 ≤ (st.f.val + 1) * width st ∧
    (st.f.val + 1) * width st ≤ 2 ^ 28 := by
  obtain ⟨a1, a2, a3⟩ := columnsOf_spec st.f.val (keys st * 8224)
  have : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have := (setup_sizes hs).2.2.1
  unfold width; omega

theorem width_spec [varve_keys.Ext] (hs : SetupOk st) : varve_keys.batch.width st ⦃ w => w.val = width st ⦄ := by
  have : st.plan.count.val ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have := (setup_sizes hs).2.2.1
  have := usize_big
  unfold varve_keys.batch.width
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  exact spec_mono (Session.Proof.spreading.1 _ _ (by omega)) fun w hw => by rw [hw, hi1, hi]; rfl

theorem digIn_bytesOf (d : Dig) (l : List ℕ) : digIn (Log.bytesOf d ++ l) 0 = d :=
  Session.Proof.Params.digIn_of fun i => by rw [Nat.zero_add]; exact Session.Proof.Params.ofFn_at _ _ i
theorem bytesOf_digIn {b : List ℕ} (hb : ∀ x ∈ b, x < 256) (hl : 48 ≤ b.length) : Log.bytesOf (digIn b 0) = b.take 48 :=
  List.ext_getElem (by simp [bytesOf_length]; omega) fun i h1 h2 => by
    have : i < b.length := by simp at h2; omega
    simp only [Log.bytesOf, List.getElem_ofFn, digIn, Nat.zero_add, List.getElem_take, Fin.val_ofNat,
      List.getD_eq_getElem _ _ this]
    exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem _))

theorem squares_length (y : Slot (types st) → F) : (squaresList y).length = keys st * 8224 := by
  unfold squaresList; simp [listAt]

/-- Rows of w values, one after the other, are the list that the slots hold. -/
theorem listAt_rows {w n : ℕ} (hw : w ≤ width st) (hn : n ≤ (st.f.val + 1) * w) {W : F → List F} (hW : ∀ x, (W x).length = w)
    {y : Slot (types st) → F} (hy : ∀ s : Slot (types st), s.2.val < w → s.1.val * w + s.2.val < n →
      y s = listOf (τ := types st) (fun x => columns st (W x)) s) :
    listAt w n y = ((List.range (st.f.val + 1)).flatMap fun k : ℕ => W (-((k : F) + 1))).take n := by
  have l := Session.Proof.Params.flat_len (l := List.range (st.f.val + 1)) (g := fun k : ℕ => W (-((k : F) + 1))) fun _ _ => hW _
  rw [List.length_range] at l
  refine List.ext_getElem (by simp only [listAt, List.length_map, List.length_range, List.length_take, l]; rw [Nat.mul_comm] at hn; omega)
    fun i h1 h2 => ?_
  have hi : i < n := by simpa [listAt] using h1
  have pos : 0 < w := Nat.pos_of_ne_zero fun e => by subst e; omega
  have a1 : i / w < st.f.val + 1 := Nat.div_lt_of_lt_mul (by nlinarith)
  have a2 : i % w < w := Nat.mod_lt _ pos
  have a3 : i / w * w + i % w = i := Nat.div_add_mod' i w
  simp only [listAt, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [dif_pos ⟨a1, by omega⟩, hy _ a2 (by show i / w * w + i % w < n; omega)]
  have := Session.Proof.Params.chunk_at (l := List.range (st.f.val + 1)) (g := fun k : ℕ => W (-((k : F) + 1))) (fun _ _ => hW _) []
    (k := i / w) (i := i % w) (by simpa using a1) a2
  rw [List.append_nil, Nat.div_add_mod, List.getElem_range] at this
  refine Eq.trans ?_ (List.getD_eq_getElem _ 0 _)
  rw [List.getD_eq_getElem?_getD, this, ← List.getD_eq_getElem?_getD]; rfl

/-! ## Posts as the machine hears them -/

section
variable {A : Finset F} {b : Slice U8} {ps : Slice log.Post} {x : F → Option Log.Message} (h : Sees st A b ps.val x)
  (hn : st.n.val ≤ 128)
include h hn

theorem Sees.bytes {j y} (e : x j = some y) : j ∈ A ∧ (∀ u ∈ y.body, u < 256) ∧ ∀ z ∈ y.part, ∀ u ∈ z, u < 256 := by
  obtain ⟨_, _, _, _, g⟩ := h.reads
  obtain ⟨p, hp, rfl, rfl⟩ := (g.inbox _ _).1 e
  refine ⟨h.active p hp, span_lt _ _, fun z hz => ?_⟩
  obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact span_lt _ _

/-- The parties whose posts pass a test are as many as these posts. -/
theorem Sees.count (g : Log.Message → Prop) :
    #{j ∈ A | ∃ y ∈ x j, g y} = ps.val.countP fun p => decide (g (msgOf b.val p)) := by
  obtain ⟨_, _, _, _, k⟩ := h.reads
  rw [← rising_length, k.card hn (fun p => decide (g (msgOf b.val p))) fun j => ?_, List.length_map, List.countP_eq_length_filter]
  simp only [mem_filter, Option.mem_def, k.inbox, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, ⟨p, hp, e, rfl⟩, a⟩ => ⟨p, hp, a, e⟩, fun ⟨p, hp, a, e⟩ => ⟨e ▸ h.active p hp, _, ⟨p, hp, e, rfl⟩, a⟩⟩

theorem Sees.short : ps.val.length < #A ↔ ∃ j ∈ A, x j = none := by
  have := h.count hn fun _ => True
  simp only [and_true, decide_true, List.countP_true] at this
  rw [← this]
  constructor
  · intro a
    by_contra d
    rw [filter_true_of_mem fun j hj => by
      by_contra e; exact d ⟨j, hj, by simpa [Option.eq_none_iff_forall_ne_some] using e⟩] at a
    omega
  · rintro ⟨j, hj, e⟩
    exact card_lt_card (filter_ssubset.2 ⟨j, hj, by simp [e]⟩)

theorem of_ends_is [varve.Ext] (len : Usize) (hl : packedLen len.val ≤ Usize.max) :
    open.Points.of_ends ps b wire.DIGEST len ⦃ p => Decodes p len.val fun j => (x j).bind fun y =>
      if 48 ≤ y.body.length then unpackF (y.body.drop 48) len.val else none ⦄ := by
  obtain ⟨_, _, _, _, k⟩ := h.reads
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have big := usize_big
  have ln := k.length hn
  let G (p : log.Post) : Option (F × List F) := (if 48 ≤ (msgOf b.val p).body.length then
    unpackF ((msgOf b.val p).body.drop 48) len.val else none).map (pt p.sender, ·)
  unfold open.Points.of_ends open.Points.of_ends_loop
  refine index_loop _ (fun i (p : open.Points) => ∃ l : List (U16 × log.Span), PointsAre p len.val (gathered b.val len.val l) ∧
    l.length ≤ i ∧ (∀ q ∈ l, q.1.val < 3329) ∧
    l.filterMap (fun q => (unpackF (spanOf b.val q.2) len.val).map (pt q.1, ·)) = (ps.val.take i).filterMap G) _ _ _ _
    (by simp) ⟨[], ⟨rfl, rfl, rfl⟩, le_rfl, by simp, rfl⟩ ?_ ?_
  · rintro i it it' v hi e ⟨l, a1, a2, a3, a4⟩
    have hi : i.val < ps.val.length := by simpa using hi
    unfold open.Points.of_ends_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    have mem : p ∈ ps.val := hp ▸ List.getElem_mem _
    have wi := (k.within p mem).1
    have sl := span_length wi
    obtain ⟨w1, w2⟩ := wi
    step as ⟨i1, hi1⟩
    rw [take_succ _ hi, List.filterMap_append, ← a4, ← hp]
    split
    · step as ⟨p1, hp1⟩
      step as ⟨i2, hi2⟩
      rw [← hp] at hp1
      subst hp1
      have el := a1.1
      (try dsimp only); refine spec_bind (Session.Proof.gathering.1 v _ p1.sender b { p1.body with «from» := i2 } (el ▸ a1)
        ((List.length_filterMap_le ..).trans_lt (by omega)) (el ▸ hl) ⟨by scalar_tac, w2⟩) ?_; rintro v1 hv
      refine ret ⟨_, rfl, l ++ [(p1.sender, { p1.body with «from» := i2 })], ?_, by simp; omega, ?_, ?_⟩
      · rw [el] at hv; rwa [gathered, List.filterMap_append]
      · have := k.range p1 mem
        rw [List.forall_mem_append]; exact ⟨a3, by simp; omega⟩
      · rw [List.filterMap_append]
        congr 1
        have : spanOf b.val { p1.body with «from» := i2 } = (msgOf b.val p1).body.drop 48 := by
          simp only [spanOf, msgOf, ← nats_drop, List.drop_drop, hi2, hD]
        simp only [List.filterMap_cons, List.filterMap_nil, G, this]
        rw [if_pos (by show 48 ≤ (spanOf _ _).length; scalar_tac)]
    · refine ret ⟨_, rfl, l, a1, by omega, a3, ?_⟩
      simp only [List.filterMap_cons, List.filterMap_nil, G]
      rw [if_neg (by show ¬ 48 ≤ (spanOf _ _).length; scalar_tac)]; simp
  · rintro it it' v e ⟨l, a1, a2, a3, a4⟩
    unfold open.Points.of_ends_loop.body
    simp only [e, bind_tc_ok]
    refine ret ⟨_, rfl, decodes_of a1 a3 (by simp at a2; omega) ?_⟩
    rw [a4, List.take_of_length_le (by simp), k.present hn (rising_rises _)]
    exact List.filterMap_congr fun q _ => if_pos (mem_rising.2 (mem_univ _))
end

/-! ## Squares and votes -/

/-- The posts that the decoder of columns takes are the unpacked ones. -/
theorem keep_cols {w : ℕ} (hw : w ≤ width st) {c : Option (List F)} (hc : ∀ l ∈ c, l.length = w) :
    (((c.map (columns st)).filter fun z => ∀ k : Columns st, w ≤ k.val → z k = 0).map fun z => (List.ofFn z).take w) = c := by
  cases c with
  | none => rfl
  | some l =>
    have := hc l rfl
    rw [Option.map_some, Option.filter_some, if_pos (by
      simp only [decide_eq_true_eq]; exact fun k hk => List.getD_eq_default _ _ (by omega)), Option.map_some]
    congr 1
    refine List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega) fun k _ _ => ?_
    rw [List.getElem_take, List.getElem_ofFn]; exact List.getD_eq_getElem _ _ _

section
variable [varve_keys.Ext] {b : Slice U8} {ps : Slice log.Post} (hs : SetupOk st) (big : 2 ^ 63 ≤ Usize.max)
include hs big

/-- The squares from the results that came. -/
theorem squares_is {β : Type} {x} (h : Sees st (activeOf st m) b ps.val x) {X : Step → F → Option (Got F (types st))}
    (hX : X .gather = fun j => (x j).map (bodyOf H st π m .gather j)) (k : Option (alloc.vec.Vec U16) → Result β) (P : β → Prop)
    (hk : ∀ o, o.map words = (decoded (planOf H st γ m) m X).map (fun y => residues (squaresList y)) → k o ⦃ P ⦄) :
    (do let i ← varve_keys.batch.width st
        let p ← open.Points.of_ends ps b wire.DIGEST i
        let i1 ← varve_keys.secret.SQUARES
        let i2 ← st.plan.count * i1
        let o ← open.Points.list p st.f i2
        k o) ⦃ P ⦄ := by
  obtain ⟨a1, a2, a3⟩ := width_le' hs
  have : st.plan.count.val ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  (try dsimp only); refine spec_bind (width_spec hs) ?_; rintro w hw
  (try dsimp only); refine spec_bind (of_ends_is h hs.2.1 w (by unfold packedLen; omega)) ?_; rintro p hp
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [hw] at hp
  (try dsimp only); refine spec_bind (list_is hp (setup_sizes hs).2.2.1 i1 (by omega)) ?_; rintro o ho
  refine hk o (ho.trans ?_)
  unfold decoded
  show _ = ((decCol st none _).map _).map _
  unfold decCol
  simp only [Option.map_map, Option.map_none, Option.getD_none]
  refine Eq.trans ?_ (congrArg (fun u => Option.map _ (decode st (width st) u)) (funext fun j => ?_ :
    (fun j => (x j).bind fun y => if 48 ≤ y.body.length then unpackF (y.body.drop 48) (width st) else none) = _))
  · cases e : decode st (width st) _ with
    | none => rfl
    | some W =>
      refine congrArg (fun l => some (residues l)) ?_
      unfold squaresList
      rw [hi1, hi]
      exact (listAt_rows le_rfl a2 (decode_length e) fun s _ hs => if_pos (by rw [show (planOf H st γ m).square s = square st s from rfl, square, dif_pos hs]; rfl)).symm
  · rw [hX, active_planOf]
    dsimp only
    cases e : x j with
    | none => split <;> rfl
    | some y =>
      rw [if_pos (h.bytes hs.2.1 e).1]
      simp only [Option.map_some, bodyOf, Option.bind_some]
      split_ifs
      · exact (keep_cols le_rfl fun l hl => (unpackF_some hl).2.1).symm
      · rfl

theorem votes_is {x} (h : Sees st (activeOf st m) b ps.val x) {X : Step → F → Option (Got F (types st))}
    (hX : X .decide = fun j => (x j).map (bodyOf H st π m .decide j)) (g : Option Dig) (body : Slice U8)
    (hb : nats body.val = (g.map Log.bytesOf).getD []) :
    log.count ps b body ⦃ n => n.val = votes (planOf H st γ m) m X g ⦄ := by
  obtain ⟨_, _, _, _, k⟩ := h.reads
  refine spec_mono (log_claim.2.1.2.2.2.2.2 ps b body fun p hp => (k.within p hp).1) fun n hn => ?_
  have := h.count hs.2.1 fun y => y.parts = [] ∧ y.body = nats body.val
  rw [hn, votes, hX, active_planOf]
  refine Eq.trans (List.countP_congr fun p _ => by simp [msgOf]) (this.symm.trans (congrArg card (ext fun j => ?_)))
  simp only [mem_filter, Option.mem_def, Option.map_eq_some_iff, hb]
  refine and_congr_right fun _ => ⟨fun ⟨y, e, a1, a2⟩ => ⟨(none, none), y, e, ?_⟩, fun ⟨a, y, e, e'⟩ => ⟨y, e, ?_⟩⟩
  · simp only [bodyOf]
    cases g with
    | none => rw [if_pos ⟨a1, a2⟩]
    | some d =>
      have l : y.body.length = 48 := by rw [a2]; exact bytesOf_length d
      rw [if_neg (by rintro ⟨-, e⟩; simp [e] at l), if_pos ⟨a1, l⟩, a2, ← List.append_nil (Option.getD _ _)]
      exact congrArg (fun d => (Body.decide (some d), none, none)) (digIn_bytesOf d [])
  · simp only [bodyOf] at e'
    split_ifs at e' with c d <;> cases e'
    · exact c
    · exact ⟨d.1, by rw [Option.map_some, Option.getD_some, bytesOf_digIn (h.bytes hs.2.1 e).2.1 d.2.ge,
        List.take_of_length_le d.2.le]⟩
end

end Refine.Seed.Batch.Proof
