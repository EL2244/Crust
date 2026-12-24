import Refine.Seed.Witness.PlayBatchDefs

/-! # The game's plan serves the batch of a draw, and its posts are short -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.PlayBatch

open Aeneas Aeneas.Std varve Classical Common Finset Refine.Seed.Batch Refine.Seed.BatchTop Refine.Seed.BatchTop.Proof
open Refine.Seed.BatchTop.Proof.Cells hiding stepAt
open _root_.Seed.Phase (Low Member Step Post Part Slot Ctx Got parts view context colAt slices)
open Session (parties present rising following packF unpackF)
open SessionTop (Block Posts Vk Msg ofBlock ctBytes ringOf tabled)
open Session.Proof (setup_sizes parties_length cast_val val_cast)
open Batch.Proof (mem_committee' committee_eq)
open Goes (stepAt)
attribute [local irreducible] rising

variable {st : setup.Setup} {G : BatchTop.Given st}
variable {y : Y G} {k : ℕ} {i j : F} {m : Member F (τ G)}

theorem planAt_eq (k : ℕ) : (goes y).planAt k = (host y).plan := by unfold Goes.planAt; split_ifs <;> rfl
theorem A_eq (h0 : G.first = ∅) : (goes y).A = committee st := by
  ext j
  simp only [Goes.A, mem_sdiff, show (goes y).X = G.first from rfl, h0, notMem_empty, not_false_eq_true, and_true]
  rfl
theorem act_eq (h0 : G.first = ∅) (h : m.out = G.first) : committee st \ m.out = committee st := by
  rw [h, h0, sdiff_empty]
theorem card_all (hs : SetupOk st) : #(committee st) = st.n.val := by
  rw [committee_eq hs.2.1, Session.Proof.card_committee hs.2.1]

theorem found {M : Type} [AddCommGroup M] [Module F M] {f : ℕ} {dec : (F → Option M) → Option (F → M)}
    (h1 : _root_.Seed.Phase.Game.Sound f dec) {W : F → M} (hW : Low f W) (h : (dec ((goes y).on W)).isSome) :
    dec ((goes y).on W) = some W := by
  obtain ⟨W', e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨lo, J, c, hJ⟩ := h1 _ _ e
  rw [e, lo.ext hW (J := J) (by omega) fun j hj => ?_]
  have := hJ j hj
  unfold Goes.on at this
  split_ifs at this
  exact (Option.some.inj this).symm

open Batch.Proof Session.Proof in
theorem fits (ok : Ok G) (h0 : G.first = ∅) (h1 : committee st ⊆ G.holds) :
    (goes y).Fits {z | ∀ c : Columns st, keysWidth (st := st) (goes y).y ≤ c.val → z c = 0} := by
  have hs := ok.2.1
  obtain ⟨a, b, c, d, e, f⟩ := setup_sizes hs
  have card : #(goes y).A = st.n.val := by rw [A_eq h0, card_all hs]
  have wide : 2 * st.f.val < #(goes y).A := by rw [card]; omega
  exact {
    batch := Nat.zero_le _
    out := ok.2.2.2.2.2.2.2.2.2.1
    wide := wide
    many := ⟨show 0 < st.t.val by omega, by rw [card]; exact e⟩
    zero := fun h => by rw [A_eq h0, mem_committee' hs.2.1] at h; simpa using h
    me := fun j _ => rfl
    tails := fun j hj => if_pos (h1 (A_eq (y := y) h0 ▸ hj))
    low := ok.2.2.2.2.2.2.2.2.2.2.2
    streamed := fun d i _ => (List.toFinset_card_le _).trans (following_length ..).le
    digits := fun (W : F → Fin (keys st * 44) → F) hW => by
      refine found digits_sound hW ?_
      obtain ⟨u, hu⟩ := hW
      show (decDigits st _).isSome
      rw [decDigits, Option.isSome_map]
      refine decode_complete (J := (goes y).A) (fun j => by unfold Goes.on; split_ifs <;> simp [*]) wide fun c hc =>
        ⟨fun i => u i ⟨c, hc⟩, fun j y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 hz).2
      refine (Params.getD_of (Params.ofFn_at' (W j) ⟨c, hc⟩)).trans ?_
      rw [hu, Finset.sum_apply]; rfl
    squares := fun W hW => found (col_sound none) hW (col_finds W _ hW wide _ fun _ => by unfold Goes.on; congr)
    col := fun (W : F → Columns st → F) hW h0 => by
      refine found (col_sound _) hW ?_
      obtain ⟨u, hu⟩ := hW
      have le := keysWidth_le (st := st) (goes y).y
      show (decCol st _ _).isSome
      rw [decCol, Option.isSome_map]
      refine decode_complete (J := (goes y).A) (fun j => ?_) wide fun c hc =>
        ⟨fun i => u i ⟨c, hc.trans_le le⟩, fun j y hy => ?_⟩
      · unfold Goes.on
        split
        · exact iff_of_true (by rw [Option.filter_some, if_pos (decide_eq_true (by exact h0 j))]; rfl) ‹_›
        · exact iff_of_false nofun ‹_›
      · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 (Option.filter_eq_some_iff.1 hz).1).2
        refine (Params.getD_of ((List.getElem?_take_of_lt hc).trans (Params.ofFn_at' (W j) ⟨c, hc.trans_le le⟩))).trans ?_
        rw [hu, Finset.sum_apply]; rfl
    slice := fun i j c hc => sum_eq_zero fun l _ => mul_eq_zero_of_right _ (by
      rw [show (goes y).keys i = _ from affine G.base st (ground G) 0 0 _ _ _]
      exact if_neg (not_lt.2 hc)) }

/-! ## Posts as bytes -/

variable (y) in
/-- m agrees with the state after k rounds in all that bytes read. -/
structure Like (k : ℕ) (m : Member F (τ G)) : Prop where
  batch : m.batch = 0
  out : m.out = G.first
  last : m.last = (σ y k).last
  squares : m.squares = (σ y k).squares
  went : m.went = (σ y k).went
theorem like_σ : Like y k (σ y k) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem like_has (h : (goes y).Has k j m) : Like y k m := by
  refine ⟨h.batch, h.out, h.last, ?_, Bool.eq_iff_iff.2 (h.went.trans decide_eq_true_iff.symm)⟩
  by_cases c : 6 ≤ k
  · exact (h.squares c).trans (if_pos c).symm
  · exact (h.idle (by omega)).trans (if_neg c).symm

variable (y) in
abbrev body (k : ℕ) (i : F) : List ℕ := bodyBytes st (BatchTop.proc G i) (bare (σ y (k + 1))) (postDown ((goes y).postAt k i)).2.1
variable (y) in
abbrev pieces (k : ℕ) (i : F) : List (List ℕ) := partsOf (σ y (k + 1)) ((goes y).postAt k i)

theorem Like.reads (h : Like y k m) (g T K) : reading g T K m = reading g T K (σ y k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 : m.batch = (σ y k).batch := h1
  have h2 : m.out = (σ y k).out := h2
  generalize σ y k = z at *
  cases m; cases z
  subst h1 h2 h3 h4 h5
  rfl
theorem Like.bytes (h : Like y k m) (π o) : bodyBytes st π (bare m) = bodyBytes st π (bare (σ y k)) ∧
    partsOf m o = partsOf (σ y k) o ∧ Batch.last st (bare m) = Batch.last st (bare (σ y k)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 : m.batch = (σ y k).batch := h1
  have h2 : m.out = (σ y k).out := h2
  generalize σ y k = z at *
  cases m; cases z
  subst h1 h2 h3 h4 h5
  exact ⟨rfl, rfl, rfl⟩
theorem last_at (k : ℕ) : last st (bare (σ y (k + 1))) = number (stepAt k) := rfl

theorem dealt_shape (ok : Ok G) {l p} (e : dealt y i l = some p) :
    l ∈ (goes y).A ∧ (∃ x, p.1 = some x) ∧ (p.2 false = none → p.2 true = none) :=
  parts_shape (y := y) (fr := (goes y).fr) (fun l ek hk => by
    obtain ⟨-, hk⟩ := Option.ite_none_right_eq_some.1 hk
    obtain rfl := Option.some.inj hk
    exact valid_key ok _) e

/-- The bodies and parts of the batch are short. -/
theorem small (ok : Ok G) (hk : k < 10) (i : F) : (body y k i).length < 2 ^ 30 ∧
    ((pieces y k i).length = 0 ∨ (pieces y k i).length = st.n.val) ∧ ∀ p ∈ pieces y k i, p.length < 2 ^ 30 := by
  have hs := ok.2.1
  obtain ⟨hn, -, hf, -⟩ := setup_sizes hs
  have h1 : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have none : ∀ p ∈ ([] : List (List ℕ)), p.length < 2 ^ 30 := fun _ hp => by cases hp
  have all : ∀ g : F → List ℕ, ((parties st).map g).length = st.n.val := fun g => (List.length_map _).trans parties_length
  interval_cases k
  · refine ⟨?_, .inl rfl, none⟩
    show (ofBlock (n := 1568) _).length < _
    rw [SessionTop.Proof.Cells.Back.ofBlock_length]; norm_num
  · refine ⟨?_, .inr (all _), fun p hp => ?_⟩
    · show (packF (responses _ _ _).flatten).length < _
      rw [Session.Proof.packF_length, Batch.Proof.responses_length]; unfold packedLen; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      show (partBytes _ ((dealt y i j).map fun p => (ctBytes p.1, p.2))).length < _
      rcases e : dealt y i j with _ | ⟨c, r⟩
      · simp [partBytes]
      · obtain ⟨-, ⟨x, rfl⟩, -⟩ := dealt_shape ok e
        rw [Option.map_some, SessionTop.Proof.Cells.Back.ctBytes_some]
        exact Keyed.part_small hs _ _ (SessionTop.Proof.Cells.Back.ofBlock_length x)
  · refine ⟨?_, .inl rfl, none⟩
    show (List.flatMap _ _).length < _
    rw [Session.Proof.flatMap_const _ _ 49 fun i _ => by split <;> simp [Log.Proof.bytesOf_length], Session.Proof.rising_length]
    have := (card_le_card (sdiff_subset (s := committee st) (t := G.first))).trans_eq (card_all hs)
    show 49 * #(committee st \ G.first) < _
    omega
  · refine ⟨by show ([] : List ℕ).length < _; simp, .inr (all _), fun p hp => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact Keyed.slice_small hs _ _
  · refine ⟨?_, .inl rfl, none⟩
    have h2 : width st ≤ keys st * 8224 + st.f.val := Nat.div_le_self _ _
    show (Log.bytesOf _ ++ packF _).length < _
    rw [List.length_append, Log.Proof.bytesOf_length, Session.Proof.packF_length, List.length_take, List.length_ofFn]
    unfold packedLen; omega
  · exact ⟨(Log.Proof.bytesOf_length _).trans_lt (by norm_num), .inl rfl, none⟩
  · refine ⟨?_, .inl rfl, none⟩
    show (packF _).length < _
    rw [Session.Proof.packF_length, List.length_ofFn]; unfold packedLen; omega
  · refine ⟨by show ([] : List ℕ).length < _; simp, .inr (all _), fun p hp => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact Keyed.slice_small hs _ _
  · exact ⟨Keyed.slice_small hs _ _, .inl rfl, none⟩
  · exact ⟨(Log.Proof.bytesOf_length _).trans_lt (by norm_num), .inl rfl, none⟩

/-- The parts are bytes. -/
theorem pieces_lt (ok : Ok G) (hk : k < 10) (i : F) : ∀ p ∈ pieces y k i, ∀ v ∈ p, v < 256 := by
  have none : ∀ p ∈ ([] : List (List ℕ)), ∀ v ∈ p, v < 256 := fun _ hp => by cases hp
  have sl : ∀ w (g : F → Option (Columns st → F)), ∀ p ∈ (parties st).map fun j => sliceBytes w (g j), ∀ v ∈ p, v < 256 :=
    fun w g p hp => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact (slice_lt ok.2.1 _ _).1
  interval_cases k <;> first | exact none | exact sl _ _ | skip
  intro p hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  show ∀ v ∈ partBytes _ ((dealt y i j).map fun p => (ctBytes p.1, p.2)), v < 256
  rcases dealt y i j with _ | ⟨c, r⟩
  · nofun
  · rw [Option.map_some, partBytes]
    split
    · refine List.forall_mem_append.2 ⟨SessionTop.Proof.Cells.Back.ctBytes_lt c, fun v hv => ?_⟩
      obtain ⟨κ, -, hv⟩ := List.mem_flatMap.1 hv
      exact SessionTop.Proof.Cells.Back.opt_lt _ _ v hv
    · exact SessionTop.Proof.Cells.Back.ctBytes_lt c

variable (y) in
/-- The known parts are parts of the dealings. -/
def Dealt (K : List (Part F (τ G))) : Prop := ∀ p ∈ K, ∃ i ∈ committee st, ∃ l, dealt y i l = some p
theorem made_eq (hk : k < 10) (i : F) : made ((goes y).postAt k i) = if k = 1 then (parties st).filterMap (dealt y i) else [] := by
  interval_cases k <;> first | rfl | exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
theorem Dealt.made {K} (h : Dealt y K) (hk : k < 10) (hi : i ∈ committee st) : Dealt y (made ((goes y).postAt k i) ++ K) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · rw [made_eq hk] at hp
    split_ifs at hp
    · obtain ⟨l, -, e⟩ := List.mem_filterMap.1 hp
      exact ⟨i, hi, l, e⟩
    · cases hp
  · exact h p hp

/-- The bytes of a dealt part stand for this part, once it is known. -/
theorem part_up (ok : Ok G) (hd : Distinct y) {K} (hK : Dealt y K) (a : ℕ) {l} (hp : ∀ p ∈ dealt y i l, p ∈ K) :
    partUp K a (partBytes a ((dealt y i l).map fun p => (ctBytes p.1, p.2))) = dealt y i l := by
  rcases e : dealt y i l with _ | ⟨c, r⟩
  · exact if_pos rfl
  obtain ⟨-, ⟨x, rfl⟩, w⟩ := dealt_shape ok e
  have := partUp_made (known := []) (a := a) w (hp _ e) fun p a p' b c => by
    obtain ⟨i, hi, l, a⟩ := hK p a
    obtain ⟨i', hi', l', b⟩ := hK p' b
    exact hd i hi i' hi' l l' p a p' b (congrArg Prod.fst c :)
  rw [List.append_nil] at this
  rw [Option.map_some, SessionTop.Proof.Cells.Back.ctBytes_some]
  exact this

variable (y) in
/-- The digests of the parts of i's post in round k + 1. -/
def digests (k : ℕ) (i : F) : List Dig :=
  if k = 1 then (parties st).map fun l => y.2.2.1 (.part (dealt y i l))
  else if k = 3 ∨ k = 7 then (parties st).map fun l => sliceDig y.2.2.1 (((goes y).postAt k i).2.2.2 l) else []

/-- The writer, before its round, and each reader give the parts of a post the same digests. -/
theorem digests_eq (ok : Ok G) (hd : Distinct y) (hr : ranks (st := st) (goes y).y ≠ []) (hk : k < 10) {T K} (hK : Dealt y K)
    (hp : k = 1 → ∀ l, ∀ p ∈ dealt y i l, p ∈ K) {n} (hn : n = k ∨ n = k + 1) :
    (pieces y k i).map (reading y.2.2.1 T K (σ y n)).S.part = digests y k i := by
  have wp := Batch.Proof.width_pos ok.2.2.1
  have kp : 0 < keysWidth (st := st) (goes y).y :=
    Nat.div_pos (by have := List.length_pos_iff.2 hr; omega) (by omega)
  interval_cases k <;> try rfl
  · refine (List.map_map ..).trans (List.map_congr_left fun l _ => ?_)
    show y.2.2.1 (partIn K _ _) = _
    rw [partIn, if_pos (by rcases hn with rfl | rfl; exacts [.inr (.inl rfl), .inr (.inr rfl)])]
    exact congrArg (fun u => y.2.2.1 (.part u)) (part_up ok hd hK _ (hp rfl l))
  · refine (List.map_map ..).trans (List.map_congr_left fun l _ => ?_)
    rcases hn with rfl | rfl <;>
      exact part_slice (w := width st) (m := σ y _) (by simp [σ, stepAt]) (by simp [σ, stepAt])
        (by simp [σ, stepAt]) rfl wp le_rfl _
        fun _ _ c k => absurd c.isLt (not_lt.2 k)
  · refine (List.map_map ..).trans (List.map_congr_left fun l _ => ?_)
    rcases hn with rfl | rfl <;>
      exact part_slice (w := keysWidth (st := st) (goes y).y) (m := σ y _) (by simp [σ, stepAt]) (by simp [σ, stepAt])
        (by simp [σ, stepAt]) rfl kp
        (Batch.Proof.keysWidth_le _) _
        (Batch.Proof.keys_zero (H := G.base) (γ := ground G) 0 0 _ _ _ _ l)

end Refine.Seed.Witness.PlayBatch
