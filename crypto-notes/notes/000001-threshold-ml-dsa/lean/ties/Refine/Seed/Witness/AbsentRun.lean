import Refine.Seed.Witness.Absent
import Refine.Seed.Witness.Run

/-! # A run of the code with missing parties

The parties of M make a member, the others reply nothing, and the coordinator delivers each round's replies. After nine
rounds each member finishes with a table under one root and a proof that certifies it. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Absent

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open _root_.Seed (through)
open _root_.Seed.Uq
open Honest (poly_at)
attribute [local irreducible] rising

section Code
variable [varve.Ext] (st : setup.Setup) (M : Finset F) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
/-- j is the number of a party of M. -/
def In (j : U16) : Prop := Of st j ∧ pt j ∈ M
/-- One round. Each member takes its delivery of the replies bs and gives its reply in bs', which the log takes as whole.
The place of each other party is empty. -/
def Turn (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) (r' : ℕ → session.Member) (bs' : Slice (alloc.vec.Vec U8)) :
    Prop := bs'.length = st.n.val ∧ (∀ j, Of st j → pt j ∉ M → ∃ b ∈ bs'.val[j.val - 1]?, b.val = []) ∧
  ∀ j, In st M j → ∃ d, ∃ b ∈ bs'.val[j.val - 1]?, log.whole b.slice = ok true ∧ log.deliver bs j = ok d ∧
    session.Member.step (r j.val) st (id j.val) d.slice = ok (.Ok b, r' j.val)
/-- The members and the replies after k rounds. -/
inductive Ran : ℕ → (ℕ → session.Member) → Slice (alloc.vec.Vec U8) → Prop
  | start {r bs} : bs.val = [] → (∀ j, In st M j → session.Member.new st (id j.val) j (fresh j.val) = ok (r j.val)) → Ran 0 r bs
  | turn {k r bs r' bs'} : Ran k r bs → Turn st M id r bs r' bs' → Ran (k + 1) r' bs'
/-- Each member finishes with a table under one root, and with a proof that certifies it. -/
def Done (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop := ∃ root, ∀ j, In st M j → ∃ d x r',
  log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok x, r') ∧
    table.Table.root x.table = ok root ∧ session.certified st root x.proof.slice = ok true
end Code

/-- M holds at least T parties and not all. -/
def Short (st : setup.Setup) (M : Finset F) : Prop := M ⊆ party st ∧ st.t.val ≤ #M ∧ M ≠ party st

section Plan
variable {H : Calls} {st : setup.Setup} {o sd : F → Key} {M : Finset F} (hs : SetupOk st) (hM : Short st M)
include hs hM
theorem card_le : #M ≤ st.n.val ∧ 2 * st.f.val + 1 ≤ #M ∧ ∀ e : F → _root_.Seed.Session.Env (model st) (types st), #(gone e M) ≤ 42 := by
  obtain ⟨-, -, a, b, -⟩ := setup_sizes hs
  have := card_le_card hM.1
  have := hM.2.1
  have := hs.2.2.2.1
  have c := card_sdiff_of_subset hM.1
  rw [(sizes hs).1] at *
  refine ⟨by omega, by omega, fun e => (card_le_card (t := party st \ M) fun i hi => mem_sdiff.2 (mem_gone.1 hi)).trans (by omega)⟩

/-- The code's decoder accepts the points of polynomials. -/
theorem decode_finds {len : ℕ} {posts : F → Option (List F)} (y : F → List F) (h1 : ∀ h ∈ M, posts h = some (y h))
    (h2 : ∀ h ∉ M, posts h = none) (hy : ∀ c < len, Poly (st.f.val + 1) fun j => (y j).getD c 0) :
    (decode st len posts).isSome := by
  unfold decode
  have el : present (rising univ) posts = (rising M).map fun j => (j, y j) :=
    present_ext (rising_rises _) (by rw [List.map_map]; simpa [Function.comp_def] using rising_rises M) fun z => by
      obtain ⟨j, v⟩ := z
      simp only [List.mem_map, mem_rising, Prod.mk.injEq, mem_univ, true_and]
      refine ⟨fun ⟨_, a, b, c⟩ => by subst b c; exact h1 _ a, fun h => ?_⟩
      by_cases a : j ∈ M
      · exact ⟨j, a, rfl, Option.some.inj ((h1 j a).symm.trans h)⟩
      · rw [h2 j a] at h; cases h
  have nd := (rising_rises M).nodup
  dsimp only
  rw [el, List.map_map, List.map_map, Option.isSome_map]
  simp only [Function.comp_def, List.map_id']
  choose! c hc using hy
  refine (Refine.Seed.Proof.true_values st.f.val len _ _ ∅
    (fun k => ∑ d ∈ range (st.f.val + 1), Polynomial.monomial d (c k d)) nd (by simp) fun k hk => ⟨?_, fun j hj => ?_⟩).2
    (by rw [sdiff_empty, rising_toFinset]; exact (card_le hs hM).2.1)
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hd))
  · have hj' : j ∈ rising M := List.mem_toFinset.1 (mem_sdiff.1 hj).1
    have hl := List.idxOf_lt_length_of_mem hj'
    rw [sent, cell, List.getD_eq_getElem (List.map _ _) _ (by simpa using hl), List.getElem_map, List.getElem_idxOf,
      show (y j).getD k 0 = _ from hc k hk j, Polynomial.eval_finset_sum]
    exact sum_congr rfl fun d _ => by rw [Polynomial.eval_monomial, smul_eq_mul, mul_comm]

omit hs hM in
theorem sound_eq {I : Type} {f : ℕ} {dec} (hd : _root_.Seed.Session.Sound (F := F) (I := I) f dec) {y W : F → I → F}
    (hy : Poly (f + 1) y) (hW : dec (on M y) = some W) : W = y := by
  funext a i
  obtain ⟨h1, J, h2, h3⟩ := hd _ W hW i
  rw [← through_poly (m := f + 1) (g := (W · i)) h1 (J := J) (by omega) a,
    ← through_poly (poly_at hy i) (J := J) (by omega) a]
  refine through_congr (fun b hb => ?_) a
  obtain ⟨c, e1, e2⟩ := h3 b hb
  unfold on at e1
  split_ifs at e1
  · exact e2.symm.trans (congrFun (Option.some.inj e1).symm i)
  · cases e1

theorem fits : Fits (plan H st #M) (envs H st o sd) M {y | ∀ c : Columns st, width st #M ≤ c.val → y c = 0} where
  sub := hM.1
  short c := hM.2.2 (subset_antisymm hM.1 fun i hi => by_contra fun a => notMem_empty i (c ▸ mem_gone.2 ⟨hi, a⟩))
  many := hM.2.1
  more := (card_le hs hM).2.1
  zero := (sizes hs).2.2.2
  streamed i hi := by
    obtain ⟨a, b⟩ := following_spec (f := st.f.val) (M := M) hi (by have := (card_le hs hM).2.1; omega)
    exact ⟨fun j hj => (b j (List.mem_toFinset.1 hj)).1, (List.toFinset_card_of_nodup a).trans (following_length ..)⟩
  low := (card_low hM.2.1).1
  listed := card_low (card_le hs hM).2.1
  coin (y : F → Fin 246 → F) (hy : Poly (st.f.val + 1) y) := by
    have h : (decCoin st (on M y)).isSome := by
      unfold decCoin
      rw [Option.isSome_map]
      refine decode_finds hs hM (fun h => List.ofFn (y h)) (fun h a => by rw [on_pos _ a]; rfl)
        (fun h a => by rw [on_neg _ a]; rfl) fun c hc => ?_
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hc, Option.getD_some] using poly_at hy ⟨c, hc⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
    exact hW.trans (congrArg some (sound_eq Params.coin_sound hy hW))
  col (y : F → Columns st → F) (hy : Poly (st.f.val + 1) y) (h0 : ∀ j, ∀ c : Columns st, width st #M ≤ c.val → y j c = 0) := by
    have h : (decCol st M (on M y)).isSome := by
      unfold decCol
      rw [Option.isSome_map]
      refine decode_finds hs hM (fun h => (List.ofFn (y h)).take (width st #M)) (fun h a => ?_)
        (fun h a => by rw [on_neg _ a]; rfl) fun c hc => ?_
      · rw [on_pos _ a, Option.filter_some, if_pos (decide_eq_true (h0 h))]; rfl
      · have hc' : c < width st 3329 := hc.trans_le (width_le (by have := (card_le hs hM).1; have := hs.2.1; omega))
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hc, hc'] using poly_at hy ⟨c, hc'⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
    exact hW.trans (congrArg some (sound_eq (Params.col_sound _) hy hW))
  shown (y : F → _root_.Seed.Session.Shown (model st)) (hy : Poly (st.f.val + 1) y) h0 := by
    generalize gone (envs H st o sd) M = G at h0 ⊢
    have h : (decShown st G (on M y)).isSome := by
      unfold decShown
      rw [Option.isSome_map]
      refine decode_finds hs hM (fun h => shownList G (y h)) (fun h a => ?_) (fun h a => by rw [on_neg _ a]; rfl) fun c hc => ?_
      · rw [on_pos _ a, Option.filter_some, if_pos (decide_eq_true (h0 h))]; rfl
      · obtain ⟨L, e⟩ : ∃ L : List (Session.Rows st × F × Fin 21), ∀ z : Session.Rows st × F × Fin 21 → F, shownList G z = L.map z :=
          ⟨(rising G).flatMap fun j => (rows st).flatMap fun v => List.ofFn fun i : Fin 21 => (v, j, i), fun z => by
            simp only [shownList, List.map_flatMap, List.map_ofFn]; rfl⟩
        have e' : ∀ z : Session.Rows st × F × Fin 21 → F, (shownList G z).getD c 0 = ((L[c]?).map z).getD 0 := fun z => by
          rw [e z, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [show (fun j => (shownList G (y j)).getD c 0) = _ from funext fun j => e' (y j)]
        rcases L[c]? with _ | i
        · exact Honest.poly_zero
        · exact poly_at hy i
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h
    exact hW.trans (congrArg some (sound_eq (Params.shown_sound hs _) hy hW))
  slice j i c h := by
    rw [sliceAt, Finset.sum_apply]
    refine sum_eq_zero fun l _ => ?_
    have z : ∀ (x : _root_.Seed.Session.Entries (model st)) (l : Fin (st.f.val + 1)), flat st M x l c = 0 := fun x l => by
      rw [flat, LinearMap.pi_apply, LinearMap.pi_apply, if_neg (not_lt.2 h), LinearMap.zero_apply]
    exact mul_eq_zero_of_right _ (z _ l)
end Plan

variable (H : Calls) (st : setup.Setup) (M : Finset F) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
abbrev σ (k : ℕ) (j : F) := stateAt (plan H st #M) (es H st id fresh) M k j
abbrev y (k : ℕ) (j : F) := postAt (plan H st #M) (es H st id fresh) M k j
/-- The body and the parts of the post of i in round k + 1. -/
abbrev body (k : ℕ) (i : F) := bodyBytes H st (π H st id fresh i) (σ H st M id fresh (k + 1) i) (y H st M id fresh k i).2.1
abbrev pieces (k : ℕ) (i : F) := partsBytes H st (π H st id fresh i) (σ H st M id fresh (k + 1) i) (y H st M id fresh k i)

/-- What the run needs of its calls: the members are ready, the keys of the session are made, each signature passes
under the key that its party listed or joined with, each ciphertext of the dealings decapsulates, and ML-DSA gives the
nine signatures of each member. -/
structure Smooth (signer : F → ext.SigningKey) (vk : F → List ℕ) : Prop where
  short : Short st M
  laws : Laws H
  ready : ∀ j ∈ M, Ready H st (π H st id fresh j) (id j.val)
  keys : ∀ j ∈ M, phaseKeys H st (π H st id fresh j) = some (signer j, vk j)
  lasting : ∀ j ∈ M, ∀ c m r, ∀ s ∈ H.sign (id j.val).signing c m r,
    s.length = 3309 ∧ Log.signedBy H.toCalls st.keys j.val c m s
  phase : ∀ j ∈ M, ∃ v ∈ H.phaseKey ((vk j).take 2592), ∀ c m r, ∀ s ∈ H.sign (signer j) c m r, H.verify v c m s
  exact : Exact (plan H st #M) (es H st id fresh) M
  signs : ∀ k < 9, ∀ j ∈ M, (reply H st (π H st id fresh j) (σ H st M id fresh (k + 1) j) (id j.val).signing (signer j)
    (y H st M id fresh k j)).isSome

variable {H st M id fresh} {signer : F → ext.SigningKey} {vk : F → List ℕ}

theorem number_at (k : ℕ) (j : F) : number (σ H st M id fresh k j).last = if k ≤ 3 then k else min (k + 1) 10 := by
  rw [last_at]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | (rw [if_neg (by omega), min_eq_right (by omega)]; rfl)

theorem members_at (hM : Short st M) {k : ℕ} (hk : 2 ≤ k) (i j : F) :
    _root_.Seed.Session.members (env H st (π H st id fresh i)) (σ H st M id fresh k j) = M :=
  env_eq i ▸ members_of hM.1 i _ ((joins_at k j).trans (if_neg (by omega)))
theorem dealers_at (hM : Short st M) {k : ℕ} (hk : 4 ≤ k) (i j : F) :
    _root_.Seed.Session.dealers (env H st (π H st id fresh i)) (σ H st M id fresh k j) = M :=
  env_eq i ▸ dealers_of hM.1 i _ ((counted_at k j).trans (if_neg (by omega)))
theorem missing_at (hM : Short st M) {k : ℕ} (hk : 4 ≤ k) (i j : F) :
    _root_.Seed.Session.missing (env H st (π H st id fresh i)) (σ H st M id fresh k j) = gone (es H st id fresh) M :=
  env_eq i ▸ missing_of hM.1 i _ ((counted_at k j).trans (if_neg (by omega)))

variable (hs : SetupOk st) (h : Smooth H st M id fresh signer vk)
include hs h

theorem next_at {k : ℕ} (hk : k < 9) {j : F} (hj : j ∈ M) (hr : Reached H st (π H st id fresh j) (σ H st M id fresh k j)) {x}
    (g : k ≠ 0 → Gets M (y H st M id fresh (k - 1)) j (inboxOf H st (π H st id fresh j) (σ H st M id fresh k j) x)) :
    next H st (π H st id fresh j) (σ H st M id fresh k j) x = some (σ H st M id fresh (k + 1) j, y H st M id fresh k j) := by
  have e := rounds (fits hs h.short) h.exact hj k hk g
  rw [env_eq] at e
  by_cases c : k ≤ 3
  · rw [(one_plan H st _ _ x hr).1 #M (by rw [number_at, if_pos c]; omega), e]
  · rw [next, planOf, dealers_at h.short (by omega), e]

theorem vk_eq {j : F} (hj : j ∈ M) : (es H st id fresh j).vk = vk j ∧ (vk j).length ≤ 5184 := by
  have e := h.keys j hj
  refine ⟨by show ((phaseKeys H st _).map _).getD [] = _; rw [e]; rfl, ?_⟩
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  have := h.laws.2.2.1 _ a ha
  split_ifs at e
  · rw [← show a.2 = vk j from congrArg Prod.snd (Option.some.inj e)]; omega
  · obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
    have := h.laws.2.2.1 _ b hb
    rw [← (Prod.mk.inj e).2, List.length_append]; omega

theorem slice_small (z) : (sliceBytes (st := st) #M z).length < 2 ^ 30 := by
  have := (Params.width_mono (st := st) (card_le hs h.short).1).trans (width_small hs)
  cases z with
  | none => simp [sliceBytes]
  | some z =>
    rw [sliceBytes, Option.map_some, Option.getD_some, packF_length, List.length_take]
    unfold packedLen; omega

/-- The listed ML-KEM key of a party passes the input check. -/
theorem long_valid {i j : F} (hi : i ∈ party st) (hj : j ∈ M) :
    H.kemValid ((plan H st #M).longKey ((model st).party () i)) := by
  obtain ⟨-, -, -, a, b, -⟩ := h.ready j hj
  obtain ⟨i1, i2⟩ := (mem_committee hs.2.1).1 hi
  have := hs.2.1
  have l : i.val - 1 < st.encapsulation.val.length := by simp only [alloc.vec.Vec.length] at a; omega
  show H.kemValid ((st.encapsulation.val.map _).getD (i.val % 256 - 1) [])
  rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ (by simpa using l), List.getElem_map]
  exact b _ (List.getElem_mem l)

theorem file_small {j : F} (hj : j ∈ M) :
    (fileBytes (fileAt (plan H st #M) (es H st id fresh) M j)).length < 2 ^ 32 - 2 ^ 14 := by
  have hp := hs.2.2.2.2
  have l : pairsLen st.plan ≤ 47500000 := by
    rw [(Refine.Seed.Proof.layout _ hp).2.2.2.2.2.2]; obtain ⟨-, a, b, c, -⟩ := hp; unfold rowsOf; omega
  have sub : ∀ z ∈ present (parties st) (fileAt (plan H st #M) (es H st id fresh) M j), z.1 ∈ gone (es H st id fresh) M ∧
      z.2.1.length = 1568 := fun z hz => by
    have e := (mem_present.1 hz).2
    unfold fileAt at e
    split_ifs at e with c
    exact ⟨c, (congrArg (·.1.length) (Option.some.inj e)).symm.trans (h.laws.2.1 _ _ (long_valid hs h (mem_gone.1 c).1 hj))⟩
  have c : (present (parties st) (fileAt (plan H st #M) (es H st id fresh) M j)).length ≤ 42 := by
    rw [← List.length_map (f := (·.1)), ← List.toFinset_card_of_nodup (by
      rw [present_fst]; exact (parties_rises hs.2.1).nodup.filter _)]
    refine (card_le_card fun i hi => ?_).trans ((card_le hs h.short).2.2 (es H st id fresh))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    exact (sub z hz).1
  rw [fileBytes, flatMap_const _ _ (1568 + packedLen (pairsLen st.plan)) fun z hz => by
    rw [List.length_append, (sub z hz).2, packF_length, pairs_length hp]]
  refine (Nat.mul_le_mul (show _ ≤ 1568 + 71250001 by unfold packedLen; omega) c).trans_lt (by norm_num)

/-- The bodies and parts of the run are short. -/
theorem small {k : ℕ} (hk : k < 9) {j : F} (hj : j ∈ M) : (body H st M id fresh k j).length < 2 ^ 32 - 2 ^ 14 ∧
    ((pieces H st M id fresh k j).length = 0 ∨ (pieces H st M id fresh k j).length = st.n.val) ∧
    ∀ p ∈ pieces H st M id fresh k j, p.length < 2 ^ 30 := by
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
      exact part_small hs _ fun w hw => (congrArg List.length (parts_fst h.short.1 i j w hw)).trans
        (h.laws.2.1 _ _ (h.laws.1 _).2)
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (List.flatMap _ _).length < _
    rw [flatMap_const _ _ 49 fun i _ => by split <;> simp [bytesOf_length], rising_length, members_at h.short (by omega)]
    have := (card_le hs h.short).1
    omega
  · exact ⟨file_small hs h hj, .inl rfl, fun _ hp => by cases hp⟩
  · exact ⟨by show ([] : List ℕ).length < _; simp, .inl rfl, fun _ hp => by cases hp⟩
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (packF _).length < _
    rw [packF_length, coin_length]; decide
  · refine ⟨?_, .inr (List.length_map _ |>.trans parties_length), fun p hp' => ?_⟩
    · show (packF (shownList (_root_.Seed.Session.missing _ _) _)).length < _
      rw [missing_at h.short (by omega), packF_length, Params.shownList_length hs]
      have : 21 * rowsOf st.plan * #(gone (es H st id fresh) M) ≤ 21 * 2 ^ 21 * 42 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (rows_le hp)) ((card_le hs h.short).2.2 _)
      unfold packedLen; omega
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp'
      rw [dealers_at h.short (by omega)]; exact slice_small hs h _
  · refine ⟨?_, .inl rfl, fun _ hp => by cases hp⟩
    show (sliceBytes _ _).length < _
    rw [dealers_at h.short (by omega)]; exact (slice_small hs h _).trans (by norm_num)
  · exact ⟨by show (Log.bytesOf _).length < _; rw [bytesOf_length]; omega, .inl rfl, fun _ hp => by cases hp⟩

omit hs h in
variable (H st M id fresh) in
/-- The members and replies after k rounds. -/
structure Stage (signer : F → ext.SigningKey) (k : ℕ) (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop where
  reached : ∀ j ∈ M, Reached H st (π H st id fresh j) (σ H st M id fresh k j)
  holds : ∀ j ∈ M, Holds H st (π H st id fresh j) (σ H st M id fresh k j) (r j.val)
  length : bs.length = if k = 0 then 0 else st.n.val
  before : k ≠ 0 → ∀ j ∈ M, Reached H st (π H st id fresh j) (σ H st M id fresh (k - 1) j) ∧
    ∃ x, next H st (π H st id fresh j) (σ H st M id fresh (k - 1) j) x = some (σ H st M id fresh k j, y H st M id fresh (k - 1) j)
  replies : k ≠ 0 → ∀ j ∈ M, (Log.strings bs)[j.val - 1]? =
    reply H st (π H st id fresh j) (σ H st M id fresh k j) (id j.val).signing (signer j) (y H st M id fresh (k - 1) j)
  empty : ∀ a, ∀ b ∈ bs.val[a]?, ((a + 1 : ℕ) : F) ∉ M → b.val = []

variable {r : ℕ → session.Member} {bs : Slice (alloc.vec.Vec U8)} {k : ℕ}

/-- The reply of i is its post under a signature of the key of the step. -/
theorem Stage.signed (g : Stage H st M id fresh signer (k + 1) r bs) (hk : k < 9) {i : F} (hi : i ∈ M) (j : F) :
    let step := number (σ H st M id fresh (k + 1) j).last
    ∃ c, ∃ s ∈ H.sign (if step = 1 ∨ step = 10 then (id i.val).signing else signer i) Log.context (Log.bytesOf (Log.idOf H.toCalls
      (contextOf st (y H st M id fresh k j).1) i.val step (body H st M id fresh k i) (pieces H st M id fresh k i))) c,
      (Log.strings bs)[i.val - 1]? = some (Log.replyOf (Log.headOf H.toCalls step (body H st M id fresh k i)
        (pieces H st M id fresh k i)) s (pieces H st M id fresh k i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.signs k hk i hi)
  have e := (g.replies (by omega) i hi).trans hb
  obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 hb
  rw [last_at (k + 1) j, ← last_at (k + 1) i, ← context_at k hk j i, context_at k hk i i]
  exact ⟨_, s, hs', e⟩

theorem head_small (hk : k < 9) {i : F} (hi : i ∈ M) (step : ℕ) :
    (Log.headOf H.toCalls step (body H st M id fresh k i) (pieces H st M id fresh k i)).length < 2 ^ 32 := by
  obtain ⟨a, b, -⟩ := small hs h hk hi
  have := hs.2.1
  rw [Log.Proof.headOf_eq, List.length_append, List.length_append, Log.Proof.flat_length, List.length_map]
  simp only [List.length_cons, List.length_nil]
  omega

theorem Stage.fits (g : Stage H st M id fresh signer k r bs) (hk : k ≤ 9) (big : 2 ^ 63 ≤ Usize.max) :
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
  by_cases hi : ((a + 1 : ℕ) : F) ∈ M
  swap
  · show bs.val[a].val.length + 5 ≤ _
    rw [g.empty a _ (List.getElem?_eq_getElem ha) hi]; simp
  obtain ⟨c, s, h1, e⟩ := g.signed hs h (by omega) hi 0
  rw [ev, Nat.add_sub_cancel, Log.strings, List.getElem?_map, List.getElem?_eq_getElem ha, Option.map_some] at e
  have := congrArg List.length (Option.some.inj e)
  have h2 := h.laws.2.2.2.1 _ _ _ _ s h1
  have h3 := head_small hs h (k := k) (by omega) hi (number (σ H st M id fresh (k + 1) 0).last)
  obtain ⟨-, h4, h5⟩ := small hs h (k := k) (by omega) hi
  have h6 := frames_length _ (2 ^ 30) fun p hp => (h5 p hp).le
  simp only [nats_length, Log.replyOf, List.length_append, Log.frame, List.length_cons, List.length_nil] at this
  have h7 : (pieces H st M id fresh k (a + 1 : ℕ)).length * (2 ^ 30 + 4) ≤ 128 * (2 ^ 30 + 4) := Nat.mul_le_mul_right _ (by omega)
  show bs.val[a].val.length + 5 ≤ _
  omega

/-- What reader j reads of the delivery: the post of each party and no other, with no clash. -/
theorem Stage.reads (g : Stage H st M id fresh signer (k + 1) r bs) (hk : k < 9) {j : F} (hj : j ∈ M) {keys : setup.Keyring}
    (hkeys : ∀ i ∈ M, ∀ c m r, ∀ s ∈ H.sign (if number (σ H st M id fresh (k + 1) j).last = 1 ∨
      number (σ H st M id fresh (k + 1) j).last = 10 then (id i.val).signing else signer i) c m r,
      Log.signedBy H.toCalls keys i.val c m s) :
    let d := Log.delivered (Log.strings bs) j.val
    (∀ run i a, ¬ Log.Clash H.toCalls run i d a) ∧ ∃ ps ∈ Log.posts H.toCalls st.n.val keys (contextOf st (y H st M id fresh k j).1)
      (number (σ H st M id fresh (k + 1) j).last) j.val d, (∀ i ∉ M, Log.inbox d ps i = none) ∧ ∀ i ∈ M,
      ∃ a c, ∃ s ∈ H.sign (if number (σ H st M id fresh (k + 1) j).last = 1 ∨ number (σ H st M id fresh (k + 1) j).last = 10
        then (id i.val).signing else signer i) Log.context (Log.bytesOf a) c, Log.inbox d ps i =
        some ⟨a, (pieces H st M id fresh k i).map H.part, body H st M id fresh k i, s, (pieces H st M id fresh k i)[j.val - 1]?, false⟩ := by
  intro d
  have hn := hs.2.1
  obtain ⟨j1, j2⟩ := (mem_committee hn).1 (h.short.1 hj)
  have hl : (Log.strings bs).length ≤ st.n.val := by rw [Log.strings, List.length_map]; exact (g.length.trans (if_neg (by omega))).le
  have hb : ∀ b ∈ Log.strings bs, ∀ x ∈ b, x < 256 := fun b hb => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hb; exact nats_lt _
  obtain ⟨hd, es, he, hes⟩ := Log.Proof.delivered_framed (r := j.val) (by omega : st.n.val < 256) hl hb rfl
  refine ⟨?_, ?_⟩
  · rintro run i a ⟨es', he', x, hx, z, hz, e1, e2, ne, -⟩
    obtain rfl := Option.some.inj (he.symm.trans he')
    have hnd : (es.map (·.sender)).Nodup := by simpa [← hes, Function.comp_def] using Log.Proof.passed_senders (Log.strings bs) j.val
    exact ne (by rw [List.inj_on_of_nodup_map hnd hx hz (e1.trans e2.symm)])
  obtain ⟨ps, hp, trip⟩ := Log.Proof.round_trip H.toCalls st.n.val keys (contextOf st (y H st M id fresh k j).1)
    (number (σ H st M id fresh (k + 1) j).last) j.val (Log.strings bs) (by omega) hl j1 j2 hb
  refine ⟨ps, hp, fun i hi => Option.eq_none_iff_forall_not_mem.2 fun m hm => hi ?_, fun i hi => ?_⟩
  · obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨en, hen, u, hu, eu⟩ := (Log.Proof.marks _ _ _ _ _ _ _ es he ps hp).2.2.2 w (List.mem_of_find?_eq_some hw)
    obtain ⟨a, b, ea, eb⟩ := Log.Proof.mem_passed.1 (hes ▸ List.mem_map_of_mem hen)
    obtain ⟨z, hz, ez⟩ := Option.map_eq_some_iff.1 eb
    have es' : w.sender = a + 1 := (congrArg (·.sender) eu).trans ((Log.Proof.accept_some hd hu).1.trans (congrArg (·.1) ez).symm)
    have ei : ((a + 1 : ℕ) : F) = i := by simpa [es'] using List.find?_some hw
    by_contra c
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans ea)
    rw [g.empty a v hv (ei ▸ c)] at hz
    simp [Log.pieces, Log.fieldAt, nats] at hz
  obtain ⟨i1, i2⟩ := (mem_committee hn).1 (h.short.1 hi)
  obtain ⟨c, s, h1, e⟩ := g.signed hs h hk hi j
  obtain ⟨-, h4, h5⟩ := small hs h hk hi
  have := trip (i.val - 1) _ s _ e h4 (head_small hs h hk hi _)
    ((h.laws.2.2.2.1 _ _ _ _ s h1).trans (by norm_num)) (fun p hp => (h5 p hp).trans (by norm_num))
    (by rw [Nat.sub_add_cancel i1]; exact hkeys i hi _ _ _ s h1)
  rw [Nat.sub_add_cancel i1, cast_val] at this
  exact ⟨_, c, s, h1, this⟩

omit hs h in
theorem holds_context (g : Stage H st M id fresh signer (k + 1) r bs) (hk : k < 9) {j : F} (hj : j ∈ M) :
    dig (r j.val).context = contextOf st (y H st M id fresh k j).1 := by
  rw [(g.holds j hj).2.2.1, planOf, context_eq _ #M, ← env_eq, context_at k hk j j]

/-- The ring under which a member reads the posts of a step accepts their signatures. -/
theorem Stage.ring (g : Stage H st M id fresh signer (k + 1) r bs) (hk : k < 8) {j : F} (hj : j ∈ M) :
    ∀ i ∈ M, ∀ c m x, ∀ s ∈ H.sign (if number (σ H st M id fresh (k + 1) j).last = 1 ∨
      number (σ H st M id fresh (k + 1) j).last = 10 then (id i.val).signing else signer i) c m x,
      Log.signedBy H.toCalls (if number (σ H st M id fresh (k + 1) j).last = 1 then st.keys else (r j.val).keys) i.val c m s := by
  intro i hi c m x s hs'
  obtain rfl | k0 := Nat.eq_zero_or_pos k
  · exact (h.lasting i hi c m x s hs').2
  have n1 : number (σ H st M id fresh (k + 1) j).last ≠ 1 := by rw [number_at]; split_ifs <;> omega
  have n2 : number (σ H st M id fresh (k + 1) j).last ≠ 10 := by rw [number_at]; split_ifs <;> omega
  rw [if_neg (not_or.2 ⟨n1, n2⟩)] at hs'
  have : Nonempty mldsa.verify.PublicKey := ⟨(h.phase i hi).choose⟩
  choose! v hv using h.phase
  obtain ⟨r1, r2⟩ := (g.holds j hj).2.2.2.2.2.2.2.2.1
  rw [members_at h.short (by omega), present_total _ _ v fun a ha => by
    rw [joins_at, if_neg (by omega), joins, on_pos _ (mem_rising.1 ha), Option.bind_some,
      (vk_eq hs h (mem_rising.1 ha)).1]
    exact (hv a (mem_rising.1 ha)).1, List.map_map] at r1 r2
  rw [if_neg n1, lookup r1 r2 (mem_rising.2 hi)]
  exact (hv i hi).2 c m x s hs'

/-- A member reads the posts of the round before. -/
theorem Stage.gets (g : Stage H st M id fresh signer k r bs) (hk : k < 9) {j : F} (hj : j ∈ M) :
    let d := Log.delivered (Log.strings bs) j.val
    ¬ Clashes H st (π H st id fresh j) (σ H st M id fresh k j) (r j.val) d ∧
    ∃ x ∈ delivered H st (π H st id fresh j) (σ H st M id fresh k j) (r j.val) d, k ≠ 0 →
      Gets M (y H st M id fresh (k - 1)) j (inboxOf H st (π H st id fresh j) (σ H st M id fresh k j) x) := by
  intro d
  obtain _ | k := k
  · exact ⟨fun c => by have := c.1; rw [number_at] at this; simp at this, _, rfl, fun c => absurd rfl c⟩
  obtain ⟨clash, ps, hp, off, got⟩ := g.reads hs h (by omega) hj (g.ring hs h (by omega) hj)
  refine ⟨fun ⟨_, _, _, _, _, _, _, c⟩ => clash _ _ _ c, Log.inbox d ps, ?_, fun _ => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [delivered, if_neg (show _ ≠ 0 by rw [number_at]; split_ifs <;> omega), holds_context g (by omega) hj]
    exact Option.mem_map_of_mem _ hp
  · rw [inboxOf, off i hi]; rfl
  · obtain ⟨a, c, s, -, e⟩ := got i hi
    obtain ⟨b1, x, b2⟩ := g.before (by omega) i hi
    obtain ⟨z, hz, z1, z2, z3⟩ := reads_back H st _ _ _ _ _ x _ _ _ a s h.laws (h.ready i hi) (h.ready j hj)
      (by rw [h.keys i hi]; rfl) b1 b2 (g.reached j hj) (by rw [last_at, last_at])
      (by rw [joins_at, joins_at]) (by rw [counted_at, counted_at])
    simp only [proc, cast_val] at hz z2 z3
    refine ⟨z.2.1, by rw [inboxOf, e, Option.bind_some]; exact hz.trans (by rw [← z1, ← z2]), fun ne some => z3
      (fun c => ne (ZMod.val_injective 3329 c).symm) ?_⟩
    obtain rfl | k0 := Nat.eq_zero_or_pos k
    · cases some
    · exact (members_at h.short (by omega) i i).ge hj

variable [varve.Ext] (hH : CallsAre H)
include hH
/-- The replies of the members are whole. -/
theorem Stage.whole (g : Stage H st M id fresh signer (k + 1) r bs) (hk : k < 9) {i : F} (hi : i ∈ M) :
    ∀ b ∈ bs.val[i.val - 1]?, log.whole b.slice = ok true := by
  intro v hv
  have hn := hs.2.1
  obtain ⟨c, s, h1, e⟩ := g.signed hs h hk hi 0
  rw [Log.strings, List.getElem?_map, show bs.val[i.val - 1]? = some v from hv, Option.map_some] at e
  obtain ⟨-, h4, h5⟩ := small hs h hk hi
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Log.Proof.coordinator.1 H.toCalls hH.1 v.slice)
  rw [ez, hz.2 ⟨_, s, _, (show nats v.slice.val = _ from Option.some.inj e) ▸ (Log.Proof.whole_means H.toCalls).1 _ _ s _
    (by omega) (head_small hs h hk hi _) ((h.laws.2.2.2.1 _ _ _ _ s h1).trans (by norm_num))
    fun p hp => (h5 p hp).trans (by norm_num)⟩]

/-- One round of the code. -/
theorem Stage.turn (g : Stage H st M id fresh signer k r bs) (hk : k < 9) :
    ∃ r' bs', Turn st M id r bs r' bs' ∧ Stage H st M id fresh signer (k + 1) r' bs' := by
  suffices ∃ r' bs', (bs'.length = st.n.val ∧ ∀ j, In st M j → ∃ d, ∃ b ∈ bs'.val[j.val - 1]?, log.deliver bs j = ok d ∧
      session.Member.step (r j.val) st (id j.val) d.slice = ok (.Ok b, r' j.val)) ∧
      Stage H st M id fresh signer (k + 1) r' bs' by
    obtain ⟨r', bs', t, g'⟩ := this
    refine ⟨r', bs', ⟨t.1, fun j hj c => ?_, fun j hj => ?_⟩, g'⟩
    · have l : j.val - 1 < bs'.val.length := by have := t.1; have := hj.1; have := hj.2; simp only [Slice.length] at *; omega
      exact ⟨_, List.getElem?_eq_getElem l, g'.empty _ _ (List.getElem?_eq_getElem l) (by rwa [Nat.sub_add_cancel hj.1])⟩
    · obtain ⟨d, b, hb, e⟩ := t.2 j hj
      exact ⟨d, b, hb, g'.whole hs h hH hk hj.2 b (by rwa [(of_iff hs hH hj.1).2]), e⟩
  have hn := hs.2.1
  have one : ∀ a : ℕ, ∃ b : alloc.vec.Vec U8, ∃ r', ((a : F) ∉ M → b.val = []) ∧ ((a : F) ∈ M → a < 3329 → (∀ (j : U16) d, j.val = a → log.deliver bs j = ok d →
      session.Member.step (r a) st (id a) d.slice = ok (.Ok b, r')) ∧
      Holds H st (π H st id fresh a) (σ H st M id fresh (k + 1) a) r' ∧
      some (octets b) = reply H st (π H st id fresh a) (σ H st M id fresh (k + 1) a) (id a).signing (signer a) (y H st M id fresh k a) ∧
      ∃ x, next H st (π H st id fresh a) (σ H st M id fresh k a) x = some (σ H st M id fresh (k + 1) a, y H st M id fresh k a)) := by
    intro a
    by_cases ha : (a : F) ∈ M ∧ a < 3329
    swap
    · exact ⟨alloc.vec.Vec.new _, r 0, fun _ => rfl, fun a1 a2 => absurd ⟨a1, a2⟩ ha⟩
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
    refine ⟨v, r', fun c => absurd ha.1 c, fun _ _ => ⟨fun j d' ej e' => ?_, h1, by rw [← ev] at hb ⊢; simpa only [cast_val] using hb.symm, x, en⟩⟩
    obtain rfl : j = ⟨BitVec.ofNat 16 a⟩ := UScalar.eq_of_val_eq (ej.trans ea.symm)
    obtain rfl : d' = d := ((spec_ok (p := (· = d)) _).1 (e' ▸ ed ▸ (spec_ok (p := (· = d)) d).2 rfl))
    exact eo
  choose B R hE hB using one
  have big := usize_big
  have atj : ∀ j ∈ M, ((j.val : ℕ) : F) ∈ M ∧ j.val < 3329 := fun j hj => ⟨by rwa [cast_val], j.val_lt⟩
  have get : ∀ a, 1 ≤ a → a ≤ st.n.val → ((List.range' 1 st.n.val).map B)[a - 1]? = some (B a) := fun a a1 a2 => by
    rw [List.getElem?_map, List.getElem?_range' (by omega), Option.map_some]; congr; omega
  refine ⟨R, .from ((List.range' 1 st.n.val).map B) (by simp; omega), ⟨by simp, fun j hj => ?_⟩, fun j hj => ?_,
    fun j hj => ?_, by simp, fun _ j hj => ?_, fun _ j hj => ?_, fun a b hb c => ?_⟩
  · obtain ⟨hj, p⟩ := hj
    have e := (of_iff hs hH hj).2
    obtain ⟨f1, f2⟩ := g.fits hs h hk.le (h.ready _ p).1
    obtain ⟨d, ed, -⟩ := spec_imp_exists (Log.Proof.deliver_spec bs j f1 f2)
    exact ⟨d, B j.val, by simpa using get _ hj.1 hj.2, ed, (hB j.val p (e ▸ (pt j).val_lt)).1 j d rfl ed⟩
  · obtain ⟨x, e⟩ := (hB _ (atj j hj).1 (atj j hj).2).2.2.2
    rw [cast_val] at e
    exact .step x (g.reached j hj) e
  · simpa only [cast_val] using (hB _ (atj j hj).1 (atj j hj).2).2.1
  · exact ⟨g.reached j hj, by simpa only [cast_val, Nat.add_sub_cancel] using (hB _ (atj j hj).1 (atj j hj).2).2.2.2⟩
  · obtain ⟨j1, j2⟩ := (mem_committee hn).1 (h.short.1 hj)
    have := (hB _ (atj j hj).1 (atj j hj).2).2.2.1
    rw [cast_val] at this
    rw [Log.strings, List.getElem?_map, show (Slice.from _ _).val = (List.range' 1 st.n.val).map B by simp, get _ j1 j2]
    exact this
  · have hb : ((List.range' 1 st.n.val).map B)[a]? = some b := by simpa using hb
    have l : a < st.n.val := by simpa using (List.getElem?_eq_some_iff.1 hb).1
    rw [← Option.some.inj ((get (a + 1) (by omega) l).symm.trans hb)]
    exact hE _ c

/-- The end: each member finishes with the table of the run. -/
theorem Stage.done (g : Stage H st M id fresh signer 9 r bs) : Done st M r bs := by
  have hn := hs.2.1
  have sub : (final (plan H st #M) (es H st id fresh) M).dealers ⊆ party st ∧
      (final (plan H st #M) (es H st id fresh) M).listed ⊆ party st := ⟨dom_sub _, dom_sub _⟩
  obtain ⟨root, hroot⟩ : ∃ a, dig a = (plan H st #M).root (final (plan H st #M) (es H st id fresh) M) :=
    ⟨_, Refine.Seed.Proof.Games.dig_digArr _⟩
  refine ⟨root, fun j ⟨hj, p⟩ => ?_⟩
  have e := (of_iff hs hH hj).2
  have rd := h.ready _ p
  obtain ⟨f1, f2⟩ := g.fits hs h le_rfl rd.1
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (Log.Proof.deliver_spec bs j f1 f2)
  have n10 : number (σ H st M id fresh (8 + 1) (pt j)).last = 10 := by rw [number_at]; rfl
  obtain ⟨-, ps, hp, -, got⟩ := g.reads hs h (k := 8) (by omega) p (keys := st.keys) fun i hi c m x s a => by
    rw [n10, if_pos (.inr rfl)] at a; exact (h.lasting i hi c m x s a).2
  rw [n10, e, ← hd] at hp got
  obtain ⟨⟨o, r'⟩, eo, ho⟩ := spec_imp_exists (Session.Proof.finish H st _ _ _ _ d.slice hH rd (g.reached _ p) (g.holds _ p))
  obtain ⟨z, -, hz, wz⟩ := spec_imp_exists (Log.Proof.read_spec H.toCalls st.n st.keys st.sid 10#u8 j d.slice hH.1 rd.2.2.1
    (by omega))
  replace hp : Log.posts H.toCalls st.n.val st.keys (dig st.sid) 10 j.val (nats d.slice.val) = some ps := hp
  rw [if_pos (show 1 ≤ j.val ∧ j.val ≤ st.n.val from hj), show (10#u8 : U8).val = 10 from rfl, hp] at hz
  rcases z with z | _ <;> cases hz
  rw [show (σ H st M id fresh 9 (pt j)).table = some (final _ _ _) from rfl] at ho
  simp only [show (π H st id fresh (pt j)).me = j.val from e, hp, planOf, dealers_at h.short (show 4 ≤ 9 by omega)] at ho
  rw [if_neg (not_lt.2 ?_)] at ho
  · obtain ⟨x, eo', t1, -, -, pr⟩ := ho
    cases eo'
    obtain ⟨t, ht, tis⟩ : ∃ x ∈ (r (pt j).val).table, TableIs H (final (plan H st #M) (es H st id fresh) M) x :=
      (g.holds _ p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain rfl : x.table = t := Option.some.inj (t1.trans ht)
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (root_is hH hs #M tis sub.1 sub.2)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Ends.certified_spec hH hs rd.2.2.1 root x.proof.slice)
    exact ⟨d, x, _, ed, e ▸ eo, dig_inj (ha.trans hroot.symm) ▸ ea, hc.2 (hroot ▸ pr) ▸ ec⟩
  · refine h.short.2.1.trans ?_
    rw [← List.length_map (f := fun q => (q.sender : F))]
    refine (card_le_card fun i hi => List.mem_toFinset.2 ?_).trans (List.toFinset_card_le _)
    obtain ⟨a, c, s, hs', ei⟩ := got i hi
    rw [if_pos (.inr rfl)] at hs'
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.1 ei
    have mem := List.mem_of_find?_eq_some hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
    simp only [Log.Message.mk.injEq] at eq
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, decide_eq_true ⟨eq.2.1, ?_, eq.2.2.1⟩⟩, by simpa using List.find?_some hq⟩
    have l := congrArg List.length eq.2.2.2.1
    rw [(h.lasting i hi _ _ _ s hs').1] at l
    exact (span_length (wz z rfl w hw).2.1).symm.trans ((congrArg List.length (span_eq _ _).symm).trans l)

/-- A smooth run of the code goes through its nine rounds. -/
theorem stages : ∃ r bs, Ran st M id fresh 9 r bs ∧ Stage H st M id fresh signer 9 r bs := by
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
  have all : ∀ k ≤ 9, ∃ r bs, Ran st M id fresh k r bs ∧ Stage H st M id fresh signer k r bs := fun k hk => by
    induction k with
    | zero =>
      refine ⟨r0, (alloc.vec.Vec.new _).slice, .start rfl fun j hj => (h0 _ j rfl (hj.1.2.trans hn)).1,
        fun _ _ => .start, fun j hj => ?_, rfl, fun c => absurd rfl c, fun c => absurd rfl c, fun a b hb => by cases hb⟩
      have := ((mem_committee hn).1 (h.short.1 hj)).2
      exact (h0 j.val ⟨BitVec.ofNat 16 j.val⟩ (by show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega)
        (by omega)).2
    | succ k ih =>
      obtain ⟨r, bs, a, g⟩ := ih (by omega)
      obtain ⟨r', bs', t, g'⟩ := g.turn hs h hH (by omega)
      exact ⟨r', bs', a.turn t, g'⟩
  exact all 9 le_rfl

end Refine.Seed.Witness.Absent
