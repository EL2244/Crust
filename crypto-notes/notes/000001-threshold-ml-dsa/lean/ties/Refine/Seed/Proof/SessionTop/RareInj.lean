import Refine.Seed.Proof.SessionTop.RareCells

/-! # The cell of a head names the head and its body -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}

open Refine.Seed.Session.Proof (mem_rising rising_length rising_rises mem_parties mem_committee dom_sub list_pairsOf)
open _root_.Seed.Session (missing)

theorem ofBlock_toBlock {n : ℕ} {l : List ℕ} (hb : ∀ y ∈ l, y < 256) (hl : l.length = n) : ofBlock (toBlock n l) = l := by
  subst hl
  refine List.ext_getElem (by simp [ofBlock]) fun i _ h => ?_
  simp only [ofBlock, toBlock, List.getElem_ofFn, Fin.val_ofNat]
  rw [List.getD_eq_getElem _ _ h]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h))

/-- A cell of the table names context, sender and head. -/
theorem tabCell_inj {c c' : Dig} {j j' : ℕ} {u v : List ℕ} (hu : ∀ y ∈ u, y < 256) (hv : ∀ y ∈ v, y < 256)
    {a : Cell st G} (eu : tabCell c j u = some a) (ev : tabCell c' j' v = some a) :
    c = c' ∧ j % 256 = j' % 256 ∧ u = v := by
  unfold tabCell at eu ev
  split_ifs at eu ev
  have e := Sum.inr.inj (Option.some.inj (eu.trans ev.symm))
  refine ⟨congrArg (·.1) e, congrArg (·.2.1.val) e, ?_⟩
  have := congrArg (fun y : Dig × Fin 256 × Head => ofBlock y.2.2.2) e
  dsimp only at this
  rwa [ofBlock_toBlock hu rfl, ofBlock_toBlock hv rfl] at this

theorem unpackF_inj {u v : List ℕ} (hu : ∀ y ∈ u, y < 256) (hv : ∀ y ∈ v, y < 256) {n : ℕ} {l : List F}
    (eu : unpackF u n = some l) (ev : unpackF v n = some l) : u = v := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 eu
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 ev
  obtain ⟨a1, -, a3⟩ := Refine.Seed.Proof.unpack12_some hu ha
  obtain ⟨b1, -, b3⟩ := Refine.Seed.Proof.unpack12_some hv hb
  have back {a : List ℕ} (h : ∀ x ∈ a, x < 3329) : (a.map (Nat.cast : ℕ → F)).map ZMod.val = a := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => ZMod.val_cast_of_lt (h x hx)).trans (List.map_id _)
  rw [← a1, ← b1, ← back a3, ← e, back b3]
theorem unpackF_length {u : List ℕ} {n : ℕ} {l : List F} (e : unpackF u n = some l) : l.length = n := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [List.length_map, (Refine.Seed.Session.Proof.unpack12_lt ha).2.1]

/-- The places of a response are distinct, whether or not the dealer is a member. -/
theorem places_nodup {f : ℕ} {M : Finset F} (h0 : 0 ∉ M) (hf : f < M.card) (i : F) : (0 :: following f M i).Nodup := by
  have hl := rising_length M
  have lt (k : ℕ) : k % (rising M).length < (rising M).length := Nat.mod_lt _ (by omega)
  refine List.nodup_cons.2 ⟨fun h => ?_, List.Nodup.map_on (fun k hk l hl' e => ?_) List.nodup_range⟩
  · obtain ⟨k, -, e⟩ := List.mem_map.1 h
    rw [List.getD_eq_getElem _ _ (lt _)] at e
    exact h0 (e ▸ mem_rising.1 (List.getElem_mem (lt _)))
  · rw [List.getD_eq_getElem _ _ (lt _), List.getD_eq_getElem _ _ (lt _)] at e
    have e' := (List.Nodup.getElem_inj_iff (rising_rises M).nodup).1 e
    have := List.mem_range.1 hk
    have := List.mem_range.1 hl'
    rw [Nat.add_assoc, Nat.add_assoc] at e'
    have e'' : k + 1 ≡ l + 1 [MOD (rising M).length] := Nat.ModEq.add_left_cancel' _ e'
    have := Nat.ModEq.eq_of_lt_of_lt e'' (by omega) (by omega)
    omega

theorem chunks_ext {e : ℕ} : ∀ (c : ℕ) {u v : List ℕ}, u.length = e * c → v.length = e * c →
    (∀ k < c, (u.drop (e * k)).take e = (v.drop (e * k)).take e) → u = v
  | 0, u, v, hu, hv, _ => by rw [List.length_eq_zero_iff.1 hu, List.length_eq_zero_iff.1 hv]
  | c + 1, u, v, hu, hv, h => by
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.mul_zero, List.drop_zero, List.drop_zero] at h0
    rw [← List.take_append_drop e u, ← List.take_append_drop e v, h0, chunks_ext (e := e) c (u := u.drop e) (v := v.drop e)
      (by rw [List.length_drop, hu, Nat.mul_succ]; omega) (by rw [List.length_drop, hv, Nat.mul_succ]; omega)
      fun k hk => by
        have := h (k + 1) (by omega)
        rwa [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← List.drop_drop] at this]

/-! ## Dealings and files from bytes -/
variable (st) in
def dealBody (nil : Dig) (M : Finset F) (i : F) (ps : List Dig) (b : List ℕ) : Option (Dealing (F := F) (types st)) :=
  if ps.length = st.n.val then (unpackF b ((st.f.val + 1) * 36)).map fun l =>
    (fun j => if j ∈ parties st then ps.getD (j.val - 1) nil else nil, fun y c =>
      if y ∈ 0 :: following st.f.val M i then l.getD (36 * (0 :: following st.f.val M i).idxOf y + c.val) 0 else 0)
  else none
variable (st) in
def valuesAt (b : List ℕ) (k : ℕ) : Option (List F) :=
  unpackF ((b.drop ((1568 + packedLen (pairsLen st.plan)) * k + 1568)).take
    (1568 + packedLen (pairsLen st.plan) - 1568)) (pairsLen st.plan)
variable (st) in
def fileBody (X : Finset F) (ps : List Dig) (b : List ℕ) : Option (File (model st) (types st)) :=
  if ps = [] ∧ b = [] then some fun _ => none
  else if ps = [] ∧ b.length = (1568 + packedLen (pairsLen st.plan)) * X.card ∧ ∀ k < X.card, (valuesAt st b k).isSome then
    some fun j => if j ∈ X then some ((b.drop ((1568 + packedLen (pairsLen st.plan)) * (rising X).idxOf j)).take 1568,
      pairsOf st ((valuesAt st b ((rising X).idxOf j)).getD [])) else none
  else none

theorem bodyOf_deal {H : Calls} {π : Process} {r : Member (model st) (types st)} (hl : r.last = some .deal) (i : F)
    (s : Log.Message) : (bodyOf H st π r i s).map (·.1) =
      (dealBody st (H.part []) (dom (p := model st) () r.joins) i s.parts s.body).map .deal := by
  unfold bodyOf dealBody
  rw [hl]
  dsimp only
  split_ifs
  · rw [Option.map_map, Option.map_map]; rfl
  · rfl
theorem bodyOf_file {H : Calls} {π : Process} {r : Member (model st) (types st)} (hl : r.last = some .file) (i : F)
    (s : Log.Message) : (bodyOf H st π r i s).map (·.1) =
      (fileBody st (missing (env H st π) r) s.parts s.body).map .file := by
  unfold bodyOf fileBody valuesAt
  rw [hl]
  dsimp only
  split_ifs <;> rfl

theorem dealBody_inj (hs : SetupOk st) {nil : Dig} {M : Finset F} (h0 : 0 ∉ M) (hf : st.f.val < M.card) {i : F}
    {ps qs : List Dig} {u v : List ℕ} (hu : ∀ y ∈ u, y < 256) (hv : ∀ y ∈ v, y < 256) {d}
    (eu : dealBody st nil M i ps u = some d) (ev : dealBody st nil M i qs v = some d) : ps = qs ∧ u = v := by
  unfold dealBody at eu ev
  split_ifs at eu ev with c1 c2
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 eu
  obtain ⟨l', hl', e⟩ := Option.map_eq_some_iff.1 ev
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hn := hs.2.1
  refine ⟨List.ext_getElem (c1.trans c2.symm) fun k h h' => ?_, ?_⟩
  · have hk : ((k + 1 : ℕ) : F).val = k + 1 := ZMod.val_cast_of_lt (by omega)
    have hp : ((k + 1 : ℕ) : F) ∈ parties st := (mem_parties hn).2 ((mem_committee hn).2 (by omega))
    have := congrFun e1 ((k + 1 : ℕ) : F)
    rw [if_pos hp, if_pos hp, hk, Nat.add_sub_cancel, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h'] at this
    exact this.symm
  · have nd := places_nodup h0 hf i
    have ln : (0 :: following st.f.val M i).length = st.f.val + 1 := by simp [following]
    generalize 0 :: following st.f.val M i = xs at e2 nd ln
    have a := unpackF_length hl
    have a' := unpackF_length hl'
    obtain rfl : l' = l := List.ext_getElem (a'.trans a.symm) fun k h h' => by
      have hk : k / 36 < xs.length := by omega
      have := congrFun (congrFun e2 xs[k / 36]) ⟨k % 36, Nat.mod_lt _ (by omega)⟩
      rw [if_pos (List.getElem_mem hk), if_pos (List.getElem_mem hk), nd.idxOf_getElem _ hk] at this
      dsimp only at this
      rwa [show 36 * (k / 36) + k % 36 = k by omega, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h'] at this
    exact unpackF_inj hu hv hl hl'

theorem fileBody_inj (hs : SetupOk st) {X : Finset F} {ps qs : List Dig} {u v : List ℕ} (hu : ∀ y ∈ u, y < 256)
    (hv : ∀ y ∈ v, y < 256) {x y} (eu : fileBody st X ps u = some x) (ev : fileBody st X qs v = some y)
    (e : fileUp (G := G) x = fileUp y) : ps = qs ∧ u = v := by
  have empty {X : Finset F} (h : ∀ j, j ∉ X) : X.card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem h)
  unfold fileBody at eu ev
  split_ifs at eu ev with c1 c2 c3 c4 c5 c6 <;> obtain rfl := Option.some.inj eu <;> obtain rfl := Option.some.inj ev
  · exact ⟨c1.1.trans c2.1.symm, c1.2.trans c2.2.symm⟩
  · refine ⟨c1.1.trans c3.1.symm, c1.2.trans (List.length_eq_zero_iff.1 ?_).symm⟩
    rw [c3.2.1, empty fun j hj => by have := congrFun e j; simp [fileUp, hj] at this, Nat.mul_zero]
  · refine ⟨c4.1.trans c5.1.symm, (List.length_eq_zero_iff.1 ?_).trans c5.2.symm⟩
    rw [c4.2.1, empty fun j hj => by have := congrFun e j; simp [fileUp, hj] at this, Nat.mul_zero]
  refine ⟨c4.1.trans c6.1.symm, chunks_ext X.card c4.2.1 c6.2.1 fun k hk => ?_⟩
  have hk' : k < (rising X).length := by rwa [rising_length]
  have hj := mem_rising.1 (List.getElem_mem hk')
  have := congrFun e (rising X)[k]
  simp only [fileUp, if_pos hj, (rising_rises X).nodup.idxOf_getElem _ hk', Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at this
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (c4.2.2 k hk)
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (c6.2.2 k hk)
  obtain ⟨e1, e2⟩ := this
  rw [hl, hl', Option.getD_some, Option.getD_some] at e2
  have a := unpackF_length hl
  have a' := unpackF_length hl'
  have e3 := congrArg pairsList e2
  rw [list_pairsOf hs.2.2.2.2 _ a.ge, list_pairsOf hs.2.2.2.2 _ a'.ge, List.take_of_length_le a.le,
    List.take_of_length_le a'.le] at e3
  subst e3
  have sub {u : List ℕ} (hu : ∀ y ∈ u, y < 256) (a b : ℕ) : ∀ y ∈ (u.drop a).take b, y < 256 :=
    fun y hy => hu y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have e4 := unpackF_inj (sub hu _ _) (sub hv _ _) hl hl'
  have len {u : List ℕ} (h : u.length = (1568 + packedLen (pairsLen st.plan)) * X.card) :
      ((u.drop ((1568 + packedLen (pairsLen st.plan)) * k)).take 1568).length = 1568 := by
    have := Nat.mul_le_mul_left (1568 + packedLen (pairsLen st.plan)) (show k + 1 ≤ X.card from hk)
    rw [Nat.mul_succ] at this
    rw [List.length_take, List.length_drop, h]
    omega
  rw [ctOf, ctOf, if_pos (len c4.2.1), if_pos (len c6.2.1)] at e1
  have e5 := congrArg ofBlock (Option.some.inj e1)
  rw [ofBlock_toBlock (sub hu _ _) (len c4.2.1), ofBlock_toBlock (sub hv _ _) (len c6.2.1)] at e5
  rw [Nat.add_sub_cancel_left, ← List.drop_drop, ← List.drop_drop] at e4
  rw [List.take_add, List.take_add, e5, e4]

theorem dom_down (m : Member (model st) (τ st G)) :
    dom (p := model st) () (joinsDown vk m.joins) = dom (p := model st) () m.joins :=
  Finset.filter_congr fun j _ => by rw [joinsDown, Option.isSome_map]

/-- The input of the game's digest that a head holds, written out. -/
theorem postIn_eq (m : Member (model st) (τ st G)) (c : Dig) (j : ℕ) (head : List ℕ) : postIn vk z m c j head =
    if 2 + 48 * head.getD 1 0 ≤ head.length ∧ head.getD 0 0 = 2 then
      (dealBody st (absent z) (dom (p := model st) () m.joins) j (Log.digestsIn head (head.getD 1 0))
        (head.drop (2 + 48 * head.getD 1 0))).map fun d => .id c j (turn z (dom (p := model st) () m.joins) j d.1, d.2)
    else if 2 + 48 * head.getD 1 0 ≤ head.length ∧ head.getD 0 0 = 5 then
      (fileBody st (missing (env G.base st ⟨0, 0, 0⟩) (down vk z m)) (Log.digestsIn head (head.getD 1 0))
        (head.drop (2 + 48 * head.getD 1 0))).map fun x => .fileId c j (fileUp (G := G) x)
    else none := by
  unfold postIn
  dsimp only
  split_ifs
  · rw [show ∀ o : Option (Body (model st) (types st) × _), o.map (fun y => bodyUp vk z (dom (p := model st) () m.joins) j y.1) =
      (o.map (·.1)).map (bodyUp vk z (dom (p := model st) () m.joins) j) from fun o => by cases o <;> rfl,
      bodyOf_deal rfl]
    rw [← dom_down (vk := vk) m]
    exact match dealBody st (absent z) (dom (p := model st) () (joinsDown vk m.joins)) j
      (Log.digestsIn head (head.getD 1 0)) (head.drop (2 + 48 * head.getD 1 0)) with | none => rfl | some _ => rfl
  · rw [show ∀ o : Option (Body (model st) (types st) × _), o.map (fun y => bodyUp vk z (dom (p := model st) () m.joins) j y.1) =
      (o.map (·.1)).map (bodyUp vk z (dom (p := model st) () m.joins) j) from fun o => by cases o <;> rfl,
      bodyOf_file rfl]
    exact match fileBody st (missing (env G.base st ⟨0, 0, 0⟩) (down vk z m))
      (Log.digestsIn head (head.getD 1 0)) (head.drop (2 + 48 * head.getD 1 0)) with | none => rfl | some _ => rfl
  · rfl

theorem turn_inj {M : Finset F} {i : F} {d d' : F → Dig} (e : turn z M i d = turn z M i d') : d = d' :=
  funext fun j => by
    have := congrFun e j
    unfold turn at this
    split_ifs at this
    · exact (Equiv.swap _ _).injective this
    · exact this

/-- Two heads of bytes with one cell are one head, once more than f members have joined. -/
theorem postCell_inj (hs : SetupOk st) {m : Member (model st) (τ st G)} (hm : Good G m) (h2 : 2 ≤ number m.last)
    {c : Dig} {j : ℕ} {u v : List ℕ} (hu : ∀ y ∈ u, y < 256) (hv : ∀ y ∈ v, y < 256) {a : Cell st G}
    (eu : postCell vk z m c j u = some a) (ev : postCell vk z m c j v = some a) : u = v := by
  have inr {w : List ℕ} {b} (e : tabCell (st := st) (G := G) c j w = some (.inl b)) : False := by
    unfold tabCell at e
    split_ifs at e
    cases e
  unfold postCell at eu ev
  rcases e1 : postIn vk z m c j u with _ | b <;> rcases e2 : postIn vk z m c j v with _ | b' <;>
    rw [e1] at eu <;> rw [e2] at ev
  · exact (tabCell_inj hu hv eu ev).2.2
  · cases ev; exact (inr eu).elim
  · cases eu; exact (inr ev).elim
  cases eu
  obtain rfl := Sum.inl.inj (Option.some.inj ev)
  have hn := hs.2.1
  have tail {u : List ℕ} (hu : ∀ y ∈ u, y < 256) (a : ℕ) : ∀ y ∈ u.drop a, y < 256 :=
    fun y hy => hu y (List.mem_of_mem_drop hy)
  have join (c1 : 2 + 48 * u.getD 1 0 ≤ u.length) (c2 : 2 + 48 * v.getD 1 0 ≤ v.length) (e0 : u.getD 0 0 = v.getD 0 0)
      (e : Log.digestsIn u (u.getD 1 0) = Log.digestsIn v (v.getD 1 0) ∧
        u.drop (2 + 48 * u.getD 1 0) = v.drop (2 + 48 * v.getD 1 0)) : u = v := by
    have k := congrArg List.length e.1
    simp only [Log.digestsIn, List.length_map, List.length_range] at k
    rw [Log.Proof.head_split hu _ c1, Log.Proof.head_split hv _ c2]
    exact congrArg₂ _ (congrArg₂ _ (by rw [e0, k]) (by rw [e.1])) e.2
  rw [postIn_eq] at e1 e2
  split_ifs at e1 e2 with c1 c2 c3 c4 c5 c6 <;> obtain ⟨d, hd, e1⟩ := Option.map_eq_some_iff.1 e1 <;>
    obtain ⟨d', hd', e2⟩ := Option.map_eq_some_iff.1 e2
  · have e := e1.trans e2.symm
    injection e with _ _ e
    obtain ⟨k1, k2⟩ := Prod.mk.inj e
    obtain rfl : d = d' := Prod.ext (turn_inj k1) k2
    refine join c1.1 c2.1 (c1.2.trans c2.2.symm) (dealBody_inj hs (fun k => ?_) ?_ (tail hu _) (tail hv _) hd hd')
    · exact absurd ((mem_committee hn).1 (dom_sub _ k)).1 (by rw [ZMod.val_zero]; omega)
    · have := hm.joined h2
      obtain ⟨a1, -, a3, a4, -⟩ := hs
      omega
  · cases e1.trans e2.symm
  · cases e1.trans e2.symm
  · have e := e1.trans e2.symm
    injection e with _ _ e
    exact join c4.1 c6.1 (c4.2.trans c6.2.symm) (fileBody_inj hs (tail hu _) (tail hv _) hd hd' e)

/-- A head of the step that m made last, whose digest is the game's, is well formed and names the body that m reads. -/
theorem postIn_read (hs : SetupOk st) {m : Member (model st) (τ st G)} {c : Dig} {j : ℕ} {head : List ℕ}
    {a : In (frame st G) Dig} (e : postIn vk z m c j head = some a) (hl : head.getD 0 0 = number m.last) :
    Log.Proof.Formed st.n.val head ∧ ∀ π (s : Log.Message), s.parts = Log.digestsIn head (head.getD 1 0) →
      s.body = head.drop (2 + 48 * head.getD 1 0) →
      (∃ d, a = .id c j d ∧ readUp vk z T m π j s = some (.deal d)) ∨
        ∃ y, a = .fileId c j y ∧ readUp vk z T m π j s = some (.file y) := by
  have up (π) (s : Log.Message) : readUp vk z T m π j s = ((bodyOf (reading vk z T m) st (proc G π 0) (down vk z m) j s).map
      (·.1)).map (bodyUp vk z (dom (p := model st) () m.joins) j) := by rw [readUp, Option.map_map]; rfl
  have len : (Log.digestsIn head (head.getD 1 0)).length = head.getD 1 0 := by simp [Log.digestsIn]
  rw [postIn_eq] at e
  split_ifs at e with c1 c2 <;> obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e
  · have l : m.last = some .deal := by
      rw [c1.2] at hl
      rcases h : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [h] at hl <;> first | rfl | cases hl
    refine ⟨⟨by omega, .inr ?_, c1.1⟩, fun π s h1 h2 => .inl ⟨_, rfl, ?_⟩⟩
    · exact len ▸ by_contra fun k => by rw [dealBody, if_neg k] at hd; cases hd
    · have nil : (reading vk z T m).part [] = absent z := by
        show z.hash (partIn m []) = _
        rw [partIn, if_pos (by rw [l]; decide), if_neg (by decide)]
        rfl
      rw [up, bodyOf_deal (r := down vk z m) l, nil, h1, h2, show (down vk z m).joins = joinsDown vk m.joins from rfl,
        dom_down, hd]
      rfl
  · have l : m.last = some .file := by
      rw [c2.2] at hl
      rcases h : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [h] at hl <;> first | rfl | cases hl
    refine ⟨⟨by omega, .inl ?_, c2.1⟩, fun π s h1 h2 => .inr ⟨_, rfl, ?_⟩⟩
    · rw [← len, List.length_eq_zero_iff]
      unfold fileBody at hd
      split_ifs at hd with k1 k2
      exacts [k1.1, k2.1]
    · rw [up, bodyOf_file (r := down vk z m) l, h1, h2]
      exact congrArg (fun o => (Option.map Body.file o).map (bodyUp vk z (dom (p := model st) () m.joins) j)) hd

end Refine.Seed.SessionTop.Proof.Cells
