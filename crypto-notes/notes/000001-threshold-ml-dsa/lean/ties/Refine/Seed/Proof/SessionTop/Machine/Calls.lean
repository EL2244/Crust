import Refine.Seed.Proof.SessionTop.Machine.Defs
import Refine.Seed.Proof.Top
import Refine.Seed.Proof.Log

/-! # The calls of a process are the game's draws -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} (ok : Ok st G) (y : CDraws st G)
  (μ : Member (model st) (τ st G)) (π : Pr)

theorem fit_length (n : ℕ) (l : List F) : (fit n l).length = n := by simp [fit]
theorem fit_self {n : ℕ} {l : List F} (h : l.length = n) : fit n l = l := by
  refine List.ext_getElem (by rw [fit_length, h]) fun i h1 h2 => ?_
  simp only [fit, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2
theorem vec_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by
  rw [vec, dif_pos h]; simp
theorem nats_block {n : ℕ} (x : Block n) : Rust.nats (Rust.unbytes (List.ofFn x)) = ofBlock x := by
  rw [ofBlock, Rust.nats, Rust.unbytes, List.map_map, List.map_ofFn]; rfl
theorem nats_bytes (l : List U8) : Bytes (Rust.nats l) := fun x hx => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  scalar_tac
theorem from_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (Slice.from l h).val = l := by simp
theorem present_length {α : Type} (l : List F) (x : F → Option α) : (present l x).length ≤ l.length :=
  List.length_filterMap_le ..

theorem like_calls : Like G.base (HA y μ π) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨fun _ _ _ _ _ => fit_length .., fun _ _ _ _ _ => fit_length ..,
    fun _ _ _ _ _ => fit_length .., fun _ _ _ _ => fit_length ..⟩⟩
theorem like_testing : Like G.base (testing G y.2.2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨fun _ _ _ _ _ => fit_length .., fun _ _ _ _ _ => fit_length ..,
    fun _ _ _ _ _ => fit_length .., fun _ _ _ _ => fit_length ..⟩⟩

include ok

theorem fits {n : ℕ} (h : n ≤ 2 ^ 20) : n ≤ Usize.max := h.trans ((by norm_num : 2 ^ 20 ≤ 2 ^ 63).trans ok.1)

include y in
theorem kemKey_bytes (s : Wide) : Bytes (G.base.kemKey s) := by
  have h := (ok.2.2.2.2.1 _ (like_testing y)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Rust.arr 64#usize fun i => s ⟨i.val, by have := i.isLt; simp at this; omega⟩)
  have e : wide (Rust.arr 64#usize fun i => s ⟨i.val, by have := i.isLt; simp at this; omega⟩) = s :=
    funext fun i => Refine.Seed.Proof.Games.byte_arr 64#usize _ ⟨i.val, by simp⟩
  obtain ⟨k, -, hk⟩ := WP.spec_imp_exists h
  rw [e] at hk
  exact (show _ = G.base.kemKey s from hk) ▸ nats_bytes _
include y in
theorem encaps_bytes (ek : Block 1568) (c : Key) (v : G.base.kemValid (ofBlock ek)) : Bytes (G.base.encaps (ofBlock ek) c).1 := by
  have hl : (Rust.unbytes (List.ofFn ek)).length ≤ Usize.max := by
    rw [Rust.unbytes_length, List.length_ofFn]; exact fits ok (by norm_num)
  have e : Rust.nats (Slice.from _ hl).val = ofBlock ek := by rw [from_val, nats_block]
  have h := (ok.2.2.2.2.1 _ (like_testing y)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Slice.from _ hl) (keyArr c) (e ▸ v)
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists h
  rw [e, Refine.Seed.Proof.Games.key_keyArr] at hr
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 hr
  exact (show _ = (G.base.encaps (ofBlock ek) c).1 from congrArg Prod.fst ha) ▸ nats_bytes _
include y in
theorem pair_bytes {s : Key} {a} (h : G.base.phasePair s = some a) : Bytes a.2 ∧ a.2.length = 2592 := by
  refine ⟨?_, ok.2.2.1.2.2.1 s a h⟩
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists ((ok.2.2.2.2.1 _ (like_testing y)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (keyArr s))
  rw [Refine.Seed.Proof.Games.key_keyArr] at hr
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 (hr.trans h)
  exact nats_bytes _
include y in
theorem kemKey_block (s : Wide) : ofBlock (toBlock 1568 (G.base.kemKey s)) = G.base.kemKey s :=
  ofBlock_toBlock (kemKey_bytes ok y s) (ok.2.2.1.1 s).1
theorem point_range : 1 ≤ (G.point π).val ∧ (G.point π).val ≤ st.n.val := (mem_committee ok.2.1.2.1).1 (ok.2.2.2.1 π)
theorem parties_fit {α : Type} {l : List α} (h : l.length ≤ (parties st).length) : l.length ≤ Usize.max :=
  fits ok (h.trans (by rw [parties_length]; exact ok.2.1.2.1.trans (by norm_num)))

theorem laws_calls : Laws (HA y μ π) := ok.2.2.1
theorem keys_ok : Log.KeysOk (setupOf y).keys := by
  show Log.KeysOk (lastingRing (st := st) (vkOf y))
  unfold lastingRing ringOf
  generalize hl : present (parties st) _ = l
  have h : l.length ≤ (parties st).length := hl ▸ present_length ..
  have e1 := vec_val (parties_fit ok (l := l.map (word ·.1)) (by rwa [List.length_map]))
  have e2 := vec_val (parties_fit ok (l := l.map (·.2)) (by rwa [List.length_map]))
  refine ⟨?_, fun k hk => ?_⟩
  · show (vec _).val.length = (vec _).val.length
    rw [e1, e2, List.length_map, List.length_map]
  · rw [show _ = _ from e2] at hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
    rw [← hl] at ha
    rw [← Option.some.inj (mem_present.1 ha).2]
    exact (ok.2.2.2.2.2 _).2
theorem encapsulation_is : (setupOf y).encapsulation.val.map (fun k => Rust.nats k.val) =
    (parties st).map fun j => G.base.kemKey (y.1.1.1 (.inr ((model st).party () j))) := by
  show (vec _).val.map _ = _
  rw [vec_val (parties_fit ok (by rw [List.length_map])), List.map_map]
  refine List.map_congr_left fun j _ => ?_
  show Rust.nats (vec _).val = _
  rw [vec_val (by rw [Rust.unbytes_length, List.length_ofFn]; exact fits ok (by norm_num)), nats_block]
  exact kemKey_block ok y _
theorem ready : Ready (HA y μ π) (setupOf y) (πA y π) (identity y ((model st).party () (G.point π))) := by
  have e := encapsulation_is ok y
  refine ⟨ok.1, ok.2.1, keys_ok ok y, ?_, fun k hk => ?_, (point_range ok π).1, (point_range ok π).2,
    (Refine.Seed.Proof.Games.key_keyArr _).symm, (ok.2.2.2.2.2 _).1⟩
  · have := congrArg List.length e
    rw [List.length_map, List.length_map, parties_length] at this
    exact this
  · have := List.mem_map_of_mem (f := fun k : alloc.vec.Vec U8 => Rust.nats k.val) hk
    rw [e] at this
    obtain ⟨j, -, hj⟩ := List.mem_map.1 this
    show G.base.kemValid (Rust.nats k.val) = true
    rw [← hj]
    exact (ok.2.2.1.1 _).2

theorem joinKey_eq : joinKey st G (vkOf y) π = (G.base.phasePair (y.2.1 (.inl π))).bind fun a =>
    if st.plan.count.val = 0 then some a.2 else (G.base.phasePair (G.phase π)).map (a.2 ++ ·.2) := by
  show ((some (((G.base.phasePair (y.2.1 (.inl π))).map (·.2)).getD [])).filter (· ≠ [])).bind _ = _
  rcases e : G.base.phasePair (y.2.1 (.inl π)) with _ | a
  · rfl
  · have : a.2 ≠ [] := fun k => by have := (pair_bytes ok y e).2; rw [k] at this; cases this
    simp [Option.filter_some, this]
omit ok in
theorem phaseKeys_eq : phaseKeys (HA y μ π) st (πA y π) = (G.base.phasePair (y.2.1 (.inl π))).bind fun a =>
    if st.plan.count.val = 0 then some a else (G.base.phasePair (G.phase π)).map fun b => (a.1, a.2 ++ b.2) := by
  have h : (1 : Key) ≠ 0 := fun k => absurd (congrFun k 0) (by decide)
  simp [phaseKeys, phaseSeed, callsOf, proc, reading, h]

theorem join_bytes {u} (h : joinKey st G (vkOf y) π = some u) : Bytes u ∧ u.length = vkLen st := by
  rw [joinKey_eq ok] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a1, a2⟩ := pair_bytes ok y ha
  unfold vkLen
  split_ifs at h ⊢
  · cases h; exact ⟨a1, a2⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨b1, b2⟩ := pair_bytes ok y hb
    exact ⟨fun x hx => (List.mem_append.1 hx).elim (a1 x) (b1 x), by rw [List.length_append, a2, b2]⟩
theorem phase_join : (phaseKeys (HA y μ π) st (πA y π)).map (·.2) = joinKey st G (vkOf y) π := by
  rw [phaseKeys_eq, joinKey_eq ok]
  rcases G.base.phasePair (y.2.1 (.inl π)) with _ | a
  · rfl
  · simp only [Option.bind_some]
    split_ifs
    · rfl
    · rw [Option.map_map]; rfl
theorem phase_signer {s v} (h : phaseKeys (HA y μ π) st (πA y π) = some (s, v)) :
    (G.base.phasePair (y.2.1 (.inl π))).map (·.1) = some s := by
  rw [phaseKeys_eq] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  rw [ha]
  split_ifs at h
  · cases h; rfl
  · obtain ⟨b, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; rfl
theorem key_is (nd J) : ((qA y μ π nd).kem.keygen (eA y μ π).seed).1 = ofBlock ((qB y).kem.keygen (eB y π J).seed).1 :=
  (kemKey_block ok y _).symm
theorem vk_is : (eA y μ π).vk = unname st G (vkOf y) (.inl π) :=
  congrArg (·.getD []) (phase_join ok y μ π)
theorem name_is (apart : Apart st G (vkOf y)) (h : (joinKey st G (vkOf y) π).isSome) (u) :
    nameOf st G (vkOf y) u = .inl π ↔ u = (eA y μ π).vk := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  have e : (eA y μ π).vk = v := by rw [vk_is ok]; exact congrArg (·.getD []) hv
  rw [e, nameOf]
  split_ifs with k
  · refine ⟨fun c => ?_, fun c => congrArg _ (apart _ _ u k.choose_spec (c ▸ hv))⟩
    have := k.choose_spec
    rw [Sum.inl.inj c, hv] at this
    exact (Option.some.inj this).symm
  · exact ⟨nofun, fun c => absurd ⟨π, c ▸ hv⟩ k⟩
theorem unname_name {u} (hb : Bytes u) (hl : u.length = vkLen st) : unname st G (vkOf y) (nameOf st G (vkOf y) u) = u := by
  rw [nameOf]
  split_ifs with k
  · exact congrArg (·.getD []) k.choose_spec
  · exact ofBlock_toBlock hb hl
omit ok in
theorem decoded_eq {β : Type} {enc : (F → Option β) → List ℕ} {fine : β → Prop} {x : F → Option β}
    (h1 : ∀ j ∉ parties st, x j = none) (h2 : ∀ j, ∀ a ∈ x j, fine a)
    (h3 : ∀ x', enc x' = enc x → (∀ j, ∀ a ∈ x' j, fine a) → ∀ j ∈ parties st, x' j = x j) :
    decoded (st := st) enc fine (enc x) = x := by
  obtain ⟨a, b, c⟩ := epsilon_spec (p := fun x' => enc x' = enc x ∧ (∀ j ∉ parties st, x' j = none) ∧ ∀ j, ∀ a ∈ x' j, fine a)
    ⟨x, rfl, h1, h2⟩
  funext j
  by_cases k : j ∈ parties st
  · exact h3 _ a c j k
  · exact (b j k).trans (h1 j k).symm
theorem unname_length {v} (h : v = nameOf st G (vkOf y) (unname st G (vkOf y) v)) : (unname st G (vkOf y) v).length = vkLen st := by
  rcases v with ρ | v
  · rw [nameOf] at h
    split_ifs at h with k
    exact (join_bytes ok y _ k.choose_spec).2
  · exact ofBlock_length v
theorem run_is {J : Joins (F := F) (τ st G)} (h : Named (vkOf y) J) (c) :
    (HA y μ π).run c ((present (parties st) (joinsDown (vkOf y) J)).flatMap fun y => y.1.val :: (y.2.1 ++ y.2.2)) =
      y.1.2.hash (.run ((), J)) := by
  refine congrArg (fun J => y.1.2.hash (.run ((), J))) (decoded_eq (x := J) (fun j hj => ?_) (fun j a ha => (h j a ha).2) ?_)
  · rcases e : J j with _ | a
    · rfl
    · exact absurd ((mem_parties ok.2.1.2.1).2 (h j a e).1) hj
  intro J' e h' j hj
  have len : ∀ J : Joins (F := F) (τ st G), (∀ j, ∀ a ∈ J j, a.2 = nameOf st G (vkOf y) (unname st G (vkOf y) a.2)) →
      ∀ j, ∀ a ∈ joinsDown (vkOf y) J j, a.1.length = 1568 ∧ a.2.length = vkLen st := fun J h j a ha => by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact ⟨ofBlock_length _, unname_length ok y (h j b hb)⟩
  have := (encodings st ok.2.1).1 _ _ _ (len J' h') (len J fun j a ha => (h j a ha).2) e j hj
  unfold joinsDown at this
  rcases e1 : J' j with _ | a <;> rcases e2 : J j with _ | b <;> rw [e1, e2] at this
  · cases this
  · cases this
  · obtain ⟨p, q⟩ := Prod.mk.inj (Option.some.inj this)
    exact congrArg some (Prod.ext (ofBlock_inj p) (by rw [h' j a e1, (h j b e2).2, q]))
theorem out_none {β : Type} {x : F → Option β} (h : ∀ j ∉ (model st).committee (), x j = none) :
    ∀ j ∉ parties st, x j = none := fun j hj => h j fun k => hj ((mem_parties ok.2.1.2.1).2 k)
theorem id_is (r : Dig) (i : F) (d : Dealing (F := F) (τ st G)) (h : Canon y.1.2 (dom (p := model st) () μ.joins) i d) :
    (HA y μ π).post r i.val ([2, st.n.val] ++ (parties st).flatMap
        (fun j => Log.bytesOf (turn y.1.2 (dom (p := model st) () μ.joins) i d.1 j)) ++
      packF (responses (st := st) (dom (p := model st) () μ.joins) i
        (turn y.1.2 (dom (p := model st) () μ.joins) i d.1, d.2)).flatten) = y.1.2.hash (.id r i d) := by
  generalize hM : dom (p := model st) () μ.joins = M at h ⊢
  generalize he : turn y.1.2 M i d.1 = e
  generalize hb : packF (responses (st := st) M i (e, d.2)).flatten = b
  have l : ((parties st).map e).length = st.n.val := by rw [List.length_map, parties_length]
  have e0 : (parties st).flatMap (fun j => Log.bytesOf (e j)) = ((parties st).map e).flatMap Log.bytesOf := by
    rw [List.flatMap_map]
  have e1 := Log.Proof.digestsIn_flat 2 st.n.val ((parties st).map e) b
  have e2 := Log.Proof.flat_length ((parties st).map e)
  rw [l] at e1 e2
  rw [e0]
  generalize ((parties st).map e).flatMap Log.bytesOf = u at e1 e2
  have e3 : ([2, st.n.val] ++ u ++ b).drop (2 + 48 * st.n.val) = b := List.drop_left' (by simp [e2]; omega)
  have e4 : ([2, st.n.val] ++ u ++ b).getD 1 0 = st.n.val := rfl
  have e5 : 2 + 48 * st.n.val ≤ ([2, st.n.val] ++ u ++ b).length := by simp [e2]; omega
  have e6 := Params.read_deal (H := { G.base with part := fun _ => absent y.1.2 }) (π := ⟨0, 0, 0⟩)
    (r := { down (vkOf y) y.1.2 μ with last := some .deal }) (i := i) (a := 0) (s := []) (pt := none) rfl l
    (M := M) (hM ▸ dom_map _ _) (e, d.2) (funext fun j => by
      unfold digestsOf
      split_ifs with k
      · exact parties_getD ok.2.1.2.1 e _ ((mem_parties ok.2.1.2.1).1 k)
      · have c : j ∉ (model st).committee () := fun c => k ((mem_parties ok.2.1.2.1).2 c)
        show absent y.1.2 = e j
        rw [← he, turn, if_neg fun a => c (dom_sub _ (hM ▸ (in_erase.1 a).2)), h.1 j c]) h.2
  show ((postIn (vkOf y) y.1.2 μ r i.val _).map y.1.2.hash).getD _ = _
  unfold postIn
  simp only [e4, e1, e3, cast_val]
  rw [if_pos ⟨e5, rfl⟩, ← hb, e6, hM, ← he]
  simp only [Option.map_some, bodyUp, turn_turn, Option.getD_some]

theorem sim (h : Named (vkOf y) μ.joins) (nd) :
    Sim (vkOf y) y.1.2 μ.joins (qA y μ π nd) (eA y μ π) (qB y) (eB y π μ.joins) where
  me := cast_val _
  own := rfl
  run := Prod.ext (run_is ok y μ π h (dig st.sid)) (dom_map _ _)
  id r i d c := id_is ok y μ π r i d c
  counted r M x hx := congrArg (fun x => y.1.2.hash (.counted r x)) (decoded_eq (x := x) (out_none ok hx) (fun _ _ _ => trivial)
    fun x' e _ => (encodings st ok.2.1).2.2.1 x' x e)
  echoed c x hx := by
    refine ite_same (p := present (parties st) x = []) (q := x = fun _ => none) ⟨fun k => funext fun j => ?_, fun k => by rw [k]; simp [present]⟩ (fun _ => rfl) fun _ =>
      congrArg (fun x => y.1.2.hash (.echoed c x)) (decoded_eq (x := x) (out_none ok hx) (fun _ _ _ => trivial)
        fun x' e _ => (encodings st ok.2.1).2.2.2.1 x' x e)
    rcases e : x j with _ | a
    · rfl
    · by_cases c : j ∈ parties st
      · have := mem_present.2 (show (j, a).1 ∈ parties st ∧ x (j, a).1 = some (j, a).2 from ⟨c, e⟩)
        rw [k] at this
        cases this
      · rw [out_none ok hx j c] at e; cases e
  part _ := rfl
  encaps ek c v := by
    show ((kem G).encaps ek c).1.isSome ∧
      G.base.encaps (ofBlock ek) c = (ctBytes ((kem G).encaps ek c).1, ((kem G).encaps ek c).2)
    rw [show (kem G).encaps ek c = _ from if_pos v]
    exact ⟨rfl, Prod.ext (ofBlock_toBlock (encaps_bytes ok y ek c v) (ok.2.2.1.2.1 _ _ v)).symm rfl⟩
  decaps c l b := by
    show G.base.decaps _ c = ((ctOf c).map fun x => G.base.decaps _ (ofBlock x)).getD 0
    rw [ctOf, if_pos l, Option.map_some, ofBlock_toBlock b l]
    rfl
  longKey j hj := by
    have e : ofBlock ((qB y).longKey ((model st).party () j)) = G.base.kemKey (y.1.1.1 (.inr ((model st).party () j))) :=
      kemKey_block ok y _
    rw [e]
    refine ⟨?_, (ok.2.2.1.1 _).2⟩
    show ((setupOf y).encapsulation.val.map fun k => Rust.nats k.val).getD (j.val % 256 - 1) [] = _
    have := ((mem_committee ok.2.1.2.1).1 hj).2.trans ok.2.1.2.1
    rw [encapsulation_is ok, Nat.mod_eq_of_lt (by omega), parties_getD ok.2.1.2.1 _ _ hj]
  check := rfl
  streamedA _ _ := rfl
  streamed _ _ := rfl
  low := rfl
  decCoin := rfl
  decShown := rfl
  decCol := rfl
  flatA := rfl
  flat := rfl
  unflat := rfl
  dealCoins r M j := congrArg (y.1.1.2.2 ((), μ.joins) (G.point π) · false) (cast_val j)
  fileCoins r M j := congrArg (y.1.1.2.2 ((), μ.joins) (G.point π) · true) (cast_val j)
  coin r M := funext fun i => by
    show (fit 246 (if 4 = 4 then List.ofFn (n := 246) (y.1.2.part ((), μ.joins) (G.point π)) else _)).getD i.val 0 = _
    rw [if_pos rfl, fit_self (coin_length _)]
    exact Params.getD_of (Params.ofFn_at' _ i)
  blind r M := funext fun i => by
    show (fit 36 (if 2 = 4 then _ else List.ofFn (n := 36) (y.1.2.blind ((), μ.joins) (G.point π)))).getD i.val 0 = _
    rw [if_neg (by decide), fit_self List.length_ofFn]
    exact Params.getD_of (Params.ofFn_at' _ i)
  key r M v j k κ := by
    show y.1.2.key r (rowAt st v.val) (j.val : F) (k.val : F) κ = y.1.2.key r v j k κ
    rw [rowAt_self, cast_val, cast_val]
  pad r M v j k κ := by
    have : ∀ w : Session.Rows st, w = v → pairOf _ (fit (padLen st.plan (v.val + 1) + 21)
        (vals (padAxes st w ++ maskAxes st w) (y.1.2.pad r w (j.val : F) (k.val : F) κ))) = y.1.2.pad r v j k κ := by
      rintro _ rfl
      rw [cast_val, cast_val, vals_append, vals_pad, vals_mask,
        fit_self (by rw [List.length_append, pad_length, tag_length])]
      exact Refine.Seed.Proof.Games.pairOf_flat _
    exact this _ (rowAt_self v)
  stream r M i j κ := by
    show pointOf st (fit _ (pointList (y.1.2.stream r (i.val : F) (j.val : F) κ))) = y.1.2.stream r i j κ
    rw [cast_val, cast_val, fit_self (point_length ok.2.1.2.2.2.2 _), pointOf_list ok.2.1.2.2.2.2]
  weigh r M i d := funext fun c => by
    show (fit _ (List.ofFn (y.1.2.weigh r (i.val : F) (_root_.Seed.Session.Real.cut (p := model st) ()
      (turn y.1.2 _ (i.val : F) fun j => ((parties st).map d).getD (j.val - 1) 0))))).getD c.val 0 =
      y.1.2.weigh r i (_root_.Seed.Session.Real.cut (p := model st) () _) c
    rw [cast_val, fit_self List.length_ofFn]
    refine (Params.getD_of (Params.ofFn_at' _ c)).trans (congrArg (y.1.2.weigh r i · c) (funext fun j => ?_))
    unfold _root_.Seed.Session.Real.cut turn
    refine ite_same Iff.rfl (fun hj => ?_) fun _ => rfl
    simp only [parties_getD ok.2.1.2.1 d 0 hj]

theorem parts_are (h : number μ.last < 7) (nd) : PartsAre y.1.2 (qA y μ π nd) := by
  have e : ∀ p, (qA y μ π nd).part p = y.1.2.hash (.part ((if 1568 ≤ (partBytes p).length then
      restOf st ((partBytes p).drop 1568) else none).map (ctOf ((partBytes p).take 1568), ·))) := fun p => by
    have k : @partBytes (setupOf y) p = @partBytes st p := by rcases p with _ | ⟨c, r⟩ <;> rfl
    show y.1.2.hash (partIn μ (@partBytes (setupOf y) p)) = _
    rw [k, partIn, if_pos h]
  refine ⟨e none, fun c r l => ?_, fun P b w => ?_⟩
  · have k : partBytes (st := st) (some (c, r)) = c ++ restBytes r := if_pos l
    rw [e, k, if_pos (by rw [List.length_append]; omega), List.drop_left' l, List.take_left' l,
      Params.restOf_restBytes ok.2.1, Option.map_some]
  · have hl : b.length ≠ 1568 := fun k => by
      rw [if_pos k.ge, List.drop_of_length_le k.le] at w
      cases w
    have k : partBytes (some (partOf st P b)) = b := by
      rw [partOf, w]
      exact if_neg hl
    rw [e, k, w]
    rfl
theorem files_are (nd) : FilesAre (dom (p := model st) () μ.counted) (qA y μ π nd) (qB y) := by
  intro c h x ⟨k1, k2⟩
  have m : missing (env { G.base with part := fun _ => absent y.1.2 } st ⟨0, 0, 0⟩)
      { down (vkOf y) y.1.2 μ with last := some .file } = (model st).committee () \ dom (p := model st) () μ.counted := by
    ext j
    refine in_sdiff.trans (.trans (and_congr_right fun _ => not_congr ?_) in_sdiff.symm)
    exact (congrArg (j ∈ ·) (dom_map μ.counted _)).to_iff
  have e1 := Params.read_file (H := { G.base with part := fun _ => absent y.1.2 }) (π := ⟨0, 0, 0⟩)
    (r := { down (vkOf y) y.1.2 μ with last := some .file }) (i := h) (a := 0) (s := []) (pt := none) ok.2.1 rfl
    (fileDown x) (by
      rw [m]
      by_cases a : (model st).committee () \ dom (p := model st) () μ.counted = ∅
      · refine .inl fun j => ?_
        rcases e : x j with _ | p
        · rw [fileDown, e]; rfl
        · have := (k1 j).1 (by rw [e]; rfl)
          rw [a] at this
          cases this
      · refine .inr ⟨a, fun j => by rw [fileDown, Option.isSome_map, k1], fun j p hp => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hp
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (k2 j u hu)
        rw [hv]
        exact ofBlock_length v)
  have e2 : fileUp (G := G) (fileDown x) = x := funext fun j => by
    unfold fileUp fileDown
    rcases e : x j with _ | ⟨u, p⟩
    · rfl
    · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (k2 j _ e)
      exact congrArg (fun u => some (u, p)) (ctOf_some v)
  show ((postIn (vkOf y) y.1.2 μ c h.val ([5, 0] ++ fileBytes (fileDown x))).map y.1.2.hash).getD _ = y.1.2.hash (.fileId c h x)
  generalize fileBytes (fileDown x) = b at e1
  have e3 : ([5, 0] ++ b).getD 1 0 = 0 := rfl
  have e4 : ([5, 0] ++ b).getD 0 0 = 5 := rfl
  have e5 : Log.digestsIn ([5, 0] ++ b) 0 = [] := rfl
  have e6 : ([5, 0] ++ b).drop (2 + 48 * 0) = b := rfl
  unfold postIn
  simp only [e3, e4, e5, e6, cast_val]
  rw [if_neg fun a => absurd a.2 (by decide), if_pos ⟨by simp, trivial⟩, e1]
  simp only [Option.map_some, bodyUp, e2, Option.getD_some]
theorem slices_are (h : 7 ≤ number μ.last) (hd : st.t.val ≤ #(dom (p := model st) () μ.counted)) :
    SlicesAre (dom (p := model st) () μ.counted) (qA y μ π #(dom (p := model st) () μ.counted)) (qB y) := by
  intro s hs
  show y.1.2.hash (partIn μ (sliceBytes _ s)) = y.1.2.hash (.slice s)
  have n : #(dom (p := model st) () μ.counted) ≤ 3329 :=
    (card_le_card (dom_sub _)).trans (by rw [card_committee ok.2.1.2.1]; exact ok.2.1.2.1.trans (by norm_num))
  have e := Params.slice_back ok.2.1 hd n s hs
  unfold partIn
  rw [if_neg (not_lt.2 h)]
  rcases s with _ | s
  · rfl
  generalize sliceBytes _ (some s) = b at e
  obtain ⟨l, k, rfl⟩ := Option.map_eq_some_iff.1 e
  have hb : b ≠ [] := fun a => by
    rw [a, Params.unpackF_nil (Params.width_pos ok.2.1 hd)] at k
    cases k
  rw [if_neg hb, k]
  rfl
theorem root_is {t} (h : μ.table = some t) (nd u) : (qA y μ π nd).root u = (qB y).root t := by
  show (μ.table.map fun t => y.1.2.hash (.root t)).getD 0 = y.1.2.hash (.root t)
  rw [h]
  rfl

end Refine.Seed.SessionTop.Proof.Machine
