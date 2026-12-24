import Refine.Seed.Proof.Session.Bridge

/-! # The dealing of the code is the machine's -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising

open _root_.Seed.Session (capsule streamTo sharing dealing pairs)

variable {st : setup.Setup}

theorem exists_key (k : Key) : ∃ a : Std.Array U8 32#usize, key a = k := by
  refine ⟨Array.from (List.ofFn fun i : Fin 32 => Rust.unbyte (k i)) (by simp), funext fun i => ?_⟩
  unfold key
  rw [Array.from_val, getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]; rfl

theorem through_at_node {M : Type} [AddCommGroup M] [Module F M] {J : Finset F} (y : F → M) {x : F} (hx : x ∈ J) :
    through J y x = y x := by
  rw [through, sum_eq_single x (fun i hi c => ?_) fun c => absurd hx c, prod_eq_one fun l hl => ?_, one_smul]
  · simp only [mem_erase] at hl
    exact div_self (sub_ne_zero.2 hl.1.symm)
  · refine smul_eq_zero_of_left (prod_eq_zero (i := x) ?_ (by simp)) _
    simp only [mem_erase]; exact ⟨c.symm, hx⟩

/-- The random sum at a point is the machine's check. -/
theorem sumAt_point (h : PlanOk st.plan) (g : List F) (y : Point (model st) (types st)) :
    sumAt g (pointList y) (dealtLen st) = List.ofFn (n := 36) (y.2 + check st (fun c => g.getD c.val 0) y.1) := by
  refine congrArg List.ofFn (funext fun i => ?_)
  refine congrArg₂ _ ?_ ?_
  · rw [← getD_drop, pointList, List.drop_left' (row_length h _), ← List.append_nil (List.ofFn _)]; exact getD_ofFn' _ _ i
  · rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [dif_pos (by have := i.isLt; have := j.isLt; omega), pointList,
      List.getD_append _ _ _ _ (by rw [row_length h]; exact j.isLt), rowList, vals_getD]
    rfl

/-- The code's values at x of the polynomials through values at the nodes. -/
theorem carried_vals {M : Type} [AddCommGroup M] [Module F M] (fs : List (M →ₗ[F] F)) {s : deal.Sharing} (hz : s.zero = false)
    {xs : List F} (hn : xs.Nodup) (y : F → M) (x : F) :
    carried s ((xs.map ZMod.val).map Nat.cast) (xs.map fun j => vals fs (y j)) fs.length x = vals fs (through xs.toFinset y x) := by
  rw [carried, skip, hz, cast_vals, if_neg (by simp), List.drop_zero, mix_vals fs hn y x le_rfl,
    List.take_of_length_le (vals_length ..).le]

theorem nodes_toFinset {H π} (m : Member (model st) (types st)) (i : F) :
    (0 :: following st.f.val (members (env H st π) m) i).toFinset = nodes (planOf H st π m) (env H st π) m i := by
  ext j; simp [nodes, planOf, plan]

theorem mem_vals {l : List F} {j : F} : j.val ∈ l.map ZMod.val ↔ j ∈ l := List.mem_map_of_injective (ZMod.val_injective 3329)

variable [varve.Ext] {H : Calls}

theorem stream_length (hH : CallsAre H) (run : Std.Array U8 48#usize) {i j : ℕ} (hi : i < 256) (hj : j < 256) (k : Key) {n : ℕ}
    (hn : n < 2 ^ 32) : (H.stream (dig run) 0 i j k n).length = n := by
  obtain ⟨a, rfl⟩ := exists_key k
  have hm := small_fits hn
  obtain ⟨v, -, h1, h2⟩ := spec_imp_exists (CallsAre.stream_is hH run 0#u8 (Rust.unbyte ⟨i, hi⟩) (Rust.unbyte ⟨j, hj⟩) a
    ⟨BitVec.ofNat _ n⟩ (by rw [usize_mk_val n hm]; omega))
  rw [usize_mk_val n hm] at h1 h2
  exact (Is.len h2).symm.trans h1

/-- The dealing of the code is the machine's. -/
theorem deal_model {π : Process} {m : Member (model st) (types st)} (hH : CallsAre H) (hL : Laws H) (hs : SetupOk st)
    (fr : deal.Frame) {s : deal.Sharing} (h : FrameIs H st π m fr s) (me : U16) (hme : me.val = π.me) (lt : π.me < 256)
    (hm : (π.me : F) ∈ members (env H st π) m) (ht : st.t.val ≤ #(members (env H st π) m))
    (hj : ∀ j, ∀ x ∈ m.joins j, H.kemValid x.1) (constants : Slice (zeroize.Zeroizing (alloc.vec.Vec U16)))
    (seed : source.Source) (hseed : sourceOf seed = (π.seed, π.me, dig fr.run)) {c0 : zeroize.Zeroizing (alloc.vec.Vec U16)}
    (hc : constants.val = [c0]) (hc0 : Is c0.val.val (rowList (pairs (planOf H st π m) (env H st π) m π.me 0 π.own,
      (env H st π).part (runOf (planOf H st π m) (env H st π) m)))) :
    fr.deal me constants seed ⦃ r => ∃ d, r = some d ∧
      (octets d.body, d.parts.val.map octets, d.own.val.map (words ·.val)) =
      (packF (responses (members (env H st π) m) π.me (dealing (planOf H st π m) (env H st π) m)).flatten,
        (parties st).map fun j => partBytes (_root_.Seed.Session.parts (planOf H st π m) (env H st π) m j),
        [residues (rowList (sharing (planOf H st π m) (env H st π) m π.me).1)]) ⦄ := by
  have big := usize_big
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes hs
  have hp := hs.2.2.2.2
  have L := dealtLen_le hp
  have mv : (π.me : F).val = π.me := val_cast (by omega)
  refine spec_mono (deal_is hH fr me constants seed h.single h.zero (by rw [h.members, hme, mem_numbers (by omega)]; exact hm)
    (h.n ▸ a1) (h.members ▸ (numbers_rise _).imp ne_of_lt) (h.n ▸ h.range) hL h.keys h.valid
    (by rw [show seed.owner.val = π.me from congrArg (·.2.1) hseed]; exact lt) hc hc0 (by rw [row_length hp, h.len])) ?_
  rintro _ ⟨d, rfl, b1, b2, b3, b4⟩
  refine ⟨d, rfl, ?_⟩
  have hk := h.key
  simp only [hme, hseed, h.n, h.len, h.deg] at b1 b2 b3 b4
  set q := planOf H st π m
  set e := env H st π
  set M := members e m
  have sub : M ⊆ (model st).committee () := dom_sub m.joins
  generalize hg : capsuleL H (nats fr.members.val) (fr.keys.val.map octets) π.me (π.seed, π.me, dig fr.run) = g at *
  have gM : ∀ j ∈ M, j ≠ π.me → capsule q e m j = some (g j.val) ∧ (g j.val).1.length = 1568 := fun j hj' c => by
    obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hj').2
    rw [← hg, capsuleL, if_pos ⟨fun a => c (by rw [← a, cast_val]), by
      rw [h.members, mem_numbers (ZMod.val_lt _), cast_val]; exact hj'⟩, hk j k ek, capsule, ek, h.run]
    exact ⟨rfl, hL.2.1 _ _ (hj j k ek)⟩
  have kM : ∀ j ∈ M, ((List.range' 1 st.n.val).map fun j => (g j).2).getD (j.val - 1) 0 = (g j.val).2 := fun j hj' => by
    obtain ⟨c1, c2⟩ := (mem_committee a1).1 (sub hj')
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range']
    congr 2; omega
  have sM : ∀ j ∈ M, j ≠ π.me → H.stream (dig fr.run) 0 π.me j.val (g j.val).2 (dealtLen st + 36) =
      pointList (streamTo q e m j) := fun j hj' c => by
    obtain ⟨c1, c2⟩ := (mem_committee a1).1 (sub hj')
    rw [streamTo, (gM j hj' c).1, ← list_pointOf hp _ (stream_length hH fr.run lt (j := j.val) (by omega) _ (by omega)), h.run]
    exact congrArg (fun a => pointList (pointOf st (H.stream _ 0 a _ _ _))) mv.symm
  have nd := nodes_nodup hs sub ht hm
  obtain ⟨-, fl⟩ := following_spec hm (f := st.f.val) (by omega)
  have ns := nodes_eq hm st.f.val
  rw [mv, ← h.members] at ns
  rw [ns] at b1 b2 b3 b4
  obtain ⟨Y, hY⟩ : ∃ Y : F → Point (model st) (types st), Y = fun j => if j = 0 then
    ((pairs q e m e.me 0 e.own, e.part (runOf q e m)), e.blind (runOf q e m)) else streamTo q e m j := ⟨_, rfl⟩
  have sh : ∀ x, sharing q e m x = through (0 :: following st.f.val M π.me).toFinset Y x := fun x => by
    rw [hY, nodes_toFinset]; unfold sharing; convert rfl; rfl
  generalize hys : rowsL H (dig fr.run) 0 π.me ((0 :: following st.f.val M π.me).map ZMod.val)
    ((List.range' 1 st.n.val).map fun j => (g j).2) s (rowList (pairs q e m π.me 0 π.own, e.part (runOf q e m)))
    (π.seed, π.me, dig fr.run) = ys at *
  have ey : ys = (0 :: following st.f.val M π.me).map fun j => vals (pointAxes st) (Y j) := by
    have l0 := b1 (rowList (pairs q e m π.me 0 π.own, e.part (runOf q e m)) ++ H.drawValues π.seed π.me (dig fr.run) 2 0 36)
      (by rw [← hys, rowsL, h.zero]; exact List.mem_append_left _ (List.mem_singleton_self _))
    rw [List.length_append, row_length hp] at l0
    rw [← hys, rowsL, h.zero, if_neg (by simp), List.map_cons, List.map_cons, List.drop_one, List.tail_cons, List.map_map,
      List.singleton_append, h.len]
    refine congrArg₂ _ ?_ (List.map_congr_left fun j hj' => ?_)
    · rw [← pointList_eq, hY]
      simp only [if_true]
      rw [pointList]
      congr 1
      have := ofFn_getD (H.drawValues π.seed π.me (dig fr.run) 2 0 36) 0 36 (by omega)
      simp only [Nat.zero_add, List.drop_zero] at this
      rw [List.take_of_length_le (by omega), h.run] at this
      rw [h.run]; exact this.symm
    · obtain ⟨c1, c2⟩ := fl j hj'
      have : j ≠ 0 := fun a => (List.nodup_cons.1 nd).1 (a ▸ hj')
      rw [Function.comp, kM j c1, sM j c1 c2, ← pointList_eq, hY]
      simp only [if_neg this]
  have car : ∀ x, carried s (((0 :: following st.f.val M π.me).map ZMod.val).map Nat.cast) ys (dealtLen st + 36) x =
      pointList (sharing q e m x) := fun x => by
    rw [ey, ← pointAxes_length hp, carried_vals _ h.zero nd, sh, pointList_eq]
  have ep : d.parts.val.map octets = (parties st).map fun j => partBytes (_root_.Seed.Session.parts q e m j) := by
    rw [b2, parties, List.map_map]
    refine List.map_congr_left fun j hj' => ?_
    have := List.mem_range'_1.1 hj'
    have jv : (j : F).val = j := val_cast (by omega)
    rw [Function.comp, _root_.Seed.Session.parts, h.members]
    by_cases c : (j : F) ∈ M ∧ (j : F) ≠ π.me
    · have c' : j ≠ π.me := fun a => c.2 (by rw [a])
      obtain ⟨g1, g2⟩ := gM _ c.1 c.2
      have k1 := kM _ c.1
      have s1 := sM _ c.1 c.2
      rw [jv] at g1 g2 k1 s1
      rw [if_pos ((mem_numbers (by omega)).2 c.1), if_pos (by simp only [mem_erase]; exact ⟨c.2, c.1⟩), g1, Option.map_some,
        partBytes, if_pos g2, extra, show e.me = π.me from rfl, ← nodes_toFinset]
      congr 1
      by_cases n : (j : F) ∈ 0 :: following st.f.val M π.me
      · rw [if_neg fun a => a.2 (jv ▸ mem_vals.2 n), if_pos (List.mem_toFinset.2 n)]; rfl
      · rw [if_pos ⟨c', fun a => n (mem_vals.1 (jv.symm ▸ a))⟩, if_neg fun a => n (List.mem_toFinset.1 a), h.len, car, k1, s1]
        simp only [restBytes, Option.map_some, Option.getD_some, pointList_eq, vals_sub]
    · refine Eq.trans ?_ (congrArg partBytes (if_neg (by simp only [mem_erase]; exact fun a => c ⟨a.2, a.1⟩)).symm)
      rw [← hg, capsuleL, h.members,
        if_neg fun a => c ⟨(mem_numbers (by omega)).1 a.2, fun b => a.1 (by rw [← jv, b, mv])⟩]
      split_ifs with n
      · rw [extra, if_neg fun a => c ⟨(mem_numbers (by omega)).1 n, fun b => a.1 (by rw [← jv, b, mv])⟩]; rfl
      · rfl
  rw [← b2, ep] at b3
  refine Prod.ext (b3.trans ?_) (Prod.ext ep (b4.trans ?_))
  · rw [ey, List.flatMap_map]
    refine congrArg packF (Eq.trans (List.flatMap_congr fun x hx => ?_) List.flatMap_def)
    rw [← pointList_eq, sumAt_point hp, ← through_at_node Y (List.mem_toFinset.2 hx), ← sh, List.map_map, h.run, ← mv]
    refine congrArg List.ofFn (Eq.symm (if_pos ?_))
    rw [show e.me = π.me from rfl, ← nodes_toFinset]; exact List.mem_toFinset.2 hx
  · rw [car, pointList, List.take_left' (row_length hp _)]

end Refine.Seed.Session.Proof
