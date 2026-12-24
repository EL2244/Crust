import Refine.RangeKeys.Proof.Admit
/-! # Round 3: ciphertexts, rows at the base, parcels, tag keys and lives -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem set_get! {α : Type} [Inhabited α] (l : List α) {i : ℕ} (j : ℕ) (y : α) (h : i < l.length) :
    (l.set i y)[j]! = if j = i then y else l[j]! := by
  by_cases c : j = i
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), c]
theorem take_succ! {α : Type} [Inhabited α] (l : List α) {j : ℕ} (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]!] := by
  rw [getElem!_pos l j h, List.take_succ_eq_append_getElem h]
theorem idx_get {P : List ℕ} (h : P.Nodup) {j : ℕ} (hj : j < P.length) : P.idxOf P[j]! = j := by
  rw [getElem!_pos P j hj]; exact h.idxOf_getElem j hj
theorem not_mem_take {P : List ℕ} (h : P.Nodup) {j : ℕ} (hj : j < P.length) : P[j]! ∉ P.take j := fun c => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem c
  rw [List.getElem_take, getElem!_pos P j hj] at e
  have := (List.Nodup.getElem_inj_iff h).1 e
  simp at hi; omega

/-- The Rust keys hold the ciphertexts with their secrets, and the digests of the receivers' keys. -/
def KeysAre (g : Group) (k : keygen.Keys) (keys : List (Bytes × Bytes)) (eks : List Bytes) : Prop :=
  k.ciphertexts.val.length = g.n ∧ k.secrets.val.val.length = g.n ∧ k.digests.val.length = g.n ∧ ∀ l, 1 ≤ l → l ≤ g.n →
    (bytes (k.ciphertexts.val[l - 1]!).val, bytes (k.secrets.val.val[l - 1]!).val) = keys[l - 1]! ∧
      (k.ciphertexts.val[l - 1]!).val.length ≤ 1568 ∧ bytes (k.digests.val[l - 1]!).val = eks[l - 1]!

theorem encapsulate_all_spec [X : Ext] (U : Under X O grp g) (P : Slice Usize) (parts coins : Slice U8)
    (hP : Inside g (nats P.val)) (hp : parts.val.length = cardLen g * P.val.length) (hc : coins.val.length = 32 * g.n) :
    keygen.encapsulate_all grp P parts coins ⦃ r => match r with
      | .Ok k => ∃ keys, sealAll O g (nats P.val) (bytes parts.val) (bytes coins.val) = .ok keys ∧ KeysAre g k keys
          (g.parties.map fun l => if l ∈ nats P.val then keyDig O (keyFor g (nats P.val) (bytes parts.val) l) else zeros 64)
      | .Err e => sealAll O g (nats P.val) (bytes parts.val) (bytes coins.val) = .error e ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  have he := ek_val
  have hcl := cardLen_le U.group.ok
  have lP : P.val.length ≤ g.n := by simpa using hP.2.1
  generalize hQ : nats P.val = Q at hP
  have lQ : Q.length = P.val.length := by rw [← hQ, nats_length]
  unfold keygen.encapsulate_all keygen.encapsulate_all_loop0 keygen.encapsulate_all_loop1
  simp only [znew, bind_tc_ok]
  apply spec_bind (vfill _ _ grp.n (array_clone _))
  intro v hv
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × zeroize.Zeroizing (alloc.vec.Vec A32)) =>
    s.1.val = List.replicate k (alloc.vec.Vec.new U8) ∧ s.2.val.val.length = k ∧
      ∀ j < k, bytes (s.2.val.val[j]!).val = cut (bytes coins.val) (32 * j) 32)
    (fun s => s.1.val = List.replicate g.n (alloc.vec.Vec.new U8) ∧ s.2.val.val.length = g.n ∧
      ∀ j < g.n, bytes (s.2.val.val[j]!).val = cut (bytes coins.val) (32 * j) 32) 0#usize grp.n _ (by simp) (by simp) ?_ ?_)
  rotate_left
  · rintro i it it' ⟨c, z⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold keygen.encapsulate_all_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut]
    apply spec_bind (vpush c _ (by rw [h1, List.length_replicate]; omega))
    rintro c1 ⟨b1, -⟩
    step as ⟨a, ha⟩
    apply spec_bind (salt_from_spec coins a (by omega))
    intro y hy
    apply spec_bind (vpush _ y (by omega))
    rintro z1 ⟨b2, l2⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [b1, h1, List.replicate_succ'], by dsimp only; omega, fun j hj => ?_⟩
    dsimp only
    rw [b2, append_get!]
    split
    · exact h3 j (by omega)
    · rw [show j - z.val.val.length = 0 by omega, show j = i.val by omega, ← ha, ← hy]; rfl
  · rintro it it' s e h
    unfold keygen.encapsulate_all_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  rintro ⟨c0, z0⟩ ⟨c1, c2, c3⟩
  dsimp only at c1 c2 c3
  let F := sealFor O g Q (bytes parts.val) (bytes coins.val)
  let I (j : ℕ) (s : alloc.vec.Vec A64 × alloc.vec.Vec (alloc.vec.Vec U8) × zeroize.Zeroizing (alloc.vec.Vec A32) × Bool) : Prop :=
    s.1.val.length = g.n ∧ s.2.1.val.length = g.n ∧ s.2.2.1.val.val.length = g.n ∧
      (s.2.2.2 = true ↔ ∀ l ∈ Q.take j, (F l).isSome) ∧ ∀ l, 1 ≤ l → l ≤ g.n → (s.2.1.val[l - 1]!).val.length ≤ 1568 ∧
        if l ∈ Q.take j then ∀ y ∈ F l, (bytes (s.2.1.val[l - 1]!).val, bytes (s.2.2.1.val.val[l - 1]!).val) = y ∧
          bytes (s.1.val[l - 1]!).val = keyDig O (keyFor g Q (bytes parts.val) l)
        else (bytes (s.2.1.val[l - 1]!).val, bytes (s.2.2.1.val.val[l - 1]!).val) = ([], cut (bytes coins.val) (32 * (l - 1)) 32) ∧
          bytes (s.1.val[l - 1]!).val = zeros 64
  apply spec_bind (index_loop _ I (I Q.length) 0#usize P.len (v, c0, z0, true) (by simp) ?_ ?_ ?_)
  · rintro ⟨d, c, z, good⟩ ⟨h1, h2, h3, h4, h5⟩
    rw [List.take_length] at h4 h5
    dsimp only at h1 h2 h3 h4 h5
    simp only [uncurry_apply_pair]
    split
    · have all := h4.1 ‹_›
      refine (spec_ok _).2 ⟨_, if_pos all, h2, h3, h1, fun l l1 l2 => ?_⟩
      obtain ⟨k1, k2⟩ := h5 l l1 l2
      rw [Group.parties, upto_get _ l1 l2, upto_get _ l1 l2]
      split at k2
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all l ‹_›)
        exact ⟨(k2 y hy).1.trans (by rw [show sealFor O g Q _ _ l = some y from hy]; rfl), k1, by rw [if_pos ‹_›, (k2 y hy).2]⟩
      · exact ⟨k2.1.trans (by simp [sealFor, ‹l ∉ Q›]), k1, by rw [if_neg ‹_›, k2.2]⟩
    · exact (spec_ok _).2 (if_neg fun all => ‹¬ _› (h4.2 all))
  · refine ⟨by simp [hv, hn], by simp [c1], c2, by simp, fun l l1 l2 => ?_⟩
    have a1 : c0.val[l - 1]! = alloc.vec.Vec.new U8 := by rw [c1, getElem!_pos _ _ (by simp; omega)]; simp
    have a2 : v.val[l - 1]! = Array.repeat 64#usize 0#u8 := by rw [hv, getElem!_pos _ _ (by simp; omega)]; simp
    simp only [a1, a2, c3 (l - 1) (by omega), bytes_zeros']
    simp
  · rintro j it it' ⟨d, c, z, good⟩ hj e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hj' : j.val < P.val.length := by simpa using hj
    have jQ : j.val < Q.length := by omega
    have b3 : cardLen g * (j.val + 1) ≤ cardLen g * P.val.length := Nat.mul_le_mul_left _ hj'
    have b4 : cardLen g * P.val.length ≤ 14387 * 128 := Nat.mul_le_mul hcl (by omega)
    have cl : 64 * g.n + 1568 ≤ cardLen g := by unfold cardLen; omega
    rw [Nat.mul_succ] at b3
    have em : (P.val[j.val]!).val = Q[j.val]! := by rw [← hQ, nats_get]
    have mm := hP.2.2 _ (get_mem jQ)
    have nm := not_mem_take hP.1 jQ
    generalize hm : Q[j.val]! = m at em mm nm
    unfold keygen.encapsulate_all_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut, zref]
    apply spec_bind (card_len_spec U.group)
    intro i2 hi2
    have b5 : i2.val * j.val ≤ Usize.max := by rw [hi2]; omega
    step as ⟨i3, hi3⟩
    rw [hi2] at hi3
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨i5, hi5⟩
    apply spec_bind (srange parts a i5 1568 (by omega) (by omega))
    rintro s ⟨hs, -⟩
    have ks : bytes s.val = keyFor g Q (bytes parts.val) m := by
      rw [hs, bytes_cut, keyFor, ← hm, idx_get hP.1 jQ, ha, hi3, hi4, hn]
    apply spec_bind (sidx P j hj')
    rintro _ rfl
    step as ⟨i7, hi7⟩
    rw [em] at hi7
    apply spec_bind (vidx _ i7 (by omega))
    intro r hr
    have old := h5 m mm.1 mm.2
    rw [if_neg nm] at old
    have er : bytes r.val = cut (bytes coins.val) (32 * (m - 1)) 32 := by
      rw [hr, hi7]; exact (Prod.mk.inj old.2.1).2
    have eF : F m = O.encaps (bytes s.val) (bytes r.val) := by
      simp only [F, sealFor, if_pos (hm ▸ get_mem jQ : m ∈ Q), ks, er]
    apply spec_bind (U.runs.encaps s r)
    rintro (_ | ⟨ct, sec⟩) ⟨k1, k2⟩
    · refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, ?_, fun l l1 l2 => ⟨(h5 l l1 l2).1, ?_⟩⟩
      · rw [take_succ! Q jQ, hm]
        exact ⟨fun c => by simp at c, fun c => by have := c m (by simp); rw [eF, ← k1] at this; simp at this⟩
      · have := (h5 l l1 l2).2
        rw [take_succ! Q jQ, hm]
        by_cases c : l = m
        · subst c; rw [if_pos (by simp), eF, ← k1]; simp
        · simpa [c] using this
    · simp only [uncurry_apply_pair]
      step as ⟨i8, hi8⟩
      apply spec_bind (srange parts a i8 1568 (by omega) (by omega))
      rintro s1 ⟨hs1, -⟩
      apply spec_bind (label_key_spec U.runs s1)
      intro a1 ha1
      rw [hs1, ← hs, ks] at ha1
      apply spec_bind (sidx P j hj')
      rintro _ rfl
      step as ⟨i10, hi10⟩
      apply spec_bind (vmut' d i10 (by omega))
      rintro ⟨_, back1⟩ ⟨-, w1⟩
      apply spec_bind (sidx P j hj')
      rintro _ rfl
      step as ⟨i12, hi12⟩
      apply spec_bind (vmut' c i12 (by omega))
      rintro ⟨_, back2⟩ ⟨-, w2⟩
      apply spec_bind (sidx P j hj')
      rintro _ rfl
      step as ⟨i14, hi14⟩
      apply spec_bind (vmut' _ i14 (by omega))
      rintro ⟨_, back3⟩ ⟨-, w3⟩
      rw [em] at hi10 hi12 hi14
      refine (spec_ok _).2 ⟨_, rfl, by simp [w1, h1], by simp [w2, h2], by simp [w3, h3], ?_, fun l l1 l2 => ?_⟩
      · rw [take_succ! Q jQ, hm]
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, eF, ← k1, ← h4]
        simp
      · have := h5 l l1 l2
        dsimp only
        rw [take_succ! Q jQ, hm, w1, w2, w3, hi10, hi12, hi14, set_get! _ _ _ (by omega), set_get! _ _ _ (by omega),
          set_get! _ _ _ (by omega)]
        by_cases c : l = m
        · subst c
          simp only [if_true, List.mem_append, List.mem_singleton, or_true, eF, ← k1, ha1]
          exact ⟨(k2 _ rfl).le, by simp⟩
        · have c' : l - 1 ≠ m - 1 := by omega
          simpa [c, c'] using this
  · rintro it it' s e h
    unfold keygen.encapsulate_all_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [lQ, ← show P.len.val = P.val.length by simp]⟩

end Refine.RangeKeys
