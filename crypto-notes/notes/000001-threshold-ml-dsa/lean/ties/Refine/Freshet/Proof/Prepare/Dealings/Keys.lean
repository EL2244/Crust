import Refine.Freshet.Proof.Prepare.Dealings.Admit
/-! # Round 3: ciphertexts and secrets -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem arrays_at {n : Usize} (l : List (Std.Array U8 n)) {j : ℕ} (h : j < l.length) : (arrays l)[j]! = bytes (l[j]!).val :=
  RangeKeys.arrays_get l j h
theorem vclone8 (v : alloc.vec.Vec U8) : (core.clone.CloneallocvecVec core.clone.CloneU8).clone v = ok v := vec_clone v

theorem encapsulate_all_spec [X : Ext] (U : On X O grp g) (P : Slice Usize) (parts coins : Slice U8)
    (hP : Inside g (nats P.val)) (hp : parts.val.length = g.shownJoinLen * P.val.length) (hc : 32 * g.s.n ≤ coins.val.length) :
    party.encapsulate_all grp P parts coins ⦃ r =>
      Gives id keysOf (fun k => (keysOf k).Ok g) r (sealAll O g (nats P.val) (bytes parts.val) (bytes coins.val)) ⦄ := by
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have big := usize_big
  have he := kem_len
  have hcl := shown_le U.group.setting.ok
  have lP : P.val.length ≤ g.s.n := by simpa using hP.2.1
  generalize hQ : nats P.val = Q at hP
  have lQ : Q.length = P.val.length := by rw [← hQ, nats_length]
  unfold party.encapsulate_all party.encapsulate_all_loop0 party.encapsulate_all_loop1
  simp only [znew, bind_tc_ok]
  apply spec_bind (vfill _ _ grp.setting.n (array_clone _))
  intro v hv
  apply spec_bind (vfill _ _ grp.setting.n (vclone8 _))
  intro c0 c1
  apply spec_bind (index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec A32)) => s.val.val.length = k ∧
      ∀ j < k, bytes (s.val.val[j]!).val = cut (bytes coins.val) (32 * j) 32)
    (fun s => s.val.val.length = g.s.n ∧
      ∀ j < g.s.n, bytes (s.val.val[j]!).val = cut (bytes coins.val) (32 * j) 32) 0#usize grp.setting.n _ (by simp) (by simp) ?_ ?_)
  rotate_left
  · rintro i it it' z hi e ⟨h2, h3⟩
    unfold party.encapsulate_all_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut]
    step as ⟨a, ha⟩
    apply spec_bind (RangeKeys.salt_from_spec coins a (by omega))
    intro y hy
    apply spec_bind (vpush _ y (by omega))
    rintro z1 ⟨b2, l2⟩
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun j hj => ?_⟩
    dsimp only
    rw [b2, RangeKeys.append_get!]
    split
    · exact h3 j (by omega)
    · rw [show j - z.val.val.length = 0 by omega, show j = i.val by omega, ← ha, ← hy]; rfl
  · rintro it it' s e h
    unfold party.encapsulate_all_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  rintro z0 ⟨c2, c3⟩
  let key (l : ℕ) := cut (bytes parts.val) (g.shownJoinLen * Q.idxOf l + 64 * g.s.n) 1568
  let F (l : ℕ) := O.encaps (key l) (cut (bytes coins.val) (32 * (l - 1)) 32)
  let I (j : ℕ) (s : alloc.vec.Vec A64 × alloc.vec.Vec (alloc.vec.Vec U8) × zeroize.Zeroizing (alloc.vec.Vec A32) × Bool) : Prop :=
    s.1.val.length = g.s.n ∧ s.2.1.val.length = g.s.n ∧ s.2.2.1.val.val.length = g.s.n ∧
      (s.2.2.2 = true ↔ ∀ l ∈ Q.take j, (F l).isSome) ∧ (∀ c ∈ s.2.1.val, c.val = [] ∨ c.val.length = 1568) ∧
      ∀ l, 1 ≤ l → l ≤ g.s.n →
        if l ∈ Q.take j then ∀ y ∈ F l, (bytes (s.2.1.val[l - 1]!).val, bytes (s.2.2.1.val.val[l - 1]!).val) = y ∧
          bytes (s.1.val[l - 1]!).val = keyDig O (key l)
        else (bytes (s.2.1.val[l - 1]!).val, bytes (s.2.2.1.val.val[l - 1]!).val) = ([], cut (bytes coins.val) (32 * (l - 1)) 32) ∧
          bytes (s.1.val[l - 1]!).val = zeros 64
  apply spec_bind (index_loop _ I (I Q.length) 0#usize P.len (v, c0, z0, true) (by simp) ?_ ?_ ?_)
  · rintro ⟨d, c, z, good⟩ ⟨h1, h2, h3, h4, h6, h5⟩
    rw [List.take_length] at h4 h5
    dsimp only at h1 h2 h3 h4 h5 h6
    simp only [uncurry_apply_pair]
    split
    swap
    · exact (spec_ok _).2 (if_neg fun all => ‹¬ _› (h4.2 all))
    have all := h4.1 ‹_›
    have each : ∀ l, 1 ≤ l → l ≤ g.s.n → bytes (d.val[l - 1]!).val = (if l ∈ Q then keyDig O (key l) else zeros 64) ∧
        bytes (c.val[l - 1]!).val = (if l ∈ Q then ((F l).getD ([], [])).1 else []) ∧ bytes (z.val.val[l - 1]!).val =
          if l ∈ Q then ((F l).getD ([], [])).2 else cut (bytes coins.val) (32 * (l - 1)) 32 := fun l l1 l2 => by
      have k2 := h5 l l1 l2
      by_cases m : l ∈ Q
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (all l m)
        rw [if_pos m] at k2
        simp only [if_pos m, hy, Option.getD_some, ← (k2 y hy).1, (k2 y hy).2, and_self]
      · rw [if_neg m] at k2
        simp only [if_neg m, k2.2, (Prod.mk.inj k2.1).1, (Prod.mk.inj k2.1).2, and_self]
    refine (spec_ok _).2 ⟨(if_pos all).trans (congrArg Except.ok (Eq.symm ?_)), by simp [keysOf, h1], by simp [keysOf, owned, h2],
      by simp [keysOf, h3], ?_⟩
    · unfold keysOf
      congr 1
      · exact upto_ext (by simp [h1]) fun l l1 l2 => (arrays_at _ (by dsimp only; omega)).trans (each l l1 l2).1
      · exact upto_ext (by simp [owned, h2]) fun l l1 l2 => (owned_get ..).trans (each l l1 l2).2.1
      · exact upto_ext (by simp [h3]) fun l l1 l2 => (arrays_at _ (by dsimp only; omega)).trans (each l l1 l2).2.2
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact (h6 u hu).imp (fun e => by rw [e]; rfl) fun e => by rw [bytes_length, e]
  · refine ⟨by simp [hv, hn], by simp [c1, hn], c2, by simp, by simp [c1], fun l l1 l2 => ?_⟩
    have a1 : c0.val[l - 1]! = alloc.vec.Vec.new U8 := by rw [c1, getElem!_pos _ _ (by simp; omega)]; simp
    have a2 : v.val[l - 1]! = Array.repeat 64#usize 0#u8 := by rw [hv, getElem!_pos _ _ (by simp; omega)]; simp
    simp only [a1, a2, c3 (l - 1) (by omega), bytes_zeros']
    simp
  · rintro j it it' ⟨d, c, z, good⟩ hj e ⟨h1, h2, h3, h4, h6, h5⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have hj' : j.val < P.val.length := by simpa using hj
    have jQ : j.val < Q.length := by omega
    have b3 : g.shownJoinLen * (j.val + 1) ≤ g.shownJoinLen * P.val.length := Nat.mul_le_mul_left _ hj'
    have b4 : g.shownJoinLen * P.val.length ≤ 13069 * 128 := Nat.mul_le_mul hcl (by omega)
    have cl : 64 * g.s.n + 1568 ≤ g.shownJoinLen := by unfold Group.shownJoinLen; omega
    rw [Nat.mul_succ] at b3
    have em : (P.val[j.val]!).val = Q[j.val]! := by rw [← hQ, nats_get]
    have mm := hP.2.2 _ (get_mem jQ)
    have nm := not_mem_take hP.1 jQ
    generalize hm : Q[j.val]! = m at em mm nm
    obtain ⟨i7, ei7, hi7⟩ := less P.val[j.val]! (k := m - 1) (by omega)
    unfold party.encapsulate_all_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut, zref, RangeKeys.sget P rfl hj', ei7]
    apply spec_bind (shown_join_len_spec U.group)
    intro i2 hi2
    have b5 : i2.val * j.val ≤ Usize.max := by rw [hi2]; omega
    step as ⟨i3, hi3⟩
    rw [hi2] at hi3
    step as ⟨i4, hi4⟩
    step as ⟨a, ha⟩
    step as ⟨i5, hi5⟩
    apply spec_bind (srange parts a i5 1568 (by omega) (by omega))
    rintro s ⟨hs, -⟩
    have ks : bytes s.val = key m := by
      simp only [key]
      rw [hs, bytes_cut, ← hm, idx_get hP.1 jQ, ha, hi3, hi4, hn]
    apply spec_bind (vidx _ i7 (by omega))
    intro r hr
    have old := h5 m mm.1 mm.2
    rw [if_neg nm] at old
    have er : bytes r.val = cut (bytes coins.val) (32 * (m - 1)) 32 := by
      rw [hr, hi7]; exact (Prod.mk.inj old.1).2
    have eF : F m = O.encaps (bytes s.val) (bytes r.val) := by simp only [F, ks, er]
    apply spec_bind (U.runs.encaps s r)
    rintro (_ | ⟨ct, sec⟩) ⟨k1, k2⟩
    · refine (spec_ok _).2 ⟨_, rfl, h1, h2, h3, ?_, h6, fun l l1 l2 => ?_⟩
      · rw [take_succ! Q jQ, hm]
        exact ⟨fun c => by simp at c, fun c => by have := c m (by simp); rw [eF, ← k1] at this; simp at this⟩
      · have := h5 l l1 l2
        rw [take_succ! Q jQ, hm]
        by_cases c : l = m
        · subst c; rw [if_pos (by simp), eF, ← k1]; simp
        · simpa [c] using this
    · simp only [uncurry_apply_pair]
      step as ⟨i8, hi8⟩
      apply spec_bind (srange parts a i8 1568 (by omega) (by omega))
      rintro s1 ⟨hs1, -⟩
      apply spec_bind (label_key_spec U.runs U.wide s1)
      intro a1 ha1
      rw [hs1, ← hs, ks] at ha1
      apply spec_bind (vmut' d i7 (by omega))
      rintro ⟨_, back1⟩ ⟨-, w1⟩
      apply spec_bind (vmut' c i7 (by omega))
      rintro ⟨_, back2⟩ ⟨-, w2⟩
      apply spec_bind (vmut' _ i7 (by omega))
      rintro ⟨_, back3⟩ ⟨-, w3⟩
      refine (spec_ok _).2 ⟨_, rfl, by simp [w1, h1], by simp [w2, h2], by simp [w3, h3], ?_, fun u hu => ?_, fun l l1 l2 => ?_⟩
      · rw [take_succ! Q jQ, hm]
        simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, eF, ← k1, ← h4]
        simp
      · dsimp only at hu
        rw [w2] at hu
        exact (List.mem_or_eq_of_mem_set hu).elim (h6 u) fun e => Or.inr (e ▸ k2 _ rfl)
      · have := h5 l l1 l2
        dsimp only
        rw [take_succ! Q jQ, hm, w1, w2, w3, hi7, set_get! _ _ _ (by omega), set_get! _ _ _ (by omega),
          set_get! _ _ _ (by omega)]
        by_cases c : l = m
        · subst c
          simp only [if_true, List.mem_append, List.mem_singleton, or_true, eF, ← k1, ha1]
          simp
        · have c' : l - 1 ≠ m - 1 := by omega
          simpa [c, c'] using this
  · rintro it it' s e h
    unfold party.encapsulate_all_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [lQ, ← show P.len.val = P.val.length by simp]⟩

end Refine.Freshet.Prepare.Dealings
