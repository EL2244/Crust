import Refine.RimeEarned.Proof.Respond.Clear
/-! # Masked responses -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {sx : signer.Signer} {a : Signer}
theorem reduce_spec (h : IsRow x ρ) (z : Slice Poly) {n Z} (hn : n ≤ 8) (hz : Wraps n z.val Z) (hZ : ∀ p < 256 * n, |Z p| < 2 ^ 31) :
    respond.reduce x.kind z ⦃ r => Words n r.val fun p => Z p % (if ρ.kind = .groups then prime else 2 ^ 20 : ℕ) ⦄ := by
  have lz : z.len.val = n := by simpa using hz.1
  unfold respond.reduce respond.reduce_loop
  refine spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [lz] at hk
  refine index_loop _ (fun k (r : Slice Poly) => Words n r.val fun p => if p < k then Z p % (if ρ.kind = .groups then prime else 2 ^ 20 : ℕ)
    else Z p % 2 ^ 32) _ _ _ _ (by simp) (hz.start _) ?_ ?_
  · intro p it it' r hp e hr
    have lr := hr.1
    unfold respond.reduce_loop.body
    simp only [e, bind_tc_ok, kind_groups h, decide_eq_true_eq, lift]
    refine spec_bind (div_spec p) fun i hi => spec_bind (rem_spec p) fun j hj => ?_
    refine spec_bind (slice_index r i (by omega)) fun t ht => spec_bind (Mldsa.read_spec t j (show _ < 256 by omega)) fun u hu => ?_
    have eu := hr.read (by omega) hi hj ht hu
    refine spec_bind (Pₘ := fun s : U32 => (s.val : ℤ) = Z p.val % (if ρ.kind = .groups then prime else 2 ^ 20 : ℕ)) ?_ fun s hs => ?_
    · split
      · have b := abs_lt.1 (hZ p.val (by omega))
        have e : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 u)).val = Z p.val := by
          rw [core.convert.num.FromI64I32.from_val_eq, UScalar.hcast_val_eq, eu, Int.bmod_def]
          simp only [IScalarTy.I32_numBits_eq]
          split <;> omega
        exact spec_mono (reduce_signed_spec _ (by rw [e, abs_lt]; omega)) fun s hs => by rw [hs, e]
      · refine (spec_ok _).2 ?_
        rw [Scalar.and_low (k := 20) rfl]; omega
    refine spec_bind (div_spec p) fun i2 hi2 => spec_bind (rem_spec p) fun j2 hj2 => spec_bind (slice_mut r i2 (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨e2, hback⟩
    refine spec_bind (Array.update_spec a2 j2 s (by simp; omega)) fun a3 e3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    exact hr.write (by omega) hi2 hj2 e2 e3 hs
  · intro it it' r e hr
    unfold respond.reduce_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.stop hk⟩
theorem mask_label_spec (C : Laws φ) (vw) (j : Usize) (hj : j.val < 2 ^ 16) {u z} (hu : IsReady ρ u z) :
    respond.mask_label vw j u ⦃ r => bytes r.val = φ.H "mask" [bytes vw.val, le 2 j.val, z.ctilde, signs z.c] ⦄ := by
  have := @usize_big
  unfold respond.mask_label
  refine spec_bind (Pₘ := fun r : session.Ready × Array U8 256#usize => r.1 = u ∧ ∀ i < 256, (r.2.val[i]!).val = (co z.c i % 256).toNat) ?_ ?_
  · unfold respond.mask_label_loop
    refine index_loop _ (fun k (s : Array U8 256#usize) => ∀ i < k, (s.val[i]!).val = (co z.c i % 256).toNat) _ _ _ _ (by simp)
      (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · intro i it it' s hi e hs
      have hi : i.val < 256 := hi
      unfold respond.mask_label_loop.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (array_index u.c i hi) fun y hy => spec_bind (Mldsa.centre_spec y (hy ▸ hu.c.1 _ hi)) fun b hb => ?_
      refine spec_bind (Array.update_spec s i _ (by simpa using hi)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
      rw [hs', Mldsa.set_get _ _ _ _ hi]
      split
      · subst k; rw [IScalar.hcast_val_eq, hb, hy, centre_byte hu.c hi]; rfl
      · exact hs k (by omega)
    · intro it it' s e hs
      unfold respond.mask_label_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
  rintro ⟨_, s⟩ ⟨rfl, s1⟩
  dsimp only at s1 hu
  have es : bytes s.val = signs z.c := by
    have : s.val = (List.range 256).map (s.val[·]!) := ext_get (by simp) fun k hk => by
      have : k < 256 := by simpa using hk
      simp [getElem!_pos, this]
    rw [signs, this, bytes, List.map_map, ← List.flatMap_singleton' ((List.range 256).map _), List.flatMap_map]
    exact List.flatMap_congr fun k hk => by rw [← s1 k (by simpa using hk), le_one]; rfl
  obtain ⟨ec, lc⟩ := hu.ctilde
  rw [← ec, bytes_length] at lc
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (h_spec _ "mask" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec h1 _ (by omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  have l3 : f3.input.length ≤ 154 := by rw [l3, l2, l1]; simp; omega
  refine spec_bind (part_spec h3 _ (by simp at l3 ⊢; omega)) fun f4 ⟨h4, _⟩ => ?_
  refine spec_mono (public_spec C h4 _) fun r ea => ?_
  have ej : (UScalar.cast .U16 j).val = j.val := by simp; omega
  rw [ea, ← ec, ← es, ej]; simp [Head.hash]
omit [rime_earned.Ext] in section
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ y ∈ l, f y = some (g y)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [h y (by simp), ih fun z hz => h z (by simp [hz])]
theorem mapM_none {α β : Type} {f : α → Option β} {l : List α} {y} (hy : y ∈ l) (h : f y = none) : l.mapM f = none := by
  induction l with
  | nil => cases hy
  | cons z l ih =>
    rcases List.mem_cons.1 hy with rfl | c
    · simp [h]
    · simp [ih c]
theorem sum_small {α : Type} (l : List α) (f : α → ℤ) {b : ℤ} (h : ∀ y, |f y| ≤ b) : |(l.map f).sum| ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    have := abs_add_le (f y) (l.map f).sum; have := h y; linarith
end
/-- z holds values of 20 bits whose encoding is b. -/
def Packs (n : ℕ) (z : alloc.vec.Vec Poly) (b : Bytes) : Prop := ∃ W, Words n z.val W ∧ (∀ p < 256 * n, W p < 2 ^ 20) ∧ b = packed 20 n W
theorem masked_spec (C : Laws φ) (hs : IsSigner sx a) (nf : a.g.ρ.kind ≠ .fixed) (set : U64)
    (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (lb) (share : Slice SignedPoly) {X}
    (hx : Holds a.g.ρ.l share.val X ∧ Within (256 * a.g.ρ.l) (2 ^ 24) X) {u z} (hu : IsReady a.g.ρ u z) {vw j}
    (hl : bytes lb.val = φ.H "mask" [vw, le 2 j, z.ctilde, signs z.c]) :
    respond.masked sx set lb share u ⦃ r => Option.Rel (Packs a.g.ρ.l) r.1 (a.masked φ set.val vw X j z) ⦄ := by
  have := hs.group.row.sizes.k
  unfold respond.masked Signer.masked
  refine spec_bind (unmasked_spec hu share hx) fun w hw => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, ← hl]
  refine spec_bind (add_masks_spec C hs nf set hq lb w.slice hw) ?_
  rintro ⟨⟨b, met⟩, s⟩ ⟨g1, g2, g3⟩
  dsimp only at g1
  simp only [uncurry_apply_pair]
  split <;> rename_i c
  swap
  · obtain ⟨l, l1, l2⟩ : ∃ l ∈ a.others set.val, ¬ (a.mask φ (bytes lb.val) l).isSome := by simpa [g1] using c
    rw [mapM_none l1 (by rw [Option.not_isSome_iff_eq_none.1 l2]; rfl)]
    exact (spec_ok _).2 .none
  rw [mapM_some (g := fun l p => if a.i < l then raw φ a (bytes lb.val) l p else -raw φ a (bytes lb.val) l p) fun l hl => by
    rw [raw_of (g1.1 c l hl)]; rfl]
  refine spec_bind (reduce_spec hs.group.row _ (by omega) g3 fun p hp => ?_) fun r hr => (spec_ok _).2 (.some ⟨_, hr, fun p _ => ?_, ?_⟩)
  · have := unmasked_small hu hx.2 hp
    have := abs_le.1 (sum_small (a.others set.val) (fun l => if a.i < l then raw φ a (bytes lb.val) l p else -raw φ a (bytes lb.val) l p)
      (b := 2 ^ 20) fun l => by split <;> simp only [abs_neg, raw_range])
    rw [abs_lt]; omega
  · refine (Int.emod_lt_of_pos _ ?_).trans_le ?_ <;> split <;> decide
  · simp only [List.map_map, Function.comp_def]
theorem all_masked_spec (C : Laws φ) (hs : IsSigner sx a) (nf : a.g.ρ.kind ≠ .fixed) (set mirror : U64)
    (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) (vw) (share : Slice SignedPoly) {X}
    (hx : Holds a.g.ρ.l share.val X ∧ Within (256 * a.g.ρ.l) (2 ^ 24) X) (ready : Slice (Option session.Ready)) {f : ℕ → Option Ready}
    (hr : ready.length ≤ 129 ∧ ∀ j (h : j < ready.val.length), Option.Rel (IsReady a.g.ρ) ready.val[j] (f j))
    (list : Slice Usize) (hl : list.length ≤ 4 ∧ ∀ j ∈ nats list.val, j < ready.length ∧ (f j).isSome) :
    respond.all_masked sx set mirror vw share ready list ⦃ r =>
      let m := (nats list.val).mapM fun j => a.masked φ set.val (bytes vw.val) X j ((f j).getD default)
      if r.1.val.length = list.val.length then ∃ b ∈ m, List.Forall₂ (Packs a.g.ρ.l) r.1.val b else m = none ⦄ := by
  have big := usize_big
  have l4 : list.val.length ≤ 4 := hl.1
  have l129 : ready.val.length ≤ 129 := hr.1
  unfold respond.all_masked respond.all_masked_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec Poly) × Bool) =>
    let m := ((nats list.val).take k).mapM fun j => a.masked φ set.val (bytes vw.val) X j ((f j).getD default)
    r.1.val.length ≤ k ∧ if r.1.val.length = k then ∃ b ∈ m, List.Forall₂ (Packs a.g.ρ.l) r.1.val b else m = none) _ _ _ _ (by simp)
    ⟨by simp, by simp⟩ ?_ ?_
  · rintro m it it' ⟨r, named⟩ hm e ⟨a1, a2⟩
    dsimp only at a1 a2
    have hm : m.val < list.val.length := by simpa using hm
    obtain ⟨li, u, eu, hu⟩ := flagged_at hr.2 hl.2 hm
    unfold respond.all_masked_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index list m hm) fun i hi => spec_bind (slice_index ready i (hi ▸ li)) fun o eo => ?_
    rw [eo, hi, eu, take_mapM _ _ _ (by rwa [nats_length]), nats_at]
    refine spec_bind (slice_index list m hm) fun i' hi' => spec_bind (mask_label_spec C vw i' (by rw [hi']; omega) hu) fun lb hlb => ?_
    refine spec_bind (masked_spec C hs nf set hq lb share hx hu hlb) fun ⟨o2, met⟩ h2 => ?_
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    dsimp only at h2
    rw [hi'] at h2
    generalize a.masked φ set.val (bytes vw.val) X (list.val[m.val]!).val _ = y at h2 ⊢
    cases h2 with
    | none => exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; rw [if_neg (by omega)]; simp⟩
    | @some z y h2 =>
    refine spec_bind (alloc.vec.Vec.push_spec r z (by omega)) fun r' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only
    rw [e', List.length_append, List.length_singleton]
    refine ⟨by omega, ?_⟩
    by_cases c : r.val.length = m.val
    · rw [if_pos c] at a2
      obtain ⟨b, b1, b2⟩ := a2
      rw [if_pos (by omega), show List.mapM _ _ = some b from b1]
      exact ⟨b ++ [y], rfl, List.rel_append b2 (.cons h2 .nil)⟩
    · rw [if_neg c] at a2
      rw [if_neg (by omega), a2]; rfl
  · rintro it it' ⟨r, named⟩ e ⟨-, a2⟩
    unfold respond.all_masked_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a2
    exact (spec_ok _).2 ⟨_, rfl, by simpa using a2⟩
theorem put_responses_spec (C : Laws φ) (hs : IsSigner sx a) (set mirror : U64) (hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val)
    (hm : set.val + mirror.val = 2 ^ 64 - 1) (vw)
    (share : Slice SignedPoly) {X} (hx : Holds a.g.ρ.l share.val X ∧ Within (256 * a.g.ρ.l) (2 ^ 24) X)
    (ready : Slice (Option session.Ready)) {f : ℕ → Option Ready}
    (hr : ready.length ≤ 129 ∧ ∀ j (h : j < ready.val.length), Option.Rel (IsReady a.g.ρ) ready.val[j] (f j))
    (list : Slice Usize) (hl : list.length ≤ 4 ∧ ∀ j ∈ nats list.val, j < ready.length ∧ (f j).isSome) (out : alloc.vec.Vec U8)
    (ho : out.length ≤ 2 ^ 16) : respond.put_responses sx set mirror vw share ready list out ⦃ r out' =>
      Gives (fun _ z => bytes out'.val = bytes out.val ++ z) r
        (must .nobody (a.responses φ set.val (bytes vw.val) X ((nats list.val).map fun j => (j, (f j).getD default)))) ⦄ := by
  have sz := hs.group.row.sizes; have := sz.k
  have l4 : list.val.length ≤ 4 := hl.1
  have ho' : out.val.length ≤ 2 ^ 16 := ho
  unfold respond.put_responses Signer.responses
  rw [kind_fixed hs.group.row, bind_tc_ok]
  split <;> rename_i c <;> rw [decide_eq_true_eq] at c
  · rw [if_pos c, still_ok hs, bind_tc_ok, try_ok, bind_tc_ok]
    refine spec_bind (put_all_clear_spec sz share hx ready hr.2 list hl out ho) fun r h => (spec_ok _).2 ?_
    simp only [List.map_map, Function.comp_def] at h ⊢
    exact h
  rw [if_neg c, List.mapM_map]
  obtain ⟨p1, p2, p3⟩ := hs.party
  refine spec_bind (Only.both (all_masked_spec C hs c set mirror hq vw share hx ready hr list hl)
    (named_only hs.group.row ⟨by omega, by omega⟩ set mirror vw share ready list)) fun ⟨all, named⟩ ⟨h, n⟩ => ?_
  obtain rfl : named = true := n.2 (.inl (by rw [p1, own_in hq.2]; exact hm))
  simp only [uncurry_apply_pair, if_true]
  simp only [Function.comp_def] at h ⊢
  rw [still_ok hs, bind_tc_ok, try_ok, bind_tc_ok]
  dsimp only
  split <;> rename_i d
  · rw [if_neg (by scalar_tac)] at h
    rw [h]; exact (spec_ok _).2 rfl
  have la : all.val.length = list.val.length := by scalar_tac
  rw [if_pos la] at h
  obtain ⟨b, b1, b2⟩ := h
  rw [show List.mapM _ _ = some b from b1]
  have lb := b2.length_eq
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = bytes out.val ++ b.flatten) ?_ fun r hr => (spec_ok _).2 hr
  unfold respond.put_responses_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + 4480 * k ∧
    bytes r.val = bytes out.val ++ (b.take k).flatten) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨a1, a2⟩
    have hk : k.val < all.val.length := by simpa using hk
    obtain ⟨W, w1, w2, w3⟩ := (List.forall₂_iff_get.1 b2).2 k.val hk (by omega)
    simp only [List.get_eq_getElem] at w1 w3
    unfold respond.put_responses_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index all k hk) fun w hw => ?_
    rw [getElem!_pos all.val _ hk] at hw
    refine spec_bind (put_values_spec _ 20#u32 r (m := 20) (n := a.g.ρ.l) (Z := W) rfl (by omega) (by omega) (by rw [deref_val, hw]; exact w1) w2
      (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length h'
      rw [List.length_append, packed_length _ _ _ (by omega), bytes_length, bytes_length] at this
      omega
    · rw [h', a2, List.take_succ_eq_append_getElem (by omega), List.flatten_append, w3]; simp
  · rintro it it' r e ⟨-, a2⟩
    unfold respond.put_responses_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [vec_len_val]; omega)] at a2⟩
end Refine.RimeEarned.Resp
