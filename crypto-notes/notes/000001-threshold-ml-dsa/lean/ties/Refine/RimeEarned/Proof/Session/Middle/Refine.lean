import Refine.RimeEarned.Proof.Session.Middle.One
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Respond.Tags
/-! # Refine -/
noncomputable section
namespace Refine.RimeEarned.Middle
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}

theorem two_bytes (b : List U8) (i : ℕ) (h : i + 1 < b.length) : bytes [b[i], b[i + 1]] = part (bytes b) i 2 := by
  rw [part, ← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]; rfl

/-- The values of the loop on the attempts after k turns, where G j is what attempt j keeps and sends. -/
structure Turned (ρ : Row) (u : session.Opened) (G : ℕ → Option (Kept × Bytes)) (k : ℕ) (w : session.Opened)
    (kept : alloc.vec.Vec (Option session.Kept)) (bits : alloc.vec.Vec Bool) (values : alloc.vec.Vec U8) : Prop where
  (alike : Alike w u) (length : w.d.nonces.val.length = ρ.K) (later : ∀ j, k ≤ j → w.d.nonces.val[j]? = u.d.nonces.val[j]?)
  (count : kept.val.length = k)
  (kept : ∀ j, ∀ z ∈ kept.val[j]?, ∀ v ∈ w.d.nonces.val[j]?, Option.Rel (IsKept ρ False · v ·) z ((G j).map (·.1)))
  (bits : bits.val = (List.range k).map (G · |>.isSome)) (short : values.val.length ≤ 256 * k)
  (values : bytes values.val = (List.range k).flatMap fun j => (G j).elim [] (·.2))
theorem Turned.succ {u G j w kept bits values} (h : Turned ρ u G j w kept bits values) (hj : j < ρ.K) {w' : session.Opened} {k v}
    {kept' : alloc.vec.Vec (Option session.Kept)} {bits' : alloc.vec.Vec Bool} {values' : alloc.vec.Vec U8} (b1 : Alike w' u)
    (b2 : values'.val.length ≤ values.val.length + 256) (b3 : bytes values'.val = bytes values.val ++ (G j).elim [] (·.2))
    (b5 : w'.d.nonces.val = w.d.nonces.val.set j v) (b6 : Option.Rel (IsKept ρ False · v ·) k ((G j).map (·.1)))
    (e1 : bits'.val = bits.val ++ [core.option.Option.is_some k]) (e2 : kept'.val = kept.val ++ [k]) :
    Turned ρ u G (j + 1) w' kept' bits' values' := by
  obtain ⟨-, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨b1, by simp [b5, a2], fun l hl => ?_, by simp [e2, a4], fun l z hz v' hv' => ?_, ?_, by omega, ?_⟩
  · rw [b5, List.getElem?_set_ne (by omega)]; exact a3 l (by omega)
  · rw [e2] at hz; rw [b5] at hv'
    by_cases c : l < j
    · rw [Option.mem_def, List.getElem?_append_left (by omega)] at hz
      rw [Option.mem_def, List.getElem?_set_ne (by omega)] at hv'
      exact a5 l z hz v' hv'
    · have : l < (kept.val ++ [k]).length := (List.getElem?_eq_some_iff.1 hz).1
      obtain rfl : l = j := by simp at this; omega
      rw [Option.mem_def, List.getElem?_append_right (by omega), a4, Nat.sub_self] at hz
      rw [Option.mem_def, List.getElem?_set_self (by omega)] at hv'
      cases hz; cases hv'; exact b6
  · rw [e1, a6, List.range_succ, List.map_append, List.map_singleton]
    congr 2
    generalize G j = z at b6
    cases z <;> cases b6 <;> rfl
  · rw [b3, a8, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem refine_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d f F} (b : Slice U8) (hu : IsOpened u d) (hF : IsFile f F)
    (hf : Fit p d.owner) (hk : F.Fits d.owner.gid d.owner.ρ) : session.Opened.refine u y account f b
      ⦃ (Ends (IsRefined False) u · (d.refine φ p (bytes account.val) F (bytes b.val)).1) ⦄ := by
  have := @usize_big
  unfold session.Opened.refine Opened.refine
  refine runs_spec u account _ hu.drawn.owner.2.2.2.1 ?_
  unfold session.refine_step
  refine spec_bind (name_fits_spec hy hu.drawn.owner step_vals.2.2.1 b) fun r hr => ?_
  rcases gives_cases hr with ⟨w, rfl, e⟩ | ⟨sx, a, rfl, e, hs⟩
  · simp only [try_err, bind_tc_ok, residual, e, err_bind]; exact (spec_ok _).2 rfl
  have eρ := (of_fits hy hf e).1.symm
  have hg := hs.group
  have eK := hg.row.k
  have eT := hg.row.t
  have zK := hg.row.sizes.K
  have zT := hg.row.sizes.T
  have zP := hg.row.sizes.nP
  have eS := seed_val
  have hB : bitsLen a.g.ρ.K ≤ 17 := by unfold bitsLen; omega
  have lS : (a.g.ρ.members d.set).length = a.g.ρ.T := eρ ▸ hu.set.2.1.2
  simp only [try_ok, bind_tc_ok, e, ok_bind, array_ne, head_val, signer.Signer.group, Resp.still_ok hs, seated_ok hs hu.set hu.mirror eρ.symm (of_fits hy hf e).2.2.1]
  refine spec_bind (row_places_spec hg.row) fun places eP => ?_
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : f.gid ≠ _) (same_array.2 (by rw [hF.names.1, hu.drawn.owner.2.2.1, k.1]))]
    exact (spec_ok _).2 rfl
  next h =>
  have c1 : F.gid = d.owner.gid := by rw [← hF.names.1, ← hu.drawn.owner.2.2.1, (by simpa using h : f.gid = _)]
  have c0 : F.k = a.g.ρ.k := eρ ▸ hk c1
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : f.fd ≠ _) (same_array.2 (by rw [hF.names.2, hu.fd, k.2]))]
    exact (spec_ok _).2 rfl
  next h =>
  rw [need_pos ⟨c1, by rw [← hF.names.2, ← hu.fd, (by simpa using h : f.fd = _)]⟩, ok_bind]
  step as ⟨i, fi⟩
  step as ⟨start, fs⟩
  step as ⟨i1, f1⟩
  step as ⟨i2, f2⟩
  step as ⟨i3, f3⟩
  step as ⟨stop, fp⟩
  rw [fi, eS, eT] at fs
  rw [f2, f1, f3, eS, eT, eK] at fp
  split
  · next h => rw [need_neg (by simp only [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next h =>
  have lb : stop.val ≤ b.val.length := by scalar_tac
  rw [need_pos (by simp only [bytes_length]; omega), ok_bind]
  have ep : stop.val = start.val + bitsLen a.g.ρ.K := by omega
  refine spec_bind (slice_range b start stop _ ep lb) fun s1 ⟨e1, l1⟩ => ?_
  step as ⟨r, hr⟩
  rw [e1, Basics.bytes_part, fs, eK] at hr
  rcases gives_cases hr with ⟨w, rfl, e'⟩ | ⟨named, N, rfl, e', rfl⟩
  · simp only [try_err, bind_tc_ok, residual, e', err_bind]; exact (spec_ok _).2 rfl
  have ln := (takeBits_length (of_must e')).1
  have lc : named.val.count true ≤ a.g.ρ.K := ln ▸ List.count_le_length
  simp only [try_ok, bind_tc_ok, e', ok_bind]
  step as ⟨i6, f6⟩
  rw [deref_val] at f6
  step as ⟨i7, f7⟩
  step as ⟨i8, f8⟩
  split
  · next h =>
    rw [need_neg (by simp only [bne_iff_ne] at h; intro k; apply h; simp only [bytes_length] at k; scalar_tac)]
    exact (spec_ok _).2 rfl
  next h =>
  have lb' : b.val.length = stop.val + 2 * named.val.count true := by simp only [bne_iff_ne, not_not] at h; scalar_tac
  rw [need_pos (by simp only [bytes_length]; omega), ok_bind]
  refine spec_bind (slice_range b 73#usize start (48 * a.g.ρ.T) fs (by omega)) fun seeds ⟨e2, l2⟩ => ?_
  have q : bytes seeds.val = part (bytes b.val) 73 (48 * a.g.ρ.T) := by rw [e2]; exact Basics.bytes_part _ _ _
  obtain ⟨u1, u2⟩ := hu.list
  obtain ⟨u3, u4⟩ := hu.sums
  rw [eρ] at u2 u4
  refine spec_bind (members_spec hg.row u.set) fun v hv => ?_
  rw [hu.set.1] at hv
  refine spec_bind (unpadded_spec C hg v.deref u.list.deref seeds u.sums.deref (by rw [← lS, ← hv]; simp) (by rw [← u2, ← u1]; simp)
    l2 (by rw [deref_val, u3]; exact u4)) fun r hr => ?_
  rw [deref_val, deref_val, deref_val, hv, u1, u3, q] at hr
  refine spec_bind (relayed_spec hr) fun r hr => ?_
  rcases gives_cases hr with ⟨w, rfl, e''⟩ | ⟨base, B, rfl, e'', rfl, k1⟩
  · simp only [try_err, bind_tc_ok, residual, e'', err_bind]; exact (spec_ok _).2 rfl
  simp only [try_ok, bind_tc_ok, e'', ok_bind, lift]
  have hb : base.val.length = a.g.ρ.nP * a.g.ρ.K := by rw [← k1.1]; simp
  let G (j : ℕ) : Option (Kept × Bytes) := if ¬ named.val[j]! then none else refineOne φ a.g F d (bytes seeds.val)
    (part (nats base.val) (a.g.ρ.nP * j) a.g.ρ.nP) j (num (bytes b.val) (stop.val + 2 * (named.val.take j).count true) 2)
  obtain ⟨n1, n2⟩ := hu.drawn.nonces
  have n3 := hu.drawn.fine
  rw [eρ] at n1 n2 n3
  refine spec_bind (Pₘ := fun s : session.Opened × alloc.vec.Vec (Option session.Kept) × alloc.vec.Vec Bool × alloc.vec.Vec U8 =>
    Turned a.g.ρ u G a.g.ρ.K s.1 s.2.1 s.2.2.1 s.2.2.2) ?_ ?_
  · unfold session.refine_step_loop
    refine index_loop _ (fun k (s : session.Opened × alloc.vec.Vec (Option session.Kept) × alloc.vec.Vec Bool × alloc.vec.Vec U8 × Usize) =>
      Turned a.g.ρ u G k s.1 s.2.1 s.2.2.1 s.2.2.2.1 ∧ s.2.2.2.2.val = stop.val + 2 * (named.val.take k).count true) _ _ _ _ (by simp)
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, n1, fun _ _ => rfl, by simp, by simp, by simp, by simp, by simp⟩, by simp⟩ ?_ ?_
    · rintro j it it' ⟨w, kept, bits, values, i⟩ hj e ⟨a0, a9⟩
      dsimp only at a0 a9
      unfold nextOf at e
      unfold session.refine_step_loop.body
      simp only [e, bind_tc_ok, lift]
      have hj' : j.val < named.val.length := by omega
      have l1 := a0.length
      have l2 := a0.short
      step as ⟨t, ht⟩
      have c1 := count_take_succ named.val _ hj'
      have c2 := count_take_le named.val (j.val + 1)
      refine spec_bind (Pₘ := fun r : session.Opened × alloc.vec.Vec U8 × Usize × Option session.Kept => Alike r.1 u ∧
        r.2.1.val.length ≤ values.val.length + 256 ∧ bytes r.2.1.val = bytes values.val ++ (G j.val).elim [] (·.2) ∧
        r.2.2.1.val = stop.val + 2 * (named.val.take (j.val + 1)).count true ∧
        ∃ v, r.1.d.nonces.val = w.d.nonces.val.set j.val v ∧ Option.Rel (IsKept a.g.ρ False · v ·) r.2.2.2 ((G j.val).map (·.1))) ?_ ?_
      · have eF : named.val[j.val]! = t := by rw [ht, getElem!_pos named.val _ hj']
        rw [eF] at c1
        cases t
        · have : G j.val = none := if_pos (by simp [eF])
          simp only [Bool.false_eq_true, if_false, this] at c1 ⊢
          exact (spec_ok _).2 ⟨a0.alike, by simp, by simp, by dsimp only; omega, _, (List.set_getElem_self (by dsimp only; omega)).symm, .none⟩
        simp only [if_true] at c1 ⊢
        step as ⟨i37, f37⟩
        step as ⟨i38, f38⟩
        step as ⟨i39, f39⟩
        have m1 : a.g.ρ.nP * (j.val + 1) ≤ a.g.ρ.nP * a.g.ρ.K := Nat.mul_le_mul_left _ (by omega)
        have m2 : a.g.ρ.nP * a.g.ρ.K ≤ 2048 * 129 := Nat.mul_le_mul zP.2.1 zK.2
        have m3 : a.g.ρ.nP * (j.val + 1) = a.g.ρ.nP * j.val + a.g.ρ.nP := Nat.mul_succ _ _
        refine spec_bind (Usize.mul_spec (by rw [eP]; omega)) fun i52 f52 => ?_
        step as ⟨i54, f54⟩
        refine spec_bind (Usize.mul_spec (by rw [eP, f54]; omega)) fun i55 f55 => ?_
        rw [eP] at f52; rw [eP, f54] at f55
        refine spec_bind (vec_range base i52 i55 a.g.ρ.nP (by omega) (by omega)) fun s ⟨es, ls⟩ => ?_
        have qs : nats s.val = part (nats base.val) (a.g.ρ.nP * j.val) a.g.ρ.nP := by
          rw [es, part, part, nats, nats, List.map_take, List.map_drop, f52]
        have ee : (core.num.U16.from_le_bytes (Array.make 2#usize [i37, i39])).val =
            num (bytes b.val) (stop.val + 2 * (named.val.take j.val).count true) 2 := by
          rw [u16_from_le, num, ← a9, ← two_bytes _ _ (by omega), f37, f39]; simp [f38]
        have hw : w.d.nonces.val[j.val]'(by omega) = u.d.nonces.val[j.val]'(by scalar_tac) := by
          have := a0.later j.val le_rfl
          rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by scalar_tac), Option.some_inj] at this
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := a0.alike
        have one := refine_one_spec C hg hF c0 w d seeds s j (core.num.U16.from_le_bytes (Array.make 2#usize [i37, i39])) values
          (q2 ▸ hu.vw) (q4 ▸ hu.drawn.tk) (q6 ▸ ⟨n3.1, n3.2.1⟩) (by omega) (by omega) (hw ▸ n2 _ _) ls
          (by show seeds.val.length ≤ _; omega) (by show values.val.length ≤ _; omega)
        rw [ee, qs, show refineOne _ _ _ _ _ _ _ _ = G j.val from (if_neg (by simp [eF])).symm] at one
        step with one as ⟨k, w', values', b1, b2, b3, v, b4, b5⟩
        step as ⟨i', hi'⟩
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := b1
        exact ⟨⟨p1.trans q1, p2.trans q2, p3.trans q3, p4.trans q4, p5.trans q5, p6.trans q6, p7.trans q7, p8.trans q8⟩,
          b2, b3, by omega, v, b4, b5⟩
      rintro ⟨w', values', i', k⟩ ⟨b1, b2, b3, b4, v, b5, b6⟩
      dsimp only at b1 b2 b3 b4 b5 b6
      simp only [uncurry_apply_pair]
      have lb : bits.val.length = j.val := by simp [a0.bits]
      have lk := a0.count
      step as ⟨bits', e1⟩
      step as ⟨kept', e2⟩
      exact ⟨_, rfl, a0.succ (by omega) b1 b2 b3 b5 b6 e1 e2, b4⟩
    · rintro it it' ⟨w, kept, bits, values, i⟩ e ⟨a0, -⟩
      unfold nextOf at e
      unfold session.refine_step_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, eK ▸ a0⟩
  rintro ⟨u', kept, bits, values⟩ ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, b2, -, b3, b4, b5, b6, b7⟩
  dsimp only at p1 p2 p3 p4 p5 p6 p7 p8 b2 b3 b4 b5 b6 b7
  simp only [uncurry_apply_pair]
  have l5 : bits.val.length = a.g.ρ.K := by simp [b5]
  refine spec_bind (bare_reply C b _ (by omega) (by simp)) fun o0 ⟨eo0, lo0⟩ => ?_
  refine spec_bind (put_bits_spec _ _ (by simp [l5]; omega)) fun out ho => ?_
  have l6 : out.val.length = 16 + bitsLen a.g.ρ.K := by
    have := congrArg List.length ho
    simpa [bitsToBytes_length, l5, lo0] using this
  refine spec_bind (extend_spec _ _ (by simp [l6]; omega)) fun out' ho' => ?_
  refine spec_bind (slice_range b start stop _ ep lb) fun s8 ⟨e8, l8⟩ => ?_
  refine spec_bind (slice_from b stop lb) fun s9 e9 => ?_
  refine spec_bind (view2_spec C hg.row u'.vw seeds s8 s9 (by simp only [Slice.length, e9, List.length_drop]; omega)) fun vw hvw => ?_
  rw [p2, hu.vw, q, e8, Basics.bytes_part, fs, e9, bytes_drop, fp] at hvw
  simp only [G, q, fp] at b4 b5 b7
  refine (spec_ok _).2 ⟨⟨p3 ▸ hu.drawn.owner, p4 ▸ hu.drawn.tk, p5 ▸ hu.drawn.seeds, ⟨p1 ▸ u1, eρ ▸ u2⟩,
    ⟨rfl, eρ ▸ k1⟩, ⟨eρ ▸ b3, eρ ▸ b2, fun j h h' => ?_⟩, (Prod.mk.inj p7).1 ▸ hu.set, by rw [(Prod.mk.inj p7).1, (Prod.mk.inj p7).2]; exact hu.mirror, hvw, p8 ▸ hu.formed⟩, ?_⟩
  · dsimp only
    rw [eρ]
    exact b4 j _ (List.getElem?_eq_getElem h) _ (List.getElem?_eq_getElem h')
  · show bytes out'.val = _
    rw [ho', bytes_append, ho, eo0, deref_val, deref_val, b5, b7]; rfl
end Refine.RimeEarned.Middle
