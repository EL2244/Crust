import Refine.Glaze.Proof.Combine.Finish
/-! # Combine -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow
open Common (Bytes Fq q modpm)
open Fips204 (R Rq R2 real pkDecode toRq modq ringProduct hintFor useHint highBits)
open Mldsa (par ri rq r2 vi vq v2 used Red AllRed IsMatrix assembleOn ballLoop centre1 Poly Hint intProduct)
open Ans (q_eq get_set cast_mod lt_q small_get)
namespace Comb

theorem add_response_spec (hw : Words64) (z : Slice U32) (resp : Slice U8) (hn : z.val.length < 2 ^ 40)
    (hz : ∀ x < z.val.length, (z.val[x]!).val < q) : session.add_response z resp ⦃ b z' =>
      z'.val.length = z.val.length ∧ (∀ x < z.val.length, (z'.val[x]!).val < q) ∧
      match unpack 23 z.val.length (bytes resp.val) with
      | none => b = false
      | some v => (b = true ↔ ∀ y ∈ v, y < q) ∧ ∀ x < z.val.length, ((z'.val[x]!).val : Fq) = (z.val[x]!).val + (v[x]! : ℕ) ⦄ := by
  have hQ : (IScalar.hcast UScalarTy.U64 params.Q).val = q := by
    have := Q_val
    rw [q_eq]; simp only [params.Q]; decide
  unfold session.add_response
  step with unpack_bits_spec hw resp 23#u32 z.len (by decide) (by decide) (by simpa using hn) as ⟨o, ho⟩
  have ho : o.map (nats ·.val) = unpack 23 z.val.length (bytes resp.val) := by simpa using ho
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, hz, rfl⟩
  | some v =>
    obtain ⟨vl, vb⟩ := unpack_shape ho.symm
    have vl' : v.val.length = z.val.length := by simpa using vl
    have vg : ∀ x < z.val.length, (nats v.val)[x]! = (v.val[x]!).val := fun x hx => by
      rw [getElem!_pos (nats v.val) x (by rw [nats_length, vl']; exact hx), getElem!_pos v.val x (by omega)]; simp [nats]
    simp only [Option.map_some]
    unfold session.add_response_loop
    refine index_loop _ (fun k (s : Slice U32 × Bool) => s.1.val.length = z.val.length ∧
      (∀ x < z.val.length, (s.1.val[x]!).val < q) ∧
      (∀ x < k, ((s.1.val[x]!).val : Fq) = (z.val[x]!).val + ((nats v.val)[x]! : ℕ)) ∧ (∀ x, k ≤ x → s.1.val[x]! = z.val[x]!) ∧
      (s.2 = true ↔ ∀ x < k, (nats v.val)[x]! < q)) _ _ _ _ (Nat.zero_le _)
      ⟨rfl, hz, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl,
        by simp only [true_iff]; exact fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨s, b⟩ hi e ⟨a1, a2, a3, a4, a5⟩
      dsimp only at a1 a2 a3 a4 a5
      have hi : i.val < z.val.length := by simpa using hi
      simp only [session.add_response_loop.body, e, bind_tc_ok, lift]
      step with vec_read v i (by omega) as ⟨u, eu⟩
      step with Mldsa.Verifier.slice_read s i (by omega) as ⟨w, ew⟩
      step with vec_read v i (by omega) as ⟨u', eu'⟩
      have ub : u'.val < 2 ^ 23 := by
        rw [eu', ← vg _ hi, getElem!_pos (nats v.val) _ (by rw [nats_length, vl']; exact hi)]; exact vb _ (List.getElem_mem _)
      step with Mldsa.reduce_spec u' (by omega) as ⟨m, em⟩
      step with Mldsa.add_spec w m (ew ▸ a2 _ hi) (by rw [em]; exact Nat.mod_lt _ (by decide)) as ⟨t, t1, t2⟩
      step as ⟨s', es⟩
      have g : ∀ x, s'.val[x]! = if x = i.val then t else s.val[x]! := fun x => by
        rw [es, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      refine ⟨_, rfl, by simp [es, a1], fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · dsimp only; rw [g]; split
        · exact t1
        · exact a2 x hx
      · dsimp only; rw [g]; split
        · rename_i c; rw [c, t2, em, ew, a4 _ le_rfl, vg _ hi, eu', ZMod.natCast_mod]
        · exact a3 x (by omega)
      · dsimp only; rw [g, if_neg (by omega), a4 x (by omega)]
      · dsimp only
        rw [Bool.and_eq_true, a5, Nat.forall_lt_succ_right, decide_eq_true_eq, vg _ hi, ← eu, ← hQ]
        rfl
    · rintro it it' ⟨s, b⟩ e ⟨a1, a2, a3, -, a5⟩
      simp only [session.add_response_loop.body, e, bind_tc_ok]
      have n : (Slice.len z).val = z.val.length := by simp
      rw [n] at a3 a5
      refine (spec_ok _).2 ⟨_, rfl, a1, a2, a5.trans ⟨fun h y hy => ?_, fun h x hx => ?_⟩, a3⟩
      · obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hy
        rw [← getElem!_pos _ x hx]; exact h x (vl ▸ hx)
      · rw [getElem!_pos _ x (vl ▸ hx)]; exact h _ (List.getElem_mem _)

theorem add_all_responses_spec (hw : Words64) (rs : Slice (Slice U8)) (n : ℕ) (hn : n < 2 ^ 40) (m : ℕ) :
    ∀ (a : Usize) (z : Slice U32), rs.val.length - a.val = m → z.val.length = n → (∀ x < n, (z.val[x]!).val < q) →
    session.add_all_responses z rs a ⦃ b z' => z'.val.length = n ∧ (∀ x < n, (z'.val[x]!).val < q) ∧
      match ((parts rs.val).drop a.val).mapM (unpack 23 n) with
      | none => b = false
      | some v => (b = true ↔ ∀ r ∈ v, ∀ y ∈ r, y < q) ∧
        (b = true → ∀ x < n, ((z'.val[x]!).val : Fq) = (z.val[x]!).val + ((v.map (·[x]!)).sum : ℕ)) ⦄ := by
  induction m with
  | zero =>
    intro a z h lz hz
    rw [session.add_all_responses, if_pos (by scalar_tac), List.drop_of_length_le (by simp [parts]; omega)]
    exact (spec_ok _).2 ⟨lz, hz, by simp, by simp⟩
  | succ m ih =>
    intro a z h lz hz
    have ha : a.val < rs.val.length := by omega
    have dr : (parts rs.val).drop a.val = bytes (rs.val[a.val]).val :: (parts rs.val).drop (a.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [parts] using ha)]; simp [parts]
    rw [session.add_all_responses, if_neg (by scalar_tac), dr, List.mapM_cons]
    step as ⟨s, es⟩
    step as ⟨s', _⟩
    step with add_response_spec hw z s (by omega) (lz ▸ hz) as ⟨b, z1, l1, r1, v1⟩
    rw [lz] at l1 r1 v1
    rw [← es]
    cases hu : unpack 23 n (bytes s.val) with
    | none =>
      rw [hu] at v1
      rw [if_neg (by simp [v1])]
      exact (spec_ok _).2 ⟨l1, r1, rfl⟩
    | some v =>
      rw [hu] at v1
      split
      · rename_i gb
        step as ⟨a1, e1⟩
        refine spec_mono (ih a1 z1 (by omega) l1 r1) ?_
        rintro ⟨b2, z2⟩ ⟨l2, r2, v2⟩
        refine ⟨l2, r2, ?_⟩
        rw [e1] at v2
        cases hv : ((parts rs.val).drop (a.val + 1)).mapM (unpack 23 n) with
        | none => rw [hv] at v2; exact v2
        | some vs =>
          rw [hv] at v2
          refine ⟨?_, fun g x hx => ?_⟩
          · show b2 = true ↔ ∀ r ∈ v :: vs, ∀ y ∈ r, y < q
            rw [List.forall_mem_cons, ← v2.1, and_iff_right (v1.1.1 gb)]
          · show _ = _ + ((((v :: vs).map (·[x]!)).sum : ℕ) : Fq)
            rw [v2.2 g x hx, v1.2 x hx, List.map_cons, List.sum_cons]; push_cast; ring
      · rename_i gb
        refine (spec_ok _).2 ⟨l1, r1, ?_⟩
        cases hv : ((parts rs.val).drop (a.val + 1)).mapM (unpack 23 n) with
        | none => rfl
        | some vs =>
          refine ⟨?_, fun g => absurd g (by simp)⟩
          show false = true ↔ ∀ r ∈ v :: vs, ∀ y ∈ r, y < q
          rw [List.forall_mem_cons, ← v1.1]; simp [gb]

theorem zeros_get (i : ℕ) (hi : i < 256) : ((Array.repeat 256#usize 0#i64).val[i]!).val = 0 := by
  rw [Array.repeat_val, getElem!_pos _ i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]; rfl
theorem offset_zero (e b i : ℕ) :
    offset (e, b) 0 i = if e < 256 then (if i = e then 1 else 0) else if i = e - 256 then -1 else 0 := if_pos rfl
theorem offset_rest (e b i : ℕ) {j : ℕ} (h : j ≠ 0) : offset (e, b) j i = if j = 1 ∧ i = b then 1 else 0 := if_neg h

theorem offset_spec (f : params.Format) (pick : steer.Pick) (h1 : pick.offset.1.val < 512) (h2 : pick.offset.2.val < 256) :
    steer.offset f pick ⦃ u => u.val.length = (par (setOf f)).l ∧
      ∀ j < (par (setOf f)).l, ∀ i < 256, ((u.val[j]!).val[i]!).val = (pickOf pick).shift j i ⦄ := by
  obtain ⟨-, -, l2⟩ := format_sizes f
  have cl : (core.clone.CloneArray 256#usize core.clone.CloneI64).clone (Array.repeat 256#usize 0#i64) =
      ok (Array.repeat 256#usize 0#i64) := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64
      (Array.repeat 256#usize 0#i64) fun x _ => rfl)
    exact e
  unfold steer.offset
  step as ⟨l, hl⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ l cl) fun u ⟨eu, lu⟩ => ?_
  have lu' : u.val.length = (par (setOf f)).l := by rw [← hl, ← lu]
  have ug : ∀ j < (par (setOf f)).l, u.val[j]! = Array.repeat 256#usize 0#i64 := fun j hj => by
    rw [eu, getElem!_pos _ _ (by simpa [hl] using hj)]; simp
  obtain ⟨⟨e, b⟩, fst, w1, ct, c⟩ := pick
  have rest (j i : ℕ) (h : j ≠ 0) : (pickOf ⟨(e, b), fst, w1, ct, c⟩).shift j i = offset (e.val, b.val) j i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rfl
  generalize ep : pickOf ⟨(e, b), fst, w1, ct, c⟩ = P at rest
  dsimp only at h1 h2 ⊢
  have last (u1 : Vec Ints) (l1 : u1.val.length = (par (setOf f)).l)
      (g0 : ∀ i < 256, ((u1.val[0]!).val[i]!).val = P.shift 0 i)
      (g1 : ∀ j < (par (setOf f)).l, j ≠ 0 → u1.val[j]! = Array.repeat 256#usize 0#i64) :
      (do let (a1, back) ← alloc.vec.Vec.index_mut_usize u1 1#usize
          let a2 ← Array.update a1 b 1#i64
          ok (back a2)) ⦃ u => u.val.length = (par (setOf f)).l ∧
        ∀ j < (par (setOf f)).l, ∀ i < 256, ((u.val[j]!).val[i]!).val = P.shift j i ⦄ := by
    step as ⟨a1, back, ea, eb⟩
    step as ⟨a2, e2⟩
    refine ⟨by rw [eb]; simp [l1], fun j hj i hi => ?_⟩
    have a1' : a1 = Array.repeat 256#usize 0#i64 := by rw [ea, ← g1 1 (by omega) (by omega), getElem!_pos]
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by rw [l1]; show 1 < _; omega)]
    show ((if j = 1 then a2 else u1.val[j]!).val[i]!).val = _
    by_cases c : j = 1
    · rw [if_pos c, e2, Mldsa.set_get _ _ _ _ h2, a1', rest _ _ (by omega), offset_rest _ _ _ (by omega)]
      by_cases d : i = b.val
      · rw [if_pos d, if_pos ⟨c, d⟩]; rfl
      · rw [if_neg d, if_neg (fun h => d h.2), zeros_get i hi]
    · rw [if_neg c]
      by_cases d : j = 0
      · rw [d]; exact g0 i hi
      · rw [g1 j hj d, zeros_get i hi, rest _ _ d, offset_rest _ _ _ d, if_neg (fun h => c h.1)]
  show WP.spec ((if e ≥ 256#usize then _ else _) >>= _) _
  refine spec_bind (?_ : WP.spec _ fun u1 : Vec Ints => u1.val.length = (par (setOf f)).l ∧
    (∀ i < 256, ((u1.val[0]!).val[i]!).val = offset (e.val, b.val) 0 i) ∧
    ∀ j < (par (setOf f)).l, j ≠ 0 → u1.val[j]! = Array.repeat 256#usize 0#i64) fun u1 h => ?_
  swap
  · cases fst with
    | none =>
      simp only [bind_tc_ok]
      exact last u1 h.1 (fun i hi => by rw [h.2.1 i hi, ← ep]; rfl) h.2.2
    | some v =>
      have l0 : 0 < u1.val.length := by rw [h.1]; omega
      refine spec_bind (Pₘ := fun u2 : Vec Ints => u2.val = u1.val.set 0 v) (by step as ⟨a1, back, ea, eb⟩; simp [eb]) fun u2 eb => ?_
      have g : ∀ j, u2.val[j]! = if j = 0 then v else u1.val[j]! := fun j => by rw [eb, get_set _ _ _ _ l0]
      exact last u2 (by rw [eb]; simp [h.1]) (fun i hi => by rw [g, if_pos rfl, ← ep, ← ip_get! _ _ hi]; rfl)
        fun j hj d => by rw [g, if_neg d, h.2.2 j hj d]
  split
  · rename_i c
    have c' : 256 ≤ e.val := c
    step as ⟨a1, back, ea, eb⟩
    step as ⟨i1, e1⟩
    step as ⟨a2, e2⟩
    have a1' : a1 = Array.repeat 256#usize 0#i64 := by rw [ea, ← ug 0 (by omega), getElem!_pos]
    have g : ∀ j, (back a2).val[j]! = if j = 0 then a2 else u.val[j]! := fun j => by
      rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by rw [lu']; show 0 < _; omega)]; rfl
    refine ⟨by rw [eb]; simp [lu'], fun i hi => ?_, fun j hj d => by rw [g, if_neg d, ug j hj]⟩
    rw [g, if_pos rfl, e2, Mldsa.set_get _ _ _ _ (by show i1.val < 256; omega), a1', offset_zero, if_neg (show ¬ e.val < 256 by omega), e1]
    split
    · rfl
    · exact zeros_get i hi
  · rename_i c
    have c' : ¬ 256 ≤ e.val := c
    step as ⟨a1, back, ea, eb⟩
    step as ⟨a2, e2⟩
    have a1' : a1 = Array.repeat 256#usize 0#i64 := by rw [ea, ← ug 0 (by omega), getElem!_pos]
    have g : ∀ j, (back a2).val[j]! = if j = 0 then a2 else u.val[j]! := fun j => by
      rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by rw [lu']; show 0 < _; omega)]; rfl
    refine ⟨by rw [eb]; simp [lu'], fun i hi => ?_, fun j hj d => by rw [g, if_neg d, ug j hj]⟩
    rw [g, if_pos rfl, e2, Mldsa.set_get _ _ _ _ (by show e.val < 256; omega), a1', offset_zero, if_pos (show e.val < 256 by omega)]
    split
    · rfl
    · exact zeros_get i hi

theorem centred_sum_spec (u cu : Ints) (sum : Slice U32) (hl : sum.val.length = 256) (hu : Small 40 (ip u)) (hc : Small 49 (ip cu))
    (hs : ∀ i < 256, (sum.val[i]!).val < q) : session.centred_sum u sum cu ⦃ z => ∀ i < 256, (z.val[i]!).val =
      modpm ((((u.val[i]!).val : ℤ) : Fq) + (sum.val[i]!).val - ((cu.val[i]!).val : ℤ)).val q ⦄ := by
  unfold session.centred_sum session.centred_sum_loop
  have hN : ring.N.val = 256 := by simp [ring.N]
  refine spec_mono (fill_loop _ (fun i (v : I64) => v.val =
    modpm ((((u.val[i]!).val : ℤ) : Fq) + (sum.val[i]!).val - ((cu.val[i]!).val : ℤ)).val q) _ _ _ (Nat.zero_le _) hN.le ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hN ▸ hi
    simp only [session.centred_sum_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec u i hi as ⟨a, ea⟩
    step with Mldsa.Verifier.slice_read sum i (by omega) as ⟨s, es⟩
    have b1 := small_get hu _ hi
    have b2 := small_get hc _ hi
    have b3 := hs _ hi
    rw [← ea, abs_lt] at b1
    rw [← es, q_eq] at b3
    have s' : (UScalar.hcast IScalarTy.I64 s).val = s.val := by
      rw [UScalar.hcast_val_eq]
      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
    step as ⟨t, et⟩
    step with Mldsa.read_spec cu i hi as ⟨d, ed⟩
    rw [← ed, abs_lt] at b2
    step as ⟨x, ex⟩
    have : x.val.natAbs < 2 ^ 50 := by omega
    step with Mldsa.reduce_signed_spec as ⟨r, er⟩
    step with Mldsa.centre_spec r (lt_q er) as ⟨m, em⟩
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    have : (IScalar.cast IScalarTy.I64 m).val = m.val := by scalar_tac
    rw [this, em, ← ea, ← es, ← ed, ← ZMod.val_cast_of_lt (lt_q er), cast_mod er, ex, et, s']
    push_cast; rfl
  · intro it it' y e; simp [session.centred_sum_loop.body, e]
  · rintro r ⟨h, -⟩ i hi
    exact h i (Nat.zero_le _) (hN ▸ hi)

theorem centre_times_spec (g : session.Group) (c : Ints) (j : Usize) (hc : Small 1 (ip c))
    (hu : ∀ u ∈ g.centre, j.val < u.length ∧ ∀ x ∈ u.val, Small 40 (ip x)) : session.centre_times g c j ⦃ r =>
      Small 49 (ip r) ∧ ∀ i (hi : i < 256), (r.val[i]!).val =
        (g.centre.map (·.val.map ip)).elim (0 : ℤ) fun u => (intProduct u[j.val]! (ip c))[i] ⦄ := by
  unfold session.centre_times
  cases e : g.centre with
  | none =>
    refine (spec_ok _).2 ⟨fun v hv => ?_, fun i hi => zeros_get i hi⟩
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [← getElem!_pos _ i hi, ip_get! _ _ hi, zeros_get i hi]; decide
  | some u =>
    obtain ⟨h1, h2⟩ := hu u e
    have h1 : j.val < u.val.length := h1
    dsimp only
    step as ⟨a, ea⟩
    have := h2 a (ea ▸ List.getElem_mem _)
    step as ⟨r, r1, r2⟩
    refine ⟨r2, fun i hi => ?_⟩
    rw [← ip_get! _ _ hi, r1, getElem!_pos _ i hi, ea]
    simp only [Option.map_some, Option.elim_some]
    rw [Rules.map_get ip h1]

theorem summed_spec (hw : Words64) (g : session.Group) (pick : steer.Pick) (sum : Slice U32)
    (hp : (pickOf pick).Ok (setting g).k) (hu : ∀ u ∈ g.centre, (setting g).l ≤ u.length ∧ ∀ x ∈ u.val, Small 40 (ip x))
    (hl : sum.val.length = (setting g).l * 256) (hs : ∀ x < (setting g).l * 256, (sum.val[x]!).val < q) :
    session.summed g pick sum ⦃ z => z.val.length = (setting g).l ∧ ∀ j < (setting g).l, ∀ i (hi : i < 256),
      ((z.val[j]!).val[i]!).val = modpm ((((pickOf pick).shift j i : ℤ) : Fq) + (sum.val[j * 256 + i]!).val -
        (((g.centre.map (·.val.map ip)).elim 0 fun u => (intProduct u[j]! (ip pick.c))[i] : ℤ) : Fq)).val q ⦄ := by
  have big := hw.max
  have kl := setting_kl g
  unfold session.summed
  step with offset_spec g.row.format pick hp.1 hp.2.1 as ⟨u, lu, eu⟩
  have lu' : u.val.length = (setting g).l := lu
  unfold session.summed_loop
  refine index_loop _ (fun k (z : Vec Ints) => z.val.length = k ∧ ∀ j < k, ∀ i (hi : i < 256),
      ((z.val[j]!).val[i]!).val = modpm ((((pickOf pick).shift j i : ℤ) : Fq) + (sum.val[j * 256 + i]!).val -
        (((g.centre.map (·.val.map ip)).elim 0 fun u => (intProduct u[j]! (ip pick.c))[i] : ℤ) : Fq)).val q) _ _ _ _ (Nat.zero_le _)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro j it it' z hj e ⟨n, a⟩
    have hj : j.val < (setting g).l := by simpa [lu'] using hj
    simp only [session.summed_loop.body, e, bind_tc_ok]
    step with centre_times_spec g pick.c j hp.2.2.2.1 (fun u h => ⟨lt_of_lt_of_le hj (hu u h).1, (hu u h).2⟩) as ⟨cu, c1, c2⟩
    step with vec_read u j (by omega) as ⟨a1, ea⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have top : (j.val + 1) * 256 ≤ (setting g).l * 256 := Nat.mul_le_mul_right _ hj
    step as ⟨s1, es, ls⟩
    have sg : ∀ i < 256, s1.val[i]! = sum.val[j.val * 256 + i]! := fun i hi => by
      rw [es, e1, e3, e2, List.slice, getElem!_pos _ i (by simp; omega), getElem!_pos sum.val _ (by omega)]; simp
    have us : Small 40 (ip a1) := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
      rw [← getElem!_pos _ i hi, ip_get! _ _ hi, ea, eu _ hj i hi]
      unfold Pick.shift
      split
      · rename_i u _ h
        rw [getElem!_pos _ i hi]
        exact hp.2.2.2.2 u h _ (Vector.getElem_mem hi)
      · rw [offset]; split_ifs <;> decide
    step with centred_sum_spec a1 cu s1 (by have : s1.length = s1.val.length := rfl; omega) us c1
      (fun i hi => by rw [sg i hi]; exact hs _ (by omega)) as ⟨a2, e4⟩
    step as ⟨z', ez⟩
    refine ⟨_, rfl, by rw [ez]; simp [n], fun r hr i hi => ?_⟩
    rw [ez]
    by_cases c : r = j.val
    · rw [c, getElem!_pos (z.val ++ [a2]) _ (by simp [n]), List.getElem_append_right (by omega)]
      simp only [n, Nat.sub_self, List.getElem_cons_zero]
      rw [e4 i hi, sg i hi, c2 i hi, ea, eu _ hj i hi]
    · rw [getElem!_pos (z.val ++ [a2]) _ (by simp [n]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos z.val r (by omega)]
      exact a r (by omega) i hi
  · rintro it it' z e ⟨n, a⟩
    simp only [session.summed_loop.body, e, bind_tc_ok]
    have n' : (alloc.vec.Vec.len u).val = (setting g).l := by simpa using lu'
    rw [n'] at n a
    exact (spec_ok _).2 ⟨z, rfl, n, a⟩

theorem w1_eq (pick : steer.Pick) (k : ℕ) (h : (pickOf pick).w1.length = k) :
    (Vector.ofFn fun r : Fin k => (pickOf pick).w1[r.val]!) = vi pick.w1.val k := by
  have h' : pick.w1.val.length = k := by simpa [pickOf] using h
  refine Vector.ext fun r hr => ?_
  simp only [vi, Vector.getElem_ofFn, pickOf]
  rw [Rules.map_get ri (h' ▸ hr), getElem!_pos _ r (h' ▸ hr)]

end Comb
open Comb

theorem combines : Combines := by
  intro _ g A hw hP pick x hp
  have big := hw.max
  have kl := setting_kl g
  obtain ⟨hf, -, hA, ⟨ht, et⟩, -, hu⟩ := hP
  unfold session.combine
  step as ⟨l, hl⟩
  have hl' : l.val = (setting g).l := hl
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sum ⟨es, ls⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have zero : ∀ y < (setting g).l * 256, (sum.slice.val[y]!).val = 0 := fun y hy => by
    show (sum.val[y]!).val = 0
    rw [es, getElem!_pos _ _ (by simpa [en, hl'] using hy)]; simp
  step with add_all_responses_spec hw x ((setting g).l * 256) (by omega) _ 0#usize sum.slice rfl
    (by rw [← hl', ← en, ← ls]; rfl) (fun y hy => by rw [zero y hy]; decide) as ⟨b, s1, l1, r1, v1⟩
  have v1' := v1
  rw [List.drop_zero] at v1'
  unfold combine
  cases hv : (parts x.val).mapM (unpack 23 ((par (setOf g.row.format)).l * 256)) with
  | none =>
    have hv' : (parts x.val).mapM (unpack 23 ((setting g).l * 256)) = none := hv
    rw [hv'] at v1'
    rw [if_neg (by simp [v1'])]; exact (spec_ok _).2 rfl
  | some v =>
    have hv' : (parts x.val).mapM (unpack 23 ((setting g).l * 256)) = some v := hv
    rw [hv'] at v1'
    obtain ⟨v2, v3⟩ := v1'
    split <;> rename_i gb
    swap
    · have : ¬ ∀ r ∈ v, ∀ y ∈ r, y < q := fun h => gb (v2.2 h)
      simp only [spec_ok, Option.bind_eq_bind, Option.bind_some, guard, if_neg this]; rfl
    step with summed_spec hw g pick (alloc.vec.Vec.deref ⟨s1⟩) hp hu (by simpa using l1) (by simpa using r1) as ⟨z, lz, ez⟩
    simp only [Option.bind_eq_bind, Option.bind_some, guard, if_pos (v2.1 gb), w1_eq pick (par (setOf g.row.format)).k hp.2.2.1]
    generalize eZ : (Vector.ofFn _ : Vector Rq (par (setOf g.row.format)).l) = Z
    refine spec_mono (finish_spec hw g.public _ hf A _ _ _ _ Z hA ht et (by simp)
      (by rw [deref_val]; exact lz.ge) (fun i hi => ?_) (by rw [deref_val]; exact (hp.2.2.1.symm.trans (List.length_map _)).le))
      fun r hr => ?_
    swap
    · rw [hr, deref_val, to_slice_val]
      simp only [pure, Option.bind_some, pickOf]
    refine Vector.ext fun j hj => ?_
    have top : i * 256 + j < (setting g).l * 256 := by
      have : (i + 1) * 256 ≤ (setting g).l * 256 := Nat.mul_le_mul_right _ hi
      omega
    rw [deref_val, ← getElem!_pos _ j hj, ip_get! _ _ hj, ez i hi j hj, deref_val, vec_mk_val, v3 gb _ top, zero _ top, ← eZ]
    simp only [centre1, Vector.getElem_map, Vector.getElem_ofFn]
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_zero, zero_add]
    rfl

theorem accepted : Accepted := by
  intro _ g A hw hP P hA pick x mu σ hp hct e v hv
  obtain ⟨r, e', h⟩ := spec_imp_exists (combines g A hw hP pick x hp)
  obtain rfl : r = some σ := by simpa using e'.symm.trans e
  rw [combine] at h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h.symm
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  rw [w1_eq pick P.k hp.2.2.1] at h
  generalize (Vector.ofFn _ : Vector Rq P.l) = Z at h
  have st : Fips204.Stock P := Mldsa.par_stock _
  have lp : (setting g).pk.length = P.pkLen := by simpa [setting] using hP.pk
  have lc : ((pickOf pick).ct.take (P.lambda / 4)).length = P.lambda / 4 := by rw [hct]; exact Fips204.h_length _ _
  cases hc : Fips204.sampleInBall P real used ((pickOf pick).ct.take (P.lambda / 4)) with
  | some c =>
    have ec : (ballLoop real used P.tau ((pickOf pick).ct.take (P.lambda / 4))).1 = c := by
      rw [Mldsa.sampleInBall_total] at hc
      split at hc
      · exact Option.some.inj hc
      · cases hc
    have : Fips204.assemble P real used (setting g).pk ((pickOf pick).ct.take (P.lambda / 4)) Z (vi pick.w1.val _) = some (text σ) := by
      rw [Mldsa.Verifier.assemble_some hA hc rfl, ← h, ← ec, assembleOn, Mldsa.Verifier.approximation_centre1 A _ rfl]
    rw [Fips204.assembleSound P st _ _ _ mu _ _ _ _ lp hct this] at hv
    exact (Option.some.inj hv).symm
  | none =>
    rw [assembleOn] at h
    split at h
    · rename_i ok
      obtain ⟨hl, hd⟩ := Fips204.sigDecode_sigEncode st _ _ _ lc (Fips204.centre_within st ok.2.1) ok.2.2
      rw [← Option.some.inj h, Fips204.verifyMu_eq, if_neg (by push Not; exact ⟨lp, hl⟩), hd] at hv
      simp only [Option.elim_some, show Fips204.expandA P real used (pkDecode P (setting g).pk).1 = some A from hA, hc,
        Option.bind_some, Option.bind_none] at hv
      cases hv
    · cases h

end Refine.Glaze
