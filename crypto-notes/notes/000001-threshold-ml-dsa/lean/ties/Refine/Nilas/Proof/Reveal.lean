import Refine.Nilas.Proof.Response
import Refine.Nilas.Proof.Asked
import Refine.Nilas.Proof.Bridge
/-! # Reveal (party.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Refine.Flurry

theorem slice_ne [nilas.Ext] (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) :=
  ne_of_eq _ (slice_eq a b)

theorem digestsOf_take (T : ℕ) (x : Bytes) : digestsOf T (x.take (64 * T)) = digestsOf T x := by
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]

theorem digestsOf_at {T j : ℕ} (hj : j < T) (x : Bytes) : (digestsOf T x)[j]? = some (fix 64 (x.drop (64 * j))) := by
  simp [digestsOf, hj, fix_take]

/-- What Reveal does, in the crate's own values. -/
theorem reveal_cases (X : nilas.Ext) (O : Oracles) (x : party.Signer) (grp : list.Group) (nc : party.Nonce)
    (request ctx M : Slice U8) (hl : grp.list.hash = x.share.list) (hρ : grp.basis.rho = x.share.rho)
    (hS : x.share.signers.val.length = grp.list.t.val)
    (hT : grp.list.t.val ≤ 128) (h1 : 1 ≤ grp.row.w_bits.val) (h2 : grp.row.w_bits.val ≤ 23)
    (hown : nc.kid = x.share.kid ∧ nc.place = x.share.place → Runs X O ∧ nc.place.val < grp.list.t.val) :
    @party.Signer.reveal X x grp nc request ctx M ⦃ out =>
      match revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val) with
      | none => out = (.Err .Malformed, x)
      | some (salt, ds, sum, c, m) =>
        if (c, m) ≠ (bytes ctx.val, bytes M.val) then out = (.Err .Disagreement, x)
        else if ¬ (nc.kid = x.share.kid ∧ nc.place = x.share.place ∧ ds[nc.place.val]? = some (Rust.fixed 64 nc.digest.val))
          then out = (.Err .OwnCommitment, x)
        else if grp.row.cap.val ≤ x.revealed.val then out = (.Err .Budget, x)
        else ∃ (bd : party.Bound) (reply : alloc.vec.Vec U8) (i : U32), out = (.Ok (bd, reply), { x with revealed := i }) ∧
          i.val = x.revealed.val + 1 ∧ ds.length = grp.list.t.val ∧ ctx.val.length ≤ 255 ∧ bd.kid = nc.kid ∧
          bd.place = nc.place ∧ bd.y = nc.y ∧ List.ofFn (Rust.fixed 64 bd.mu.val) =
            take 64 (O.h (bytes x.tr.val ++ Nilas.formatted (bytes ctx.val) (bytes M.val))) ∧
          Rust.fixed 32 bd.salt.val = salt ∧ bd.digests.val.length = 64 * grp.list.t.val ∧
          digestsOf grp.list.t.val (bytes bd.digests.val) = ds ∧ Within (2 ^ grp.row.w_bits.val) 6 bd.sum.val ∧
          modB grp.row.w_bits.val 6 bd.sum.val = sum ∧ reply.val = nc.opening.val ⦄ := by
  have big := usize_big
  unfold party.Signer.reveal
  rw [array_ne, bind_tc_ok, if_neg (by simp [hl]), array_ne, bind_tc_ok, if_neg (by simp [hρ])]
  apply spec_bind (message_of_spec grp request hT h2)
  intro res hres
  cases hr : revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val) with
  | none =>
    rw [hr] at hres
    cases res with
    | Ok v => exact hres.elim
    | Err k =>
      cases hres
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some v =>
    obtain ⟨salt, ds, sum, c, m⟩ := v
    rw [hr] at hres
    cases res with
    | Err k => exact hres.elim
    | Ok w =>
    obtain ⟨ac, am⟩ := w
    obtain ⟨ec, em⟩ := hres
    unfold revealOf at hr
    dsimp only at hr
    split_ifs at hr with hlen
    simp only [Option.some.injEq, Prod.mk.injEq, bytes_length] at hr hlen
    obtain ⟨rs, rd, ru, rc, rm⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, slice_ne, deref_val]
    by_cases e1 : ac.val = ctx.val
    swap
    · have : c ≠ bytes ctx.val := fun h => e1 (bytes_injective (ec.trans h))
      simp [e1, this]
    by_cases e2 : am.val = M.val
    swap
    · have : m ≠ bytes M.val := fun h => e2 (bytes_injective (em.trans h))
      simp [e1, e2, this]
    have c1 : c = bytes ctx.val := by rw [← ec, e1]
    have c2 : m = bytes M.val := by rw [← em, e2]
    have lb := (List.getD (bytes request.val) (32 + 64 * grp.list.t.val + 192 * grp.row.w_bits.val) 0).isLt
    have lc := congrArg List.length (rc.trans c1)
    have lm := congrArg List.length (rm.trans c2)
    have lr := request.property
    simp only [List.length_take, List.length_drop, bytes_length] at lc lm
    simp only [e1, e2, c1, c2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have ei : i1.val = 32 + 64 * grp.list.t.val := by rw [hi1, hi, vec_len_val, hS]
    step as ⟨dg, hdg, hdl⟩
    have ed : bytes dg.val = ((bytes request.val).drop 32).take (64 * grp.list.t.val) := by
      rw [hdg, List.slice, ei, bytes_take, bytes_drop]; simp
    have el : dg.val.length = 64 * grp.list.t.val := by
      have := congrArg List.length ed
      simp only [List.length_take, List.length_drop, bytes_length] at this
      omega
    have eds : digestsOf grp.list.t.val (bytes dg.val) = ds := by rw [ed, digestsOf_take, rd]
    apply spec_bind (owns_spec x nc.kid nc.place)
    intro b3 hb3
    by_cases y3 : b3 = true
    swap
    · rw [if_neg y3, spec_ok, if_pos fun h => y3 (hb3.2 ⟨h.1, h.2.1⟩)]
    rw [if_pos y3]
    obtain ⟨hX, hp⟩ := hown (hb3.1 y3)
    step as ⟨i2, hi2⟩
    have ei2 : i2.val = 64 * nc.place.val := hi2
    apply spec_bind (digest_at_spec dg i2 nc.digest (by omega))
    intro b4 hb4
    have at4 : ds[nc.place.val]? = some (Rust.fixed 64 nc.digest.val) ↔ b4 = true := by
      rw [hb4, ← eds, digestsOf_at hp, ei2, Option.some.injEq]
    by_cases y4 : b4 = true
    swap
    · rw [if_neg y4, spec_ok, if_pos fun h => y4 (at4.1 h.2.2)]
    rw [if_pos y4]
    have own := not_not.2 (And.intro (hb3.1 y3).1 (And.intro (hb3.1 y3).2 (at4.2 y4)))
    by_cases y5 : x.revealed ≥ grp.row.cap
    · rw [if_pos y5, spec_ok, if_neg own, if_pos (by scalar_tac)]
    rw [if_neg y5]
    have room : ¬ grp.row.cap.val ≤ x.revealed.val := by scalar_tac
    apply spec_bind (message_hash_spec hX x.tr ctx M (by omega))
    intro o ho
    rw [if_pos (by omega)] at ho
    obtain ⟨mu, rfl, hmu⟩ := Option.map_eq_some_iff.1 ho
    dsimp only
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have ei5 : i5.val = 32 + 64 * grp.list.t.val := by rw [hi5, hi4, vec_len_val, hS]
    apply spec_bind (get_vector_spec request i5 grp.row.w_bits h1 h2 (by omega))
    rintro su ⟨s1, s2⟩
    apply spec_bind (salt_from_spec request 0#usize (by simp; omega))
    intro sa hsa
    simp only [to_vec_eq, lift, bind_tc_ok, spec_ok]
    rw [if_neg own, if_neg room]
    refine ⟨_, _, i3, rfl, hi3, by rw [← eds, digestsOf_length], by omega, rfl, rfl, rfl, hmu, ?_, el, eds, s1, ?_, by simp⟩
    · rw [hsa, ← rs]; rfl
    · rw [← ru]
      funext k
      simp only [modB]
      rw [s2 k k.isLt, ei5]

/-- What a group and a share that hold the same committee have in common. -/
theorem share_fits {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes} {grp : list.Group}
    {x : party.Share} {r : Nilas.Run Bytes P.b} {o : Nilas.Opened} (hg : GroupIs O grp P L set)
    (hs : HoldsShare O set P L x r o) : grp.list.hash = x.list ∧ grp.basis.rho = x.rho ∧
      x.signers.val.length = grp.list.t.val ∧ grp.list.t.val ≤ 128 ∧ P.T = grp.list.t.val ∧ x.place.val < grp.list.t.val := by
  obtain ⟨ok, -, -, -, -, gt, -, -, gh, pT, -, -, -, -, -, gρ, -⟩ := hg
  obtain ⟨⟨-, rh, -⟩, sl, sρ, sS, ⟨sT, -⟩, -, sp, -⟩ := hs
  have := congrArg List.length sS
  rw [nats_length] at this
  have := ok.2.1
  have := ok.2.2.1
  refine ⟨Std.Array.ext _ _ ((fixed_inj (n := 64) (by simp) (by simp)).1 (gh.trans (sl.trans rh).symm)),
    Std.Array.ext _ _ ((fixed_inj (n := 32) (by simp) (by simp)).1 (gρ.trans sρ.symm)), ?_, ?_, ?_, ?_⟩ <;> omega

theorem ans_h (O : Oracles) (set b : ℕ) (y : Bytes) : ans O set b (.h y) = O.h y := rfl

theorem reveals (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Reveals O set P L := by
  intro X grp x r nc n e o request ctx M hX hg hx ho he hn
  obtain ⟨o', t, ho', ht, hs, htr, hc, ha, hac, hcc, hl, hB⟩ := id hx
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := share_fits hg hs
  obtain ⟨nk, np, ny, ns, no, nd, nb⟩ := hn
  obtain ⟨sb, sl, sρ, sS, sT, sp, sp', sk, sr, s1, s2, sm, smc, sn⟩ := hs
  have own : nc.kid = x.share.kid ∧ nc.place = x.share.place :=
    ⟨Std.Array.ext _ _ ((fixed_inj (n := 64) (by simp) (by simp)).1 (nk.trans sk.symm)), UScalar.eq_of_val_eq np⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, pc, -, pb, -, ⟨b1, b2, -⟩, -⟩ := hg
  obtain ⟨T, cap, B, b, R, sh, nl⟩ := P
  dsimp only at *
  subst pb pc f5
  refine spec_mono (reveal_cases X O x grp nc request ctx M f1 f2 f3 f4 b1 b2 fun _ => ⟨hX, np ▸ f6⟩) fun out h => ?_
  cases hr : revealOf grp.list.t.val grp.row.w_bits.val (bytes request.val) with
  | none => rw [hr] at h; subst h; exact ⟨rfl, rfl, hx⟩
  | some v =>
    obtain ⟨salt, ds, sum, c, m⟩ := v
    have hd : ds.length = grp.list.t.val := by
      unfold revealOf at hr
      dsimp only at hr
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      rw [← hr.2.1, digestsOf_length]
    rw [hr] at h
    dsimp only at h ⊢
    by_cases c1 : (c, m) ≠ (bytes ctx.val, bytes M.val)
    · rw [if_pos c1] at h ⊢; subst h; exact ⟨rfl, rfl, hx⟩
    rw [if_neg c1] at h ⊢
    simp only [Nilas.reveal, ho, ht, he, hd, ne_eq, not_true_eq_false, if_false, nb, true_and, ← sp, ← nd, ← hc]
    rw [np] at h
    by_cases c2 : ds[x.share.place.val]? = some (Rust.fixed 64 nc.digest.val)
    swap
    · rw [if_pos fun k => c2 k.2.2] at h
      subst h
      rw [if_pos c2, eval_pure]
      exact ⟨rfl, rfl, hx⟩
    rw [if_neg (not_not.2 ⟨own.1, own.2, c2⟩)] at h
    rw [if_neg (not_not.2 c2)]
    by_cases c3 : grp.row.cap.val ≤ x.revealed.val
    · rw [if_pos c3] at h ⊢
      subst h
      rw [eval_pure]
      exact ⟨rfl, rfl, hx⟩
    rw [if_neg c3] at h ⊢
    obtain ⟨bd, reply, i, rfl, hi, -, hctx, bk, bp, bY, bm, bs, bl, bd', bw, bu, hrep⟩ := h
    rw [if_neg (by simp; omega)]
    have htr' : bytes x.tr.val = take 64 (O.h (PK.of (aOf O) t).encode) := by rw [← htr, ofFn_fixed _ _ (by simp)]
    have hlt : n < r.made := by
      by_contra k
      rw [sn n (by omega)] at he
      cases he
    simp only [digest, eval_bind, eval_hashH, eval_pure, Option.bind_some]
    refine ⟨trivial, ⟨o', t, rfl, rfl, ⟨sb, sl, sρ, sS, sT, sp, sp', sk, sr, s1, s2, sm, smc, fun k hk => ?_⟩, htr, hi, ha,
      by dsimp only; omega, by dsimp only; omega, hl, hB⟩, by rw [hrep, ← no, ofFn_fixed _ _ (by simp)], _,
      Function.update_self .., bk ▸ nk, bp ▸ np, bY ▸ ny, bY ▸ ns, _, rfl, ?_, bs, bl, bd', bw, bu, rfl⟩
    · dsimp only at hk ⊢
      rw [Function.update_of_ne (by omega)]
      exact sn k hk
    · rw [bm, htr', ans_h, ans_h]

end Refine.Nilas
