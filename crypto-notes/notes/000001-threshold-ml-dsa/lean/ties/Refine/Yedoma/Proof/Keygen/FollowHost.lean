import Refine.Yedoma.Proof.Keygen.FollowProgram
import Refine.Yedoma.Proof.Key.Record
import Refine.Yedoma.Proof.Key.Salt
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Ended
/-! # The code of new and of the coordinator follows the steps -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Deal
open yedoma.seed_engine.program
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Refine.SeedEngine (Words64 Matches Either Valid)
open Refine.SeedEngine.Proof

theorem tagOf_bytes (a : Tag) : tagOf (bytes a.val) = a := by
  apply Std.Array.ext
  apply bytes_injective
  have : a.val.length = 64 := a.property
  exact (bytes_arr _ _).trans (ofFn_fix 64 _ (by simp [this]))
theorem tag_of {a : Tag} {b} (h : bytes a.val = b) : a = tagOf b := by rw [← h, tagOf_bytes]

theorem stand_in_spec (c : profile.Profile) (t) (h : Valid t) : keygen.stand_in c t ⦃ r => r = standIn (.of c) t ⦄ := by
  unfold keygen.stand_in
  step with profile_encode_spec c as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with encodeTerms_spec t h as ⟨v, hv⟩
  step as ⟨p, hp⟩
  refine spec_mono (digest_spec _ p ⟨by decide, by decide⟩) fun r e => tag_of ?_
  rw [e, hp, hs, ← ha, ← hv]
  simp [SeedEngine.joined, parts]

theorem salts_spec (m : Slice (alloc.vec.Vec U8)) : keygen.salts_of m ⦃ o =>
    if ∃ b ∈ m.val, b.val.length ≠ 64 then o = none else o = some (vec (m.val.map fun b => tagOf (bytes b.val))) ⦄ := by
  unfold keygen.salts_of
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) _ m.len (array_clone _) as ⟨v, hv, lv⟩
  have loop : keygen.salts_of_loop ⟨0#usize, m.len⟩ m v true ⦃ s g => s.val.length = m.val.length ∧
      (g = true ↔ ∀ j (h : j < m.val.length), m.val[j].val.length = 64) ∧
      (g = true → ∀ j (h : j < m.val.length), s.val[j]? = some (tagOf (bytes m.val[j].val))) ⦄ := by
    unfold keygen.salts_of_loop
    refine range_loop _ m.val.length (fun k x => x.1.val.length = m.val.length ∧
      (x.2 = true ↔ ∀ j (h : j < m.val.length), j < k → m.val[j].val.length = 64) ∧
      (x.2 = true → ∀ j (h : j < m.val.length), j < k → x.1.val[j]? = some (tagOf (bytes m.val[j].val)))) _ _ _ (by simp) (by simp) (by simpa using lv) ?_ ?_
    · rintro i it it' ⟨s, g⟩ hi e ⟨ls, hg, hs⟩
      simp only [keygen.salts_of_loop.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      dsimp only at *
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have lb : b.val.length = 64 := by simpa using congrArg UScalar.val h.2
        step as ⟨a, back, ha, hback⟩
        simp only [Array.to_slice_mut, lift, bind_tc_ok]
        step as ⟨b', hb'⟩
        step as ⟨s2, hs2⟩
        · simp [hb', ← hb, lb]
        refine Exists.intro (back (a.from_slice s2), true) ⟨rfl, by simp [hback, ls], ⟨fun _ j h' hj =>
          (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hg.1 h.1 j h') fun e => by subst e; rw [← hb, lb], fun _ => rfl⟩, fun _ j h' hj => ?_⟩
        simp only [hback, alloc.vec.Vec.set_val_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with k | rfl
        · rw [List.getElem?_set_ne (by omega)]; exact hs h.1 j h' k
        · rw [List.getElem?_set_self (by omega)]
          congr 1
          apply tag_of
          rw [Array.from_slice_val _ _ (by simp [hs2, hb', ← hb, lb])]
          simp [hs2, hb']
      · rename_i h
        refine spec_of_eq rfl ⟨_, rfl, ls, ⟨nofun, fun all => absurd ?_ h⟩, nofun⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hg.2 fun j h' hj => all j h' (by omega), UScalar.eq_of_val_eq (by simpa [hb] using all i.val hi (by omega))⟩
    · rintro it ⟨s, g⟩ e ⟨ls, hg, hs⟩
      simp only [keygen.salts_of_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, ls, ⟨fun x j h => hg.1 x j h h, fun x => hg.2 fun j h _ => x j h⟩,
        fun x j h => hs x j h h⟩
  step with loop as ⟨s, g, ls, hg, hs⟩
  by_cases h : ∃ b ∈ m.val, b.val.length ≠ 64
  · have bad : ¬ g = true := by
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      exact fun x => h (hg.1 x j hj)
    simp only [if_neg bad, spec_ok, if_pos h]
  · have good : g = true := hg.2 fun j hj => by_contra fun x => h ⟨_, List.getElem_mem hj, x⟩
    simp only [if_pos good, spec_ok, if_neg h, Option.some.injEq]
    refine vec_ext ?_
    rw [vec_val (by simp)]
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < m.val.length
    · rw [hs good j hj]; simp [hj]
    · simp [ls, Nat.le_of_not_lt hj]

variable [X : Engine] (W : Words64) (B : Below)
include W B
theorem host_new_follows (c t setup) : Tells (keygen.Host.new c t setup) (Host.new (.of c) t setup) (Matches IsHost) := by
  intro o run
  simp only [Host.new, Option.map_eq_map, Option.map_eq_some_iff] at run
  obtain ⟨a, e, rfl⟩ := run
  unfold keygen.Host.new
  step with program_follows W B c t a e as ⟨r, hr⟩
  cases r <;> cases a <;> simp only [Matches] at hr
  · rename_i x y
    obtain ⟨x, l⟩ := x
    simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, Except.map, IsHost] using ⟨(program_valid e).2.1, hr.1.symm⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, Except.map,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr

theorem begin_follows (c k) (fresh : Tag) (hk : Either k) {a} (e : program (.of c) k.terms = some a) : keygen.Keygen.begin c k fresh ⦃ r =>
    Matches (fun a b => IsHolder a.1 b.1 ∧ Same a.2 b.2) r
      (a.map (Holder.begin (.of c) k (salt k (standIn (.of c) k.terms) (bytes fresh.val)))) ⦄ := by
  unfold keygen.Keygen.begin
  step with program_follows W B c k.terms a e as ⟨r, hr⟩
  cases r <;> cases a <;> simp only [Matches] at hr
  · rename_i x y
    obtain ⟨x, l⟩ := x
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with stand_in_spec c k.terms (program_valid e).2.1 as ⟨kid, hkid⟩
    refine spec_bind (plainSalt_spec k kid fresh) fun s (es : s = salt k kid (bytes fresh.val)) => ?_
    step with bytesSalt_spec s as ⟨a1, ha1⟩
    step as ⟨u, hu⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 u (fun _ _ => rfl) as ⟨out, hout⟩
    step with Sealed.delta_spec W hk.fit.by hk.marks.1 as ⟨z, hz⟩
    step as ⟨a2, ha2⟩
    step as ⟨u', hu'⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 u' (fun _ _ => rfl) as ⟨v, hv⟩
    step as ⟨z1, hz1⟩
    step as ⟨z2, hz2⟩
    step as ⟨z3, hz3⟩
    have ev : v.val = z.val.val := by have := congrArg (·.val) (hv.symm.trans hu'); simp [ha2] at this; exact this
    have eo : out.val = s.bytes.val := by have := congrArg (·.val) (hout.symm.trans hu); simp [ha1] at this; exact this
    simp only [Matches, Except.map, IsHolder, Same, Holder.begin]
    refine ⟨⟨hr.2, ?_⟩, by rw [eo, es, hkid]⟩
    simp [hz1, hz2, hz3, ev, hz, secret, secrets, es, hkid, ← hr.1, alloc.vec.Vec.with_capacity, nats]
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, Except.map,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr

theorem new_follows (c k dealer kems) (fresh : Tag) (hk : Either k) (few : FewKeys kems) : Tells (keygen.Keygen.new c (k, dealer, kems) fresh)
    (Holder.new (.of c) k (keyBytes dealer) (owned kems.val) (bytes fresh.val)) (Matches fun a b => IsHolder a.1 b.1 ∧ Same a.2 b.2) := by
  intro o run
  unfold keygen.Keygen.new
  simp only [uncurry_apply_pair, recorded_eq W k dealer few, profile_sealed, sealed_eq, family_eq, family_empty,
    show k.tag.digest.val = [] from hk.fit.tag.1, bind_tc_ok, decide_eq_true_eq]
  unfold Holder.new at run
  split at run
  · next no =>
    cases run
    split
    · exact spec_of_eq rfl rfl
    · rw [if_neg (by rcases no.resolve_left ‹_› with x | x <;> simp [x])]; exact spec_of_eq rfl rfl
  next yes =>
  simp only [not_or, not_not] at yes
  rw [if_neg (not_not.2 yes.1), if_pos (by simp [yes.2.1, yes.2.2])]
  obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 run
  exact begin_follows W B c k fresh hk e

theorem sealed_follows (c k dealer kems) (fresh : Tag) (hk : Either k) (few : FewKeys kems) : Follows (keygen.Keygen.sealed c (k, dealer, kems) fresh)
    (Holder.sealed (.of c) k (keyBytes dealer) (owned kems.val) (bytes fresh.val)) (Matches fun a b => IsHolder a.1 b.1 ∧ Same a.2 b.2) Eq := by
  intro o k' run
  unfold keygen.Keygen.sealed
  simp only [uncurry_apply_pair, recorded_eq W k dealer few, profile_sealed,
    sealed_eq, bind_tc_ok, decide_eq_true_eq]
  unfold Holder.sealed at run
  split at run
  · next no =>
    cases run
    repeat' split
    all_goals first | exact spec_of_eq rfl ⟨rfl, rfl⟩ | simp_all
  next yes =>
  simp only [not_or, not_not] at yes
  rw [if_pos (by simp [yes.2.2]), if_pos yes.1, if_pos (by simpa [Option.isSome_iff_ne_none] using yes.2.1)]
  obtain ⟨a, e, run⟩ := Option.map_eq_some_iff.1 run
  step with begin_follows W B c k fresh hk e as ⟨r, hr⟩
  cases r <;> cases a <;> simp only [Matches, Except.map] at hr
  · rename_i x y
    obtain ⟨x, l⟩ := x
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with stand_in_spec c k.terms (program_valid e).2.1 as ⟨kid, hkid⟩
    step with sealedSalt_spec k kid kid fresh as ⟨r1, k1, h1⟩
    rw [hkid] at h1
    generalize sealedSalt _ _ _ _ = z at h1 run
    cases z with
    | error w =>
      cases run
      obtain ⟨rfl, rfl⟩ := h1
      simp [Matches, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | ok z =>
      cases run
      obtain ⟨rfl, rfl⟩ := h1
      simp only [bind_tc_ok]
      step with bytesSalt_spec z.1 as ⟨a1, ha1⟩
      step as ⟨u, hu⟩
      step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 u (fun _ _ => rfl) as ⟨out, hout⟩
      have eo : out.val = z.1.bytes.val := by have := congrArg (·.val) (hout.symm.trans hu); simp [ha1] at this; exact this
      obtain ⟨⟨hl, hx⟩, -⟩ := hr
      simp only [Holder.begin] at hl hx
      obtain ⟨h1, h2, h3, h4, -, h5, h6, h7, h8, h9, h10⟩ := Holder.mk.inj hx
      rw [← h5]
      refine (spec_ok _).2 ⟨⟨⟨hl, ?_⟩, congrArg bytes eo⟩, rfl⟩
      simp only [Holder.begin, ← h1, ← h2, ← h3, ← h4, ← h6, ← h7, ← h8, ← h9, ← h10]
  · cases hr
    cases run
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

omit W B in
theorem host_round_follows (c h m) (hh : IsHost c h) :
    Follows (keygen.Host.round c m) (h.round m) (Matches (owned ·.val = ·)) IsHost := by
  obtain ⟨hv, rfl⟩ := hh
  obtain ⟨p, t, setup, plan, relay⟩ := c
  intro o h' run
  unfold keygen.Host.round
  cases relay with
  | some r =>
    simp only [Host.round, Option.map_eq_map, Option.map_eq_some_iff, Pass.round] at run
    obtain ⟨⟨o', r'⟩, e, e'⟩ := run
    cases e'
    simp only [run_bind, run_map, run_need, run_pure, answers, if_true, returns_eq_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, ⟨out, r1, e, rfl, rfl⟩, _, r1, ⟨-, -, rfl⟩, rfl, rfl⟩ := e
    have e : yedoma.seed_engine.relay.Relay.round r m = ok (out, r1) := e
    simp only [e, bind_tc_ok]
    cases out <;> simp [core.result.Result.is_err, outcome, Matches, IsHost, hv, Except.toOption]
  | none =>
    cases plan with
    | none =>
      cases run
      simp [core.option.Option.take, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Matches, IsHost, hv,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some P =>
      simp only [Host.round] at run
      simp only [core.option.Option.take, uncurry, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      by_cases hl : m.val.length ≠ t.n.val
      · rw [if_pos hl] at run
        cases run
        rw [if_pos (by simpa [bne_iff_ne, ← UScalar.val_eq_imp_iff] using hl)]
        simp [Matches, IsHost, hv]
      · rw [if_neg hl] at run
        rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not] at hl ⊢; exact UScalar.eq_of_val_eq (by simpa using hl))]
        step with salts_spec m as ⟨o2, ho⟩
        split at run
        · rename_i bad
          rw [if_pos bad] at ho
          cases run; subst ho
          simp [Matches, IsHost, hv, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · rename_i good
          rw [if_neg good] at ho
          subst ho
          simp only [Option.map_eq_map, Option.map_eq_some_iff, Pass.new, returns_eq_some, Prod.mk.injEq] at run
          obtain ⟨r, e, rfl, rfl⟩ := run
          have n31 : t.n.val ≤ 31 := hv.2.2.1
          have big := usize_big
          simp only [bind_tc_ok]
          step with stand_in_spec p t hv as ⟨kid, hkid⟩
          step as ⟨i, hi, _⟩
          have pi : i.val = 2 ^ t.n.val := by
            rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]
            exact Nat.pow_lt_pow_right (by omega) (show t.n.val < 32 by omega) |>.trans_le (by norm_num)
          have pos : 0 < 2 ^ t.n.val := Nat.two_pow_pos _
          step as ⟨all, hall, _⟩
          have ea : word32 (2 ^ t.n.val - 1) = all := by rw [← pi, show i.val - 1 = all.val by simp [hall], word32_of_val]
          step as ⟨s, hs⟩
          have short : (vec (m.val.map fun b => tagOf (bytes b.val))).val.length ≤ 31 := by rw [vec_val (by simp)]; simp; omega
          rw [ea, vec_nil, ← hkid] at e ⊢
          generalize vec (m.val.map fun b => tagOf (bytes b.val)) = salts at *
          have fits : 140 + (alloc.vec.Vec.new U8).val.length + 64 * salts.val.length ≤ Usize.max := by simp; omega
          step with nameRequest_spec ⟨kid, setup, all, 0#u32, .new U8, salts⟩ s fits as ⟨a, ha⟩
          have : yedoma.seed_engine.relay.Relay.new P a = ok r := by rw [tag_of ha, hs]; exact e
          rw [this, bind_tc_ok]
          step with encodeRequest_spec ⟨kid, setup, all, 0#u32, .new U8, salts⟩ fits as ⟨v, hv'⟩
          step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) v t.n (vec_clone v) as ⟨v1, hv1, _⟩
          simp [Matches, IsHost, hv, owned, hv1, hv']

end Refine.Yedoma.Keygen
