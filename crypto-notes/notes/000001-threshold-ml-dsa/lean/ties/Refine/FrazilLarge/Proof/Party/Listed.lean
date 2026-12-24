import Refine.FrazilLarge.Proof.Party.Start
/-! # List as a whole -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

def Started (P : Party) (y : Except Abort (Bytes × Memory)) (r : core.result.Result Unit Abort) (P' : Party) (out : alloc.vec.Vec U8) : Prop :=
  match y with
  | .error e => r = .Err e ∧ P' = P
  | .ok x => r = .Ok () ∧ bytes out.val = x.1 ∧ Same P P' x.2 ∧
        Keeps P.signer.share.group.profile P.signer.share.me.val (memory P) x.2

variable [X : frazil.Ext]
theorem start_spec (hX : Real X) {P : Party} (hP : FitParty P) (A : Approval) (b : Slice U8) :
    Party.start P A b (.new U8) ⦃ r P' out => match (memory P).start P.signer A (bytes b.val) with
      | .error e => r = .Err e ∧ P' = P
      | .ok x => r = .Ok () ∧ bytes out.val = x.1 ∧ Same P P' x.2 ∧
        Keeps P.signer.share.group.profile P.signer.share.me.val (memory P) x.2 ⦄ := by
  have hfull : alloc.vec.Vec.len P.lists ≥ party.MOST_HELD ↔ ¬ (memory P).lists.length < 64 := by rw [lists_length]; have := held_val; scalar_tac
  have W : Fact Words64 := ⟨hX.words⟩
  have big := usize_big
  have seat := hP.signer.share.1.group.row.seated
  have sl := seat.setLength_le
  have c1 : P.signer.share.group.profile.chain.toNat ≤ 1 := Bool.toNat_le _
  unfold Party.start Memory.start
  obtain ⟨head, eh, hh⟩ := spec_imp_exists (Usize.mul_spec (x := 10#usize) (y := UScalar.cast_fromBool .Usize P.signer.share.group.profile.chain)
    (by cases P.signer.share.group.profile.chain <;> simp <;> omega))
  have hh : head.val = 10 * P.signer.share.group.profile.chain.toNat := by rw [hh]; cases P.signer.share.group.profile.chain <;> simp
  obtain ⟨sb, es, hs⟩ := spec_imp_exists (Calls.Profile.set_bytes_spec _ seat)
  obtain ⟨i3, e3, h3⟩ := spec_imp_exists (Usize.add_spec (x := head) (y := sb) (by omega))
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.div_spec (core.num.Usize.saturating_sub (Slice.len b) i3) (y := 20#usize) (by simp))
  have hn : n.val = (b.val.length - (head.val + sb.val)) / 20 := by
    rw [hn, ← h3, core.num.Usize.saturating_sub, UScalar.saturating_sub, Nat.zero_max]
    exact congrArg (· / 20) (usize_mk_val _ ((Nat.sub_le ..).trans b.property))
  obtain ⟨lim, el, hl⟩ : ∃ lim : Usize, (if P.signer.share.group.profile.chain = true then ok (true, true, profile.MOST_POSITIONS) else ok (false, false, 1#usize)) =
      ok (P.signer.share.group.profile.chain, P.signer.share.group.profile.chain, lim) ∧
      lim.val = if P.signer.share.group.profile.chain then 16 else 1 := by
    cases P.signer.share.group.profile.chain
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, Calls.MOST_POSITIONS_val⟩]
  simp only [lift, bind_tc_ok, eh, es, e3, en, el, uncurry_apply_pair, bytes_length, ← hh, ← hs, ← hn, ← hl, test]
  have l16 : lim.val ≤ 16 := by split at hl <;> omega
  split
  · rw [if_neg (by scalar_tac)]; simp [err_then]
  split
  · rw [if_neg (by scalar_tac)]; simp [err_then]
  have n1 : 1 ≤ n.val ∧ n.val ≤ lim.val := by scalar_tac
  obtain ⟨i7, e7, h7⟩ := spec_imp_exists (Usize.mul_spec (x := 20#usize) (y := n) (by simp; omega))
  have h7 : i7.val = 20 * n.val := h7
  obtain ⟨i8, e8, h8⟩ := spec_imp_exists (Usize.add_spec (x := head) (y := i7) (by omega))
  obtain ⟨i10, e10, h10⟩ := spec_imp_exists (Usize.add_spec (x := i8) (y := sb) (by omega))
  simp only [e7, e8, e10, bind_tc_ok]
  split
  · rw [if_neg (by scalar_tac)]; simp [err_then]
  have lb : b.val.length = head.val + 20 * n.val + sb.val := by scalar_tac
  rw [if_pos ⟨n1.1, n1.2, lb⟩, ok_then]
  obtain ⟨s, ef, hf, lf⟩ := from_eq b head (by omega)
  obtain ⟨⟨items, set⟩, esp, li, ls, hi, hset⟩ := spec_imp_exists (core.slice.Slice.split_at.spec s i7 (by simp only [Slice.length]; omega))
  simp only [Slice.length] at li ls
  have hset : bytes set.val = (bytes b.val).drop (head.val + 20 * n.val) := by rw [hset, bytes_drop, hf, List.drop_drop, h7]
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Calls.Profile.signers_spec _ set seat (by omega))
  simp only [ef, esp, eo, bind_tc_ok, uncurry_apply_pair, ← hset, ← ho]
  cases o with
  | none => simp [orElse, err_then]
  | some S =>
  obtain ⟨-, -, lS, rS⟩ := signersOf_some ho.symm
  have hk : Pair.Insts.CoreCmpPartialEqPair.eq (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) A.key (P.signer.share.group.kid, P.signer.share.group.tr) =
      ok (decide (A.key = (P.signer.share.group.kid, P.signer.share.group.tr))) := by
    rcases A.key with ⟨a, b⟩
    by_cases c : a = P.signer.share.group.kid <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, array_eq, c]
  have hm : P.signer.share.me.val ∈ nats S.val ↔ P.signer.share.me ∈ S.val := List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq
  simp only [Option.map_some, show orElse Abort.Order (some (nats S.val)) = .ok (nats S.val) from rfl, ok_then, hk, bind_tc_ok, hfull, deref_val,
    vec_slice_eq core.cmp.PartialEqU8 (by simp), contains_eq core.cmp.PartialEqUsize (by simp), bytes_inj, hm]
  by_cases a1 : A.key = (P.signer.share.group.kid, P.signer.share.group.tr)
  swap; · simp [a1, err_then]
  by_cases a2 : A.set.val = set.val
  swap; · simp [a1, a2, err_then]
  by_cases a3 : P.signer.share.me ∈ S.val
  swap; · simp [a1, a2, a3, err_then]
  by_cases a4 : (memory P).lists.length < 64
  swap; · simp [a1, a2, a3, a4, err_then]
  simp only [a1, a2, a3, a4, decide_true, if_true, bind_tc_ok, not_true, if_false, and_self, ok_then]
  refine spec_bind (find_spec P b (by omega)) fun r hr => ?_
  rcases r with ⟨fr, nm⟩ | e
  swap; · simp [hr.1, hr.2, tryBranch, tryBack, orElse]
  have hr : (memory P).find (bytes b.val) = some (nat (fr, nm)) := hr
  obtain ⟨_, g, -⟩ := find_found hr
  have hj : fr.val < P.stock.val.length := (List.getElem?_eq_some_iff.1 g).1
  obtain ⟨n2, e2, h2⟩ := spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := n) (by simp; omega))
  have h2 : n2.val = 2 * n.val := h2
  simp only [tryBranch, e2, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hj, holds_at, deref_val, hr]
  let F (i : ℕ) := (memory P).find (((bytes b.val).drop head.val).drop (10 * i))
  have pairs : (fun i => do
      let x ← (memory P).find ((bytes b.val).drop (head.val + 20 * i))
      let y ← (memory P).find ((bytes b.val).drop (head.val + 20 * i + 10))
      pure (x, y)) = pairOf F := funext fun i => by
    simp only [pairOf, F, List.drop_drop, show 10 * (2 * i) = 20 * i by omega, show 10 * (2 * i + 1) = 20 * i + 10 by omega, Nat.add_assoc]
  have coin : P.stock.val[fr.val].coins.val[nm.index.val]?.join = cAt P.stock.val (nat (fr, nm)) := by simp [cAt, nat, hj]
  rw [pairs, coin]
  change _ ⦃ r P' out => Started P (orElse .Used (block (memory P) P.signer (nats S.val) (bytes A.mu.val) (nat (fr, nm)) F n.val)) r P' out ⦄
  refine spec_bind (look_loop hX P items ((bytes b.val).drop head.val) n2 n2 (by omega) (by omega)
    (by rw [hi, bytes_take, hf, h7, h2]; congr 1; omega) _) ?_
  rintro ⟨found, free⟩ h
  rw [h2] at h
  cases free with
  | false =>
    rw [show block (memory P) _ _ _ (nat (fr, nm)) F n.val = none from block_none h]
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r.1 = P) ?_ ?_
    · unfold Party.start_loop1
      refine index_loop _ (fun _ (r : Party × alloc.vec.Vec Position) => r.1 = P) _ _ _ _ le_rfl rfl (fun i _ _ _ hi => absurd hi (Nat.not_lt_zero _)) ?_
      rintro it it' ⟨Q, l⟩ en h
      simp only [Party.start_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
    rintro ⟨_, l⟩ rfl
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  | true =>
  obtain ⟨hc, good⟩ := h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨its, fl, em, ha⟩ := pairs_of good
  have lits : n.val = its.length := by
    have := flat_length its
    rw [fl, good.length] at this
    omega
  have nd : (flat its).Nodup := fl ▸ good.2.1
  simp only [uncurry_apply_pair, if_true, bind_tc_ok]
  refine spec_bind (lend_loop P hP.memory found its n n lits (by omega) fl.symm nd
    (fun x hx => (good.found x (fl ▸ hx)).elim fun _ => find_found) ha) ?_
  rintro ⟨Q, l⟩ ⟨q1, q2, q3, q4, q5⟩
  obtain ⟨st, rfl⟩ : ∃ st, Q = { P with stock := st } := ⟨_, q1⟩
  dsimp only at q2
  have all := lent_all (p := P.signer.share.group.profile) its _ hP.memory.store.2
  have hz' : cAt st.val (nat (fr, nm)) = some z := by rw [q2, (lent_at ..).2.2, hz]
  obtain ⟨k1, k2, k3⟩ := at_some (g := (·.coins.val)) hz'
  dsimp only [nat] at k1 k2 k3
  simp only [uncurry_apply_pair, index_mut_eq _ _ k1, index_mut_eq _ _ k2, bind_tc_ok, core.option.Option.take, k3, set_putAt _ nm.index]
  step as ⟨o1, ho1⟩
  subst ho1
  refine spec_bind (FrazilLarge.starts_holds hX _ hP.signer S A.mu nm z l (.new U8) ⟨rS, lS, hm.2 a3⟩ (by omega) (by omega)
    (fun x hx => (q5 x hx).1) (by simp)) ?_
  rintro ⟨L, out⟩ ⟨b1, b2, -, b4⟩
  obtain ⟨v2, ev, hv2⟩ := push_eq P.lists L (by rw [lists_length] at a4; omega)
  simp only [uncurry_apply_pair, ev, bind_tc_ok, spec_ok]
  rw [block_some hz em q3 nd]
  refine ⟨rfl, b2, ⟨rfl, ?_⟩, keeps_of hP.memory ?_ ?_ ⟨by simp; omega, fun o ho => ?_⟩ (.refl _)⟩
  · simp only [memory, hv2, List.map_append, List.map_singleton, b1, ← q2]
    rw [set_modify _ fr (fun h => { h with coins := putAt h.coins nm.index.val none }) k1]
    rfl
  · rw [shape_modify _ _ _ (by simp)]
    exact all.1
  · exact all_modify _ all.2 fun h hh => ⟨by simpa using (all.2 h hh).sizes, (all.2 h hh).attempts, (all.2 h hh).kits⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact (hP.memory.sub (.refl _)).2 o ho
    · cases List.mem_singleton.1 ho
      exact ⟨b4, fun x hx => (q5 x hx).2⟩

end Refine.FrazilLarge.Holder
