import Refine.Serac.Proof.Party.Starts
import Refine.Serac.Proof.Order
import Refine.NunatakCores.Proof.Party.Joins
import Refine.SeedEngine.Proof.Name
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get ok_then err_then matches_cases tryBranch requestOf requestOf_spec mapM_some forall₂_right)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
theorem lastOf_some {α : Type} {hit : α → Prop} {l : List α} {i : ℕ} (e : lastOf hit l = some i) : ∃ x ∈ l[i]?, hit x := by
  simpa using (List.mem_filter.1 (List.mem_of_getLast? e)).2
omit X G in
theorem admits_lt {φ : Type} {m : Memory φ} {names S j places} (e : m.admits names S j = some places) : ∀ i ∈ places, i < m.items.length := by
  intro i hi
  obtain ⟨x, hx⟩ := forall₂_right (mapM_some e) i hi
  obtain ⟨h, hh, -⟩ := lastOf_some (Option.filter_eq_some_iff.1 hx).1
  exact (List.getElem?_eq_some_iff.1 hh).1
omit X G in
theorem number_two (b : List U8) (i : ℕ) (h : i + 1 < b.length) : number (((bytes b).drop i).take 2) = b[i].val + 256 * b[i + 1].val := by
  have : (b.drop i).take 2 = [b[i], b[i + 1]] := List.ext_getElem (by simp; omega) fun n a c => by
    simp only [List.length_cons, List.length_nil] at c
    rcases n with _ | _ | n <;> first | omega | simp
  rw [← bytes_drop, ← bytes_take, this]
  simp [number, Nat.ofDigits_cons]

theorem salt_loop (W : Words64) {P : Party} (h : FitParty P) (b : Slice U8) (n : Usize) (hn : n.val = b.val.length / 10) :
    Party.impl.salt_loop ⟨0#usize, n⟩ P.pool b ⦃ pl => memory id pl = (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool) ∧
      FitParty { P with pool := pl } ⦄ := by
  unfold Party.impl.salt_loop
  have := b.property
  have big := @usize_big
  refine index_loop _ (fun i pl => memory id pl = ((dropList (bytes b.val)).take i).foldl Memory.dropNamed (memory id P.pool) ∧
    FitParty { P with pool := pl }) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' pl hi e ⟨h1, h2⟩
    simp only [Party.impl.salt_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, ex⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨y, ey⟩
    have bx := x.hBounds
    have by' := y.hBounds
    step as ⟨i9, e9⟩
    step as ⟨k, ek⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨s, hs, ls⟩
    refine spec_bind ((G.pools W _ id pl P.limits).2.2.1 s k).2.1 fun v hv => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2.sub (hv ▸ dropNamed_sub _ _)⟩
    rw [List.take_add_one, List.foldl_append, ← h1, hv]
    have : i.val < (bytes b.val).length / 10 := by simp; omega
    simp only [dropList, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [number_two _ _ (by simp at this; omega), hs, List.slice, bytes_take, bytes_drop, e10, e12, e11, ek, e9]
    simp only [ex, ey, e2, e1, e6, e5, U8.cast_Usize_val_eq]
    congr 3; omega
  · rintro it it' pl e ⟨h1, h2⟩
    simp only [Party.impl.salt_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
    rw [h1, List.take_of_length_le (by simp [dropList, hn])]

omit X G in
theorem _root_.Refine.Serac.FitParty.salted {P : Party} (h : FitParty P) {k} (c : NunatakCores.Proof.Salted P.keys k) (o l)
    (ho : ∀ s ∈ o, s.kid = P.share.group.kid ∧ (P.keys.«seal».isSome → s.setup = P.keys.«name»)) : FitParty { P with keys := k, salt := o, last := l } := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := c.same
  refine ⟨h.share, ⟨c.either h.keys.1, ?_⟩, by rw [layerKeys, h1, h2, h7]; exact h.layer, h.limits, h.named, h.noise, by rw [h3, h4]; exact ho, h.pool, h.work, h.count⟩
  have a := h.keys.2
  unfold HasAdmitted Suits at *
  rwa [h1, h2, h3, h4, h5]
omit X G in
theorem gave_eq (P : Party) (a) : Party.gave P a = ok (decide (P.last = some a)) := by
  unfold Party.gave
  cases P.last <;> simp [array_eq]
theorem salt_spec (W : Words64) {P : Party} (h : FitParty P) (fresh : Array U8 64#usize) (b : Slice U8) {x k}
    (hs : salted P fresh = .ok (x, k)) : Party.impl.salt P fresh b ⦃ r P' =>
    if P.work.isSome then r = .Err .Order ∧ P' = P
    else if b.val.length % 10 ≠ 0 ∨ 20480 < b.val.length then r = .Err .Malformed ∧ P' = P
    else let m := (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool)
      match (generalizing := false) x with
      | .Ok s => (∃ v, r = .Ok v ∧ v.val = s.bytes.val) ∧ With { P with keys := k, salt := some s, last := some s.bytes } P' m
      | .Err e => r = .Err e ∧ With { P with keys := k } P' m ⦄ := by
  unfold Party.impl.salt
  by_cases c : P.work.isSome
  · simp [c]
  have c' : ¬ core.option.Option.is_some P.work = true := by simpa using c
  rw [if_neg c']
  have hd : party.MOST_DROPPED.val = 2048 := by simp [party.MOST_DROPPED]
  step as ⟨b1, h1⟩
  split
  · step as ⟨i2, e2⟩
    split
    · exact (spec_ok _).2 (by simp [show 20480 < b.val.length by scalar_tac])
    · step as ⟨i4, e4⟩
      refine spec_bind (salt_loop W h b i4 (by simpa using e4)) fun pl ⟨e, f⟩ => ?_
      obtain ⟨s, es, d⟩ := spec_imp_exists (drawSalt_spec P.keys P.share.group.kid fresh)
      unfold salted at hs
      simp only [es, sealed_eq, seed_engine.name.Salt.impl.bytes, gave_eq, lift, bind_tc_ok]
      by_cases z : P.keys.«seal».isSome = true <;> simp only [z, if_true, Bool.false_eq_true, if_false, not_true_eq_false, not_false_eq_true, decide_false,
        decide_true, Bool.false_and, Bool.true_and, decide_eq_true_eq] at hs ⊢
      · obtain ⟨⟨_, _⟩, e', c, d'⟩ := spec_imp_exists (NunatakCores.Proof.sealed_salt P.keys P.share.group.kid P.share.keys fresh)
        cases Result.ok_injective (e'.symm.trans hs)
        simp only [hs, bind_tc_ok, uncurry_apply_pair]
        cases x with
        | Ok s =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          step as ⟨v, hv⟩
          rw [if_neg (by scalar_tac)]
          exact ⟨⟨v, rfl, by simpa using hv⟩, rfl, e, f.salted c _ _ (by rintro _ ⟨⟩; exact ⟨d'.2.1, fun _ => d'.2.2⟩)⟩
        | Err a =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok, uncurry'_pair]
          rw [if_neg (by scalar_tac)]
          exact ⟨trivial, rfl, e, f.salted c _ _ h.salt⟩
      rw [es, map_eq_pure_bind, bind_tc_ok] at hs
      cases Result.ok_injective hs
      split
      · rw [spec_ok, uncurry'_pair, if_neg (by scalar_tac)]
        exact ⟨rfl, rfl, e, f⟩
      step as ⟨v, hv⟩
      rw [if_neg (by scalar_tac)]
      exact ⟨⟨v, rfl, by simpa using hv⟩, rfl, e, f.share, f.keys, f.layer, f.limits, f.named, f.noise, by rintro _ ⟨⟩; exact ⟨d.1, fun y => absurd y z⟩, f.pool, f.work, f.count⟩
  · exact (spec_ok _).2 (by simp [show b.val.length % 10 ≠ 0 by scalar_tac])

omit X G in
theorem parts_of {p : Profile} {o : order.Order} (ho : Ordered p o) {τ all} (e : o.task = .Attempts τ all) :
    named o = partsOf all.val ∧ all.val.length ≤ 128 ∧ ∀ a ∈ all.val, a.val.length = 1 + stages p := by
  have n : named o = partsOf all.val := by simp [named, e]
  refine ⟨n, by simpa [e, countOf, kindOf] using ho.count.2, fun a ha => ?_⟩
  simpa using (ho.parts (a.val.map (·.map nameId)) (by rw [n]; exact List.mem_map_of_mem ha)).1
omit X G in
theorem room_spec {p : Profile} (h : Row p) {o : order.Order} (ho : Ordered p o) :
    party.room o.task p.cores.stages ⦃ r => r.val = room p o ∧ r.val ≤ 1025 ⦄ := by
  have := h.fields
  have big := @usize_big
  have c := ho.count.2
  unfold party.room room
  cases e : o.task <;> simp only [e, countOf, kindOf] at c ⊢
  · step as ⟨i, hi⟩
    have : ‹alloc.vec.Vec _›.val.length * i.val ≤ 128 * 4 := Nat.mul_le_mul (by simpa using c) (by omega)
    step as ⟨j, hj⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hj
    exact ⟨by rw [hj, hi], by omega⟩
  · simp at c; exact (spec_ok _).2 ⟨rfl, by omega⟩
  · simp at c
    unfold SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add
    step as ⟨j, hj⟩
    omega

theorem places_spec (W : Words64) {P : Party} (h : FitParty P) {o : order.Order} (ho : Ordered P.share.group.profile o) :
    Party.places P o ⦃ r => Matches (fun v l => nats v.val = l) r (placesOf P o) ⦄ := by
  have := h.row.fields
  unfold Party.places placesOf
  cases e : o.task with
  | Attempts τ all =>
    obtain ⟨n, l, parts⟩ := parts_of ho e
    dsimp only
    split
    · rw [if_pos (by simp only [T]; scalar_tac)]; exact (spec_ok _).2 rfl
    rw [if_neg (by simp only [T]; scalar_tac), n, ← deref_val all]
    refine ((G.pools W _ id P.pool P.limits).2.2.2.2.2.2.2 all.deref o.signers (by simpa using l) fun a ha => ?_).1 P.share.me ?_ fun k hk => ?_
    · have := parts a (by simpa using ha); simp only [stages] at this; omega
    · have := h.share.me; simp only [N] at this; omega
    · have := h.pool.items k hk
      cases c : k.item <;> simp only [c, FitItem, partOf] at this ⊢
      · have := this.stage; simp only [stages] at this; omega
      · omega
  | Kits n => exact (spec_ok _).2 rfl
  | Nonces n named =>
    simp only [Party.holds_pool, kindEq_eq, bind_tc_ok, decide_eq_true_eq]
    by_cases k : P.share.group.profile.kind = .First <;> cases named with
    | none => simp [k, need, ok_then, err_then, tryBranch, NunatakCores.residual, Matches, pure, Except.pure, nats]
    | some g =>
      simp only [k, if_true, if_false, need, Option.isSome_some, iff_self, ok_then, err_then, bind_assoc, iff_false, not_true, bind_tc_ok, tryBranch,
        NunatakCores.residual, Option.mem_def, Option.some.injEq, forall_eq']
      first
      | exact (spec_ok _).2 rfl
      | refine spec_bind ((G.pools W _ id P.pool P.limits).2.1 g) ?_
        rintro (_ | i) hi <;> rw [← hi]
        · simp [Matches]
        obtain ⟨x, hx, -⟩ := lastOf_some hi.symm
        simp only [memory, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
        obtain ⟨⟨y, S, β⟩, hy, rfl⟩ := hx
        simp only [vec_get _ _ hy, bind_tc_ok, Option.map_some, memory, List.getElem?_map, hy, Option.some.injEq, exists_eq_left']
        by_cases c : S = o.signers
        · simp [c, ok_then, Matches, pure, Except.pure, nats]
        · simp [c, Matches, mt UScalar.eq_of_val_eq c]

omit G in
/-- The test on admitted signers, before the rest x. -/
theorem named_then {β : Type} (P : Party) (S : U32) (x : Result (core.result.Result β Abort)) (post : core.result.Result β Abort → Prop)
    (no : ¬ (P.share.group.profile.sealed → S ∈ P.admitted.val) → post (.Err .Order))
    (yes : (P.share.group.profile.sealed → S ∈ P.admitted.val) → x ⦃ post ⦄) :
    (if P.share.group.profile.sealed then do
      let b ← core.slice.Slice.contains core.cmp.PartialEqU32 P.admitted.deref S
      if b then x else do
        let i ← rule.NAMED
        let c ← view.Limits.holds P.limits i
        if c then ok (.Err .Order) else x
    else x) ⦃ post ⦄ := by
  split
  · rw [contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq]), bind_tc_ok, deref_val]
    split <;> rename_i d
    · exact yes fun _ => by simpa using d
    · unfold rule.NAMED
      refine spec_bind (NunatakCores.rule_ok _ (by decide) (by decide)) fun _ _ => ?_
      simp only [view.Limits.holds, bind_tc_ok, if_true]
      exact (spec_ok _).2 (no fun c => d (by simpa using c ‹_›))
  · exact yes fun c => absurd c ‹_›
theorem admitParty_spec (W : Words64) {P : Party} (h : FitParty P) (b : Slice U8) : Party.admit P b ⦃ r => match admitted P (bytes b.val) with
    | .error e => r = .Err e
    | .ok (s, q, o, places) => P.salt = some s ∧ Ordered P.share.group.profile o ∧ Chosen P.share.group.profile o.signers.val ∧
      (memory id P.pool).count + room P.share.group.profile o ≤ 8192 ∧ placesOf P o = .ok places ∧ ∃ v, r = .Ok (q, o, v) ∧ nats v.val = places ⦄ := by
  have row := h.row
  have := row.fields
  have big := @usize_big
  unfold Party.admit admitted
  cases hs : P.salt with
  | none => simp [orElse, err_then]
  | some s =>
  cases hw : P.work with
  | some w => simp [orElse, need, ok_then, err_then]
  | none =>
  simp only [orElse, need, ok_then, Option.isNone_none, if_true, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
  refine spec_bind (requestOf_spec W b) fun r hr => ?_
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨q, _, rfl, ex, rfl⟩
  · simp [ex, err_then, tryBranch, NunatakCores.residual]
  simp only [ex, ok_then, tryBranch, bind_tc_ok]
  refine spec_bind ((admission_holds q P.keys s h.keys.1).2) ?_
  rintro _ rfl
  by_cases c : SeedEngine.Admits q P.keys s
  swap
  · simp [c, orOrder, err_then, NunatakCores.residual]
  simp only [c, orOrder, if_true, ok_then, bind_tc_ok]
  refine spec_bind (((orders_holds W).2 _ row.stages.2).2 _) fun r hr => ?_
  rw [deref_val] at hr
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨o, _, rfl, ex, rfl⟩
  · simp [ex, err_then, NunatakCores.residual]
  have ho := (orderOf_ok ex).1
  simp only [ex, ok_then, bind_tc_ok]
  refine spec_bind (roles_spec W o.signers q.preparers 0#usize row) fun ro hro => ?_
  cases ro with
  | none =>
    have : ¬ (Chosen P.share.group.profile o.signers.val ∧ q.preparers.val = everyone P.share.group.profile ∧ q.outsiders.val = 0) :=
      fun c => hro ⟨c.1, c.2.1, by simp only [T]; scalar_tac⟩
    simp [this, err_then]
  | some x =>
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
  split
  · have : q.outsiders.val ≠ 0 := by scalar_tac
    simp [this, err_then]
  have z : q.outsiders.val = 0 := by scalar_tac
  simp only [hro.1, hro.2.1, z, and_self, if_true, ok_then]
  refine named_then P o.signers _ _ (fun c => by simp [c, err_then]) fun c => ?_
  rw [if_pos c, ok_then]
  refine spec_bind (held_spec h) ?_
  rintro ⟨n1, n2, n3⟩ ⟨e1, e2, e3⟩
  have cnt := h.count
  simp only [hw, Option.elim, Memory.count] at cnt
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (room_spec row ho) fun i2 ⟨hi2, l2⟩ => ?_
  step as ⟨i3, hi3⟩
  have tot : i3.val = (memory id P.pool).count + room P.share.group.profile o := by simp only [Memory.count]; omega
  have most : party.MOST_HELD.val = 8192 := by simp [party.MOST_HELD]
  split
  · rw [if_neg (by scalar_tac)]; simp [err_then]
  rw [if_pos (by scalar_tac), ok_then]
  refine spec_bind (places_spec W h ho) fun r hr => ?_
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨v, _, rfl, ex, rfl⟩
  · simp [ex, err_then, NunatakCores.residual]
  · simp only [ex, ok_then, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, ho, hro.1, by scalar_tac, ex, v, rfl, rfl⟩

omit G in
theorem begin_eq (P : Party) (s q o places fresh) : Party.begin { P with salt := none } s q o places fresh = begin P s q o places fresh := by
  unfold Party.begin begin
  cases o.task <;> simp only [map_eq_pure_bind] <;> refine bind_congr fun r => ?_ <;> cases r <;>
    simp [tryBranch, NunatakCores.residual, pure] <;> rfl

omit X G in
theorem one_more (x : U64) : (core.num.U64.saturating_add x 1#u64).val = min (x.val + 1) (2 ^ 64 - 1) := by
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + 1))).toNat = _
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by simp; scalar_tac
  rw [BitVec.toNat_ofNat, hm, Nat.mod_eq_of_lt (by omega)]
  omega
theorem joins_of : Joins := by
  refine fun W P h => ⟨fun fresh b x k hs => salt_spec W h fresh b hs, fun fresh b hj => ?_⟩
  obtain ⟨r, er, ha⟩ := spec_imp_exists (admitParty_spec W h b)
  revert ha
  cases admitted P (bytes b.val) with
  | error e =>
    rintro rfl
    simp [Party.join, er, tryBranch, NunatakCores.residual]
  | ok y =>
    obtain ⟨s, q, o, places⟩ := y
    rintro ⟨hs, ho, hc, hn, hp, v, rfl, rfl⟩ at' x hat hx
    have : at' = v.deref := Slice.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (by simpa [nats] using hat))
    subst this
    simp only [Party.join, er, tryBranch, bind_tc_ok, hs, core.option.Option.take, uncurry_apply_pair, begin_eq, hx]
    cases x with
    | Err e =>
      simp only [NunatakCores.residual, bind_tc_ok, core.convert.FromSame.from]
      exact (spec_ok _).2 ⟨rfl, rfl, h.share, h.keys, h.layer, h.limits, h.named, h.noise, fun _ c => (by cases c), h.pool, h.work, h.count⟩
    | Ok y =>
      obtain ⟨B, out⟩ := y
      have runs : Runs B o.task := by
        revert hx
        unfold begin
        cases o.task <;> intro hx <;> obtain ⟨r, -, hx⟩ := map_ok hx <;> cases r <;> cases hx <;> trivial
      have lt : ∀ i ∈ v.deref.val, i.val < (memory id P.pool).items.length ∧ True := fun i hi => by
        have hi : i.val ∈ nats v.val := List.mem_map_of_mem (by simpa using hi)
        revert hp
        unfold placesOf
        cases o.task <;> dsimp only
        · split
          · rintro ⟨⟩
          · cases c : Memory.admits _ _ _ _ <;> rintro ⟨⟩
            exact ⟨admits_lt c _ hi, trivial⟩
        · unfold need
          split_ifs <;> simp only [ok_then, err_then, reduceCtorEq, false_imp_iff]
          intro c; rw [← Except.ok.inj c] at hi; cases hi
        · intro c; rw [← Except.ok.inj c] at hi; cases hi
      have kind : ∀ n pool, o.task = .Nonces n pool → (pool.isSome ↔ P.share.group.profile.kind = .First) := fun n pool e => by
        revert hp
        simp only [placesOf, e]
        unfold need
        split
        exacts [fun _ => ‹_›, fun c => by cases c]
      simp only [bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Pₘ := fun z : (U64 × U64) × order.Task => z.2 = o.task ∧ z.1.2 = P.used.2 ∧ z.1.1.val = P.used.1.val + (named o).length) ?_ ?_
      · cases e : o.task with
        | Attempts τ all =>
          obtain ⟨n, l, -⟩ := parts_of ho e
          have e1 := usize_cast_u64 (alloc.vec.Vec.len all)
          rw [vec_len_val] at e1
          revert hj
          simp only [lift, bind_tc_ok]
          obtain ⟨u, u'⟩ := P.used
          intro hj
          simp only [uncurry_apply_pair] at hj ⊢
          step as ⟨i2, e2⟩
          simp [n, partsOf, e2, e1]
        | _ => simp [named, e]
      rintro ⟨⟨u, u'⟩, t⟩ ⟨rfl, rfl, hu⟩
      simp only [uncurry_apply_pair, lift, bind_tc_ok]
      refine spec_bind ((G.pools W _ id P.pool P.limits).2.2.2.2.2.2.1 v.deref fun i hi => (lt i hi).1) fun pl e => ?_
      have sub : Sub (memory id P.pool) (memory id pl) := e ▸ lock_sub _ _
      refine (spec_ok _).2 ⟨rfl, hu, one_more _, rfl, by simpa using e, h.share, h.keys, h.layer, h.limits, h.named, h.noise, fun _ c => (by cases c), h.pool.sub sub, fun w hw => ?_,
        (Nat.add_le_add_right sub.count _).trans hn⟩
      cases hw
      exact ⟨runs, ho, hc, kind⟩

end Refine.Serac.Proof
