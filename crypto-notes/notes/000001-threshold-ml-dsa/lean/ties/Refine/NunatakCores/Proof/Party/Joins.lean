import Refine.NunatakCores.Proof.Party.Rounds
import Refine.NunatakCores.Proof.Pool.Room
import Refine.NunatakCores.Proof.Pool.Salt
import Refine.NunatakCores.Proof.Items
import Refine.NunatakCores.Proof.Keys.Sealed
import Refine.NunatakCores.Proof.Profile.Roles
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by simp at h; subst h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, r', hr, rfl⟩ := h
    exact .cons hb (mapM_some hr)
theorem forall₂_left {α β : Type} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ a ∈ l, ∃ b, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h⟩, ih⟩
theorem forall₂_right {α β : Type} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ b ∈ r, ∃ a, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h⟩, ih⟩
theorem Memory.admits_some {φ : Type} {m : Memory φ} (hm : m.Apart) {o n places} (e : m.admits o n = some places) :
    (∀ i ∈ places, i < m.items.length) ∧ ∀ x ∈ carriedAt o, m.Serve o.signers.val x := by
  have := mapM_some e
  refine ⟨fun i hi => ?_, fun x hx k hk c => ?_⟩
  · obtain ⟨x, hx⟩ := forall₂_right this i hi
    obtain ⟨h, hh, -⟩ := Memory.find_some (Option.filter_eq_some_iff.1 hx).1
    exact (List.getElem?_eq_some_iff.1 hh).1
  · obtain ⟨i, hi⟩ := forall₂_left this x hx
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hi
    obtain ⟨h, hh, e1, e2, -⟩ := of_decide_eq_true h2
    obtain ⟨h', hh', e3⟩ := Memory.find_some h1
    cases hh.symm.trans hh'
    cases List.inj_on_of_nodup_map hm.1 hk (List.mem_of_getElem? hh) (c.trans e3.symm)
    exact ⟨e1, congrArg _ e2⟩

theorem salt_loop {P : Party} (h : FitParty P) (b : Slice U8) (n : Usize) (hn : n.val = b.val.length / 10) :
    Party.impl.salt_loop0 ⟨0#usize, n⟩ P.pool b ⦃ pl => memory id pl = (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool) ∧
      FitParty { P with pool := pl } ⦄ := by
  unfold Party.impl.salt_loop0
  have := b.property
  refine index_loop _ (fun i pl => memory id pl = ((dropList (bytes b.val)).take i).foldl Memory.dropNamed (memory id P.pool) ∧
    FitParty { P with pool := pl }) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' pl hi e ⟨h1, h2⟩
    simp only [Party.impl.salt_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, hs, ls⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨t, ht, lt⟩
    refine spec_bind (Pool.salt_inner id pl s t (by rw [hs]; simp [List.slice]; omega) (by rw [ht]; simp; omega)) ?_
    rintro ⟨v, v1⟩ hv
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2.below (hv ▸ Memory.dropNamed_below _ _)⟩
    rw [List.take_add_one, List.foldl_append, ← h1, hv]
    have : i.val < (bytes b.val).length / 10 := by simp; omega
    simp only [dropList, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [hs, ht, List.slice, bytes_take, bytes_drop, bytes_drop, e1, e5, e4, e3, e2]
    congr 3; omega
  · rintro it it' pl e ⟨h1, h2⟩
    simp only [Party.impl.salt_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
    rw [h1, List.take_of_length_le (by simp [dropList, hn])]

theorem FitParty.salted {P : Party} (h : FitParty P) {k} (c : Proof.Salted P.keys k) (s l) : FitParty { P with keys := k, salt := s, last := l } := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := c.same
  exact ⟨h.share, ⟨c.either h.keys.1, c.admitted h.keys.2⟩, by rw [layerKeys, h1, h2, h7]; exact h.layer, h.limits, h.pool, h.work⟩
theorem gave_eq (P : Party) (a) : Party.gave P a = ok (decide (P.last = some a)) := by
  unfold Party.gave
  cases P.last <;> simp [array_eq]
theorem salt_spec {P : Party} (h : FitParty P) (fresh : Array U8 64#usize) (b : Slice U8) {x k}
    (hs : salted P fresh = .ok (x, k)) : Party.impl.salt P fresh b ⦃ r P' =>
    if P.work.isSome then r = .Err .Order ∧ P' = P
    else if b.val.length % 10 ≠ 0 ∨ 40960 < b.val.length then r = .Err .Malformed ∧ P' = P
    else let m := (dropList (bytes b.val)).foldl Memory.dropNamed (memory id P.pool)
      match (generalizing := false) x with
      | .Ok s => (∃ v, r = .Ok v ∧ v.val = s.bytes.val) ∧ With { P with keys := k, salt := some s, last := some s.bytes } P' m
      | .Err e => r = .Err e ∧ With { P with keys := k } P' m ⦄ := by
  unfold Party.impl.salt
  by_cases c : P.work.isSome
  · simp [c]
  have c' : ¬ core.option.Option.is_some P.work = true := by simpa using c
  rw [if_neg c']
  have hd : party.MOST_DROPPED.val = 4096 := by simp [party.MOST_DROPPED]
  step as ⟨b1, h1⟩
  split
  · step as ⟨i2, e2⟩
    split
    · exact (spec_ok _).2 (by simp [show 40960 < b.val.length by scalar_tac])
    · step as ⟨i4, e4⟩
      refine spec_bind (salt_loop h b i4 (by simpa using e4)) fun pl ⟨e, f⟩ => ?_
      obtain ⟨s, es, -⟩ := spec_imp_exists (drawSalt_spec P.keys P.share.group.kid fresh)
      unfold salted at hs
      simp only [es, sealed_eq, seed_engine.name.Salt.impl.bytes, gave_eq, lift, bind_tc_ok]
      by_cases z : P.keys.«seal».isSome
      · rw [if_pos z] at hs
        simp only [z, if_true, not_true, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
        obtain ⟨⟨_, _⟩, e', c, -⟩ := spec_imp_exists (Proof.sealed_salt P.keys P.share.group.kid P.share.setup fresh)
        cases Result.ok_injective (e'.symm.trans hs)
        simp only [hs, bind_tc_ok, uncurry_apply_pair]
        cases x with
        | Ok s =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          step as ⟨v, hv⟩
          rw [if_neg (by scalar_tac)]
          exact ⟨⟨v, rfl, by simpa using hv⟩, rfl, e, f.salted c _ _⟩
        | Err a =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok, uncurry'_pair]
          rw [if_neg (by scalar_tac)]
          exact ⟨trivial, rfl, e, f.salted c _ _⟩
      rw [if_neg z, es, map_eq_pure_bind, bind_tc_ok] at hs
      simp only [z, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq, if_false]
      by_cases l : P.last = some s.bytes
      · rw [if_pos l] at hs ⊢
        cases Result.ok_injective hs
        rw [spec_ok, uncurry'_pair, if_neg (by scalar_tac)]
        exact ⟨rfl, rfl, e, f⟩
      rw [if_neg l] at hs ⊢
      cases Result.ok_injective hs
      step as ⟨v, hv⟩
      rw [if_neg (by scalar_tac)]
      exact ⟨⟨v, rfl, by simpa using hv⟩, rfl, e, f.share, f.keys, f.layer, f.limits, f.pool, f.work⟩
  · exact (spec_ok _).2 (by simp [show b.val.length % 10 ≠ 0 by scalar_tac])

theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem err_then {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
theorem matches_cases {α β : Type} {rel : α → β → Prop} {r : core.result.Result α Abort} {x : Except Abort β} (h : Matches rel r x) :
    (∃ e, r = .Err e ∧ x = .error e) ∨ ∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b := by
  cases r <;> cases x <;> simp_all [Matches]
alias tryBranch := core.result.Result.Insts.CoreOpsTry.branch.eq_def
alias residual := core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual.eq_def
theorem requestOf_spec (W : Words64) (b : Slice U8) : seed_engine.name.Request.decode b ⦃ r => Matches Eq r (requestOf (bytes b.val)) ⦄ := by
  unfold requestOf
  split
  · rename_i c
    exact spec_mono ((requests_holds W).2.2.1 _ b c.choose_spec.1 c.choose_spec.2.symm) fun r e => by rw [e]; rfl
  · rename_i c
    refine spec_mono (decodeRequest_spec b) fun r e => ?_
    cases r with
    | Ok q => exact (c ⟨q, e⟩).elim
    | Err x => exact e.1

theorem admitParty_spec (W : Words64) {P : Party} (h : FitParty P) (b : Slice U8) : Party.admit P b ⦃ r => match admitted P (bytes b.val) with
    | .error e => r = .Err e
    | .ok (s, q, o, places) => P.salt = some s ∧ Ordered P.share.group.profile o ∧ (memory id P.pool).admits o q.preparers.val = some places ∧
      ∃ v, r = .Ok (q, o, v) ∧ nats v.val = places ⦄ := by
  have row := h.row
  have := row.block_eq
  have := row.n_le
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
  · simp [ex, err_then, tryBranch, residual]
  simp only [ex, ok_then, tryBranch, bind_tc_ok]
  refine spec_bind (admission_holds q P.keys s h.keys.1).2 ?_
  rintro _ rfl
  by_cases c : SeedEngine.Admits q P.keys s
  swap
  · simp [c, orOrder, err_then, residual]
  simp only [c, orOrder, if_true, ok_then, bind_tc_ok]
  refine spec_bind (order_decode_spec W _ (by omega) (by omega) _) fun r hr => ?_
  rw [deref_val] at hr
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨o, _, rfl, ex, rfl⟩
  · simp [ex, err_then, residual]
  have ho : Ordered P.share.group.profile o := by
    unfold orderOf at ex
    split at ex
    · rename_i c'; cases ex; exact c'.choose_spec.1
    · cases ex
  simp only [ex, ok_then, bind_tc_ok]
  refine spec_bind (Proof.roles_spec o.signers q.preparers row) fun ro hro => ?_
  cases ro with
  | none => simp [show ¬ Admitted _ _ _ from hro, err_then]
  | some x =>
  have ad : Admitted P.share.group.profile o.signers.val q.preparers.val := by
    obtain ⟨h1, h2, h3⟩ := hro
    rw [← h2, ← h3]; exact h1.1
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
  split
  · have : q.outsiders.val ≠ 0 := by scalar_tac
    simp [this, err_then]
  have z : q.outsiders.val = 0 := by scalar_tac
  simp only [ad, z, and_self, if_true, ok_then, sealed_eq, bind_tc_ok]
  have one : ∀ {β : Type} (u v : Result β), (if P.keys.«seal».isSome then (do
      let b ← core.slice.Slice.contains core.cmp.PartialEqU32 P.admitted.deref o.signers; if b then u else v) else u) =
      if P.keys.«seal».isSome → o.signers ∈ P.admitted.val then u else v := fun u v => by
    rw [contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq]), bind_tc_ok]
    split_ifs <;> simp_all
  rw [one]
  split
  swap
  · simp [err_then]
  simp only [ok_then, lift, bind_tc_ok]
  rw [has_room_eq row _ _ (x := P.pool.items.val.length + P.pool.attempts.val.length) (by rw [saturated]; simp) (by simpa [named] using ho.count.2),
    bind_tc_ok, show (alloc.vec.Vec.len o.attempts).val = (named o).length by simp [named]]
  by_cases room : HasRoom P.share.group.profile (P.pool.items.val.length + P.pool.attempts.val.length) (named o).length
  swap
  · simp [room, err_then]
  simp only [room, decide_true, if_true, ok_then]
  refine spec_bind (((pools_holds _ id P.pool P.limits).2.2.2.2.2.2.2.2 o ho.count.2 fun a ha => by rw [ho.parts a ha]; omega).1 q.preparers) fun r hr => ?_
  cases hp : (memory id P.pool).admits o q.preparers.val <;> rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨v, _, rfl, ex, rfl⟩ <;>
    simp only [hp, orElse, reduceCtorEq, Except.error.injEq, Except.ok.injEq] at ex
  · simp [ex, residual]
  · simp only [ok_then, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, ho, hp, v, rfl, ex.symm⟩

variable [X : nunatak_cores.Ext]
theorem joins_holds : Joins := by
  refine fun W P h => ⟨fun fresh b _ _ hs => salt_spec h fresh b hs, fun fresh b hj => ?_⟩
  have ha := admitParty_spec W h b
  obtain ⟨r, er, ha⟩ := spec_imp_exists ha
  revert ha
  cases admitted P (bytes b.val) with
  | error e =>
    rintro rfl
    simp [Party.join, er, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | ok y =>
    obtain ⟨s, q, o, places⟩ := y
    rintro ⟨hs, ho, hp, v, rfl, rfl⟩ at' x hat hx
    have : at' = v.deref := Slice.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (by simpa [nats] using hat))
    subst this
    obtain ⟨a1, a2⟩ := Memory.admits_some h.pool.apart hp
    simp only [Party.join, er, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hs, core.option.Option.take, uncurry_apply_pair, hx]
    cases x with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, h.share, h.keys, h.layer, h.limits, h.pool, h.work⟩
    | Ok y =>
      obtain ⟨B, out⟩ := y
      simp only [bind_tc_ok, uncurry_apply_pair]
      refine spec_bind ((pools_holds _ id P.pool P.limits).2.2.2.2.2.2.2.1 v.deref fun i hi => a1 _ (List.mem_map_of_mem (by simpa using hi))) fun pl e => ?_
      have c := ho.count.2
      have c' : (named o).length = o.attempts.val.length := by simp [named]
      have e1 := usize_cast_u64 (alloc.vec.Vec.len o.attempts)
      rw [vec_len_val] at e1
      simp only [lift, bind_tc_ok]
      step as ⟨i2, e2⟩
      have sh : (memory id P.pool).Shrinks (memory id pl) := e ▸ (spentOnce_holds _ _ h.pool.apart).2.2.2.2.2.1 _
      refine ⟨by omega, rfl, by simpa using e, h.share, h.keys, h.layer, h.limits, h.pool.shrinks sh, fun w hw => ?_⟩
      cases hw
      exact ⟨rfl, ho, fun x hx => (a2 x hx).shrinks sh⟩
theorem saltCounts_holds : SaltCounts := fun W P fresh b out P' f e s hs => by
  obtain ⟨⟨x, k⟩, ex, g⟩ := spec_imp_exists (SeedEngine.Proof.Sealed.salts_holds P.keys P.share.group.kid P.share.setup fresh)
  obtain ⟨⟨r, Q⟩, e1, g1⟩ := spec_imp_exists ((joins_holds W P f).1 fresh b x k (by rw [salted, if_pos (by simp [Option.mem_def.1 hs]), ex]))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (e1.symm.trans e))
  simp only [uncurry'_pair, Option.mem_def.1 hs] at g g1
  split at g1
  · simp at g1
  split at g1
  · simp at g1
  cases x with
  | Err _ => simp at g1
  | Ok y =>
    obtain ⟨⟨v, ⟨⟩, ev⟩, w, -⟩ := g1
    by_cases c : s.drawn.val % 2 ^ 32 = 2 ^ 32 - 1
    · rw [Option.filter_some_neg (by simpa using c)] at g; simp at g
    · rw [Option.filter_some_pos (by simpa using c)] at g
      obtain ⟨x, z, ⟨⟩, rfl, hz, -, -, -, -, hb⟩ := g
      exact ⟨⟨_, by rw [w]; rfl, hz⟩, by rw [ev, hb]⟩

end Refine.NunatakCores
