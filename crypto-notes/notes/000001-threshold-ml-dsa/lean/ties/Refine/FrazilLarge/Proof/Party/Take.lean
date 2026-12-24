import Refine.FrazilLarge.Proof.Party.Base
import Refine.SeedEngine.Proof.Wire
/-! # The commitment is taken once -/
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

/-- What take does at one place, on the bytes w. -/
def One (x : Ident) (w : Bytes) (old new : Option Attempt) : Prop :=
  match old.filter (·.w.val = []) with
  | none => new = old
  | some a => ∃ y : Attempt, new = some y ∧ y = { a with w := y.w, d := y.d } ∧
      nats y.w.val = split 14 1536 (number w) ∧ bytes y.d.val = attemptDigest x w

theorem narrow (values : alloc.vec.Vec U32) (h : ∀ x ∈ nats values.val, x < 2 ^ 14) :
    party.commit_to_loop ⟨0#usize, alloc.vec.Vec.len values⟩ (alloc.vec.Vec.new U16) values ⦃ r => nats r.val = nats values.val ⦄ := by
  unfold party.commit_to_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = nats (values.val.take k)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < values.val.length := by simpa using hi
    have hl : v.val.length = i.val := by simpa [Nat.min_eq_left hi.le] using congrArg List.length hv
    have := values.property
    have hx := h _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [party.commit_to_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, lift]
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', List.take_succ_eq_append_getElem hi, nats_append, nats_append, hv]
    simp only [nats, List.map_cons, List.map_nil, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (hx.trans (by decide))]
  · intro it it' v e hv
    simpa [party.commit_to_loop.body, e] using hv
theorem split_lt (w c n : ℕ) : ∀ x ∈ split w c n, x < 2 ^ w := by
  simp only [split, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  exact Nat.mod_lt _ (by positivity)

theorem one_spec (W : Words64) (old : Option Attempt) (x : view.Name) (b : Slice U8) (hb : b.val.length = 2688) :
    party.commit_to old x b ⦃ r new => r = .Ok () ∧ One (ident x) (bytes b.val) old new ⦄ := by
  unfold party.commit_to One
  cases old with
  | none => simp
  | some a =>
    by_cases c : a.w.val = []
    swap
    · simp [c, Option.filter, alloc.vec.Vec.is_empty]
    have e : a.w = alloc.vec.Vec.new U16 := vec_ext c
    simp only [alloc.vec.Vec.is_empty, c, List.isEmpty_nil, bind_tc_ok, decide_true, Option.filter, if_true, Calls.PLACES_one]
    refine spec_bind (SeedEngine.Proof.take_values_spec W b 1536#usize 14#usize (by simp) (by simp)) fun r hr => ?_
    have lt : number (bytes b.val) < 2 ^ (14 * 1536) := by
      have := number_lt (bytes b.val)
      rwa [bytes_length, hb, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
    rw [show (1536#usize).val = 1536 from rfl, show (14#usize).val = 14 from rfl, unpack, if_pos ⟨by simp [hb], lt⟩] at hr
    cases r with
    | Err _ => exact hr.elim
    | Ok v =>
      have hr : nats v.val = split 14 1536 (number (bytes b.val)) := hr
      simp only [tryBranch, bind_tc_ok, e]
      refine spec_bind (narrow v (hr ▸ split_lt _ _ _)) fun w hw => spec_bind (View.attempt_spec x b) fun d hd => ?_
      exact (spec_ok _).2 ⟨rfl, _, rfl, rfl, hw.trans hr, hd⟩

theorem take_loop_spec (W : Words64) (h : Held) (b : Slice U8) (hb : b.val.length = 8 + 2688 * h.attempts.val.length) :
    Party.take_loop ⟨0#usize, alloc.vec.Vec.len h.attempts⟩ b h.digest h.attempts (.Ok ()) ⦃ v r =>
      r = .Ok () ∧ Took h ((bytes b.val).drop 8) { h with attempts := v } ⦄ := by
  unfold Party.take_loop
  let chunk (a : ℕ) := (((bytes b.val).drop 8).drop (2688 * a)).take 2688
  refine index_loop _ (fun k (s : alloc.vec.Vec (Option Attempt) × core.result.Result Unit Abort) => s.2 = .Ok () ∧ s.1.val.length = h.attempts.val.length ∧
    ∀ a : ℕ, ∀ x ∈ h.attempts.val[a]?, if a < k then ∃ y ∈ s.1.val[a]?, One (bytes h.digest.val, a) (chunk a) x y else s.1.val[a]? = some x)
    _ _ _ _ (by simp) ⟨rfl, rfl, fun a x hx => by simpa using hx⟩ ?_ ?_
  · rintro i it it' ⟨v, _⟩ hi e ⟨rfl, hl, hv⟩
    have hi : i.val < h.attempts.val.length := by simpa using hi
    have hi' : i.val < v.val.length := hl ▸ hi
    have hc : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
    have now : v.val[i.val] = h.attempts.val[i.val] := by
      have := hv i.val _ (List.getElem?_eq_getElem hi)
      rw [if_neg (lt_irrefl _), List.getElem?_eq_getElem hi'] at this
      exact Option.some.inj this
    have := b.property
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.mul_spec (x := view.COMMITMENT) (y := i) (by rw [hc]; omega))
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (Usize.add_spec (x := 8#usize) (y := j) (by rw [hj, hc]; simp; omega))
    have hk : k.val = 8 + 2688 * i.val := by rw [hk, hj, hc]; rfl
    obtain ⟨s, es, hs, ls⟩ := from_eq b k (by omega)
    obtain ⟨t, et, ht, lt⟩ := upto_eq s view.COMMITMENT (by omega)
    simp only [Party.take_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, index_mut_eq _ _ hi', now, ej, ek, es, et]
    refine spec_bind (one_spec W _ ⟨h.digest, i⟩ t (lt.trans hc)) ?_
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa using hl, fun a x hx => ?_⟩
    have old := hv a x hx
    by_cases c : a = i.val
    · subst c
      rw [if_pos (Nat.lt_succ_self _)]
      cases (List.getElem?_eq_getElem hi).symm.trans hx
      refine ⟨y, by simp [hi'], ?_⟩
      have : bytes t.val = chunk i.val := by simp only [ht, hs, hk, hc, chunk, List.drop_drop]
      exact this ▸ hy
    · have e : (v.set i y).val[a]? = v.val[a]? := by simp [List.getElem?_set_ne (Ne.symm c)]
      dsimp only
      rw [e]
      by_cases c' : a < i.val
      · rwa [if_pos c', if_pos (by omega)] at *
      · rwa [if_neg c', if_neg (by omega)] at *
  · rintro it it' ⟨v, _⟩ e ⟨rfl, hl, hv⟩
    simp only [Party.take_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, hl, fun a x hx => ?_⟩
    have := hv a x hx
    rw [if_pos (by simpa using (List.getElem?_eq_some_iff.1 hx).1)] at this
    obtain ⟨y, hy, o⟩ := this
    have hy : v.val[a]? = some y := hy
    unfold One at o
    dsimp only
    split <;> rename_i c <;> simp only [c] at o
    · rw [hy, o]
    · obtain ⟨z, rfl, o⟩ := o
      exact ⟨z, hy, o⟩

theorem took_fit {p : Profile} {h h' : Held} {b} (f : FitHeld p h) (t : Took h b h') : FitHeld p h' := by
  obtain ⟨e, hl, ht⟩ := t
  obtain ⟨s1, s2, s3, s4⟩ := f.sizes
  refine ⟨⟨hl ▸ s1, by rw [hl, e]; exact s2, e ▸ s3, s4.imp (fun c => List.eq_nil_of_length_eq_zero (by simp [hl, c])) fun c => e ▸ c⟩, fun a ha => ?_, e ▸ f.kits⟩
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ha
  have := ht i _ (List.getElem?_eq_getElem (hl ▸ hi))
  have mem := List.getElem_mem (l := h.attempts.val) (hl ▸ hi)
  rw [List.getElem?_eq_getElem hi, ei] at this
  dsimp only at this
  split at this <;> rename_i c
  · exact f.attempts a (Option.some.inj this ▸ mem)
  · obtain ⟨y, e1, e2, e3, -⟩ := this
    cases e1
    rename_i x
    have g := f.attempts x ((Option.filter_eq_some_iff.1 c).1 ▸ mem)
    exact ⟨e2 ▸ g.u, e2 ▸ g.mu, e2 ▸ g.blinds, .inr ⟨by simpa [split] using congrArg List.length e3,
      fun z hz => split_lt 14 1536 _ _ (by rw [← e3]; exact List.mem_map_of_mem hz)⟩⟩

theorem takes : Takes := by
  intro W P b h m
  unfold Party.take
  by_cases c : b.val.length < 8
  · simp only [if_pos (show b.len < 8#usize by scalar_tac)]
    rw [spec_ok]
    simp only [uncurry'_pair]
    split
    · simp [c]
    · rw [if_neg (by omega)]; trivial
  obtain ⟨s, es, hs, ls⟩ := upto_eq b 8#usize (by simp; omega)
  obtain ⟨o, eo, ho⟩ := batch_eq P.stock s (by simp [ls])
  rw [show bytes s.val = (bytes b.val).take 8 from hs] at ho
  simp only [if_neg (show ¬ b.len < 8#usize by scalar_tac), es, eo, bind_tc_ok]
  rw [show Store.batch m.store _ = _ from ho.symm]
  cases o with
  | none => simp [c]
  | some i =>
    have hi : i.val < P.stock.val.length := batch_lt ho.symm
    have f := h.memory.store.2 _ (List.getElem_mem hi)
    have := f.sizes.1
    have := usize_big
    have hc : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
    have em : m.store[i.val]? = some P.stock.val[i.val] := List.getElem?_eq_getElem hi
    simp only [Option.map_some, Option.bind_some, em, index_mut_eq _ _ hi, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have h4 : i4.val = 8 + 2688 * P.stock.val[i.val].attempts.val.length := by rw [h4, h3, hc]; simp
    split
    · refine (spec_ok _).2 ?_
      simp only [uncurry'_pair]
      rw [if_neg (by scalar_tac), show P.stock.set i P.stock.val[i.val] = P.stock from vec_ext (by simp)]
      trivial
    have lb : b.val.length = 8 + 2688 * P.stock.val[i.val].attempts.val.length := by scalar_tac
    refine spec_bind (take_loop_spec W _ b lb) ?_
    rintro ⟨v, _⟩ ⟨rfl, t⟩
    simp only [uncurry_apply_pair, spec_ok, uncurry'_pair]
    rw [if_pos lb]
    refine ⟨by trivial, _, t, Same.fit ⟨rfl, by simp [memory, m]⟩ h (keeps_of h.memory ?_ (fun x hx => ?_) (h.memory.sub (.refl _)) (.refl _))⟩
    · refine List.ext_getElem (by simp [shape, m]) fun k h1 h2 => ?_
      simp only [shape, List.getElem_map, List.getElem_set, m]
      split
      · subst k; exact congrArg _ t.2.1
      · rfl
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      exacts [h.memory.store.2 x hx, took_fit f t]

end Refine.FrazilLarge.Holder
