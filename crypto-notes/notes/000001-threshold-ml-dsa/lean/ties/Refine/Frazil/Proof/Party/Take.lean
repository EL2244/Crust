import Refine.Frazil.Proof.Party.Rules
import Refine.Frazil.Proof.Profile.Calls
import Refine.Frazil.Proof.View.Digests
import Refine.SeedEngine.Proof.Wire
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party Approval)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

namespace Taking
/-- What take does at one place, on the bytes w. -/
def One (x : Ident) (w : Bytes) (old new : Option Ready) : Prop :=
  match old.filter (·.mark = .Sent) with
  | none => new = old
  | some a => ∃ y : Ready, new = some y ∧ y = { a with w := y.w, d := y.d, mark := .Free } ∧
      nats y.w.val = split 14 1536 (number w) ∧ bytes y.d.val = attemptDigest x w

theorem narrow (values : alloc.vec.Vec U32) (h : ∀ x ∈ nats values.val, x < 2 ^ 14) :
    party.take_one_loop ⟨0#usize, alloc.vec.Vec.len values⟩ (alloc.vec.Vec.new U16) values ⦃ r => nats r.val = nats values.val ⦄ := by
  unfold party.take_one_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = nats (values.val.take k)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < values.val.length := by simpa using hi
    have hl : v.val.length = i.val := by simpa [Nat.min_eq_left hi.le] using congrArg List.length hv
    have := values.property
    have hx := h _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [party.take_one_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, lift]
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', List.take_succ_eq_append_getElem hi, nats_append, nats_append, hv]
    simp only [nats, List.map_cons, List.map_nil, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (hx.trans (by decide))]
  · intro it it' v e hv
    simpa [party.take_one_loop.body, e] using hv

theorem split_lt (w c n : ℕ) : ∀ x ∈ split w c n, x < 2 ^ w := by
  simp only [split, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  exact Nat.mod_lt _ (by positivity)

variable [X : Ext]
theorem one_spec (W : Words64) (old : Option Ready) (x : view.Name) (b : Slice U8) (hb : b.val.length = 2688)
    (hw : ∀ a ∈ old, a.mark = .Sent → a.w.val = []) :
    party.take_one old x b ⦃ r new => r = true ∧ One (ident x) (bytes b.val) old new ⦄ := by
  unfold party.take_one One
  cases old with
  | none => simp
  | some a =>
    simp only [mark_ne, bind_tc_ok]
    by_cases c : a.mark = .Sent
    swap
    · simp [c, Option.filter]
    have e : a.w = alloc.vec.Vec.new U16 := vec_ext (hw a rfl c)
    simp only [c, decide_true, Bool.not_true, Bool.false_eq_true, if_false, Option.filter, if_true, e]
    refine spec_bind (Proof.places_spec 1#usize (by simp)) fun n hn => ?_
    have hn : n.val = 1536 := hn
    refine spec_bind (SeedEngine.Proof.take_values_spec W b n 14#usize (by omega) (by simp)) fun r hr => ?_
    have lt : number (bytes b.val) < 2 ^ (14 * 1536) := by
      have := number_lt (bytes b.val)
      rwa [bytes_length, hb, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
    rw [hn, show (14#usize).val = 14 from rfl, unpack, if_pos ⟨by simp [hb], lt⟩] at hr
    cases r with
    | Err _ => exact hr.elim
    | Ok v =>
      have hr : nats v.val = split 14 1536 (number (bytes b.val)) := hr
      refine spec_bind (narrow v (hr ▸ split_lt _ _ _)) fun w hw => spec_bind (Proof.attempt_spec x b) fun d hd => ?_
      exact (spec_ok _).2 ⟨rfl, _, rfl, rfl, hw.trans hr, hd⟩

theorem all_spec (W : Words64) {p : Profile} (h : Held) (f : FitHeld p h) (b : Slice U8) (hb : b.val.length = 2688 * h.attempts.val.length) :
    party.take_all h b ⦃ r h' => r = true ∧ Took h (bytes b.val) h' ⦄ := by
  unfold party.take_all party.take_all_loop
  let chunk (a : ℕ) := ((bytes b.val).drop (2688 * a)).take 2688
  refine spec_bind (Pₘ := fun r => r.2 = true ∧ r.1.val.length = h.attempts.val.length ∧ ∀ a : ℕ, ∀ x ∈ h.attempts.val[a]?,
    ∃ y ∈ r.1.val[a]?, One (bytes h.digest.val, a) (chunk a) x y) ?_ ?_
  · refine index_loop _ (fun k (s : alloc.vec.Vec (Option Ready) × Bool) => s.2 = true ∧ s.1.val.length = h.attempts.val.length ∧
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
      simp only [party.take_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, if_true, index_mut_eq _ _ hi', now]
      have hm : 2688 * i.val + 2688 ≤ b.val.length := by omega
      step as ⟨j, hj⟩
      rw [hc] at hj
      step as ⟨s, hs, ls⟩
      have hs' : view.COMMITMENT.val ≤ s.length := by rw [ls, hc, hj]; simp only [Slice.length]; omega
      step as ⟨s1, hs1, ls1⟩
      refine spec_bind (one_spec W _ ⟨h.digest, i⟩ s1 (ls1.trans (by simpa using hc)) fun a ha c => ?_) ?_
      · have := (f.attempts.2 a (ha ▸ List.getElem_mem hi)).w
        rwa [if_pos c] at this
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, by simpa using hl, fun a x hx => ?_⟩
      have old := hv a x hx
      by_cases c : a = i.val
      · subst c
        rw [if_pos (Nat.lt_succ_self _)]
        cases (List.getElem?_eq_getElem hi).symm.trans hx
        refine ⟨y, by simp [hi'], ?_⟩
        have : bytes s1.val = chunk i.val := by
          rw [hs1, hs, hj, hc]; simp [chunk, List.slice, bytes_take, bytes_drop]
        exact this ▸ hy
      · have e : (v.set i y).val[a]? = v.val[a]? := by simp [List.getElem?_set_ne (Ne.symm c)]
        dsimp only
        rw [e]
        by_cases c' : a < i.val
        · rwa [if_pos c', if_pos (by omega)] at *
        · rwa [if_neg c', if_neg (by omega)] at *
    · rintro it it' ⟨v, _⟩ e ⟨rfl, hl, hv⟩
      simp only [party.take_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, hl, fun a x hx => ?_⟩
      have := hv a x hx
      rwa [if_pos (by simpa using (List.getElem?_eq_some_iff.1 hx).1)] at this
  · rintro ⟨v, _⟩ ⟨rfl, hl, hv⟩
    refine (spec_ok _).2 ⟨rfl, rfl, hl, fun a x hx => ?_⟩
    obtain ⟨y, hy, o⟩ := hv a x hx
    have hy : v.val[a]? = some y := hy
    unfold One at o
    dsimp only
    split <;> rename_i c <;> simp only [c] at o
    · rw [hy, o]
    · obtain ⟨z, rfl, o⟩ := o
      exact ⟨z, hy, o⟩

omit X in
theorem took_fit {p : Profile} {h h' : Held} {b} (f : FitHeld p h) (t : Took h b h') : FitHeld p h' := by
  obtain ⟨e, hl, ht⟩ := t
  refine ⟨e ▸ f.turn, ⟨hl ▸ f.attempts.1, fun a ha => ?_⟩, e ▸ f.kits, e ▸ f.coins, e ▸ f.steps, e ▸ f.signers⟩
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ha
  have := ht i _ (List.getElem?_eq_getElem (hl ▸ hi))
  have mem := List.getElem_mem (l := h.attempts.val) (hl ▸ hi)
  rw [List.getElem?_eq_getElem hi, ei] at this
  dsimp only at this
  split at this <;> rename_i c
  · exact f.attempts.2 a (Option.some.inj this ▸ mem)
  · obtain ⟨y, e1, e2, e3, -⟩ := this
    cases e1
    rename_i x
    have g := f.attempts.2 x ((Option.filter_eq_some_iff.1 c).1 ▸ mem)
    refine ⟨e2 ▸ g.data, e2 ▸ g.kit, ?_⟩
    rw [if_neg (by rw [e2]; simp)]
    refine ⟨by simpa [split] using congrArg List.length e3, fun z hz => split_lt 14 1536 _ _ (by rw [← e3]; exact List.mem_map_of_mem hz)⟩
end Taking

variable [X : Ext]
theorem takes_holds : Takes := by
  intro W P b h m
  unfold Party.take
  obtain ⟨hl, hf⟩ : FitStock _ m := h.memory.store
  by_cases c : b.val.length < 8
  · simp only [if_pos (show b.len < 8#usize by scalar_tac)]
    rw [spec_ok]
    simp only [uncurry_apply_pair, WP.uncurry', Function.uncurry]
    split
    · simp [c]
    · rw [if_neg (by omega)]; trivial
  simp only [if_neg (show ¬ b.len < 8#usize by scalar_tac)]
  step as ⟨s, hs, ls⟩
  refine spec_bind (batch_spec P.stock s (by scalar_tac)) fun o ho => ?_
  have es : bytes s.val = (bytes b.val).take 8 := by rw [hs]; simp [List.slice, bytes_take]
  rw [es] at ho
  rw [show Store.batch m _ = _ from ho.symm]
  cases o with
  | none => simp [c]
  | some i =>
    have hi : i.val < P.stock.val.length := batch_lt ho.symm
    have f := hf _ (List.getElem_mem hi)
    have := f.attempts.1
    have := usize_big
    have hc : view.COMMITMENT.val = 2688 := by simp [view.COMMITMENT]
    have em : m[i.val]? = some P.stock.val[i.val] := List.getElem?_eq_getElem hi
    simp only [Option.map_some, Option.bind_some, em, index_eq _ _ hi, index_mut_eq _ _ hi, bind_tc_ok]
    step as ⟨x, hx⟩
    subst hx
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have h4 : i4.val = 8 + 2688 * P.stock.val[i.val].attempts.val.length := by rw [h4, h3, hc]; simp
    split
    · refine (spec_ok _).2 ?_
      simp only [WP.uncurry']
      rw [if_neg (by scalar_tac)]; trivial
    have lb : b.val.length = 8 + 2688 * P.stock.val[i.val].attempts.val.length := by scalar_tac
    rw [index_mut_eq' _ _ hi]
    simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨s1, hs1, ls1⟩
    refine spec_bind (Taking.all_spec W _ f s1 (by rw [hs1]; simp; omega)) ?_
    rintro ⟨_, h'⟩ ⟨rfl, t⟩
    rw [hs1, bytes_drop] at t
    simp only [uncurry_apply_pair, if_true, spec_ok, WP.uncurry']
    rw [if_pos lb]
    have e : memory { P with stock := P.stock.set i h' } = ⟨m.set i.val h', (memory P).lists⟩ := by simp [memory, m]
    refine ⟨by trivial, h', t, rfl, e, h.signer, ?_, fun w => by simpa using h.room w, h.named⟩
    rw [e]
    refine ⟨⟨by simpa using hl, fun x hx => ?_⟩, h.memory.lists, h.memory.owned.took em t⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hf x hx
    · exact Taking.took_fit f t

end Refine.Frazil.Holder
