import Refine.RimeWider.Proof.Desk.Base
import Refine.AllLive.Proof.Coordinator.Responded
/-! # The checks that all steps of the coordinator share -/
noncomputable section
namespace Refine.RimeWider.Desks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-! ## Results -/
theorem try_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on {T : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem need_pos {p : Prop} (h : p) (w : Why) : need p w = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (w : Why) : need p w = .error w := if_neg h
theorem gives_ok {α β : Type} {P : α → β → Prop} {a : α} {b : β} (h : P a b) : Gives P (.Ok a) (pure b) := h
section
variable {α β σ τ : Type} {P : α → β → Prop} {R : σ → τ → Prop} {d : τ}
theorem moves_err {e : Abort} {x : σ} (h : R x d) : Moves P R d (.error (why e)) (.Err e) x := ⟨rfl, fun _ _ => h⟩
theorem moves_ok {a : α} {b : β} {x : σ} {d' : τ} (h : P a b) (h' : R x d') : Moves P R d (.ok (b, d')) (.Ok a) x :=
  ⟨⟨h, h'⟩, nofun⟩
end

/-! ## The first party that fails a test -/
/-- The first of the first n parties of l at which p holds, or 0. -/
def firstN (l : List ℕ) (p : ℕ → Bool) (n : ℕ) : ℕ := ((l.take n).find? p).getD 0
theorem firstN_succ {l : List ℕ} (h0 : 0 ∉ l) (p : ℕ → Bool) {n : ℕ} (hn : n < l.length) :
    firstN l p (n + 1) = if firstN l p n = 0 then (if p l[n] then l[n] else 0) else firstN l p n := by
  unfold firstN
  rw [List.take_succ_eq_append_getElem hn, List.find?_append]
  cases e : (l.take n).find? p with
  | none => cases h : p l[n] <;> simp [h]
  | some a =>
    have : a ≠ 0 := fun k => h0 (k ▸ List.mem_of_mem_take (List.mem_of_find?_eq_some e))
    simp [this]
theorem firstN_all (l : List ℕ) (p : ℕ → Bool) {n : ℕ} (h : n = l.length) : firstN l p n = (l.find? p).getD 0 := by
  rw [firstN, h, List.take_length]
/-- blame, from the first party at which p holds, where p is the failure of the test. -/
theorem blame_cases {l : List ℕ} (h0 : 0 ∉ l) {P : ℕ → Prop} {p : ℕ → Bool} (hp : ∀ i ∈ l, p i = true ↔ ¬ P i) {j : ℕ}
    (hj : j = (l.find? p).getD 0) : (j = 0 ∧ blame l P = .ok () ∧ ∀ i ∈ l, P i) ∨ (j ≠ 0 ∧ blame l P = .error (.party j)) := by
  have e : l.find? (¬ P ·) = l.find? p := List.find?_congr fun i hi => Bool.eq_iff_iff.2 (by rw [hp i hi]; simp)
  unfold blame
  rw [e]
  cases k : l.find? p with
  | none =>
    rw [k] at hj
    exact .inl ⟨hj, rfl, fun i hi => not_not.1 fun c => List.find?_eq_none.1 k i hi ((hp i hi).2 c)⟩
  | some a =>
    rw [k] at hj
    exact .inr ⟨fun c => h0 (c ▸ hj ▸ List.mem_of_find?_eq_some k), by rw [hj]; rfl⟩
theorem zero_not_mem {ρ : Row} {S : Parties} (h : ρ.Quorum S) : 0 ∉ members S := fun k => by
  have := Finset.mem_Icc.1 (h.2 (mem_members.1 k)); omega
theorem valueOf_get (S : Parties) (v : List Bytes) {n : ℕ} (hn : n < (members S).length) : valueOf S v (members S)[n] = v[n]! := by
  rw [valueOf, List.Nodup.idxOf_getElem (xs := members S) (S.sort_nodup _)]
theorem owned_get (vs : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < vs.length) : (owned vs)[j]! = bytes vs[j].val := by
  simp [owned, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem owned_length (vs : List (alloc.vec.Vec U8)) : (owned vs).length = vs.length := by simp [owned]
/-- If each signer's value passes, so does each value of the list. -/
theorem fits_all {S : Parties} {v : List Bytes} {fits : Bytes → Prop} (h : ∀ i ∈ members S, fits (valueOf S v i)) {n : ℕ}
    (hn : n < (members S).length) : fits v[n]! := valueOf_get S v hn ▸ h _ (List.getElem_mem hn)
theorem signer_get {s : List U16} {l : List ℕ} (h : nats s = l) {n : ℕ} (hn : n < s.length) (hl : n < l.length) : s[n].val = l[n] := by
  subst h; simp [nats]
/-- The step that notes signer m as the first, if none was noted before. -/
theorem note_spec {β : Type} (signers : Slice U16) {l : List ℕ} (hs : nats signers.val = l) (first : U16) (m : Usize)
    (hm : m.val < l.length) (k : U16 → β) {P : β → Prop}
    (h : ∀ y : U16, y.val = (if first.val = 0 then l[m.val] else first.val) → P (k y)) :
    (if first = 0#u16 then do
      let f ← Slice.index_usize signers m
      ok (k f) else ok (k first)) ⦃ P ⦄ := by
  have hl : m.val < signers.val.length := by rw [← nats_length, hs]; exact hm
  split <;> rename_i c
  · step as ⟨f, hf⟩
    exact h f (by rw [if_pos (by scalar_tac), hf, signer_get hs hl hm])
  · exact (spec_ok _).2 (h _ (by rw [if_neg (by scalar_tac)]))

variable {φ : Fns}
theorem require_zero {j : U16} (h : j.val = 0) : coordinator.require j = ok (.Ok ()) := by
  unfold coordinator.require; rw [if_pos (by scalar_tac)]
theorem require_some {j : U16} (h : j.val ≠ 0) : coordinator.require j = ok (.Err (.Party j)) := by
  unfold coordinator.require; rw [if_neg (by scalar_tac)]
theorem silent_spec (vs : Values) : coordinator.silent vs ⦃ r => r = if [] ∈ owned vs.val then .Err .Nobody else .Ok () ⦄ := by
  unfold coordinator.silent coordinator.silent_loop
  refine spec_bind (index_loop _ (fun n (b : Bool) => b = true ↔ [] ∈ (owned vs.val).take n) (fun b : Bool => b = true ↔ [] ∈ owned vs.val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · intro j it it' f hj e hf
    have hj : j.val < vs.val.length := by simpa using hj
    unfold coordinator.silent_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by rw [owned_length]; exact hj), List.mem_append, ← hf, ← getElem!_pos, owned_get _ hj, ← hv]
    rw [Bool.or_eq_true, List.mem_singleton, eq_comm (a := []), ← bytes_nil, bytes_inj, hb, List.isEmpty_iff]
  · intro it it' f e hf
    unfold coordinator.silent_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hf, List.take_of_length_le (by simp [owned_length])]⟩
  · split <;> rename_i c <;> rw [spec_ok]
    · rw [if_pos (hb.1 c)]
    · rw [if_neg fun k => c (hb.2 k)]
theorem misfit_spec (signers : Slice U16) (vs : Values) (len : Usize) {S : Parties} (hs : nats signers.val = members S)
    (h0 : 0 ∉ members S) (hl : vs.val.length = (members S).length) : coordinator.misfit signers vs len
      ⦃ j => j.val = ((members S).find? fun i => (valueOf S (owned vs.val) i).length ≠ len.val).getD 0 ⦄ := by
  unfold coordinator.misfit coordinator.misfit_loop
  refine index_loop _ (fun n (f : U16) => f.val = firstN (members S) (fun i => (valueOf S (owned vs.val) i).length ≠ len.val) n)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' f hj e hf
    have hj : j.val < vs.val.length := by simpa using hj
    have hm : j.val < (members S).length := hl ▸ hj
    have hn : j.val < signers.val.length := by rw [← nats_length, hs]; exact hm
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [firstN_succ h0 _ hm, ← hf, valueOf_get S _ hm, owned_get _ hj, bytes_length]
    split <;> rename_i c
    · step as ⟨v, hv⟩
      rw [← hv]
      split <;> rename_i d
      · step as ⟨f', hf'⟩
        exact ⟨_, rfl, by rw [if_pos (by scalar_tac), if_pos (by scalar_tac), hf', signer_get hs hn hm]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]⟩
  · intro it it' f e hf
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hf, firstN_all _ _ (by simp [hl])]⟩

/-- The tests on the group, the step and the number of values. -/
theorem gate {x : coordinator.Session} {d : Desk} (hs : IsDesk x d) {y : group.Group} {g : Group} (hg : IsGroup φ y g) (stage : U8)
    (n : Usize) : (d.ready φ g stage.val n.val = .ok () ∧ x.same y = ok (.Ok ()) ∧ x.ready stage n = ok (.Ok ()) ∧
      d.gid = g.gid φ ∧ d.stage = stage.val ∧ n.val = d.S.card) ∨ (d.ready φ g stage.val n.val = .error .refused ∧
      (x.same y = ok (.Err .Refused) ∨ x.same y = ok (.Ok ()) ∧ x.ready stage n = ok (.Err .Refused))) := by
  have e : y.gid.val = x.gid.val ↔ g.gid φ = d.gid := by rw [← hg.gid, ← hs.gid.1, bytes_inj]
  have l : x.signers.len.val = d.S.card := by rw [vec_len_val, ← nats_length, hs.set.2.1, members_length]
  have same : x.same y = ok (if g.gid φ = d.gid then .Ok () else .Err .Refused) := by
    unfold coordinator.Session.same
    simp only [AllLive.Tie.array_full, bind_tc_ok, slice_eq, to_slice_val, decide_eq_true_eq, e]
    split <;> rfl
  have ready : x.ready stage n = ok (if d.stage = stage.val ∧ n.val = d.S.card then .Ok () else .Err .Refused) := by
    unfold coordinator.Session.ready
    split <;> rename_i c1
    · dsimp only
      split <;> rename_i c2
      · rw [if_pos ⟨by rw [← hs.stage, c1], by rw [c2, l]⟩]
      · rw [if_neg fun h => c2 (UScalar.eq_of_val_eq (by rw [h.2, l]))]
    · rw [if_neg fun h => c1 (UScalar.eq_of_val_eq (hs.stage.trans h.1))]
  rw [same, ready, Desk.ready]
  by_cases a : g.gid φ = d.gid
  · by_cases b : d.stage = stage.val ∧ n.val = d.S.card
    · exact .inl ⟨need_pos ⟨a, b⟩ _, by rw [if_pos a], by rw [if_pos b], a.symm, b⟩
    · exact .inr ⟨need_neg (fun k => b k.2) _, .inr ⟨by rw [if_pos a], by rw [if_neg b]⟩⟩
  · exact .inr ⟨need_neg (fun k => a k.1) _, .inl (by rw [if_neg a])⟩
end Refine.RimeWider.Desks
