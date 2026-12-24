import Refine.PingoHelped.Statement.Desk
import Refine.PingoHelped.Proof.Own
/-! # Small facts on the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session After)
open List (range finRange ofFn)
variable {Γ : Family} {K : Signer Γ} {σ τ α β δ : Type}

/-! ## Steps that may refuse -/

theorem Q.run_pure (a : β) (s : σ) : (pure a : Q σ β).run.run s = (.ok a, s) := rfl
theorem Q.run_throw (e : Abort) (s : σ) : (throw e : Q σ β).run.run s = (.error e, s) := rfl
theorem Q.run_bind (x : Q σ β) (f : β → Q σ δ) (s : σ) : (x >>= f).run.run s = match x.run.run s with
    | (.ok a, s') => (f a).run.run s'
    | (.error e, s') => (.error e, s') := by
  have e : (x >>= f).run.run s = (ExceptT.bindCont f (x.run.run s).1).run (x.run.run s).2 := rfl
  rw [e]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl
theorem Q.run_get (s : σ) : (get : Q σ σ).run.run s = (.ok s, s) := rfl
theorem Q.run_set (t s : σ) : (set t : Q σ PUnit).run.run s = (.ok ⟨⟩, t) := rfl
theorem Q.run_modify (f : σ → σ) (s : σ) : (modify f : Q σ PUnit).run.run s = (.ok ⟨⟩, f s) := rfl
theorem Q.run_must (c : Prop) (e : Abort) (s : σ) : (must c e : Q σ Unit).run.run s = if c then (.ok (), s) else (.error e, s) := by
  unfold must; split <;> rfl
theorem Q.run_orFail (e : Abort) (x : Option β) (s : σ) : (orFail e x : Q σ β).run.run s = (x.elim (.error e) .ok, s) := by
  cases x <;> rfl
theorem Q.run_lift (x : Except Abort β) (s : σ) : (liftExcept x : Q σ β).run.run s = (x, s) := by cases x <;> rfl
/-- A test, and then the rest. -/
theorem Q.must_bind (c : Prop) (e : Abort) (f : Unit → Q σ δ) (s : σ) :
    (must c e >>= f).run.run s = if c then (f ()).run.run s else (.error e, s) := by
  rw [Q.run_bind, Q.run_must]; by_cases h : c <;> simp only [h, if_true, if_false]
theorem Q.get_bind (f : σ → Q σ δ) (s : σ) : (get >>= f).run.run s = (f s).run.run s := rfl
theorem Q.set_bind (t : σ) (f : PUnit → Q σ δ) (s : σ) : (set t >>= f).run.run s = (f ⟨⟩).run.run t := rfl
theorem Q.modify_bind (g : σ → σ) (f : PUnit → Q σ δ) (s : σ) : (modify g >>= f).run.run s = (f ⟨⟩).run.run (g s) := rfl
theorem Q.orFail_bind (e : Abort) (x : Option β) (f : β → Q σ δ) (s : σ) :
    (orFail e x >>= f).run.run s = x.elim (.error e, s) fun a => (f a).run.run s := by cases x <;> rfl
theorem Q.lift_bind (x : Except Abort β) (f : β → Q σ δ) (s : σ) : (liftExcept x >>= f).run.run s = match x with
    | .ok a => (f a).run.run s
    | .error e => (.error e, s) := by cases x <;> rfl
theorem Did.ok {R : α → β → Prop} {S : σ → τ → Prop} {x : Q τ β} {t t' b a s} (e : x.run.run t = (.ok b, t')) (h1 : R a b) (h2 : S s t') :
    Did R S x t (.Ok a, s) := by unfold Did; rw [e]; exact ⟨h1, h2⟩
theorem Did.err {R : α → β → Prop} {S : σ → τ → Prop} {x : Q τ β} {t t' a s} (e : x.run.run t = (.error a, t')) (h2 : S s t') :
    Did R S x t (.Err a, s) := by unfold Did; rw [e]; exact ⟨rfl, h2⟩

/-! ## Lists of replies -/

@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := List.length_map ..
theorem owned_get (l : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < l.length) : (owned l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [owned]
theorem owned_snoc (l : List (alloc.vec.Vec U8)) (v) : owned (l ++ [v]) = owned l ++ [bytes v.val] := by simp [owned]
theorem owned_take (l : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < l.length) : (owned l).take (i + 1) = (owned l).take i ++ [bytes l[i].val] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp [owned]
theorem counted_iff (l : List (alloc.vec.Vec U8)) (c n : ℕ) : Counted (owned l) c n ↔ l.length = c ∧ ∀ v ∈ l, v.val.length = n := by
  simp [Counted, owned]
theorem Counted.get {l : List (alloc.vec.Vec U8)} {c n : ℕ} (h : Counted (owned l) c n) (i : ℕ) (hi : i < l.length) : l[i].val.length = n :=
  ((counted_iff ..).1 h).2 _ (List.getElem_mem hi)
theorem flatten_le {l : List Bytes} {n : ℕ} (h : ∀ x ∈ l, x.length ≤ n) : l.flatten.length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x m => h x (List.mem_cons_of_mem _ m); have := h a List.mem_cons_self
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem lengths_spec (x : Slice (alloc.vec.Vec U8)) (c n : Usize) : glaze_helped.coordinator.lengths x c n ⦃ r =>
    r = if Counted (owned x.val) c.val n.val then .Ok () else .Err .Malformed ⦄ := by
  unfold glaze_helped.coordinator.lengths glaze_helped.coordinator.lengths_loop
  refine spec_bind (all_loop _ (fun i => (x.val[i]!).val.length = n.val) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' s _ hi e
    have hi : i.val < x.val.length := by simpa using hi
    simp only [glaze_helped.coordinator.lengths_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [getElem!_pos x.val _ hi, ← hv]; simp [UScalar.eq_equiv]
  · intro it it' s e
    simp only [glaze_helped.coordinator.lengths_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · have : b = true ↔ Counted (owned x.val) c.val n.val := by
      rw [hb, counted_iff]
      refine and_congr (by simp [UScalar.eq_equiv]) ⟨fun h v m => ?_, fun h j _ hj => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
        have := h j (by simp) (by simpa using hj)
        rwa [getElem!_pos x.val _ hj] at this
      · have hj : j < x.val.length := by simpa using hj
        rw [getElem!_pos x.val _ hj]; exact h _ (List.getElem_mem hj)
    split <;> rename_i c' <;> simp only [spec_ok]
    · rw [if_pos (this.1 c')]
    · rw [if_neg fun h => c' (this.2 h)]

theorem joined_spec (x : Slice (alloc.vec.Vec U8)) (h : (owned x.val).flatten.length ≤ Usize.max) :
    glaze_helped.coordinator.joined x ⦃ r => bytes r.val = (owned x.val).flatten ⦄ := by
  unfold glaze_helped.coordinator.joined glaze_helped.coordinator.joined_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = ((owned x.val).take k).flatten) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    simp only [glaze_helped.coordinator.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have t := owned_take x.val i.val hi
    have l := ((List.take_sublist (i.val + 1) (owned x.val)).flatten).length_le
    rw [t, List.flatten_append, ← ho, ← hv] at l
    step with extend_spec o v.deref (by simpa using l.trans h) as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [t, List.flatten_append, ← ho, ← hv, ho', bytes_append]; simp⟩
  · intro it it' o e ho
    simp only [glaze_helped.coordinator.joined_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

/-! ## The pool -/

variable {co : Coordinator} {D : Desk} (h : IsDesk co K D)
include h
theorem IsDesk.facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := h.group.1.facts
theorem IsDesk.row : IsRow co.group.val.d Γ.row := h.group.1.row.1.1
theorem IsDesk.order : co.order.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < co.order.val.length), co.order.val[p.val].val = K.party p :=
  get_of_map h.group.2.1
theorem IsDesk.count : engine.Layout.count co.layout ⦃ n => n.val = K.blocks * K.size ⦄ := by
  obtain ⟨a, b, -, -, -, c⟩ := h.layout
  have := @usize_big
  unfold engine.Layout.count
  step as ⟨n, hn⟩
  rw [hn, a, b]
theorem desk_actives (b : Usize) : Coordinator.actives co b ⦃ r => nats r.val = ofFn fun a => (K.seat b.val a).val ⦄ := by
  unfold Coordinator.actives
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  exact group_actives_spec h.group.1 b
theorem owns_spec {c y} (hc : IsSummed K c y) : Coordinator.owns co c ⦃ r => r = if K.Owns D y then .Ok () else .Err .Refused ⦄ := by
  have e1 : K.Owns D y ↔ c.pid.val = co.pid.val ∧ c.b.val < co.layout.blocks.val := by
    rw [Signer.Owns, ← hc.1, ← hc.2.1, ← h.names.1, h.layout.1, bytes_inj]
  unfold Coordinator.owns
  rw [array_eq, bind_tc_ok]
  split
  · split <;> simp only [spec_ok]
    · rw [if_pos (e1.2 ⟨by simp_all, by scalar_tac⟩)]
    · rw [if_neg fun q => by have := (e1.1 q).2; scalar_tac]
  · simp only [spec_ok]
    rename_i n
    rw [if_neg fun q => n (by simpa using Std.Array.ext _ _ (e1.1 q).1)]
theorem desk_parties (b : Usize) : Coordinator.parties co b ⦃ r => nats r.val = K.parties b.val ⦄ := by
  unfold Coordinator.parties Coordinator.parties_loop
  step with desk_actives h b as ⟨v, hv⟩
  obtain ⟨lv, gv⟩ := get_of_map hv
  have := h.facts; have := h.order.1; have := @usize_big
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (K.parties b.val).take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < Γ.row.active := by simpa [lv] using hi
    have lo : o.val.length = i.val := by simpa [Signer.parties, hi.le] using congrArg List.length ho
    simp only [Coordinator.parties_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    have ep : p.val = (K.seat b.val ⟨i.val, hi⟩).val := by rw [hp]; exact gv ⟨i.val, hi⟩ _
    have := (K.seat b.val ⟨i.val, hi⟩).2
    step as ⟨q, hq⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', nats_append, ho, List.take_succ_eq_append_getElem (by simpa [Signer.parties] using hi)]
    have := h.order.2 (K.seat b.val ⟨i.val, hi⟩) (by omega)
    simp [nats, Signer.parties, hq, ep, this]
  · intro it it' o e ho
    simp only [Coordinator.parties_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Signer.parties, lv])] at ho⟩
omit h in
theorem parties_length (b : ℕ) : (K.parties b).length = Γ.row.active := List.length_ofFn
omit h in
theorem parties_lt (b : ℕ) : ∀ i ∈ K.parties b, i < Γ.row.N := fun i m => by
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 m
  exact (K.S _).2

end Refine.PingoHelped
