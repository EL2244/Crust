import Refine.RimeEarned.Proof.Coordinator.Tools
import Refine.RimeEarned.Proof.Wire
import Refine.RimeEarned.Proof.Bits
/-! # The small calls of the coordinator -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem Plays.congr {v f f'} (h : Plays φ ρ v f) (e : ∀ j < ρ.K, f j = f' j) : Plays φ ρ v f' := ⟨h.1, fun j hj => e j hj ▸ h.2 j hj⟩
theorem Plays.set {v f} (h : Plays φ ρ v f) {j o a} (hj : j < ρ.K) (r : Option.Rel (IsAttempt φ ρ) o a) :
    Plays φ ρ (v.set j o) (Function.update f j a) := ⟨by simpa using h.1, fun i hi => by
  rw [Co.get_set _ _ _ _ (h.1 ▸ hj)]
  split
  · subst i; simpa using r
  · rw [Function.update_of_ne ‹_›]; exact h.2 i hi⟩
theorem Co.rel_isSome {α β : Type} {r : α → β → Prop} {a b} (h : Option.Rel r a b) : a.isSome = b.isSome := by cases h <;> rfl
theorem Plays.playing {v f} (h : Plays φ ρ v f) : v.map (·.isSome) = (List.range ρ.K).map (f · |>.isSome) := by
  refine List.ext_getElem (by simp [h.1]) fun j h1 _ => ?_
  have hj : j < v.length := by simpa using h1
  have := Co.rel_isSome (h.2 j (h.1 ▸ hj))
  rw [getElem!_pos v j hj] at this
  simpa using this
theorem IsDesk.count (h : IsDesk φ s F u t) : u.signers.val.length = s.ρ.T := by rw [← nats_length, h.signers, h.set.2.2]
/-- What require and fits_bind ask of the signers. -/
theorem IsDesk.party (h : IsDesk φ s F u t) : nats u.signers.deref.val = s.ρ.members t.set ∧ u.signers.deref.val.length = s.ρ.T := by
  rw [deref_val]; exact ⟨h.signers, h.count⟩
theorem IsDesk.few (h : IsDesk φ s F u t) (_hρ : s.ρ.Sizes) : t.rounds ≤ 24 := by
  have := h.rounds.2; have := h.asks.2
  have : t.stage.rank ≤ 6 := by cases t.stage <;> simp [Stage.rank]
  omega
theorem IsDesk.listed (h : IsDesk φ s F u t) (r : 1 ≤ t.stage.rank) : t.list.length = 128 * s.ρ.T := by rw [h.list.2, if_pos r]
theorem IsCoordinator.row (h : IsCoordinator y s F) : IsRow y.g.row s.ρ := h.group.row
theorem IsCoordinator.gid (h : IsCoordinator y s F) : bytes y.g.gid.val = s.gid := h.group.names.2.1

namespace Co
theorem gives_must {α β : Type} {P : α → β → Prop} {r : Res α} {o : Option β} {w} (h : Gives P r (must w o)) :
    (∃ a b, r = .Ok a ∧ o = some b ∧ P a b) ∨ (∃ e, r = .Err e ∧ o = none) := by
  cases r <;> cases o
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, rfl⟩
  · exact h.elim
theorem map_take {α β : Type} [Inhabited α] (v : List α) (f : α → β) {k : ℕ} (h : k < v.length) :
    (v.take (k + 1)).map f = (v.take k).map f ++ [f v[k]!] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, getElem!_pos v k h]; rfl
theorem nats_ext {ty} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ p < n, (l[p]!).val = f p) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simpa) fun p h1 _ => ?_
  have hp : p < l.length := by simpa using h1
  have := h p (hl ▸ hp)
  rw [getElem!_pos l p hp] at this
  simpa [nats] using this


theorem misfit_spec (v : Slice (alloc.vec.Vec U8)) (len : Usize) (hv : v.val.length ≤ 17) :
    coordinator.misfit v len ⦃ f => f.val = least (fun l => (owned v.val)[l - 1]!.length = len.val) v.val.length ⦄ := by
  unfold coordinator.misfit coordinator.misfit_loop
  refine index_loop _ (fun k (f : Usize) => f.val = least (fun l => (owned v.val)[l - 1]!.length = len.val) k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' f hl e hf
    have hl : l.val < v.val.length := by simpa using hl
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok]
    split <;> rename_i c
    · refine spec_bind (slice_index v l hl) fun y hy => ?_
      have ey : (owned v.val)[l.val + 1 - 1]!.length = y.val.length := by rw [Nat.add_sub_cancel, owned_get _ hl, hy, bytes_length]
      split <;> rename_i d
      · exact note_spec l (by omega) hf c (by rw [ey]; scalar_tac) (fun y => cont (it', y)) fun y h => ⟨_, rfl, h⟩
      · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inr (by rw [ey]; scalar_tac))⟩
    · exact (spec_ok _).2 ⟨_, rfl, least_keep hf (.inl c)⟩
  · intro it it' f e hf
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hf⟩
theorem flatMap_take {α β : Type} [Inhabited α] (v : List α) (f : α → List β) {k : ℕ} (h : k < v.length) :
    (v.take (k + 1)).flatMap f = (v.take k).flatMap f ++ f v[k]! := by
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append, getElem!_pos v k h]; simp
theorem concat_spec (v : Slice (alloc.vec.Vec U8)) (len : Usize) (hv : v.val.length ≤ 17) (hn : len.val ≤ 128)
    (hl : ∀ b ∈ owned v.val, len.val ≤ b.length) :
    coordinator.concat v len ⦃ r => bytes r.val = (owned v.val).flatMap (·.take len.val) ∧ r.val.length = len.val * v.val.length ⦄ := by
  have big := usize_big
  unfold coordinator.concat coordinator.concat_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((owned v.val).take k).flatMap (·.take len.val) ∧ r.val.length = len.val * k)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro l it it' r hi e ⟨h1, h2⟩
    have hi : l.val < v.val.length := by simpa using hi
    unfold coordinator.concat_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v l hi) fun y hy => ?_
    have ey : (owned v.val)[l.val]! = bytes y.val := by rw [owned_get _ hi, hy]
    have ly : len.val ≤ y.val.length := by
      rw [← bytes_length, ← ey, getElem!_pos (owned v.val) _ (by rwa [owned_length])]; exact hl _ (List.getElem_mem _)
    refine spec_bind (vec_to y len ly) fun s hs => ?_
    have ls : s.val.length = len.val := by rw [hs, List.length_take]; omega
    have : len.val * l.val ≤ 128 * 17 := Nat.mul_le_mul hn (by omega)
    refine spec_bind (extend_spec r s (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hz, bytes_append, h1, flatMap_take _ _ (by rwa [owned_length]), ey, hs, bytes_take]
    · rw [hz, List.length_append, h2, ls]; ring
  · rintro it it' r e ⟨h1, h2⟩
    unfold coordinator.concat_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [owned_length])], by simpa using h2⟩
theorem flatMap_take_eq {v : List Bytes} {n : ℕ} (h : ∀ b ∈ v, b.length = n) : v.flatMap (·.take n) = v.flatten := by
  rw [List.flatten_eq_flatMap]
  exact List.flatMap_congr fun b hb => List.take_of_length_le (h b hb).le


theorem add_mod_spec (y : Slice U16) (M : U32) (s : Slice U16) (hy : s.val.length ≤ y.val.length) (hM : 0 < M.val ∧ M.val ≤ 2 ^ 16) :
    coordinator.add_mod y M s ⦃ r => r.val.length = s.val.length ∧
      ∀ p < s.val.length, (r.val[p]!).val = ((s.val[p]!).val + (y.val[p]!).val) % M.val ⦄ := by
  unfold coordinator.add_mod coordinator.add_mod_loop
  refine spec_mono (fill_list (·.val) _ (fun p (z : U16) => z.val = ((s.val[p]!).val + (y.val[p]!).val) % M.val) _ s (by simp) ?_ ?_)
    fun r h => ⟨h.1, fun p hp => h.2 p (by simpa using hp)⟩
  · intro p it it' w hp e hl hw
    have hp : p.val < s.val.length := by simpa using hp
    unfold coordinator.add_mod_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index w p (by omega)) fun a ha => spec_bind (slice_index y p (by omega)) fun b hb => ?_
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨z, hz⟩
    have : d.val < M.val := by rw [hd]; exact Nat.mod_lt _ hM.1
    refine ⟨_, _, ?_, by rw [hz]; simp; rfl, rfl⟩
    have : (UScalar.cast .U16 d).val = d.val := by scalar_tac
    rw [this, hd, hc, ← hw, ← ha, ← hb]; simp
  · intro it it' w e
    simp [coordinator.add_mod_loop.body, e]


/-! ## Requests and echoes -/
/-- The requests of send, for a body that all signers share. -/
theorem requests_spec (C : Laws φ) (hT : s.ρ.T ≤ 17) (hc : u.signers.val.length = s.ρ.T) (hs : bytes u.seed.val = t.seed)
    (hr : u.rounds.val = t.rounds ∧ t.rounds ≤ 24) (step : U8) {n : ℕ} (hn : step.val = n) (gid) (hg : bytes gid.val = s.gid)
    (hl : n ≠ 1 → Same u.list t.list ∧ t.list.length = 128 * s.ρ.T) (body : Slice U8) (hb : body.val.length ≤ 2 ^ 31 + 2 ^ 20) (z : Bytes) :
    coordinator.Session.requests u step gid body ⦃ r u' => owned r.val = (Desk.send φ s t n (fun _ => bytes body.val) z).2 ∧
      (r.val.length = s.ρ.T ∧ ∀ b ∈ owned r.val, b.length = 73 + body.val.length) ∧
      ∃ k : U16, k.val = t.rounds + 1 ∧ u' = { u with rounds := k } ⦄ := by
  have big := usize_big; have pv := pair_val; have cv := step_vals.1
  subst hn
  let f (a : ℕ) : Bytes := le 1 step.val ++ (if step.val = 1 then s.gid else part t.list (128 * a) 64) ++
    φ.H "fresh" [t.seed, le 2 t.rounds, le 2 a] 8 ++ bytes body.val
  unfold coordinator.Session.requests
  refine spec_bind (Pₘ := fun r : Array U8 32#usize × alloc.vec.Vec (alloc.vec.Vec U8) => r.1 = u.seed ∧ owned r.2.val = (List.range s.ρ.T).map f ∧
    ∀ b ∈ owned r.2.val, b.length = 73 + body.val.length) ?_ ?_
  · unfold coordinator.Session.requests_loop
    refine index_loop _ (fun k (r : Array U8 32#usize × alloc.vec.Vec (alloc.vec.Vec U8)) => r.1 = u.seed ∧ owned r.2.val = (List.range k).map f ∧
      ∀ b ∈ owned r.2.val, b.length = 73 + body.val.length) _ _ _ _ (by simp) ⟨rfl, rfl, by simp [owned]⟩ ?_ ?_
    · rintro l it it' ⟨w, r⟩ hi e ⟨rfl, h, h'⟩
      dsimp only at h h'
      have hi : l.val < s.ρ.T := by simpa [hc] using hi
      have lr : r.val.length = l.val := by simpa [owned_length] using congrArg List.length h
      unfold coordinator.Session.requests_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (Pₘ := fun z : Slice U8 => z.val.length = 64 ∧
        bytes z.val = if step.val = 1 then s.gid else part t.list (128 * l.val) 64) ?_ fun z ⟨z1, z2⟩ => ?_
      · split <;> rename_i c
        · rw [if_pos (by rw [c, cv])]
          simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
            core.slice.index.SliceIndexRangeFullSlice.index, hg]
        · have c : step.val ≠ 1 := fun z => c (UScalar.eq_of_val_eq (z.trans cv.symm))
          have ll : u.list.val.length = 128 * s.ρ.T := by rw [← bytes_length, (hl c).1, (hl c).2]
          rw [if_neg c]
          step as ⟨a, ha⟩
          step as ⟨b, hb'⟩
          step as ⟨d, hd⟩
          rw [pv] at ha hb'
          refine spec_mono (vec_part u.list a d 64 (by omega) (by omega)) fun z hz => ⟨by rw [hz, part_length _ _ _ (by omega)], ?_⟩
          rw [hz, bytes_part, (hl c).1, ha]
      refine spec_bind (fresh_spec C u.seed u.rounds l (by omega)) fun a ha => ?_
      refine spec_bind (request_spec step z a body ⟨z1, hb⟩) fun q hq => ?_
      refine spec_bind (alloc.vec.Vec.push_spec r q (by omega)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩
      · show owned r'.val = _
        rw [List.range_succ, List.map_append, ← h, hr', List.map_singleton]
        simp only [owned, List.map_append, List.map_singleton, hq, f, z2, ha, hs, hr.1]
      · show ∀ b ∈ owned r'.val, _
        simp only [hr', owned, List.map_append, List.map_singleton, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨h', by rw [hq]; simp [z1]; omega⟩
    · rintro it it' ⟨w, r⟩ e h
      unfold coordinator.Session.requests_loop.body
      simp only [e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa [hc] using h⟩
  rintro ⟨w, r⟩ ⟨rfl, h, h'⟩
  simp only [uncurry_apply_pair]
  step as ⟨k, hk⟩
  exact ⟨h, by simpa [owned_length] using congrArg List.length h, h', k, by omega, rfl⟩
theorem expect_spec (C : Laws φ) (u : coordinator.Session) (rq : Slice (alloc.vec.Vec U8)) (z : Slice U8)
    (h : ∀ b ∈ owned rq.val, b.length + z.val.length ≤ 2 ^ 31 + 2 ^ 21) : coordinator.Session.expect u rq z
      ⦃ u' => ∃ e, u' = { u with echoes := e } ∧ e.val.map (bytes ·.val) = (owned rq.val).map (echo φ · (bytes z.val)) ⦄ := by
  unfold coordinator.Session.expect
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec (Array U8 16#usize) => e.val.map (bytes ·.val) = (owned rq.val).map (echo φ · (bytes z.val)))
    ?_ fun e he => (spec_ok _).2 ⟨e, rfl, he⟩
  unfold coordinator.Session.expect_loop
  refine index_loop _ (fun k (e : alloc.vec.Vec (Array U8 16#usize)) =>
    e.val.map (bytes ·.val) = ((owned rq.val).take k).map (echo φ · (bytes z.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' e hi ei he
    have hi : l.val < rq.val.length := by simpa using hi
    have le : e.val.length = l.val := by have := congrArg List.length he; simp [owned_length] at this; omega
    have := rq.property
    unfold coordinator.Session.expect_loop.body
    simp only [ei, bind_tc_ok]
    refine spec_bind (slice_index rq l hi) fun c hc => ?_
    have ec : (owned rq.val)[l.val]! = bytes c.val := by rw [owned_get _ hi, hc]
    have lc := h _ (Basics.get_mem (j := l.val) (by rwa [owned_length]))
    rw [ec, bytes_length] at lc
    refine spec_bind (echo_spec C c.deref z (by simpa using lc)) fun a ha => ?_
    refine spec_bind (alloc.vec.Vec.push_spec e a (by omega)) fun e' he' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [he', List.map_append, he, map_take _ _ (by rwa [owned_length]), ec, List.map_singleton, ha, deref_val]
  · intro it it' e ei he
    unfold coordinator.Session.expect_loop.body
    simp only [ei, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned_length])] at he⟩
theorem send_fst (t : Desk) (n : ℕ) (body : ℕ → Bytes) (z : Bytes) : (Desk.send φ s t n body z).1 =
    { t with rounds := t.rounds + 1, echoes := (Desk.send φ s t n body z).2.map (echo φ · z) } := rfl
theorem send_length (t : Desk) (n : ℕ) (body : ℕ → Bytes) (z : Bytes) : (Desk.send φ s t n body z).2.length = s.ρ.T := by simp [Desk.send]
theorem empty_val : (Std.Array.empty U8).to_slice.val = [] := by simp [Std.Array.empty]
/-- requests and then expect, as each step but Sign ends. The goal that is left is the relation on the new session. -/
theorem send_spec (C : Laws φ) (hT : s.ρ.T ≤ 17) (hc : u.signers.val.length = s.ρ.T) (hs : bytes u.seed.val = t.seed)
    (hr : u.rounds.val = t.rounds ∧ t.rounds ≤ 24) (step : U8) {n : ℕ} (hn : step.val = n) (gid) (hg : bytes gid.val = s.gid)
    (hl : n ≠ 1 → Same u.list t.list ∧ t.list.length = 128 * s.ρ.T) (body : Slice U8) (hb : body.val.length ≤ 2 ^ 31 + 2 ^ 20)
    (z : Slice U8) (hz : z.val.length ≤ 2 ^ 10) {B Z : Bytes} (hB : bytes body.val = B) (hZ : bytes z.val = Z) {β : Type}
    (k : coordinator.Session × alloc.vec.Vec (alloc.vec.Vec U8) → β) {Q : β → Prop}
    (hk : ∀ (i : U16) e r, i.val = t.rounds + 1 →
      (e.val.map (bytes ·.val) = (Desk.send φ s t n (fun _ => B) Z).1.echoes ∧ (Desk.send φ s t n (fun _ => B) Z).1.echoes.length = s.ρ.T) →
      owned r.val = (Desk.send φ s t n (fun _ => B) Z).2 → Q (k ({ u with rounds := i, echoes := e }, r))) :
    (coordinator.Session.requests u step gid body >>= fun p => coordinator.Session.expect p.2 p.1.deref z >>= fun w => ok (k (w, p.1))) ⦃ Q ⦄ := by
  subst hB hZ
  refine spec_bind (requests_spec C hT hc hs hr step hn gid hg hl body hb (bytes z.val)) ?_
  rintro ⟨r, _⟩ ⟨r1, r2, i, hi, rfl⟩
  refine spec_bind (expect_spec C _ r.deref z fun b hb' => by rw [deref_val] at hb'; rw [r2.2 b hb']; omega) ?_
  rintro _ ⟨e, rfl, he⟩
  exact (spec_ok _).2 (hk i e r hi ⟨by rw [he, deref_val, r1]; rfl, by rw [send_fst]; simp [send_length]⟩ r1)
theorem ok_bind {α β : Type} (a : α) (f : α → Except Why β) : (Except.ok a >>= f) = f a := rfl
/-- The end of a step that asks: requests, expect and the result. -/
theorem send_asks (C : Laws φ) {D : coordinator.Session → Desk → Prop} {step : U8} {n : ℕ} {gid} {body z : Slice U8} {B Z : Bytes}
    (hT : s.ρ.T ≤ 17) (hc : u.signers.val.length = s.ρ.T) (hs : bytes u.seed.val = t.seed) (hr : u.rounds.val = t.rounds ∧ t.rounds ≤ 24)
    (hn : step.val = n) (hg : bytes gid.val = s.gid) (hl : n ≠ 1 → Same u.list t.list ∧ t.list.length = 128 * s.ρ.T)
    (hb : body.val.length ≤ 2 ^ 31 + 2 ^ 20) (hz : z.val.length ≤ 2 ^ 10) (hB : bytes body.val = B) (hZ : bytes z.val = Z)
    (hk : ∀ (i : U16) e, i.val = t.rounds + 1 →
      (e.val.map (bytes ·.val) = (Desk.send φ s t n (fun _ => B) Z).1.echoes ∧ (Desk.send φ s t n (fun _ => B) Z).1.echoes.length = s.ρ.T) →
      D { u with rounds := i, echoes := e } (Desk.send φ s t n (fun _ => B) Z).1) :
    (coordinator.Session.requests u step gid body >>= fun p => coordinator.Session.expect p.2 p.1.deref z >>= fun w => ok (.Ok (w, p.1)))
      ⦃ (Gives (Asks D) · (pure (Desk.send φ s t n (fun _ => B) Z))) ⦄ :=
  send_spec C hT hc hs hr step hn gid hg hl body hb z hz hB hZ core.result.Result.Ok fun i e _ hi he hr => ⟨hk i e hi he, hr⟩

/-! ## Turns and replies -/
theorem stage_inj {a b} (h : stage a = stage b) : a = b := by cases a <;> cases b <;> first | rfl | cases h
theorem advance_at (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (a b : coordinator.Stage) (n : Usize) {st m} (hs : stage a = st)
    (hm : n.val = m) : coordinator.Session.advance u y a b n ⦃ r => Gives (fun _ _ => (t.stage = st ∧ m = s.ρ.T) ∧ r.2 = { u with stage := b }) r.1
      (need (t.stage = st ∧ m = s.ρ.T) .refused) ⦄ := by
  subst hs hm
  have e : coordinator.Stage.Insts.CoreCmpPartialEqStage.eq u.stage a = ok (decide (u.stage = a)) := by
    unfold coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
    cases u.stage <;> cases a <;> simp [read_discriminant, coordinator.Stage.read_discriminant]
  have c := hu.count
  have ek : u.fd = y.file.fd := Std.Array.ext _ _ (bytes_injective (hu.fd.1.trans (hu.fd.2.trans h.file.1.names.2.symm)))
  unfold coordinator.Session.advance
  rw [array_ne, bind_tc_ok, if_neg (by simp [ek]), ne_of_eq _ e, bind_tc_ok]
  by_cases d : u.stage = a
  · rw [if_neg (by simp [d])]
    dsimp only
    split <;> rename_i d'
    · rw [spec_ok, need_neg fun z => by have := z.2; scalar_tac]; rfl
    · have z : t.stage = stage a ∧ n.val = s.ρ.T := ⟨by rw [← hu.stage, d], by scalar_tac⟩
      rw [spec_ok, need_pos z]; exact ⟨z, rfl⟩
  · rw [if_pos (by simp [d]), spec_ok, need_neg fun z => d (stage_inj (hu.stage.trans z.1))]; rfl
theorem advance_foreign (h : IsCoordinator y s F) (e : bytes u.fd.val ≠ F.fd) (a b n) :
    coordinator.Session.advance u y a b n = ok (.Err .Refused, u) := by
  have e : u.fd ≠ y.file.fd := fun z => e (by rw [z]; exact h.file.1.names.2)
  unfold coordinator.Session.advance
  rw [array_ne, bind_tc_ok, if_pos (by simpa using e)]
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem echoed_spec (e : Array U8 16#usize) (b : Slice U8) :
    coordinator.echoed e b ⦃ r => (r = true ↔ (bytes b.val).take 16 = bytes e.val) ∧ (r = true → 16 ≤ b.val.length) ⦄ := by
  have ev := echo_val
  unfold coordinator.echoed
  dsimp only
  split <;> rename_i c
  · have c : 16 ≤ b.val.length := by scalar_tac
    refine spec_bind (slice_to b _ (by omega)) fun z hz => ?_
    rw [Slice.Insts.CoreCmpPartialEqArray.eq, same_list, spec_ok, hz, ev, ← bytes_take, bytes_inj]
    exact ⟨decide_eq_true_iff, fun _ => c⟩
  · have c : b.val.length < 16 := by scalar_tac
    refine (spec_ok _).2 ⟨⟨by simp, fun z => ?_⟩, by simp⟩
    have := congrArg List.length z
    simp at this; omega
/-- The two lines of takes that bodies stands for. -/
def heard (s : Group) (t : Desk) (v : List Bytes) : Except Why (List Bytes) := do
  need ([] ∉ v) .nobody; need (∀ a < s.ρ.T, t.Echoes a v[a]!) .stale; pure (v.map (·.drop 16))
theorem takes_eq {δ : Type} (st : Stage) (v : List Bytes) (fine : Bytes → Prop) (n : List Bytes → Except Why δ) : t.takes s st v fine >>= n =
    need (t.stage = st ∧ v.length = s.ρ.T) .refused >>= fun _ => heard s t v >>= fun w => t.names s (fine w[·]!) >>= fun _ => n w := by
  simp only [Desk.takes, heard, bind_assoc, pure_bind]
theorem bodies_spec (e : Slice (Array U8 16#usize)) (he : e.val.map (bytes ·.val) = t.echoes ∧ t.echoes.length = s.ρ.T)
    (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = s.ρ.T) : coordinator.bodies e v
      ⦃ (Gives (fun o w => owned o.val = w ∧ o.val.length = s.ρ.T) · (heard s t (owned v.val))) ⦄ := by
  have ev := echo_val
  have le : e.val.length = s.ρ.T := by rw [← he.2, ← he.1, List.length_map]
  unfold coordinator.bodies heard
  refine spec_bind (present_spec v) fun r hr => try_bind hr (fun _ => passed_on _) fun _ _ _ _ => ?_
  let I (k : ℕ) (r : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) : Prop := (r.2 = true ↔ ∀ a < k, t.Echoes a (owned v.val)[a]!) ∧
    r.1.val.length ≤ k ∧ (r.2 = true → owned r.1.val = ((owned v.val).take k).map (·.drop 16))
  refine spec_bind (Pₘ := I s.ρ.T) ?_ ?_
  · unfold coordinator.bodies_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp, by simp, fun _ => by simp [owned]⟩ ?_ ?_
    · rintro l it it' ⟨o, all⟩ hl ei ⟨i1, i2, i3⟩
      dsimp only at i1 i2 i3
      have hl : l.val < v.val.length := by simpa using hl
      have := v.property
      unfold coordinator.bodies_loop.body
      simp only [ei, bind_tc_ok]
      refine spec_bind (slice_index e l (by omega)) fun a ha => spec_bind (slice_index v l hl) fun c hc => ?_
      have ec : (owned v.val)[l.val]! = bytes c.val := by rw [owned_get _ hl, hc]
      have ea : t.echoes[l.val]! = bytes a.val := by
        rw [← he.1, getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, ha, getElem!_pos e.val _ (by omega)]
      refine spec_bind (echoed_spec a c.deref) fun b ⟨b1, b2⟩ => ?_
      rw [deref_val] at b1 b2
      have key : (all && b) = true ↔ ∀ a < l.val + 1, t.Echoes a (owned v.val)[a]! := by
        rw [Nat.forall_lt_succ_right, ← i1, Bool.and_eq_true, b1, Desk.Echoes, ec, ea]
      split <;> rename_i d
      · have d' := (Bool.and_eq_true _ _).mp d
        refine spec_bind (slice_index v l hl) fun c' hc' => ?_
        obtain rfl : c' = c := hc'.trans hc.symm
        refine spec_bind (vec_from c' _ (by have := b2 d'.2; omega)) fun z hz => spec_bind (to_vec_spec z) fun w hw => ?_
        refine spec_bind (alloc.vec.Vec.push_spec o w (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simpa using key.1 d, by simp [ho']; omega, fun _ => ?_⟩
        show owned o'.val = _
        rw [map_take _ _ (by rwa [owned_length]), ← i3 d'.1, ec, ho', ← bytes_drop, ← ev, ← hz, ← hw]; simp [owned]
      · exact (spec_ok _).2 ⟨_, rfl, by rw [← key]; simpa using d, by dsimp only; omega, by simp⟩
    · rintro it it' ⟨o, all⟩ ei h
      unfold coordinator.bodies_loop.body
      simp only [ei, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [hv] using h⟩
  rintro ⟨o, all⟩ ⟨i1, -, i3⟩
  dsimp only at i1 i3
  simp only [uncurry_apply_pair]
  rw [List.take_of_length_le (by rw [owned_length, hv])] at i3
  split <;> rename_i d
  · rw [spec_ok, need_pos (i1.1 d)]
    exact ⟨i3 d, by simpa [owned_length, hv] using congrArg List.length (i3 d)⟩
  · rw [spec_ok, need_neg (mt i1.2 d)]; rfl
/-- bodies with the operator ?, on the echoes of the session. -/
theorem bodies_bind {γ δ : Type} {Q : γ → δ → Prop} (hu : IsDesk φ s F u t) (v : Slice (alloc.vec.Vec U8)) (hv : v.val.length = s.ρ.T)
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) (alloc.vec.Vec (alloc.vec.Vec U8)) → Result (Res γ)}
    {n : List Bytes → Except Why δ} (hb : ∀ e, k (.Break (.Err e)) = ok (.Err e))
    (hk : ∀ o : alloc.vec.Vec (alloc.vec.Vec U8), o.val.length = s.ρ.T → k (.Continue o) ⦃ (Gives Q · (n (owned o.val))) ⦄) :
    (coordinator.bodies u.echoes.deref v >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= k)
      ⦃ (Gives Q · (heard s t (owned v.val) >>= n)) ⦄ :=
  spec_bind (bodies_spec _ (by rw [deref_val]; exact hu.echoes) v hv) fun _ hr => try_bind hr hb fun o _ _ z => z.1 ▸ hk o z.2
theorem playing_spec (u : coordinator.Session) : coordinator.Session.playing u ⦃ r => r.val = u.attempts.val.map (·.isSome) ⦄ := by
  unfold coordinator.Session.playing coordinator.Session.playing_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Bool) => r.val = (u.attempts.val.take k).map (·.isSome)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' r hj e h
    have hj : j.val < u.attempts.val.length := by simpa using hj
    have lr : r.val.length = j.val := by rw [h]; simp; omega
    have := u.attempts.property
    unfold coordinator.Session.playing_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨o, ho⟩
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hz, h, List.take_succ_eq_append_getElem hj, ho, List.map_append]; rfl⟩
  · intro it it' r e h
    unfold coordinator.Session.playing_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩

theorem in_play_spec (h : IsDesk φ s F u t) : coordinator.Session.in_play u ⦃ (·.val = (t.playing s).count true) ⦄ := by
  unfold coordinator.Session.in_play
  refine spec_bind (playing_spec u) fun v hv => spec_mono (ones_spec _) fun r hr => ?_
  rw [hr, deref_val, hv, Desk.playing]
  by_cases c : t.stage.rank < 2
  · simp [(h.fresh c).1, (h.fresh c).2, List.count_replicate]
  · rw [(h.attempts (by omega)).playing]
end Co
end Refine.RimeEarned
