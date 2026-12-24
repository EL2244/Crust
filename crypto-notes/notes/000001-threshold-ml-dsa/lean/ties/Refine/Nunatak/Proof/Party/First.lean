import Refine.Nunatak.Proof.Party.FirstItems
import Refine.Nunatak.Proof.Party.Forget
/-! # The calls sign, signing and abandon -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {c : Corruption}
abbrev Parts := List Bytes × Bool × Option Bytes
/-- The items to send, the flag and the signature after the items l. -/
def Summed (out : alloc.vec.Vec (alloc.vec.Vec U8)) (opened : Bool) (sig : Option (alloc.vec.Vec U8)) (l : List Parts) : Prop :=
  Made out (l.flatMap (·.1)) ∧ (l.flatMap (·.1)).length ≤ l.length ∧ opened = l.any (·.2.1) ∧
    sig.map (bytes ·.val) = (l.filterMap (·.2.2)).getLast?
theorem Summed.add {out out' opened opened' sig sig' l v} (h : Summed out opened sig l)
    (a : Added out' (l.flatMap (·.1)) opened opened' sig sig' v) : Summed out' opened' sig' (l ++ [v]) := by
  obtain ⟨-, h₂, h₃, h₄⟩ := h
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  refine ⟨by simpa using a₁, by rw [List.flatMap_append, List.length_append, List.length_append, List.flatMap_singleton, List.length_singleton]; omega, by simp [a₃, h₃], ?_⟩
  rw [a₄, h₄, List.filterMap_append]
  cases e : v.2.2 <;> simp [e]
/-- The loop's variables after n items. -/
def Looped (n : ℕ) (e : Except Abort (List Parts)) (out : alloc.vec.Vec (alloc.vec.Vec U8)) (opened : Bool)
    (sig : Option (alloc.vec.Vec U8)) (going : Bool) (why : Abort) : Prop :=
  match e with
  | .ok l => going = true ∧ l.length = n ∧ Summed out opened sig l
  | .error e => going = false ∧ why = e
/-- The end of a reply, after its items. -/
def closing (mac : Mac) (p : Party) (done : List Parts) : Run (Bool × Bytes) :=
  match (done.filterMap (·.2.2)).getLast? with
  | some σ => do endSession p; pure (true, σ)
  | none => do
    let out := done.flatMap (·.1) ++ (← if done.any (·.2.1) then pure [] else startSet mac p)
    if out = [] then throw .Used
    pure (false, frame 0 out)
/-- The part of signing that runs inside the session. -/
def inner (mac : Mac) (c : Corruption) (p : Party) (s : Session) (reply : Bytes) : Run (Bool × Bytes) := do
  let some items := readItems false reply | throw .Malformed
  if ¬ AnswersAll s.steps items then throw .Order
  closing mac p (← items.mapM (signingItem mac c p))
theorem signing_eq (mac : Mac) (h : Host) (reply : Bytes) (hz : (N.party p).session = some z) :
    sem h (signing mac c p reply) N st = sem h (thenForget p (orEnd p (inner mac c p z reply))) N st := by
  unfold signing; rw [sem_bind_ok _ _ _ (sem_me ..), hz]; rfl
theorem sem_end_throw {α : Type} (N : Notes) (st : MState) (e : Abort) :
    sem (alone K) (endSession p >>= fun _ => (throw e : Run α)) N st = pure ((.error e, N.upd p Note.finish), st.endSession p) := by
  rw [sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))]; rfl


variable [nunatak.Ext]
theorem items_loop (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st)
    (items : alloc.vec.Vec nunatak.party.Item) (len : items.val.length < 2 ^ 40) :
    nunatak.party.Party.signing_step_loop ⟨0#usize, items.len⟩ x y items (alloc.vec.Vec.new _) false none true .Malformed
      ⦃ s => ∃ o, sem (alone K) ((items.val.map itemOf).mapM (signingItem O.mac c p)) N st = pure o ∧
        Went O K p x s.1 s.2.1 o ∧ Looped items.val.length o.1.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ⦄ := by
  unfold nunatak.party.Party.signing_step_loop
  refine index_loop (fun s : Span × nunatak.party.Party × nunatak.party.Signing × alloc.vec.Vec (alloc.vec.Vec U8) × Bool ×
      Option (alloc.vec.Vec U8) × Bool × Abort => nunatak.party.Party.signing_step_loop.body items s.1 s.2.1 s.2.2.1 s.2.2.2.1
        s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2)
    (fun i s => ∃ o, sem (alone K) (((items.val.map itemOf).take i).mapM (signingItem O.mac c p)) N st = pure o ∧
      Went O K p x s.1 s.2.1 o ∧ Looped i o.1.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2) _ _ _ _ (by simp)
    ⟨((.ok [], N), st), rfl, ⟨.refl x, S, z, h⟩, rfl, rfl, ⟨rfl, by simp⟩, le_rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x₁, y₁, out, opened, sig, b, why⟩ hi en ⟨⟨⟨e | l, N₁⟩, st₁⟩, E, ⟨like, fine, z₁, h₁⟩, rest⟩
    all_goals
      have li : i.val < (items.val.map itemOf).length := by simpa using hi
      unfold nunatak.party.Party.signing_step_loop.body
    · obtain ⟨rfl, rfl⟩ := rest
      simp only [en, bind_tc_ok, Bool.false_eq_true, if_false]
      refine WP.spec_ok _ |>.2 ⟨_, rfl, ((.error why, N₁), st₁), ?_, ⟨like, fine, z₁, h₁⟩, rfl, rfl⟩
      rw [List.take_succ_eq_append_getElem li, sem_mapM_concat, sem_bind_error _ _ _ E]
    · obtain ⟨rfl, ll, sum⟩ := rest
      simp only [en, bind_tc_ok, if_true]
      step as ⟨a, ea⟩
      step with signing_item_spec (c := c) w R h₁ fine a sum.1 (by have := sum.2.1; simp only [List.length_map] at li; omega) opened sig
        as ⟨res, x₂, y₂, out', opened', sig', o, E', went, g⟩
      have E₂ : sem (alone K) (((items.val.map itemOf).take (i.val + 1)).mapM (signingItem O.mac c p)) N st =
          pure (Outcome.after (fun v => .ok (l ++ [v])) o) := by
        rw [List.take_succ_eq_append_getElem li, sem_mapM_concat, sem_bind_ok _ _ _ E, List.getElem_map, ← ea]
        exact sem_after E' fun _ _ _ => rfl
      have went' : Went O K p x x₂ y₂ (Outcome.after (fun v => .ok (l ++ [v])) o) :=
        ⟨like.trans went.1, (went.after _).2⟩
      obtain ⟨⟨e | v, N₂⟩, st₂⟩ := o <;> cases res <;> simp only [Gives] at g
      · exact WP.spec_ok _ |>.2 ⟨_, rfl, _, E₂, went', rfl, g⟩
      · exact WP.spec_ok _ |>.2 ⟨_, rfl, _, E₂, went', rfl, by simp [ll], sum.add g⟩
  · rintro it it' ⟨x₁, y₁, out, opened, sig, b, why⟩ en ⟨o, E, went, rest⟩
    unfold nunatak.party.Party.signing_step_loop.body
    simp only [en, bind_tc_ok]
    have e : items.len.val = (items.val.map itemOf).length := by simp
    rw [e, List.take_length] at E
    exact WP.spec_ok _ |>.2 ⟨_, rfl, o, E, went, rest⟩

/-- After signing_step: the outcome before the session ends on a signature. -/
def Stepped (O : Oracles) (K : Keys) (c : Corruption) (p : Party) (x : nunatak.party.Party) (z : Session) (N : Notes)
    (st : MState) (reply : Bytes) (r : core.result.Result nunatak.party.Signed Abort) (x' : nunatak.party.Party)
    (y' : nunatak.party.Signing) : Prop :=
  ∃ o : Outcome (Bool × Bytes), Went O K p x x' y' o ∧ match r, o.1.1 with
    | .Ok (.Send m), .ok v => v = (false, bytes m.val) ∧ sem (alone K) (inner O.mac c p z reply) N st = pure o
    | .Ok (.Signature σ), .ok v => v = (true, bytes σ.val) ∧
      sem (alone K) (inner O.mac c p z reply) N st = pure ((.ok v, o.1.2.upd p Note.finish), o.2.endSession p)
    | .Err a, .error e => a = e ∧ sem (alone K) (inner O.mac c p z reply) N st = pure o
    | _, _ => False
theorem send_part (w : Words64) {x₁ y₁ z₁ N₁ st₁} (like : Like x x₁) (h₁ : Mid O K p x₁ y₁ z₁ N₁ st₁)
    (S₁ : Sound p (N₁.party p) N₁.names st₁) {out l} (made : Made out l) (len : l.length < 2 ^ 42) {reply : Bytes}
    (E : sem (alone K) (inner O.mac c p z reply) N st =
      sem (alone K) (do if l = [] then throw .Used
                        pure (false, frame 0 l)) N₁ st₁) :
    (do let b ← alloc.vec.Vec.is_empty Global out
        if b then ok (core.result.Result.Err Abort.Used, x₁, y₁)
        else do
          let v ← nunatak.party.items_message false out.deref
          ok (core.result.Result.Ok (nunatak.party.Signed.Send v), x₁, y₁)) ⦃ r x' y' => Stepped O K c p x z N st reply r x' y' ⦄ := by
  have lo := made.length
  step as ⟨b, eb⟩
  by_cases e : l = []
  · have : b = true := by rw [eb, List.isEmpty_iff, ← List.length_eq_zero_iff, lo, e]; rfl
    rw [if_pos this]
    exact WP.spec_ok _ |>.2 ⟨((.error .Used, N₁), st₁), ⟨like, ⟨S₁.ends, S₁.ranged⟩, z₁, h₁⟩, rfl, by rw [E, if_pos e]; rfl⟩
  · have : ¬ b = true := by rw [eb, List.isEmpty_iff, ← List.length_eq_zero_iff, lo, List.length_eq_zero_iff]; exact e
    rw [if_neg this]
    step with made.message w len false as ⟨v, ev⟩
    exact ⟨((.ok (false, frame 0 l), N₁), st₁), ⟨like, S₁, z₁, h₁⟩, by rw [ev]; rfl, by rw [E, if_neg e]; rfl⟩
theorem signing_step_spec (w : Words64) (R : Runs O) (h : Mid O K p x y z N st) (S : Sound p (N.party p) N.names st)
    (reply : Slice U8) (len : reply.val.length < 2 ^ 40) :
    nunatak.party.Party.signing_step x y reply ⦃ r x' y' => Stepped O K c p x z N st (bytes reply.val) r x' y' ⦄ := by
  have stop (e : Abort) : Went O K p x x y (α := Bool × Bytes) ((.error e, N), st) := ⟨.refl x, ⟨S.ends, S.ranged⟩, z, h⟩
  unfold nunatak.party.Party.signing_step
  simp only [wiped_new, wiped_read, wiped_change, bind_tc_ok, Std.uncurry_apply_pair]
  step with read_items_spec w reply false len as ⟨r₀, e₀⟩
  cases o : readItems false (bytes reply.val) with
  | none =>
    rw [o] at e₀; subst e₀
    simp only [res_branch_err, res_back, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, stop .Malformed, rfl, by unfold inner; rw [o]; rfl⟩
  | some l₀ =>
    rw [o] at e₀
    obtain ⟨items, rfl, rfl⟩ := e₀
    have li : items.val.length < 2 ^ 40 := by have := readItems_length o; simp at this; omega
    have ls : y.steps.val.length ≤ 2 ^ 27 := h.session.steps.length_eq ▸ (S.caps h.base.marks).2.2 z h.note
    simp only [res_branch_ok, bind_tc_ok]
    step with answers_all_spec y.steps.deref items.deref (by rw [deref_val]; omega) (by rw [deref_val]; exact li) as ⟨b, eb⟩
    have all : b = true ↔ AnswersAll z.steps (items.val.map itemOf) := by
      rw [eb, AnswersAll, deref_val, deref_val, List.map_map]
      refine and_congr Iff.rfl (forall_congr' fun pos => iff_congr Iff.rfl ?_)
      by_cases lp : pos < y.steps.val.length
      · have lp' : pos < z.steps.length := h.session.steps.length_eq ▸ lp
        have := StepRel.attempt ((List.forall₂_iff_get.1 h.session.steps).2 pos lp lp')
        simp only [List.get_eq_getElem] at this
        simp [lp, lp', this]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt lp),
          List.getElem?_eq_none (h.session.steps.length_eq ▸ Nat.le_of_not_lt lp : z.steps.length ≤ pos)]
    by_cases a : AnswersAll z.steps (items.val.map itemOf)
    swap
    · rw [if_neg (mt all.1 a)]
      exact WP.spec_ok _ |>.2 ⟨_, stop .Order, rfl, by unfold inner; simp only [o, a, not_false_eq_true, if_true]; rfl⟩
    rw [if_pos (all.2 a)]
    have I : sem (alone K) (inner O.mac c p z (bytes reply.val)) N st =
        sem (alone K) ((items.val.map itemOf).mapM (signingItem O.mac c p) >>= closing O.mac p) N st := by
      unfold inner; simp only [o, a, not_true, if_false, pure_bind]
    refine WP.spec_bind (items_loop (c := c) w R h S items li) ?_
    rintro ⟨x₁, y₁, out, opened, sig, ok₁, why⟩ ⟨⟨⟨e | l, N₁⟩, st₁⟩, E, went, rest⟩ <;> simp only [Std.uncurry_apply_pair]
    · obtain ⟨rfl, rfl⟩ := rest
      exact WP.spec_ok _ |>.2 ⟨((.error why, N₁), st₁), went, rfl, by rw [I, sem_bind_error _ _ _ E]⟩
    obtain ⟨rfl, ll, made, count, rfl, sg⟩ := rest
    obtain ⟨like, S₁, z₁, h₁⟩ := went
    rw [sem_bind_ok _ _ _ E, closing, ← sg] at I
    rw [if_pos rfl]
    cases sig with
    | some σ =>
      refine WP.spec_ok _ |>.2 ⟨((.ok (true, bytes σ.val), N₁), st₁), ⟨like, S₁, z₁, h₁⟩, rfl, ?_⟩
      rw [I]; exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))
    | none =>
      simp only [Option.map_none] at I ⊢
      split
      · rename_i op
        exact send_part w like h₁ S₁ made (by omega) (by rw [I, if_pos op, pure_bind, List.append_nil])
      · rename_i op
        step with start_set_spec w R h₁ S₁ made (by omega) as ⟨r₁, x₂, y₂, out₁, like', l', z₂, N₂, st₂, cnt, er, _, E', h₂, S₂,
          made', l26, _⟩
        subst er
        simp only [res_branch_ok, bind_tc_ok]
        exact send_part w (like.trans like') h₂ S₂ made' (by rw [List.length_append]; omega)
          (by rw [I, if_neg op, sem_bind_ok _ _ _ E'])

theorem calls_signing (w : Words64) (R : Runs O) (h : Tracks O K p x N st) (reply : Slice U8) (len : reply.val.length < 2 ^ 40) :
    nunatak.party.Party.impl.signing x reply ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (signing O.mac c p (bytes reply.val)) N st (fun y z => match y with
        | .Send m => z = (false, bytes m.val) | .Signature σ => z = (true, bytes σ.val)) r x' fun _ => True ⦄ := by
  unfold nunatak.party.Party.impl.signing
  cases o : x.signing with
  | none =>
    have e : ({ x with signing := none } : nunatak.party.Party) = x := by rw [← o]
    simp only [core.option.Option.take, Std.uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok]
    simp only [res_branch_err, res_back, bind_tc_ok, e]
    refine WP.spec_ok _ |>.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, .error .Order, N, st, ?_, rfl, h, trivial⟩
    rw [yields_iff]; unfold signing; rw [sem_bind_ok _ _ _ (sem_me ..), h.1.noSession o]; rfl
  | some y =>
    obtain ⟨z, m⟩ := h.1.mid o
    simp only [core.option.Option.take, Std.uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok]
    simp only [res_branch_ok, bind_tc_ok]
    step with signing_step_spec (c := c) w R m h.2 reply len as ⟨r, x₁, y₁, stepped⟩
    obtain ⟨⟨⟨e, N₁⟩, st₁⟩, ⟨like, fine, z₁, h₁⟩, rest⟩ := stepped
    replace like := (Like.signing x none).trans like
    have E {o : Outcome (Bool × Bytes)} (I : sem (alone K) (orEnd p (inner O.mac c p z (bytes reply.val))) N st = pure o) :
        Yields K (signing O.mac c p (bytes reply.val)) N st o.1.1 (o.1.2.upd p Note.forget) o.2 := by
      rw [yields_iff, signing_eq _ _ _ m.note]; exact sem_thenForget _ _ _ _ I
    obtain (σ | σ) | a := r <;> obtain e | v := e <;> simp only at rest
    · obtain ⟨rfl, I⟩ := rest
      have l := (like.trans (Like.signing x₁ (some y₁))).same
      have Y := E (o := ((.ok _, N₁), st₁)) (by rw [sem_orEnd, I]; rfl)
      have e : (N₁.party p).forget = N₁.party p := by rw [Note.forget, if_pos (.inl (by rw [show (N₁.party p).session = _ from h₁.note]; rfl))]
      rw [show N₁.upd p Note.forget = N₁ by rw [Notes.upd, e, update_eq_self]] at Y
      exact WP.spec_ok _ |>.2 ⟨l.1, l.2, .ok _, N₁, st₁, Y, rfl, ⟨h₁.mirrors, fine⟩, trivial⟩
    · obtain ⟨rfl, I⟩ := rest
      step with end_session_mid h₁ (Sound.ends fine) (Sound.ranged fine) as ⟨x₂, like', _, T⟩
      step with forget_tracks T as ⟨x₃, same, idle, T'⟩
      have l := (like.trans like').same
      exact ⟨l.1.trans same, idle.trans l.2, .ok _, _, _, E (by rw [sem_orEnd, I]; rfl), rfl, T', trivial⟩
    · obtain ⟨rfl, I⟩ := rest
      step with end_session_mid h₁ fine.1 fine.2 as ⟨x₂, like', _, T⟩
      step with forget_tracks T as ⟨x₃, same, idle, T'⟩
      have l := (like.trans like').same
      exact ⟨l.1.trans same, idle.trans l.2, .error a, _, _, E (by rw [sem_orEnd, I]; exact sem_end_throw N₁ st₁ a), rfl, T',
        trivial⟩

theorem calls_sign (w : Words64) (R : Runs O) (h : Tracks O K p x N st) (roles : nunatak.Roles) (ctx msg : Slice U8)
    (width : Usize) (len : msg.val.length < 2 ^ 29) :
    nunatak.party.Party.sign x roles ctx msg width ⦃ r x' => Same x x' ∧ x'.preparing = x.preparing ∧
      Follows O K p (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st (fun y z => bytes y.val = z) r x'
        fun _ => True ⦄ := by
  have room := room64 w
  have num := h.1.number
  have stop (e : Abort) (E : sem (alone K) (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st =
      pure ((.error e, N), st)) : Same x x ∧ x.preparing = x.preparing ∧
      Follows O K p (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st
        (fun (y : alloc.vec.Vec U8) z => bytes y.val = z) (.Err e) x fun _ => True :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, .error e, N, st, E, rfl, h, trivial⟩
  unfold nunatak.party.Party.sign
  simp only [wiped_new, wiped_read, wiped_change, bind_tc_ok, Std.uncurry_apply_pair]
  step with valid_spec roles as ⟨b, eb⟩
  by_cases v : Valid roles
  swap
  · rw [if_neg (mt eb.1 v)]
    exact WP.spec_ok _ |>.2 (stop _ (by unfold sign; simp only [v, not_false_eq_true, true_or, if_true]; rfl))
  rw [if_pos (eb.2 v)]
  have most : nunatak.party.MOST_ITEMS.val = 64 := by simp [global_simps]
  step as ⟨half, eh⟩
  by_cases big : 32 < width.val
  · rw [if_pos (by scalar_tac)]
    exact WP.spec_ok _ |>.2 (stop _ (by unfold sign; simp only [big, or_true, if_true]; rfl))
  rw [if_neg (by scalar_tac)]
  by_cases f : roles.first.val ≠ p ∨ width.val = 0
  · have E : sem (alone K) (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st = pure ((.error .Order, N), st) := by
      unfold sign; simp only [v, big, not_true, or_self, if_false, pure_bind, if_pos f]; rfl
    split
    · exact WP.spec_ok _ |>.2 (stop _ E)
    · rename_i a
      rw [if_pos (by rcases f with f | f <;> scalar_tac)]
      exact WP.spec_ok _ |>.2 (stop _ E)
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step with end_session_tracks h as ⟨x₁, like, none₁, T⟩
  obtain ⟨T₁, S₁⟩ := T
  have I : sem (alone K) (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) N st = sem (alone K) (do
      if 255 < (bytes ctx.val).length then throw .Malformed
      change p ({ · with session := some ⟨formatted (bytes ctx.val) (bytes msg.val), width.val, roles, [], false⟩ })
      let items ← startSet O.mac p
      if items = [] then change p ({ · with session := none }); throw .Used
      pure (frame 1 items)) (N.upd p Note.finish) (st.endSession p) := by
    unfold sign; simp only [v, big, not_true, or_self, if_false, pure_bind, if_neg f]
    exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))
  step with formatted_spec ctx msg (by omega) as ⟨r₀, e₀⟩
  split at e₀
  swap
  · subst e₀
    simp only [res_branch_err, res_back, bind_tc_ok]
    refine WP.spec_ok _ |>.2 ⟨like.same.1, like.same.2, .error .Malformed, _, _, ?_, rfl, ⟨T₁, S₁⟩, trivial⟩
    rw [yields_iff, I, if_pos (by simp; omega)]; rfl
  rename_i short
  obtain ⟨fm, rfl, ef⟩ := e₀
  simp only [res_branch_ok, bind_tc_ok]
  obtain ⟨kh, ek, -⟩ := WP.spec_imp_exists (key_held_spec x₁ roles v)
  rw [ek, bind_tc_ok]
  let z : Session := ⟨formatted (bytes ctx.val) (bytes msg.val), width.val, roles, [], false⟩
  let N₂ := (N.upd p Note.finish).upd p ({ · with session := some z })
  have wd : width.val ≠ 0 := fun e => f (.inr e)
  have S₂ : Sound p (N₂.party p) N₂.names (st.endSession p) := by
    rw [upd_party]
    refine S₁.session_change (by simp [Note.steps, z]) fun z' hz' => ?_
    obtain rfl : z = z' := Option.some.inj hz'
    exact ⟨v, by rw [if_neg wd]; exact not_not.1 fun e => f (.inl e), fun _ e => by simp at e⟩
  have h₂ : Mid O K p x₁ ⟨fm, width, roles, alloc.vec.Vec.new _, kh, alloc.vec.Vec.new _, false⟩ z N₂ (st.endSession p) :=
    ⟨T₁.base.keep (.refl x₁) (by rw [upd_party]; exact T₁.base.marks) rfl rfl (.refl _ none), by rw [upd_party],
      ⟨ef, rfl, rfl, rfl, by simp [z, formatted]; omega⟩, ek, by simp, by simp [z]⟩
  step with start_set_spec w R h₂ S₂ (out := alloc.vec.Vec.new _) (l := []) ⟨rfl, by simp⟩ (by simp)
    as ⟨r₁, x₂, y₂, out, like', l', z₃, N₃, st₃, cnt, er, ec, E, h₃, S₃, made, l26, empty⟩
  subst er
  rw [if_neg (by simpa using short)] at I
  replace I := I.trans ((sem_bind_ok _ _ _ (sem_change' ..)).trans (sem_bind_ok _ _ _ E))
  simp only [res_branch_ok, bind_tc_ok]
  by_cases e : l' = []
  · obtain ⟨rfl, rfl, rfl⟩ := empty e
    rw [if_pos (by subst e; scalar_tac)]
    refine WP.spec_ok _ |>.2 ⟨like.same.1, like.same.2, .error .Used, N₂.upd p ({ · with session := none }), _,
      by rw [yields_iff, I, if_pos e]; rfl, rfl, ?_, trivial⟩
    have : N₂.upd p ({ · with session := none }) = N.upd p Note.finish := by simp only [N₂, upd_upd]; rfl
    rw [this]; exact ⟨T₁, S₁⟩
  · rw [if_neg (by have := List.length_pos_iff.2 e; scalar_tac)]
    step with made.message w (by simp; omega) true as ⟨v', ev⟩
    have l := ((like.trans like').trans (Like.signing x₂ (some y₂))).same
    exact ⟨l.1, l.2, .ok (frame 1 l'), N₃, st₃, by rw [yields_iff, I, if_neg e]; rfl, ev, ⟨h₃.mirrors, S₃⟩, trivial⟩

end Refine.Nunatak
