import Refine.Nunatak.Proof.Party.SecondItem
import Refine.Nunatak.Proof.Party.End
import Refine.Nunatak.Proof.Party.Maker
/-! # A message of E₁ at E₂ -/
noncomputable section
namespace Refine.Nunatak.Second
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {y : nunatak.party.Signing} {z : Session}
  {N : Notes} {st : MState} {k : ℕ} {a : nunatak.party.Approval}

variable (O K p k) in
/-- What the items so far leave. -/
structure Along (x : nunatak.party.Party) (a : nunatak.party.Approval) (N : Notes) {β : Type}
    (o : (Except Abort β × Notes) × MState) (x' : nunatak.party.Party) (y' : nunatak.party.Signing)
    (a' : nunatak.party.Approval) : Prop where
  names : o.1.2.names = N.names
  like : Like x x' ∧ x'.signing = x.signing
  approval : Kin a a' ∧ (o.1.2.approvals p)[k]? = some (noted a')
  mid : ∃ z', Mid O K p x' y' z' o.1.2 o.2 ∧ ∀ u ∈ z'.steps, ∀ t ∈ u.attempt, t < x'.attempts.val.length
  settled : Settled p N.names o

theorem cosign_items_along [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (items : Slice nunatak.party.Item)
    (few : items.val.length ≤ 2 ^ 40) (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) :
    ∃ r x' y' a' o, nunatak.party.Party.cosign_items x y a items = ok (r, x', y', a') ∧
      sem (alone K) ((items.val.map itemOf).mapM (cosignItem O.mac c p k)) N st = pure o ∧
      Along O K p k x a N o x' y' a' ∧ Gives r o.1.1 fun v l => bytes v.val = frame 0 l.flatten := by
  let I (j : ℕ) (v : nunatak.party.Party × nunatak.party.Signing × nunatak.party.Approval ×
      alloc.vec.Vec (alloc.vec.Vec U8) × Bool × Abort) : Prop := ∃ o,
    sem (alone K) (((items.val.take j).map itemOf).mapM (cosignItem O.mac c p k)) N st = pure o ∧
    Along O K p k x a N o v.1 v.2.1 v.2.2.1 ∧ match o.1.1 with
      | .ok l => v.2.2.2.2.1 = true ∧ v.2.2.2.1.val.map (bytes ·.val) = l.flatten ∧ l.flatten.length ≤ j ∧
        ∀ b ∈ l.flatten, b.length ≤ 2 ^ 13
      | .error e => v.2.2.2.2.1 = false ∧ v.2.2.2.2.2 = e
  have loop : nunatak.party.Party.cosign_items_loop ⟨0#usize, items.len⟩ x y a items (alloc.vec.Vec.new _) true .Malformed
      ⦃ v => I items.val.length v ⦄ := by
    unfold nunatak.party.Party.cosign_items_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨((.ok [], N), st), rfl, ⟨rfl, ⟨.refl x, rfl⟩, ⟨rfl, ha⟩, ⟨z, h, sound_in h s⟩, s⟩,
      by simp⟩ ?_ ?_
    · rintro j it it' ⟨x₁, y₁, a₁, out, good, why⟩ lj e ⟨⟨⟨res, N₁⟩, st₁⟩, E, A, F⟩
      have lj' : j.val < items.val.length := by simpa using lj
      have cut : (items.val.take (j.val + 1)).map itemOf = (items.val.take j.val).map itemOf ++ [itemOf items.val[j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem lj', List.map_append]; rfl
      simp only [nunatak.party.Party.cosign_items_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases res with
      | error err =>
        obtain ⟨rfl, rfl⟩ : good = false ∧ why = err := F
        simp only [Bool.false_eq_true, if_false, WP.spec_ok]
        exact ⟨_, rfl, _, by rw [cut, sem_mapM_concat]; exact sem_bind_error _ _ _ E, A, rfl, rfl⟩
      | ok l =>
        obtain ⟨rfl, f₁, f₂, f₃⟩ : good = true ∧ out.val.map (bytes ·.val) = l.flatten ∧ l.flatten.length ≤ j.val ∧
          ∀ b ∈ l.flatten, b.length ≤ 2 ^ 13 := F
        obtain ⟨z₁, h₁, -⟩ := A.mid
        have s₁ : Sound p (N₁.party p) N₁.names st₁ := A.names ▸ A.settled
        obtain ⟨r, x₂, y₂, a₂, out', ⟨⟨res, N₂⟩, st₂⟩, e₂, E₂, B⟩ := cosign_item_after (a := a₁) (k := k) w R c items.val[j.val]
          out h₁ s₁ A.approval.2 (by have := congrArg List.length f₁; simp only [List.length_map] at this; omega)
        obtain ⟨_, e₁, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec items j lj')
        have A' {β : Type} (f : List Bytes → β) : Along O K p k x a N ((res.map f, N₂), st₂) x₂ y₂ a₂ :=
          ⟨B.names.trans A.names, ⟨A.like.1.trans B.like.1, B.like.2.trans A.like.2⟩,
            ⟨A.approval.1.trans B.approval.1, B.approval.2⟩, B.mid, by
              have := B.settled; rw [show N₁.names = N.names from A.names] at this; cases res <;> exact this⟩
        have G := B.gives
        simp only [if_true, e₁, e₂, bind_tc_ok, Std.uncurry_apply_pair]
        rcases r with _ | err <;> rcases res with err' | b <;> simp only [Gives] at G
        · obtain ⟨g₁, g₂, g₃⟩ := G
          refine (WP.spec_ok _).2 ⟨_, rfl, ((.ok (l ++ [b]), N₂), st₂), ?_, A' (l ++ [·]), rfl, by simp [g₁, f₁], ?_, ?_⟩
          · rw [cut, sem_mapM_concat, sem_bind_ok _ _ _ E, sem_bind_ok _ _ _ E₂]; rfl
          · simp only [List.flatten_append, List.flatten_singleton, List.length_append]; omega
          · simp only [List.flatten_append, List.flatten_singleton, List.mem_append]
            exact fun v hv => hv.elim (f₃ v) (g₃ v)
        · subst G
          refine (WP.spec_ok _).2 ⟨_, rfl, ((.error err, N₂), st₂), ?_, A' (l ++ [·]), rfl, rfl⟩
          rw [cut, sem_mapM_concat, sem_bind_ok _ _ _ E]; exact sem_bind_error _ _ _ E₂
    · rintro it it' ⟨x₁, y₁, a₁, out, good, why⟩ e F
      simp only [nunatak.party.Party.cosign_items_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, WP.spec_ok]
      exact ⟨_, rfl, by simpa using F⟩
  obtain ⟨⟨x₁, y₁, a₁, out, good, why⟩, e, ⟨⟨res, N₁⟩, st₁⟩, E, A, F⟩ := WP.spec_imp_exists loop
  rw [List.take_length] at E
  cases res with
  | error err =>
    obtain ⟨rfl, rfl⟩ : good = false ∧ why = err := F
    refine ⟨.Err why, x₁, y₁, a₁, _, ?_, E, A, rfl⟩
    simp only [nunatak.party.Party.cosign_items, e, wiped_new, bind_tc_ok, Std.uncurry_apply_pair, Bool.false_eq_true, if_false]
  | ok l =>
    obtain ⟨rfl, f₁, f₂, f₃⟩ : good = true ∧ out.val.map (bytes ·.val) = l.flatten ∧ l.flatten.length ≤ items.val.length ∧
      ∀ b ∈ l.flatten, b.length ≤ 2 ^ 13 := F
    have sum : (out.val.map (·.val.length)).sum ≤ out.val.length * 2 ^ 13 := by
      have := List.sum_le_card_nsmul (out.val.map (·.val.length)) (2 ^ 13) fun n hn => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
        simpa using f₃ (bytes v.val) (f₁ ▸ List.mem_map_of_mem hv)
      simpa using this
    have len : out.val.length ≤ 2 ^ 40 := by have := congrArg List.length f₁; simp only [List.length_map] at this; omega
    obtain ⟨v, e₁, hv⟩ := WP.spec_imp_exists (items_message_spec false out.deref
      (by rw [deref_val]; exact (small w (by omega)).le))
    refine ⟨.Ok v, x₁, y₁, a₁, _, ?_, E, A, ?_⟩
    · simp only [nunatak.party.Party.cosign_items, e, wiped_new, wiped_read, e₁, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    · show bytes v.val = frame 0 l.flatten
      rw [hv, ← f₁, deref_val]; rfl

/-- A released session with no attempt in flight. -/
abbrev Over (n : Note) : Prop := ∃ s ∈ n.session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none
/-- The items of a message, in the session that the call has found or begun. -/
def runItems (mac : Mac) (c : Corruption) (p : Party) (k : ℕ) (l : List Item) : Run Bytes :=
  orEnd p (l.mapM (cosignItem mac c p k)) >>= fun out => me p >>= fun n =>
    if Over n then endSession p >>= fun _ => pure (frame 0 out.flatten) else pure (frame 0 out.flatten)
/-- The first start opens a session once its length and MAC hold. -/
def opening (mac : Mac) (c : Corruption) (p : Party) (k : ℕ) (msg : Bytes) (roles : nunatak.Roles) (l : List Item) (id : Name)
    (t : ℕ) : Run Bytes := check mac c p throw t "1" 832 (header id.1 id.2 msg) (l.head?.elim [] (·.body)) >>= fun _ =>
  change p ({ · with session := some ⟨msg, 0, roles, [], false⟩ }) >>= fun _ => runItems mac c p k l
/-- The call after the first byte is read. -/
def inTurn (mac : Mac) (c : Corruption) (p : Party) (k : ℕ) (msg : Bytes) (roles : nunatak.Roles) (b : Bytes) (l : List Item) :
    Run Bytes := me p >>= fun n =>
  match n.session with
  | some s => if s.roles ≠ roles ∨ s.msg ≠ msg then endSession p >>= fun _ => (throw .Order : Run Unit) >>= fun _ =>
      runItems mac c p k l else runItems mac c p k l
  | none => match l.head?.bind (·.id) with
    | some id => findAttempt p id >>= fun t => me p >>= fun n =>
      if b.head? = some 0 ∨ n.roles t ≠ some roles then (throw .Order : Run Unit) >>= fun _ => opening mac c p k msg roles l id t
      else opening mac c p k msg roles l id t
    | _ => (throw .Order : Run Unit) >>= fun _ => runItems mac c p k l
/-- The call on an approval for the party's own key. -/
def framed (mac : Mac) (c : Corruption) (p : Party) (k : ℕ) (msg : Bytes) (roles : nunatak.Roles) (b : Bytes) : Run Bytes :=
  orEnd p ((readItems true b).elim (throw .Malformed) pure) >>= fun l =>
    if b.head? = some 1 then endSession p >>= fun _ => inTurn mac c p k msg roles b l else inTurn mac c p k msg roles b l
theorem cosignFrame_eq (mac : Mac) (c : Corruption) (own : Bool) (msg : Bytes) (roles : nunatak.Roles) (b : Bytes) :
    cosignFrame mac c p k own msg roles b = if own = false then endSession p >>= fun _ => (throw .Order : Run Unit) >>= fun _ =>
      framed mac c p k msg roles b else framed mac c p k msg roles b := rfl

variable (O K p k) in
/-- What cosign_frame gives. -/
def Done (prog : Run Bytes) (x : nunatak.party.Party) (a : nunatak.party.Approval) (N : Notes) (st : MState)
    (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.party.Party) (a' : nunatak.party.Approval) : Prop :=
  Like x x' ∧ Kin a a' ∧ Follows O K p prog N st (fun y z => bytes y.val = z) r x'
    fun N' => (N'.approvals p)[k]? = some (noted a')
theorem ended {prog : Run Bytes} {x' x₁ : nunatak.party.Party} {N₁ st₁ e} (l : Like x x₁) (l' : Like x₁ x')
    (T : Tracks O K p x' (N₁.upd p Note.finish) (st₁.endSession p)) {a' : nunatak.party.Approval} (f : Kin a a')
    (ha : (N₁.approvals p)[k]? = some (noted a'))
    (E : sem (alone K) prog N st = sem (alone K) (endSession p >>= fun _ => throw e) N₁ st₁) :
    Done O K p k prog x a N st (.Err e) x' a' :=
  ⟨l.trans l', f, .error e, _, _, E.trans (sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))), rfl, T, ha⟩
/-- The test of an idle released session. -/
theorem over_eq (h : Mid O K p x y z N st) : (if y.released = true then (do
      let b ← nunatak.party.idle y.steps.deref
      ok (true, b)) else ok (false, false) : Result (Bool × Bool)) = ok (y.released, decide (Over (N.party p))) := by
  have rel : y.released = z.released := h.session.notes.2.2.2.1
  split
  · rename_i u
    obtain ⟨b, e, hb⟩ := WP.spec_imp_exists (idle_spec y.steps.deref)
    rw [e, bind_tc_ok, u]
    congr 2
    rw [Bool.eq_iff_iff, hb, decide_eq_true_eq, deref_val]
    have f := h.session.steps.imp fun _ _ => StepRel.attempt (x := x)
    simp only [Over, h.note, Option.mem_def, Option.some.injEq, exists_eq_left', ← rel, u, true_and]
    refine ⟨fun d v hv => ?_, fun d v hv => ?_⟩
    · obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem hv
      exact ((List.forall₂_iff_get.1 f).2 j (f.length_eq ▸ lj) lj).symm.trans (d _ (List.get_mem _ _))
    · obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem hv
      exact ((List.forall₂_iff_get.1 f).2 j lj (f.length_eq ▸ lj)).trans (d _ (List.get_mem _ _))
  · rename_i u
    simp [Over, h.note, ← rel, u]

theorem items_done [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (items : Slice nunatak.party.Item)
    (few : items.val.length ≤ 2 ^ 40) (h : Mid O K p x y z N st) (s : Sound p (N.party p) N.names st)
    (ha : (N.approvals p)[k]? = some (noted a)) :
    ∃ r x' a', (do
      let (r, x₂, y₂, a₂) ← nunatak.party.Party.cosign_items x y a items
      let (b₂, done) ← if y₂.released then (do
          let b ← nunatak.party.idle y₂.steps.deref
          ok (true, b))
        else ok (false, false)
      let b ← core.result.Result.is_err r
      if b then do
        let x₃ ← nunatak.party.Party.end_session { x₂ with signing := some { y₂ with released := b₂ } }
        ok (r, x₃, a₂)
      else if done then do
        let x₃ ← nunatak.party.Party.end_session { x₂ with signing := some { y₂ with released := b₂ } }
        ok (r, x₃, a₂)
      else ok (r, { x₂ with signing := some { y₂ with released := b₂ } }, a₂)) = ok (r, x', a') ∧
      Done O K p k (runItems O.mac c p k (items.val.map itemOf)) x a N st r x' a' := by
  obtain ⟨r, x₂, y₂, a₂, ⟨⟨res, N₂⟩, st₂⟩, e, E, A, G⟩ := cosign_items_along w R c items few h s ha
  obtain ⟨z₂, h₂, fl⟩ := A.mid
  have T := A.settled
  have ov := over_eq h₂
  rw [← show N₂.names = N.names from A.names] at T
  have rg : Ranged (N₂.party p) := fun u hu t ht => by
    rw [h₂.base.marks.length.1]; exact fl u (by rwa [Note.steps, show (N₂.party p).session = _ from h₂.note] at hu) t ht
  rcases r with v | err <;> rcases res with err' | b <;> simp only [Gives] at G
  · have E' : sem (alone K) (orEnd p ((items.val.map itemOf).mapM (cosignItem O.mac c p k))) N st = pure ((.ok b, N₂), st₂) := by
      rw [sem_orEnd, E]; rfl
    by_cases d : Over (N₂.party p)
    · obtain ⟨x₃, e₃, l₃, -, T₃⟩ := WP.spec_imp_exists (end_session_mid h₂ (Sound.ends T) rg)
      refine ⟨.Ok v, x₃, a₂, ?_, A.like.1.trans l₃, A.approval.1, .ok (frame 0 b.flatten), _, _, ?_, G, T₃, A.approval.2⟩
      · simp only [e, ov, d, e₃, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.is_err, Bool.false_eq_true, if_false,
          decide_true, if_true]
      · rw [yields_iff, runItems, sem_bind_ok _ _ _ E', sem_bind_ok _ _ _ (sem_me ..), if_pos d]
        exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))
    · refine ⟨.Ok v, { x₂ with signing := some y₂ }, a₂, ?_, A.like.1.trans (.signing _ _), A.approval.1,
        .ok (frame 0 b.flatten), N₂, st₂, ?_, G, ⟨h₂.mirrors, T⟩, A.approval.2⟩
      · simp only [e, ov, d, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.is_err, Bool.false_eq_true, if_false,
          decide_false]
      · rw [yields_iff, runItems, sem_bind_ok _ _ _ E', sem_bind_ok _ _ _ (sem_me ..), if_neg d]; rfl
  · subst G
    obtain ⟨x₃, e₃, l₃, -, T₃⟩ := WP.spec_imp_exists (end_session_mid h₂ T rg)
    refine ⟨.Err err, x₃, a₂, ?_, A.like.1.trans l₃, A.approval.1, .error err, _, _, ?_, rfl, T₃, A.approval.2⟩
    · simp only [e, ov, e₃, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.is_err, if_true]
    · refine sem_bind_error _ _ _ ?_
      rw [sem_orEnd, E]
      exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))

theorem Done.from {prog prog' : Run Bytes} {x₀ N₀ st₀ r x' a'} (h : Done O K p k prog x a N st r x' a') (l : Like x₀ x)
    (E : sem (alone K) prog' N₀ st₀ = sem (alone K) prog N st) : Done O K p k prog' x₀ a N₀ st₀ r x' a' := by
  obtain ⟨a₁, a₂, e, N', st', Y, rest⟩ := h
  exact ⟨l.trans a₁, a₂, e, N', st', E.trans Y, rest⟩

theorem frame_done [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (T : Tracks O K p x N st) (k : ℕ)
    (approval : nunatak.party.Approval) (incoming : Slice U8) (short : incoming.val.length < 2 ^ 40)
    (msg : approval.formatted.val.length < 2 ^ 30) (ha : (N.approvals p)[k]? = some (noted approval)) :
    ∃ r x' a', nunatak.party.Party.cosign_frame x approval incoming = ok (r, x', a') ∧ Done O K p k
      (cosignFrame O.mac c p k (Owns x approval) (bytes approval.formatted.val) approval.roles (bytes incoming.val))
      x approval N st r x' a' := by
  have head : nunatak.party.Party.cosign_frame x approval incoming = nunatak.party.Party.cosign_frame x approval incoming := rfl
  conv at head =>
    rhs
    rw [nunatak.party.Party.cosign_frame]
    simp only [made_eq, bind_tc_ok]
  by_cases own : Owns x approval
  swap
  · obtain ⟨x₁, e₁, l₁, -, T₁⟩ := WP.spec_imp_exists (end_session_tracks T)
    rw [if_neg (by simpa using own), e₁, bind_tc_ok] at head
    refine ⟨_, x₁, approval, head, ended (.refl _) l₁ T₁ rfl ha ?_⟩
    rw [cosignFrame_eq, if_pos (by simpa using own)]
    simp only [sem_bind, sem_throw, pure_bind]
  rw [if_pos (by simp [own])] at head
  rw [cosignFrame_eq, if_neg (by simp [own]), framed]
  obtain ⟨r₀, e₀, f₀⟩ := WP.spec_imp_exists (read_items_spec w incoming true short)
  cases rd : readItems true (bytes incoming.val) with
  | none =>
    rw [rd] at f₀; subst f₀
    obtain ⟨x₁, e₁, l₁, -, T₁⟩ := WP.spec_imp_exists (end_session_tracks T)
    simp only [e₀, e₁, bind_tc_ok] at head
    refine ⟨.Err .Malformed, x₁, approval, head, l₁, rfl, .error .Malformed, _, _, ?_, rfl, T₁, ha⟩
    refine sem_bind_error _ _ _ ?_
    rw [sem_orEnd]
    exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))
  | some l =>
  rw [rd] at f₀
  obtain ⟨items, rfl, rfl⟩ := f₀
  have len := readItems_length rd
  rw [List.length_map, bytes_length] at len
  obtain ⟨i₀, e₁, hi₀⟩ := WP.spec_imp_exists (Slice.index_usize_spec incoming 0#usize (by simp; omega))
  have lead (u : U8) : (bytes incoming.val).head? = some (byte u) ↔ i₀ = u := by
    rw [hi₀, kind_eq, bytes, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.some.injEq, Fin.ext_iff]; rfl
  have first : (bytes incoming.val).head? = some 1 ↔ i₀ = 1#u8 := lead 1#u8
  have later : (bytes incoming.val).head? = some 0 ↔ i₀ = 0#u8 := lead 0#u8
  -- the first byte may end the session
  obtain ⟨x₁, N₁, st₁, e₂, l₁, T₁, ha₁, E₁⟩ : ∃ x₁ N₁ st₁, (if i₀ = 1#u8 then nunatak.party.Party.end_session x else ok x) = ok x₁ ∧
      Like x x₁ ∧ Tracks O K p x₁ N₁ st₁ ∧ (N₁.approvals p)[k]? = some (noted approval) ∧
      ∀ prog : Run Bytes, sem (alone K) (if (bytes incoming.val).head? = some 1 then endSession p >>= fun _ => prog else prog)
        N st = sem (alone K) prog N₁ st₁ := by
    by_cases d : i₀ = 1#u8
    · obtain ⟨x₁, e₁, l₁, -, T₁⟩ := WP.spec_imp_exists (end_session_tracks T)
      exact ⟨x₁, _, _, by rw [if_pos d, e₁], l₁, T₁, ha, fun _ => by
        rw [if_pos (first.2 d)]; exact sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))⟩
    · exact ⟨x, N, st, by rw [if_neg d], .refl x, T, ha, fun _ => by rw [if_neg (first.not.2 d)]⟩
  suffices ∃ r x' a', nunatak.party.Party.cosign_frame x approval incoming = ok (r, x', a') ∧ Done O K p k
      (inTurn O.mac c p k (bytes approval.formatted.val) approval.roles (bytes incoming.val) (items.val.map itemOf))
      x₁ approval N₁ st₁ r x' a' by
    obtain ⟨r, x', a', e, D⟩ := this
    refine ⟨r, x', a', e, D.from l₁ ?_⟩
    rw [sem_bind_ok _ _ _ (show sem (alone K) (orEnd p _) N st = _ by rw [sem_orEnd]; rfl), E₁]
  simp only [e₀, e₁, e₂, bind_tc_ok, core.option.Option.take, Std.uncurry_apply_pair] at head
  have few : items.deref.val.length ≤ 2 ^ 40 := by rw [deref_val]; omega
  cases sg : x₁.signing with
  | some y =>
    obtain ⟨z, h⟩ := T₁.1.mid sg
    have yz : bytes y.formatted.val = z.msg := h.session.notes.1
    have yr : y.roles = z.roles := h.session.notes.2.2.1
    simp only [sg, roles_eq, equal_eq, bind_tc_ok, deref_val] at head
    by_cases d : y.roles = approval.roles ∧ y.formatted.val = approval.formatted.val
    · obtain ⟨r, x', a', e, D⟩ := items_done w R c items.deref few h T₁.2 ha₁
      rw [if_pos (by simpa using d.1), if_pos (by simpa using d.2), e] at head
      refine ⟨r, x', a', head, D.from (.signing _ _) ?_⟩
      rw [inTurn, sem_bind_ok _ _ _ (sem_me ..), h.note]
      simp only [← yz, ← yr, d.1, d.2, ne_eq, not_true_eq_false, or_self, if_false, deref_val]
    · obtain ⟨x₂, e₃, l₂, -, T₂⟩ := WP.spec_imp_exists (end_session_tracks T₁)
      have head' : nunatak.party.Party.cosign_frame x approval incoming = ok (.Err .Order, x₂, approval) := by
        rw [head]
        by_cases d₁ : y.roles = approval.roles
        · rw [if_pos (by simpa using d₁), if_neg (by simpa using fun d₂ => d ⟨d₁, d₂⟩), ← sg, e₃, bind_tc_ok]
        · rw [if_neg (by simpa using d₁), ← sg, e₃, bind_tc_ok]
      refine ⟨_, x₂, approval, head', ended (.refl _) l₂ T₂ rfl ha₁ ?_⟩
      rw [inTurn, sem_bind_ok _ _ _ (sem_me ..), h.note]
      dsimp only
      rw [if_pos (by rw [← yz, ← yr, ne_eq, ne_eq, bytes_inj]; exact not_and_or.1 d)]
      simp only [sem_bind, sem_throw, pure_bind]
  | none =>
    have ns := T₁.1.noSession sg
    have idle : ({ x₁ with signing := none } : nunatak.party.Party) = x₁ := by rw [← sg]
    simp only [sg, idle] at head
    have B := T₁.1.base
    obtain ⟨r₁, e₃, f₃⟩ := WP.spec_imp_exists (roles_of_note _ items.deref _ B.marks.1 (B.ranges T₁.2))
    rw [deref_val, B.number] at f₃
    simp only [← found_eq] at f₃
    have stop (g : nunatak.party.Party.cosign_frame x approval incoming = ok (.Err .Order, x₁, approval))
        (E : sem (alone K) (inTurn O.mac c p k (bytes approval.formatted.val) approval.roles (bytes incoming.val)
        (items.val.map itemOf)) N₁ st₁ = pure ((.error .Order, N₁), st₁)) : ∃ r x' a',
        nunatak.party.Party.cosign_frame x approval incoming = ok (r, x', a') ∧ Done O K p k
          (inTurn O.mac c p k (bytes approval.formatted.val) approval.roles (bytes incoming.val) (items.val.map itemOf))
          x₁ approval N₁ st₁ r x' a' := ⟨_, _, _, g, .refl _, rfl, _, _, _, E, rfl, T₁, ha₁⟩
    have refuse (g : r₁ = .Err .Order) := stop (by
      subst g
      simpa only [e₃, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, residual_eq] using head)
    cases hd : (items.val.map itemOf).head?.bind (·.id) with
    | none =>
      rw [hd] at f₃
      exact refuse f₃ (by rw [inTurn, sem_bind_ok _ _ _ (sem_me ..), ns]; simp only [hd]; rfl)
    | some id =>
    simp only [hd] at f₃
    cases fd : found (N₁.party p) p id with
    | none =>
      rw [fd] at f₃
      exact refuse f₃ (by
        rw [inTurn, sem_bind_ok _ _ _ (sem_me ..), ns]; simp only [hd, sem_bind, sem_findAttempt, fd, pure_bind])
    | some t =>
    rw [fd] at f₃
    obtain ⟨roles, hr, rfl⟩ := f₃
    obtain ⟨lt, named, ρ, hρ, second⟩ := found_some p _ _ fd
    obtain rfl : roles = ρ := Option.some.inj (hr.symm.trans hρ)
    simp only [e₃, e₁, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, roles_ne] at head
    have E₀ : sem (alone K) (inTurn O.mac c p k (bytes approval.formatted.val) approval.roles (bytes incoming.val)
        (items.val.map itemOf)) N₁ st₁ = if i₀ = 0#u8 ∨ roles ≠ approval.roles then pure ((.error .Order, N₁), st₁) else
        sem (alone K) (opening O.mac c p k (bytes approval.formatted.val) approval.roles (items.val.map itemOf) id t) N₁ st₁ := by
      rw [inTurn, sem_bind_ok _ _ _ (sem_me ..), ns]
      simp only [hd, sem_bind, sem_findAttempt, fd, pure_bind, sem_me, later, Option.mem_def.1 hr, ne_eq, Option.some.injEq,
        sem_ite, sem_throw]
    by_cases d : i₀ = 0#u8 ∨ roles ≠ approval.roles
    · refine stop ?_ (by rw [E₀, if_pos d])
      rw [head]
      by_cases d₀ : i₀ = 0#u8
      · rw [if_pos d₀]
      · rw [if_neg d₀, if_pos (by simpa using d.resolve_left d₀)]
    rw [if_neg d] at E₀
    obtain ⟨d₀, d₁⟩ := not_or.1 d
    obtain rfl : roles = approval.roles := not_not.1 d₁
    rw [if_neg d₀, if_neg (by simp)] at head
    -- the first start
    obtain ⟨it, rest, hit⟩ : ∃ it rest, items.val = it :: rest := by
      cases e : items.val with
      | nil => rw [e] at hd; cases hd
      | cons it rest => exact ⟨_, _, rfl⟩
    obtain ⟨nm, hnm, rfl⟩ : ∃ nm, it.name = some nm ∧ id = (bytes nm.1.val, nm.2.val) := by
      simp only [hit, List.map_cons, List.head?_cons, Option.bind_some, itemOf, Option.map_eq_some_iff] at hd
      exact hd.imp fun _ e => ⟨e.1, e.2.symm⟩
    obtain ⟨r₄, e₄, f₄⟩ := WP.spec_imp_exists (find_attempt_note x₁ nm _ B.marks.1 (B.ranges T₁.2))
    rw [B.number, ← found_eq, fd] at f₄
    obtain ⟨u, rfl, rfl⟩ := f₄
    obtain ⟨am, ham⟩ : ∃ am, x₁.attempts.val[u.val]? = some am := ⟨_, List.getElem?_eq_getElem (B.marks.length.1 ▸ lt)⟩
    obtain ⟨r₅, e₅, G⟩ := WP.spec_imp_exists (check_start_note R B u ham approval.formatted.deref it.body.deref
      (by rw [deref_val]; exact msg))
    simp only [deref_val, named] at G
    simp only [vget items 0#usize (a := it) (by rw [hit]; rfl), nunatak.party.Party.check_first, hnm, nunatak.party.start_name,
      core.result.Result.Insts.CoreOpsTry.branch, e₄, e₅, bind_tc_ok] at head
    rw [opening, sem_bind, sem_check', show (items.val.map itemOf).head?.elim [] (·.body) = bytes it.body.val by
      rw [hit]; rfl] at E₀
    unfold startTest at G
    by_cases g₁ : (bytes it.body.val).length ≠ 832
    · rw [if_pos g₁] at G E₀
      obtain _ | e := r₅
      · exact G.elim
      obtain rfl : e = .Malformed := G
      simp only [residual_eq, bind_tc_ok] at head
      exact ⟨_, _, _, head, .refl _, rfl, _, _, _, E₀, rfl, T₁, ha₁⟩
    rw [if_neg g₁] at G E₀
    by_cases g₂ : ¬ (N₁.linkAt O.mac p u.val).Sealed "1" (header (bytes nm.1.val) nm.2.val (bytes approval.formatted.val))
      (bytes it.body.val)
    · rw [if_pos g₂] at G E₀
      obtain _ | e := r₅
      · exact G.elim
      obtain rfl : e = .Mac := G
      simp only [residual_eq, bind_tc_ok] at head
      exact ⟨_, _, _, head, .refl _, rfl, _, _, _, E₀, rfl, T₁, ha₁⟩
    rw [if_neg g₂] at G E₀
    obtain _ | e := r₅
    swap; exact G.elim
    generalize hN : N₁.flag c p u.val "1" _ = N₂ at E₀
    have same : N₂.party = N₁.party ∧ N₂.names = N₁.names ∧ N₂.link = N₁.link ∧ N₂.approvals = N₁.approvals := by
      rw [← hN]; simp
    obtain ⟨m, r, n, i, P⟩ := T₁.2.placed lt
    have mr : m.roles = approval.roles := Option.some.inj (P.roles.1.symm.trans hr)
    have valid : Valid approval.roles := by
      obtain ⟨a₀, a₁, a₂⟩ := mr ▸ P.roles.2.1
      have ne {u v : Usize} {i j : Role} (a : u.val = n.roles i) (b : v.val = n.roles j) (d : i ≠ j) : u ≠ v := fun e =>
        d (n.roles.injective (Fin.ext (by rw [← a, ← b, e])))
      exact ⟨a₀ ▸ (n.roles 0).isLt, a₁ ▸ (n.roles 1).isLt, a₂ ▸ (n.roles 2).isLt, ne a₀ a₁ (by decide), ne a₀ a₂ (by decide),
        ne a₁ a₂ (by decide)⟩
    have kh := key_held_eq x₁ approval.roles valid
    generalize hk : (⟨_, _, _, _, _, _⟩ : nunatak.online.KeyHeld) = key at kh
    let z : Session := ⟨bytes approval.formatted.val, 0, approval.roles, [], false⟩
    have s₂ : Sound p ((N₂.upd p ({ · with session := some z })).party p) (N₂.upd p ({ · with session := some z })).names st₁ := by
      rw [upd_party, upd_names, same.1, same.2.1]
      exact T₁.2.session_change (by simp [Note.steps, ns, z]) fun z' e => by
        cases e; exact ⟨valid, second, fun _ e => by rw [ns] at e; cases e⟩
    have h₂ : Mid O K p x₁
        ⟨approval.formatted, 0#usize, approval.roles, alloc.vec.Vec.new _, key, alloc.vec.Vec.new _, false⟩ z
        (N₂.upd p ({ · with session := some z })) st₁ :=
      ⟨B.keep (.refl _) (by rw [upd_party, same.1]; exact B.marks) same.2.1 same.2.2.1 (.refl st₁ none), by rw [upd_party],
        ⟨rfl, rfl, rfl, rfl, by simpa [z] using msg⟩, kh, by simp, by simp [z]⟩
    obtain ⟨r, x', a', e, D⟩ := items_done w R c items.deref few h₂ s₂ (by rw [upd_approvals, same.2.2.2]; exact ha₁)
    simp only [bind_tc_ok, vec_clone, kh] at head
    exact ⟨r, x', a', head.trans e, D.from (.refl _) (by rw [E₀, deref_val]; rfl)⟩

theorem calls_cosign [nunatak.Ext] (w : Words64) (R : Runs O) (c : Corruption) (T : Tracks O K p x N st) (k : ℕ)
    (approval : nunatak.party.Approval) (incoming : Slice U8) (short : incoming.val.length < 2 ^ 40)
    (msg : approval.formatted.val.length < 2 ^ 30)
    (ha : (N.approvals p)[k]? = some ((bytes approval.formatted.val, approval.roles), approval.released)) :
    nunatak.party.Party.cosign_frame x approval incoming ⦃ r x' approval' => Same x x' ∧ x'.preparing = x.preparing ∧
      approval' = { approval with released := approval'.released } ∧
      Follows O K p (cosignFrame O.mac c p k (Owns x approval) (bytes approval.formatted.val) approval.roles
        (bytes incoming.val)) N st (fun y z => bytes y.val = z) r x'
        fun N' => (N'.approvals p)[k]? = some ((bytes approval.formatted.val, approval.roles), approval'.released) ⦄ := by
  obtain ⟨r, x₁, a', e, l, f, res, N₁, st₁, Y, G, T₁, more⟩ := frame_done w R c T k approval incoming short msg ha
  rw [e]
  exact (WP.spec_ok _).2 ⟨l.same.1, l.same.2, f, res, _, _, Y, G, T₁, f.noted ▸ more⟩

end Refine.Nunatak.Second
