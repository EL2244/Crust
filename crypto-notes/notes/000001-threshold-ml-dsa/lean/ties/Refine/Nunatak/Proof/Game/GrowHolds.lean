import Refine.Nunatak.Proof.Game.Grow
/-! # The move that draws a batch -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

variable {mac : Mac} {c : Corruption} {K : Keys} {g : State} {N : Notes} {st : MState} {p : Party} {roles : Roles} {sid key : Bytes}
  {plan : nunatak.engine.Plan} {B : BatchRec} {ns : List NRec} {rs : List ARec}
/-- The game's state after a batch. -/
def State.grow (g : State) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (key : Bytes) (B : BatchRec)
    (ns : List NRec) (rs : List ARec) : State :=
  { g with records := app g.records [B] ns rs, names := grown g.names roles sid plan, link := update g.link sid key }
/-- The notes after a batch. -/
def growNotes (N : Notes) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (key : Bytes) : Notes :=
  { N with names := grown N.names roles sid plan, link := update N.link sid key }
theorem mirrors_grow {x} (h : Held mac K g N st p) (T : Tracks (g.oracles mac K) K p x N st) (run : Runnable g.names roles sid plan) :
    Mirrors ((g.grow roles sid plan key B ns rs).oracles mac K) K p x (growNotes N roles sid plan key) (app st [B] ns rs) := by
  obtain ⟨e₁, e₂⟩ := h.names
  obtain ⟨-, -, -, l₁, l₂, l₃⟩ := h.named.names
  have M := T.1
  have ob {b B₀} (w : st.batches[g.names.batch b]? = some B₀) (k) :=
    oracles_batch (mac := mac) (pair := K.pair) (link := g.link) (key := key) (bs := [B]) (ns := ns) (rs := rs) (roles := roles)
      (plan := plan) run.2.1 (h.alike.batches ▸ w) (batch_mem l₁ w) k
  have lk {b B₀} (w : st.batches[g.names.batch b]? = some B₀) : update N.link sid key b = N.link b :=
    update_of_ne (fun x : b = sid => run.2.1 (x ▸ batch_mem l₁ w)) _ _
  refine ⟨M.number, M.pieces, M.key, M.marks, fun b hb => ?_, fun m hm => ?_, fun t m hm => ?_, ?_⟩
  · obtain ⟨B₀, w, i, H⟩ := M.batches b hb
    rw [e₁] at w
    refine ⟨B₀, ?_, i, H.roles, H.tags, ?_, ?_⟩
    · show _ ∈ (app st [B] ns rs).batches[(grown N.names roles sid plan).batch _]?
      rw [e₁, grown_batch (batch_mem l₁ w), Option.mem_def, app_batches (some_lt w)]; exact w
    · exact H.key.trans (Prod.ext (ob w _).1.symm (ob w _).2.1.symm)
    · exact (lk w).trans (H.link.trans (congrArg List.ofFn (ob w _).2.2.symm))
  · obtain ⟨k, w, i, H⟩ := M.nonces m hm
    rw [e₁] at w
    obtain ⟨k₀, w₀, -⟩ := (forall₂_get? h.alike.nonces).2 k w
    refine ⟨k, ?_, i, H.roles, fun J hJ => (H.pieces J hJ).trans (oracles_nonce w₀ (nonce_mem l₂ w) _).symm, H.rounding⟩
    show _ ∈ (app st [B] ns rs).nonces[(grown N.names roles sid plan).nonce _]?
    rw [e₁, grown_nonce (nonce_mem l₂ w), Option.mem_def, app_nonces (some_lt w)]; exact w
  · obtain ⟨b, hb, r, w, v, H⟩ := M.attempts t m hm
    have nm := nameOf_eq T (some_lt hm)
    simp only [nameOf, Option.mem_def.1 hm, Option.mem_def.1 hb, Option.bind_some, Option.map_some, Option.some.injEq] at nm
    rw [e₁] at w v
    obtain ⟨r₀, w₀, -⟩ := (forall₂_get? h.alike.attempts).2 r w
    have mem := attempt_mem l₃ w
    have oa (k) := oracles_attempt (mac := mac) (pair := K.pair) (link := g.link) (key := key) (bs := [B]) (ns := ns) (rs := rs)
      (roles := roles) (sid := sid) (plan := plan) (nm ▸ w₀) (nm ▸ mem) k
    refine ⟨b, hb, r, ?_, ?_, fun i hi => ?_⟩
    · show _ ∈ (app st [B] ns rs).attempts[(grown N.names roles sid plan).attempt ((N.party p).id t)]?
      rw [e₁, grown_attempt mem, Option.mem_def, app_attempts (some_lt w)]; exact w
    · show _ = (app st [B] ns rs).batches[(grown N.names roles sid plan).batch _]?
      rw [e₁, grown_batch (batch_mem l₁ v.symm), app_batches (some_lt v.symm)]; exact v
    · have H := H i hi
      exact ⟨fun J hJ => (H.pieces J hJ).trans (oa _).1.symm, H.eta.trans (oa _).2.1.symm,
        H.key.trans (Prod.ext (congrArg (fun y : Tag × Tag => y.1) (oa _).2.2.2.symm)
          (Prod.ext (congrArg (fun y : Tag × Tag => y.2) (oa _).2.2.2.symm) (oa _).2.2.1.symm)), H.masked, H.tags⟩
  · have s := M.session
    show match x.signing, (N.party p).session with
      | some y, some z => HasSession _ K p x _ _ y z | none, none => True | _, _ => False
    revert s
    cases x.signing <;> cases (N.party p).session <;> intro s
    · trivial
    · exact s.elim
    · exact s.elim
    · refine ⟨s.notes, s.key, ⟨s.batches.1, fun e he => ?_⟩, s.steps.imp fun a u w => w.imp id ?_⟩
      · obtain ⟨b, hb, a₁, a₂, a₃, a₄, a₅⟩ := s.batches.2 e he
        obtain ⟨B₀, w, -⟩ := M.batches b (List.mem_of_getElem? hb)
        rw [e₁] at w
        exact ⟨b, hb, a₁, a₂, (ob w _).1 ▸ a₃, (ob w _).2.1 ▸ a₄, a₅.trans (lk w).symm⟩
      · rintro ⟨t, ht, r, f, H⟩
        refine ⟨t, ht, r, ?_, H⟩
        rw [e₁] at f
        show _ ∈ (app st [B] ns rs).find ((grown N.names roles sid plan).attempt ((N.party p).id t))
        rw [e₁, grown_attempt (attempt_mem l₃ (find_iff.1 f).1)]; exact app_find f _ _ _
theorem Held.grow (h : Held mac K g N st p) (run : Runnable g.names roles sid plan) (F : Fits g.names roles sid plan B ns rs)
    (hk : key.length = 32) :
    Held mac K (g.grow roles sid plan key B ns rs) (growNotes N roles sid plan key) (app st [B] ns rs) p := by
  have A := h.named.brings run F
  refine ⟨⟨congrArg (grown · roles sid plan) h.names.1, congrArg (fun l : Bytes → Bytes => update l sid key) h.names.2⟩, h.kept,
    ⟨alike_app h.alike _ _ _, h.named.grow run F hk⟩, (alike_app h.alike _ _ _).near, (h.named.grow run F hk).roles, h.approvals, ?_, h.known,
    fun id hid => ⟨fun k w i e => ?_, fun r w i e => ?_⟩⟩
  · have w := h.party
    show match g.party p with | none => _ | some x => _
    split at w <;> rename_i e <;> simp only [e]
    · refine ⟨w.1, w.2.1, fun k hk i => (List.mem_append.1 hk).elim (w.2.2 k · i) fun x => (F.nonces.2 k x).2.1 i⟩
    · exact ⟨w.1, mirrors_grow h w.2 run, by
        show Sound p (N.party p) (grown N.names roles sid plan) _
        have := w.2.2
        rw [h.names.1] at this ⊢; exact Sound.grow this A⟩
  · rcases A.nonce_back w with w | w
    · exact (h.pristine id hid).1 k w i e
    · exact ⟨(F.nonces.2 k w).2.2 i, (F.nonces.2 k w).2.1 i⟩
  · rcases A.attempt_back w with w | w
    · exact (h.pristine id hid).2 r w i e
    · exact (A.new h.named.names.2.1 w).2.1.1 i
theorem getElem!_grown {M : Names} {j : ℕ} (h : j < M.attempts.length) : (grown M roles sid plan).attempts[j]! = M.attempts[j]! := by
  simp [grown, List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
theorem Joint.grow (I : Joint mac c K g N st) (run : Runnable g.names roles sid plan) (F : Fits g.names roles sid plan B ns rs)
    (hk : key.length = 32) :
    Joint mac c K (g.grow roles sid plan key B ns rs) (growNotes N roles sid plan key) (app st [B] ns rs) := by
  obtain ⟨p, hp⟩ := exists_honest c
  have h := I.holds p hp
  have A := h.named.brings run F
  have L := h.named.grow run F hk
  have l₃ := h.named.names.2.2.2.2.2
  refine ⟨I.whole, fun q hq => Held.grow (I.holds q hq) run F hk, I.corrupt, ⟨fun id hid => ?_, fun e he => ?_, I.links.shaped,
    fun e he => ?_⟩, fun j ⟨r, k⟩ f i m hi e => ?_, I.signs⟩
  · have hid : id ∈ (grown g.names roles sid plan).attempts := h.names.1 ▸ hid
    exact ⟨(L.batch _ (L.origin.2 id hid).1).1, (L.origin.2 id hid).2⟩
  · obtain ⟨num, msg, r, k, rest, a, f, b⟩ := I.links.sealed e he
    exact ⟨num, msg, r, k, rest, List.mem_append_left _ a, by
      show (app st [B] ns rs).find ((grown N.names roles sid plan).attempt _) = _
      rw [grown_attempt a]; exact app_find f _ _ _, b⟩
  · obtain ⟨j, r, k, f, a, b⟩ := I.links.log e he
    have up (i) (s : Spent' g j i) : Spent' (g.grow roles sid plan key B ns rs) j i := by
      obtain ⟨r₀, f₀, s⟩ := s
      refine ⟨r₀, app_find f₀ _ _ _, ?_⟩
      show ((grown g.names roles sid plan).attempts[j]!, _) ∈ g.spent
      rwa [getElem!_grown (l₃ ▸ some_lt (find_iff.1 f).1)]
    exact ⟨j, r, k, app_find f _ _ _, a, fun σ x => ⟨(b σ x).1, (b σ x).2.imp (fun y => ⟨y.1, up _ y.2⟩) fun y => ⟨y.1, up _ y.2⟩⟩⟩
  · rcases find_app_back h.named.found f with f | ⟨hr, -⟩
    · show ((grown g.names roles sid plan).attempts[j]!, _) ∈ g.took
      rw [getElem!_grown (l₃ ▸ some_lt (find_iff.1 f).1)]; exact I.took j _ f i m hi e
    · rw [show r.message i = none from (A.new h.named.names.2.1 hr).2.1.1 i] at e; cases e

theorem sim_left {α β : Type} {R : α → β → Prop} {Bad : β → Prop} {P : α → Prop} {x y} (h : Sim R Bad x y) (l : Leaves P x) :
    Sim (fun a b => R a b ∧ P a) Bad x y := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw d _ ih => exact .draw d fun v => ih v (l v)
  | bad b => exact .bad b
theorem app_inj {bs bs' ns' rs'} (e : app st bs ns rs = app st bs' ns' rs') : bs = bs' ∧ ns = ns' ∧ rs = rs' := by
  simpa [app] using e
theorem Held.fits (h : Held mac K g N st p) (run : Runnable g.names roles sid plan) (v) :
    Leaves (fun r => r.1.2 = grown g.names roles sid plan ∧ ∃ B ns rs, r.2 = app g.records [B] ns rs ∧
      Fits g.names roles sid plan B ns rs) ((prepare g.names roles sid plan v).serve (model c K) g.records) := by
  obtain ⟨-, nd, -, l₁, l₂, -⟩ := h.named.names
  refine prep_fits v run (h.alike.batches ▸ l₁) (l₂.trans ?_) nd h.named.origin.1
  refine List.ext_getElem (by simp [h.alike.nonces.length_eq]) fun i a b => ?_
  simpa using ((List.forall₂_iff_get.1 h.alike.nonces).2 i (by simpa using b) (by simpa using a)).1
theorem batch_moves (C : Outside) (roles sid plan v) :
    Matched mac c K C (.batch roles sid plan v) ∧ Safe mac c K C (.batch roles sid plan v) := by
  obtain ⟨p, hp⟩ := exists_honest c
  have len (d) : (linkKey c roles v d).length = 32 := by simp [linkKey]
  refine ⟨fun g N st I => ?_, fun g S => ?_⟩
  · have h := I.holds p hp
    simp only [host, below, relay, h.names.1]
    split
    swap; exact .ret ⟨rfl, I⟩
    rename_i run
    simp only [serve_seq]
    refine .draw _ fun d => ?_
    refine (sim_left (prep_sim (c := c) (K := K) (prep_prepare g.names roles sid plan v) h.alike) (Held.fits h run v)).bind
      (fun r r' w => ?_) fun _ x => x.elim
    obtain ⟨⟨shown, names⟩, rec⟩ := r
    obtain ⟨⟨shown', names'⟩, st'⟩ := r'
    obtain ⟨⟨e, bs, ns', rs', a₁, a₂⟩, a₃, B, ns, rs, a₄, F⟩ := w
    obtain ⟨rfl, rfl, rfl⟩ := app_inj (a₁.symm.trans a₄)
    cases e
    dsimp only at a₁ a₂ a₃
    subst a₁ a₂ a₃
    refine .ret ⟨rfl, ?_⟩
    have := Joint.grow I run F (len d)
    simp only [growNotes, h.names.1] at this
    exact this
  · simp only [host]
    split
    swap; exact S
    rename_i run
    refine leaves_bind (leaves_true _) fun d _ => ?_
    obtain ⟨N, st, h⟩ := S.2 p hp
    refine leaves_bind (Held.fits (c := c) h run v) fun r w => ?_
    obtain ⟨⟨shown, names⟩, rec⟩ := r
    obtain ⟨a₃, B, ns, rs, a₄, F⟩ := w
    dsimp only at a₃ a₄
    subst a₃ a₄
    refine ⟨S.1, fun q hq => ?_⟩
    obtain ⟨N', st', h'⟩ := S.2 q hq
    exact ⟨_, _, Held.grow h' run F (len d)⟩

end Refine.Nunatak.Code
