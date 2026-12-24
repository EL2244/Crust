import Refine.Nunatak.Proof.Game.Still
import Refine.Nunatak.Proof.Game.First
import Refine.Nunatak.Proof.Game.Cosign
/-! # The calls of signing as moves, for any outside calls that meet the claims on the parties -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {O : Oracles} {c : Corruption} {K : Keys} {G : MState → Prop} {g : State} {N : Notes} {st : MState} {p : Party} {α β : Type}
/-- The call f of p is the program prog, whenever p holds its notes. -/
def Does (O : Oracles) (K : Keys) (G : MState → Prop) (g : State) (p : Party)
    (f : nunatak.party.Party → Result (Except Abort α × nunatak.party.Party × List nunatak.party.Approval)) (prog : Run α) : Prop :=
  ∀ x N st, g.party p = some x → Holds O K G g N st p → ∃ e x' l N' s₁, f x = ok (e, x', l) ∧
    sem (alone K) prog N st = pure ((e, N'), s₁) ∧ Ran O K p x' l N N' st s₁
theorem safe_act {f} {prog : Run α} (firm : Firm G) (D : Does O K G g p f prog) (S : Sane O c K G g) (msg takes) :
    Sane O c K G (act c p msg takes g f).2 := by
  by_cases hp : Honest c p
  swap; rw [act_none (.inr hp)]; exact S
  cases hx : g.party p with
  | none => rw [act_none (.inl hx)]; exact S
  | some x =>
    obtain ⟨N, st, h⟩ := S.2 p hp
    obtain ⟨e, x', l, N', s₁, run, -, R⟩ := D x N st hx h
    rw [act_eq hp hx run]; exact sane_after firm S hx h R
/-- Both, from one state. -/
def At (c : Corruption) (K : Keys) (prog : Run α) (N : Notes) (st : MState) (Q : Except Abort α → Notes → MState → Prop) : Prop :=
  ∀ e N' s₁, sem (alone K) prog N st = pure ((e, N'), s₁) →
    (N'.forged = false → ∃ s₂, sem (model c K) prog N st = pure ((e, N'), s₂) ∧ LogEq s₁ s₂ ∧ Q e N' s₂) ∧
    (N'.forged = true → Leaves (fun r => r.1.2.forged = true) (sem (model c K) prog N st))
theorem Both.at {prog : Run α} {S Q} (B : Both c K prog (Start S N st (c := c) (K := K) (p := p)) Q) (L : Links c K S N st)
    (s : Sound p (N.party p) N.names st) : At c K prog N st Q := B N st st (.refl _) ⟨rfl, rfl, s, L⟩
theorem At.mono {prog : Run α} {Q Q'} (B : At c K prog N st Q) (i : ∀ e N s, Q e N s → Q' e N s) : At c K prog N st Q' :=
  fun e N' s E => ⟨fun u => ((B e N' s E).1 u).imp fun _ x => ⟨x.1, x.2.1, i _ _ _ x.2.2⟩, (B e N' s E).2⟩
theorem Both.faded {prog : Run α} {S} {A B : Except Abort α → Notes → Notes → MState → Prop}
    (h : Both c K prog (Start S N st (c := c) (K := K) (p := p)) fun e N' s => ∃ N₁, A e N₁ N' s ∧ Forgot p N₁ N' ∧ B e N₁ N' s)
    (L : Links c K S N st) (s : Sound p (N.party p) N.names st) :
    At c K prog N st fun e N' s => ∃ N₁, A e N₁ N' s ∧ Faded p N₁ N' ∧ B e N₁ N' s :=
  (h.at L s).mono fun _ _ _ => Exists.imp fun _ x => ⟨x.1, x.2.1.faded, x.2.2⟩
theorem sem_forgets (h : Host) (prog : Run α) : sem h (thenForget p prog) N st =
    (fun r => ((r.1.1, r.1.2.upd p Note.forget), r.2)) <$> sem h prog N st := by
  unfold thenForget
  rw [sem_bind, sem_tryCatch, LawfulMonad.bind_assoc, ← bind_pure_comp]
  congr 1
  funext ⟨⟨e, N'⟩, s⟩
  cases e <;> rfl
theorem At.forgets {prog : Run α} {Q} (B : At c K prog N st Q) : At c K (thenForget p prog) N st fun e N' s =>
    ∃ N₁, Q e N₁ s ∧ N' = N₁.upd p Note.forget ∧ ∃ s₁, sem (alone K) prog N st = pure ((e, N₁), s₁) := by
  intro e N' s₁ E
  rw [sem_forgets, ← bind_pure_comp] at E
  obtain ⟨⟨⟨e₁, N₁⟩, t₁⟩, E₁, E₂⟩ := bind_eq_pure E
  cases pure_inj.1 E₂
  obtain ⟨a, b⟩ := B _ _ _ E₁
  refine ⟨fun u => ?_, fun u => by rw [sem_forgets]; exact leaves_map (b u)⟩
  obtain ⟨s₂, F, l, q⟩ := a u
  exact ⟨s₂, by rw [sem_forgets, F]; rfl, l, N₁, q, rfl, _, E₁⟩
theorem matched_act {f} {prog : Run α} (firm : Firm G) (D : Does O K G g p f prog) (I : Inv O c K G g N st) (msg takes) {A : Prop}
    {msg'} {Post : Except Abort α → Notes → Notes → Prop}
    (B : Honest c p → Sound p (N.party p) N.names st → At c K prog N st
      fun e N' s => ∃ N₁, Since c K p A msg' (Spent' g) N st N₁ s ∧ Faded p N₁ N' ∧ Post e N₁ N')
    (same : A → msg' = msg ∧ msg ≠ [])
    (taken : ∀ e x x' N₁ N' s, g.party p = some x → Tracks O K p x' N' s → Grows (N.party p) (N₁.party p) → Post e N₁ N' →
      ∀ t, Taken (N.party p) (N₁.party p) t → (N.party p).id t ∈ takes e.toBool x x')
    (signs : Said α → Party → Bytes) (idle : signs none = g.signs) (other : ∀ e, ∀ q ≠ p, signs e q = g.signs q)
    (own : ∀ e N₁ N', Post e N₁ N' → ∀ z ∈ (N'.party p).session, z.width ≠ 0 → z.msg = signs (some e) p ∧ z.msg ≠ []) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ Inv O c K G r.2 r'.1.2 r'.2) (·.1.2.forged = true)
      (pure ((act c p msg takes g f).1, { (act c p msg takes g f).2 with signs := signs (act c p msg takes g f).1 }))
      ((play c K.a.1 p N prog).serve (model c K) st) := by
  unfold play
  by_cases hp : Honest c p
  swap
  · rw [act_none (.inr hp), if_neg fun x => hp x.2, idle]; exact .ret ⟨rfl, I⟩
  have h := I.holds p hp
  cases hx : g.party p with
  | none =>
    have P := h.party
    rw [hx] at P
    rw [act_none (.inl hx), if_neg fun x => P.1 x.1, idle]; exact .ret ⟨rfl, I⟩
  | some x =>
    obtain ⟨e, x', l, N', s₁, run, Y, R⟩ := D x N st hx h
    rw [act_eq hp hx run, if_pos ⟨(h.tracks hx).1, hp⟩, serve_map]
    obtain ⟨b₁, b₂⟩ := B hp (h.tracks hx).2.2 e N' s₁ Y
    cases u : N'.forged with
    | true => exact .bad (leaves_map (b₂ u))
    | false =>
      obtain ⟨s₂, E, le, N₁, S, F, post⟩ := b₁ u
      unfold sem at E
      rw [E]
      refine .ret ⟨rfl, inv_after firm I hp hx R le S F same
        (taken e x x' N₁ N' s₁ hx R.tracks S.grows post) fun q z hz y => ?_⟩
      by_cases d : q = p
      · subst d; exact own e N₁ N' post z hz y
      · rw [other _ q d]; exact I.signs q z (((F.sub.2.2.2.1 q d).trans (S.others q d).1) ▸ hz) y
theorem matched_act' {f} {prog : Run α} (firm : Firm G) (D : Does O K G g p f prog) (I : Inv O c K G g N st) (msg takes) {A : Prop}
    {msg'} {Post : Except Abort α → Notes → Notes → Prop}
    (B : Honest c p → Sound p (N.party p) N.names st → At c K prog N st
      fun e N' s => ∃ N₁, Since c K p A msg' (Spent' g) N st N₁ s ∧ Faded p N₁ N' ∧ Post e N₁ N')
    (same : A → msg' = msg ∧ msg ≠ [])
    (taken : ∀ e x x' N₁ N' s, g.party p = some x → Tracks O K p x' N' s → Grows (N.party p) (N₁.party p) → Post e N₁ N' →
      ∀ t, Taken (N.party p) (N₁.party p) t → (N.party p).id t ∈ takes e.toBool x x')
    (own : ∀ e N₁ N', Post e N₁ N' → ∀ z ∈ (N'.party p).session, z.width ≠ 0 → z.msg = g.signs p ∧ z.msg ≠ []) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ Inv O c K G r.2 r'.1.2 r'.2) (·.1.2.forged = true) (pure (act c p msg takes g f))
      ((play c K.a.1 p N prog).serve (model c K) st) := by
  have := matched_act firm D I msg takes B same taken (fun _ => g.signs) rfl (fun _ _ _ => rfl) own
  rwa [← (act_fixed (c := c) (p := p) msg takes f).2.2.2.2] at this
/-- An attempt that E₁ took is in flight after the call. -/
theorem flying_of {e : Bool} {x x' N₁ N' s t} (T' : Tracks O K p x' N' s) (gr : Grows (N.party p) (N₁.party p))
    (h : e = true ∧ N' = N₁ ∧ Flying (N'.party p) t) : (N.party p).id t ∈ flying e x x' := by
  obtain ⟨rfl, rfl, u, hu, ht⟩ := h
  rw [flying, if_pos rfl, ← (gr.at t).2]
  refine mem_named T' ?_ (inFlight_of T' ⟨u, hu, ht⟩)
  cases o : (N'.party p).session with
  | none => simp [Note.steps, o] at hu
  | some z => exact ((T'.2.session z o).2.2.2.2 u (by simpa [Note.steps, o] using hu) t ht).1
theorem ran_of {x' N' s₁ e} {prog : Run α} (h : Holds O K G g N st p)
    (Y : sem (alone K) prog N st = pure ((e, N'), s₁)) (T : Tracks O K p x' N' s₁)
    (k : ∀ I, Plain (p, (g.approvals p).length) I → Pays false I → Forgets I → Keeps false I I prog) :
    Ran O K p x' (g.approvals p) N N' st s₁ := by
  have even := even_of (k _ (even_plain _ N) (even_pays _ N) (even_forgets _ N)) Y
  refine ⟨T, even.party p, alone_alike _ Y, ?_, h.approvals.2⟩
  have l := congrArg List.length h.approvals.1
  rw [h.approvals.1]
  refine List.ext_getElem? fun j => ?_
  by_cases d : j = (g.approvals p).length
  · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;> simp_all [even.approvals.2.1]
  · exact (even.approvals.2.2 j d).symm

variable [nunatak.Ext] (P : Called O K)
include P
theorem does_sign (roles) (ctx msg : Slice U8) (width : Usize) (short : msg.val.length < 2 ^ 29) : Does O K G g p (fun x => do
      let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
      ok (said (bytes ·.val) r, x, g.approvals p)) (sign O.mac p roles (bytes ctx.val) (bytes msg.val) width.val) := by
  intro x N st hx h
  obtain ⟨⟨r, x'⟩, run, -, -, e, N', s₁, Y, E, T, -⟩ :=
    WP.spec_imp_exists ((P p ⟨0, false⟩ x N st (h.tracks hx).2).sign roles ctx msg width short)
  exact ⟨e, x', _, N', s₁, by simp only [run, bind_tc_ok]; rw [← said_of E (f := (bytes ·.val)) fun _ _ => id]; rfl, Y,
    ran_of h Y T fun I a b _ => a.sign O.mac p b _ _ _ _⟩
theorem does_signing (reply : Slice U8) (short : reply.val.length < 2 ^ 40) : Does O K G g p (fun x => do
      let (r, x) ← nunatak.party.Party.impl.signing x reply
      ok (said (fun | .Send m => (false, bytes m.val) | .Signature σ => (true, bytes σ.val)) r, x, g.approvals p))
      (signing O.mac c p (bytes reply.val)) := by
  intro x N st hx h
  obtain ⟨⟨r, x'⟩, run, -, -, e, N', s₁, Y, E, T, -⟩ := WP.spec_imp_exists ((P p c x N st (h.tracks hx).2).signing reply short)
  refine ⟨e, x', _, N', s₁, ?_, Y, ran_of h Y T fun I a b d => a.signing O.mac c p b d _⟩
  simp only [run, bind_tc_ok]
  rw [← said_of E (f := fun | .Send m => (false, bytes m.val) | .Signature σ => (true, bytes σ.val))
    fun a b y => by cases a <;> exact y.symm]
  rfl
theorem does_abandon : Does O K G g p (fun x => do
      let x ← nunatak.party.Party.abandon x
      ok (.ok (), x, g.approvals p)) (abandon p) := by
  intro x N st hx h
  obtain ⟨x', run, -, -, e, N', s₁, Y, E, T, -⟩ := WP.spec_imp_exists (P p ⟨0, false⟩ x N st (h.tracks hx).2).abandon
  cases e <;> simp only [Gives] at E
  exact ⟨.ok (), x', _, _, _, by simp only [run, bind_tc_ok], Y, ran_of h Y T fun I a _ d => a.abandon p d⟩
theorem does_discard (roles) : Does O K G g p (fun x => do
      let x ← nunatak.party.Party.discard x roles
      ok (.ok (), x, g.approvals p)) (discard p roles) := by
  intro x N st hx h
  obtain ⟨x', run, -, -, e, N', s₁, Y, E, T, -⟩ := WP.spec_imp_exists ((P p ⟨0, false⟩ x N st (h.tracks hx).2).discard roles)
  cases e <;> simp only [Gives] at E
  exact ⟨.ok (), x', _, _, _, by simp only [run, bind_tc_ok], Y, ran_of h Y T fun I a _ d => a.discard p d roles⟩
/-- The note of discard before it forgets. -/
def cleared (roles : nunatak.Roles) (n : Note) : Note :=
  let n₁ := if ∃ w ∈ n.working, w.roles = roles then { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
  { n₁ with nonces := n₁.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }
omit [nunatak.Ext] P in
theorem cleared_facts (roles) (n : Note) : Grows n (cleared roles n) ∧ (cleared roles n).session = n.session ∧
    (cleared roles n).attempts = n.attempts := by
  have spend (n₁ : Note) : Grows n₁ { n₁ with
      nonces := n₁.nonces.map fun m => if m.roles = roles then { m with spent := true } else m } := by
    refine ⟨rfl, rfl, fun _ => id, fun t x => ?_, ?_⟩
    · simp only [Note.spent, List.getElem?_map] at x ⊢
      cases e : n₁.nonces[n₁.attempts[t]!.nonce]? with
      | none => rfl
      | some m => rw [e] at x; simp only [Option.map_some, Option.elim] at x ⊢; split; exacts [rfl, x]
    · simp only [List.map_map]; congr 1; funext m; simp only [Function.comp]; split <;> rfl
  unfold cleared
  dsimp only
  split
  · cases n.working.bind (·.drops)
    · exact ⟨Grows.trans (n := { n with working := none }) ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩ (spend _), rfl, rfl⟩
    · rename_i plan
      have w : Grows (dropPlan plan n) { dropPlan plan n with working := none } := ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩
      exact ⟨((grows_dropPlan plan n).trans w).trans (spend _), rfl, rfl⟩
  · exact ⟨spend n, rfl, rfl⟩
omit [nunatak.Ext] P in
theorem sem_discard (h : Host) (roles) (N : Notes) (st : MState) (ha : h (.inr (.abandon p)) st = pure ((), st.endSession p)) :
    sem h (discard p roles) N st = if ∃ s ∈ (N.party p).session, s.roles = roles then
      pure ((.ok (), ((N.upd p Note.finish).upd p (cleared roles)).upd p Note.forget), st.endSession p)
      else pure ((.ok (), (N.upd p (cleared roles)).upd p Note.forget), st) := by
  unfold Wire.discard
  rw [sem_bind_ok _ _ _ (sem_me ..)]
  dsimp only
  split
  · rw [sem_bind_ok _ _ _ (sem_endSession _ _ _ _ ha), sem_bind_ok _ _ _ (sem_change' ..), sem_change']
    simp only [upd_upd]; rfl
  · rw [sem_bind_ok _ _ _ (sem_change' ..), sem_change']
    simp only [upd_upd]; rfl
omit [nunatak.Ext] P in
theorem both_discard (S roles) : Both c K (discard p roles) (Start S N st (c := c) (K := K) (p := p)) fun _ N' s =>
    ∃ N₁, Since c K p False [] S N st N₁ s ∧ Faded p N₁ N' ∧
      ((N'.party p).session = none ∨ (N'.party p).session = (N.party p).session) ∧ ∀ t, ¬ Taken (N.party p) (N₁.party p) t := by
  refine Both.of_eq fun N₀ s₁ s₂ l i => ?_
  obtain ⟨rfl, rfl, snd, lk⟩ := i
  have last {M : Notes} {s} (a : Since c K p False [] S N₀ s₂ M s) (same : (M.party p).attempts = (N₀.party p).attempts) :
      Since c K p False [] S N₀ s₂ (M.upd p (cleared roles)) s ∧
        ∀ t, ¬ Taken (N₀.party p) ((M.upd p (cleared roles)).party p) t := by
    obtain ⟨g, e₁, e₂⟩ := cleared_facts roles (M.party p)
    refine ⟨a.notes g (fun t ⟨u, hu, ht⟩ => .inl ⟨u, by simpa only [Note.steps, e₁] using hu, ht⟩)
      fun z hz => a.links.shaped p z (e₁ ▸ hz), fun t w => ?_⟩
    have := w.2.2
    rw [upd_party, e₂, same, w.2.1] at this; cases this
  have forgot (M : Notes) : Faded p M (M.upd p Note.forget) := Forgot.faded (.inr rfl)
  by_cases e : ∃ s ∈ (N₀.party p).session, s.roles = roles
  · refine ⟨_, _, (sem_discard _ roles _ _ (alone_abandon K p)).trans (if_pos e),
      (sem_discard _ roles _ _ (model_abandon c K p)).trans (if_pos e), rfl, l.endSession p, fun _ => ?_⟩
    obtain ⟨a, b⟩ := last ((Since.start (A := False) (msg := []) p S lk).endSession snd) (by rw [upd_party, finish_attempts])
    exact ⟨_, a, forgot _, .inl (by rw [upd_party, forget_session, upd_party, (cleared_facts _ _).2.1, upd_party]; rfl), b⟩
  · refine ⟨_, _, (sem_discard _ roles _ _ (alone_abandon K p)).trans (if_neg e),
      (sem_discard _ roles _ _ (model_abandon c K p)).trans (if_neg e), rfl, l, fun _ => ?_⟩
    obtain ⟨a, b⟩ := last (Since.start (A := False) (msg := []) p S lk) rfl
    exact ⟨_, a, forgot _, .inr (by rw [upd_party, forget_session, upd_party, (cleared_facts _ _).2.1]), b⟩
theorem frame_runs {k y x} (hy : (g.approvals p)[k]? = some y) (incoming : Slice U8) (short : incoming.val.length < 2 ^ 40)
    (hx : g.party p = some x) (h : Holds O K G g N st p) : ∃ r x' y' e N' s₁,
      nunatak.party.Party.cosign_frame x y incoming = ok (r, x', y') ∧ said (bytes ·.val) r = e ∧
      sem (alone K) (cosignFrame O.mac c p k true (bytes y.formatted.val) y.roles (bytes incoming.val)) N st = pure ((e, N'), s₁) ∧
      Ran O K p x' ((g.approvals p).set k y') N N' st s₁ := by
  have T₀ := (h.tracks hx).2
  have a : (N.approvals p)[k]? = some ((bytes y.formatted.val, y.roles), y.released) := by rw [← h.approvals.1]; simp [hy]
  have b := h.approvals.2 y (List.mem_of_getElem? hy)
  have tr : Owns x y := ⟨(Std.Array.eq_iff _ _).2 (bytes_inj.1 (b.2.2.1.trans T₀.1.key.1.2.1.2.2.2.2.symm)), fun j hj ne =>
    have ne : (⟨j, hj⟩ : Party) ≠ p := fun e => ne ((congrArg Fin.val e).trans T₀.1.number.symm)
    (Std.Array.eq_iff _ _).2 (bytes_inj.1 ((b.2.2.2 _ ne).trans (T₀.1.pieces _ ne).2.symm))⟩
  obtain ⟨⟨r, x', y'⟩, run, -, -, same, e, N', s₁, Y, E, T, more⟩ :=
    WP.spec_imp_exists ((P p c x N st T₀).cosign k y incoming short b.1 a)
  rw [decide_eq_true tr] at Y
  have even := even_of (Plain.cosignFrame O.mac c p (even_pays _ N) k _ _ _ _ (even_plain _ N)) Y
  have same : y' = { y with released := y'.released } := same
  refine ⟨r, x', y', e, N', s₁, run, said_of E fun _ _ => id, Y, T, even.party p, alone_alike _ Y,
    List.ext_getElem? fun j => ?_, fun z hz => ?_⟩
  · have l := (List.getElem?_eq_some_iff.1 hy).1
    by_cases d : j = k
    · subst d; rw [more, same]; simp [l]
    · rw [even.approvals.2.2 j d, ← h.approvals.1]; simp [List.getElem?_set, Ne.symm d]
  · rcases List.mem_or_eq_of_mem_set hz with z | rfl
    exacts [h.approvals.2 _ z, by rw [same]; exact b]
theorem does_cosign {k y} (hy : (g.approvals p)[k]? = some y) (incoming : Slice U8) (short : incoming.val.length < 2 ^ 40) :
    Does O K G g p (fun x => do
      let (r, x, y) ← nunatak.party.Party.cosign x y incoming
      ok (said (bytes ·.val) r, x, (g.approvals p).set k y))
      (cosign O.mac c p k true (bytes y.formatted.val) y.roles (bytes incoming.val)) := by
  intro x N st hx h
  obtain ⟨r, x', y', e, N', s₁, run, E, Y, R⟩ := frame_runs (c := c) P hy incoming short hx h
  obtain ⟨x'', run', T⟩ := forget_runs P R.tracks
  refine ⟨e, x'', _, _, s₁, ?_, by unfold cosign; rw [sem_forgets, Y]; rfl, T,
    R.shrinks.upd (fun n => (forget_sub n).1) fun n m hm => ⟨m, (forget_sub n).2.1 m hm, rfl⟩, R.alike, R.approvals⟩
  have z : nunatak.party.Party.cosign x y incoming = ok (r, x'', y') := by
    rw [(P p c x N st (h.tracks hx).2).cosignForgets, run, bind_tc_ok]
    show (nunatak.party.Party.forget x' >>= _) = _
    rw [run', bind_tc_ok]
  simp only [z, bind_tc_ok, ← E]
  rfl
theorem answered_of {k y x e N₁ s₁ t} (hy : (g.approvals p)[k]? = some y) (incoming : Slice U8) (short : incoming.val.length < 2 ^ 40)
    (hx : g.party p = some x) (h : Holds O K G g N st p) (gr : Grows (N.party p) (N₁.party p))
    (Y : sem (alone K) (cosignFrame O.mac c p k true (bytes y.formatted.val) y.roles (bytes incoming.val)) N st = pure ((e, N₁), s₁))
    (w : Taken (N.party p) (N₁.party p) t) : (N.party p).id t ∈ answered x y incoming := by
  obtain ⟨r, x', y', e', N', s', run, -, Y', R⟩ := frame_runs (c := c) P hy incoming short hx h
  cases pure_inj.1 (Y.symm.trans Y')
  have T := (h.tracks hx).2
  have l : (N₁.party p).attempts.length = (N.party p).attempts.length := by simpa using congrArg List.length gr.attempts
  simp only [answered, run, value_ok, Option.elim]
  exact mem_named T w.1 ⟨(used_iff R.tracks (l ▸ w.1)).2 w.2.2, by rw [used_iff T w.1, w.2.1]; simp⟩

omit P in
theorem steps_sign (roles ctx msg width) (short : ¬ 2 ^ 29 ≤ msg.val.length) : steps c (.sign p roles ctx msg width) g =
    let r := act c p (formatted (bytes ctx.val) (bytes msg.val)) flying g fun x => do
      let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
      ok (said (bytes ·.val) r, x, g.approvals p)
    (r.1, { r.2 with signs := match r.1 with
      | some (.ok _) => update g.signs p (formatted (bytes ctx.val) (bytes msg.val))
      | _ => g.signs }) := by
  simp only [steps, if_neg short]
  have a := (act_fixed (c := c) (g := g) (p := p) (formatted (bytes ctx.val) (bytes msg.val)) flying fun x => do
    let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
    ok (said (bytes ·.val) r, x, g.approvals p)).2.2.2.2
  revert a
  generalize act c p _ _ g _ = r
  rcases r with ⟨_ | _ | _, r⟩ <;> intro a
  exacts [by rw [← a], by rw [← a], rfl]
omit P in
/-- A call of signing changes no name, link, record or finished batch of the game. -/
theorem steps_fixed (m : Step) : let g' := (steps c m g).2
    g'.names = g.names ∧ g'.link = g.link ∧ g'.records = g.records ∧ g'.kept = g.kept := by
  have a {α : Type} {p msg takes} {f : _ → Result (Except Abort α × _)} := act_fixed (c := c) (g := g) (p := p) msg takes f
  cases m <;> simp only [steps] <;> repeat' split
  all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩
/-- **The calls of signing**, for any outside calls, values O and property G of the records. -/
theorem steps_all (firm : Firm G) (m : Step) : StepMatched O c K G m ∧ StepSafe O c K G m := by
  cases m with
  | approve p roles ctx msg =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩ <;> simp only [steps, relayStep] <;> split
    · exact .ret ⟨rfl, I⟩
    · have := matched_stays (stays_approve (p := p) P roles ctx msg (by omega)) (fun _ => id) I
      rwa [(I.holds _ (exists_honest c).choose_spec).kept_eq] at this
    · exact S
    · exact safe_stays (stays_approve P roles ctx msg (by omega)) (fun _ => id) S
  | sign p roles ctx msg width =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩
    · by_cases short : 2 ^ 29 ≤ msg.val.length
      · simp only [steps, relayStep, if_pos short]; exact .ret ⟨rfl, I⟩
      rw [steps_sign _ _ _ _ short]
      simp only [relayStep, if_neg short]
      refine matched_act firm (does_sign P roles ctx msg width (by omega)) I _ _
        (fun hp => (both_sign _ N st O.mac hp roles _ _ _ (by simpa using short)).faded I.links) (fun _ => ⟨rfl, by simp [formatted]⟩)
        (fun _ _ _ _ _ _ _ T' gr post t w => flying_of T' gr (post.1 t w))
        (fun r => match r with | some (.ok _) => update g.signs p _ | _ => g.signs) rfl (fun r q d => ?_) fun r _ N' post z hz y => ?_
      · split; exacts [update_of_ne d _ _, rfl]
      · cases r with
        | ok => rw [post.2 z hz]; simp [formatted]
        | error =>
          rcases post.2 with post | post
          · rw [post] at hz; cases hz
          · exact I.signs p z (post ▸ hz) y
    · by_cases short : 2 ^ 29 ≤ msg.val.length
      · simp only [steps, if_pos short]; exact S
      rw [steps_sign _ _ _ _ short]
      have := safe_act firm (does_sign (g := g) (p := p) P roles ctx msg width (by omega)) S
        (formatted (bytes ctx.val) (bytes msg.val)) flying
      exact ⟨this.1, fun q hq => (this.2 q hq).imp fun _ => Exists.imp fun _ h =>
        ⟨h.names, h.kept, h.ground, h.near, h.roles, h.approvals, h.party, h.known, h.pristine⟩⟩
  | signing p reply =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩ <;> by_cases short : 2 ^ 40 ≤ reply.val.length
    · simp only [steps, relayStep, if_pos short]; exact .ret ⟨rfl, I⟩
    · simp only [steps, relayStep, if_neg short]
      refine matched_act' firm (does_signing P reply (by omega)) I _ _ (fun hp => (both_signing _ N st O.mac hp _).faded I.links)
        (fun ⟨z, hz, y⟩ => ?_) (fun _ _ _ _ _ _ _ T' gr post t w => flying_of T' gr (post.1 t w)) fun _ _ N' post z hz y => ?_
      · obtain ⟨a, b⟩ := I.signs p z hz y
        rw [Option.mem_def.1 hz]; exact ⟨a, a ▸ b⟩
      · obtain ⟨z₀, h₀, a, b⟩ := post.2 z hz
        rw [a]; exact I.signs p z₀ h₀ (b ▸ y)
    · simp only [steps, if_pos short]; exact S
    · simp only [steps, if_neg short]; exact safe_act firm (does_signing (c := c) P reply (by omega)) S _ _
  | cosign p k incoming =>
    refine ⟨fun g N st I => ?_, fun g S => ?_⟩
    · have ap : (N.approvals p)[k]? = ((g.approvals p)[k]?).map fun y => ((bytes y.formatted.val, y.roles), y.released) := by
        by_cases hp : Honest c p
        · rw [← (I.holds p hp).approvals.1, List.getElem?_map]
        · simp [(I.corrupt p hp).2]
      simp only [steps, relayStep, ap]
      cases hy : (g.approvals p)[k]? with
      | none => exact .ret ⟨rfl, I⟩
      | some y =>
        dsimp only [Option.map_some]
        by_cases short : 2 ^ 40 ≤ incoming.val.length
        · simp only [if_pos short]; exact .ret ⟨rfl, I⟩
        simp only [if_neg short]
        have hp : Honest c p := by by_contra x; simp [(I.corrupt p x).2.2] at hy
        have b := (I.holds p hp).approvals.2 y (List.mem_of_getElem? hy)
        refine matched_act' (A := True) (Post := fun e N₁ N' => (∀ z ∈ (N₁.party p).session, z.width = 0 ∨
            ∃ z₀ ∈ (N.party p).session, z.msg = z₀.msg ∧ z.width = z₀.width) ∧ N' = N₁.upd p Note.forget ∧ ∃ s₁, sem (alone K)
            (cosignFrame O.mac c p k true (bytes y.formatted.val) y.roles (bytes incoming.val)) N st = pure ((e, N₁), s₁))
          firm (does_cosign P hy incoming (by omega)) I _ _ (fun hp s e N' s₁ E => ?_)
          (fun _ => ⟨rfl, fun x => b.2.1 (by simpa [bytes] using x)⟩)
          (fun _ _ _ _ _ _ hx _ gr post t w => answered_of P hy incoming (by omega) hx (I.holds p hp) gr post.2.2.choose_spec w)
          fun _ _ N' post z hz y => ?_
        · have := ((both_cosignFrame _ N st O.mac hp k true _ y.roles (bytes incoming.val) (by simpa using b.1)).at I.links s).forgets
            (p := p) e N' s₁ E
          exact ⟨fun u => (this.1 u).imp fun _ x => ⟨x.1, x.2.1, x.2.2.imp fun _ v => ⟨v.1.1, Forgot.faded (.inr v.2.1), v.1.2, v.2⟩⟩, this.2⟩
        · rw [post.2.1, upd_party, (forget_sub _).2.2.1] at hz
          obtain ⟨z₀, h₀, a, b⟩ := (post.1 z hz).resolve_left y
          rw [a]; exact I.signs p z₀ h₀ (b ▸ y)
    · simp only [steps]
      cases hy : (g.approvals p)[k]? with
      | none => exact S
      | some y =>
        by_cases short : 2 ^ 40 ≤ incoming.val.length
        · simp only [if_pos short]; exact S
        · simp only [if_neg short]; exact safe_act firm (does_cosign (c := c) P hy incoming (by omega)) S _ _
  | abandon p =>
    refine ⟨fun g N st I => ?_, fun g S => safe_act firm (does_abandon P) S _ _⟩
    refine matched_act' (A := False) (msg' := []) (Post := fun _ N₁ N' => (N'.party p).session = none ∧
      ∀ t, ¬ Taken (N.party p) (N₁.party p) t) firm (does_abandon P) I [] (fun _ _ _ => [])
      (fun _ => (both_abandon _ N st).faded I.links) False.elim (fun _ _ _ _ _ _ _ _ _ post t w => absurd w (post.2 t)) fun _ _ N' post z hz => ?_
    rw [post.1] at hz; cases hz
  | discard p roles =>
    refine ⟨fun g N st I => ?_, fun g S => safe_act firm (does_discard P roles) S _ _⟩
    refine matched_act' (A := False) (msg' := []) (Post := fun _ N₁ N' =>
      ((N'.party p).session = none ∨ (N'.party p).session = (N.party p).session) ∧
      ∀ t, ¬ Taken (N.party p) (N₁.party p) t) firm (does_discard P roles) I [] (fun _ _ _ => [])
      (fun _ => (both_discard _ roles).at I.links) False.elim (fun _ _ _ _ _ _ _ _ _ post t w => absurd w (post.2 t))
      fun _ _ N' post z hz => ?_
    rcases post.1 with e | e
    · rw [e] at hz; cases hz
    · exact I.signs p z (e ▸ hz)

end Refine.Nunatak.Code
