import Refine.Nunatak.Proof.Game.Act
/-! # The moves that leave the model's state alone -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {O : Oracles} {c : Corruption} {K : Keys} {G : MState → Prop} {g : State} {N N' : Notes} {st : MState} {p q : Party}
  {α : Type} {x x' : nunatak.party.Party} {l : List nunatak.party.Approval} {κ : List (Bytes × Party)}
theorem Tracks.notes (T : Tracks O K q x N st) (a : N'.party q = N.party q) (names : N'.names = N.names)
    (link : N'.link = N.link) : Tracks O K q x N' st :=
  (Frame.refl (q + 1) st).tracks ((by decide : ∀ a : Fin 3, a ≠ a + 1) q) T a names link
/-- The batch in work is set or cleared. -/
theorem Tracks.work (h : Tracks O K p x N st) (y : Option nunatak.party.Preparing) :
    Tracks O K p { x with preparing := y } (N.upd p ({ · with working := y.map workOf })) st := by
  obtain ⟨m, s⟩ := h
  refine ⟨⟨m.number, m.pieces, m.key, by rw [upd_party]; exact ⟨m.marks.1, m.marks.2.1, rfl⟩, m.batches, m.nonces, ?_, ?_⟩, ?_⟩
  · rw [upd_party]; exact m.attempts
  · have := m.session
    rw [upd_party]
    split at this
    · rename_i a b c d
      simp only [c, d]
      exact ⟨this.notes, this.key, this.batches, by rw [upd_party]; exact this.steps⟩
    · rename_i c d; simp [c, d]
    · exact this.elim
  · rw [upd_party]; exact ⟨s.names, s.apart, s.counts, s.nonces, s.attempts, s.session, s.live⟩
theorem Holds.notes (h : Holds O K G g N st q) (a : N'.party q = N.party q) (b : N'.approvals q = N.approvals q)
    (names : N'.names = N.names) (link : N'.link = N.link) (kept : N'.kept = N.kept) : Holds O K G g N' st q := by
  refine ⟨⟨names.trans h.names.1, link.trans h.names.2⟩, kept.trans h.kept, h.ground, h.near, h.roles, b ▸ h.approvals, ?_,
    a ▸ h.known, h.pristine⟩
  have w := h.party
  revert w
  cases g.party q <;> intro w
  · exact a ▸ w
  · exact ⟨w.1, Tracks.notes w.2 a names link⟩
/-- More batches count as finished. -/
theorem Holds.kept_more (h : Holds O K G g N st q) (more : ∀ y ∈ g.kept, y ∈ κ) :
    Holds O K G { g with kept := κ } { N with kept := κ } st q := by
  refine ⟨h.names, rfl, h.ground, h.near, h.roles, h.approvals, ?_, ⟨fun b hb => more _ (h.known.1 b hb),
    fun m hm => more _ (h.known.2 m hm)⟩, fun id d => h.pristine id fun y => d (more _ y)⟩
  have w := h.party
  show match g.party q with | none => _ | some x => _
  revert w
  cases g.party q <;> intro w
  · exact w
  · exact ⟨w.1, Tracks.notes w.2 rfl rfl rfl⟩
theorem Inv.kept_more (I : Inv O c K G g N st) (more : ∀ y ∈ g.kept, y ∈ κ) :
    Inv O c K G { g with kept := κ } { N with kept := κ } st :=
  ⟨I.whole, fun q hq => (I.holds q hq).kept_more more, I.corrupt, ⟨I.links.ids, I.links.sealed, I.links.shaped, I.links.log⟩,
    I.took, I.signs⟩
theorem Holds.after (h : Holds O K G g N st p) (hx : g.party p = some x) (T : Tracks O K p x' N' st)
    (names : N'.names = N.names) (link : N'.link = N.link) (kept : N'.kept = N.kept) (ap : Approved K p l (N'.approvals p))
    (known : (∀ b ∈ (N'.party p).batches, (b.1, p) ∈ g.kept) ∧ ∀ m ∈ (N'.party p).nonces, (m.id.1, p) ∈ g.kept) :
    Holds O K G (after g p [] [] x x' l g.signs) N' st p := by
  refine ⟨⟨names.trans h.names.1, link.trans h.names.2⟩, kept.trans h.kept, h.ground, h.near, h.roles,
    by simpa [Code.after] using ap, ?_, known, h.pristine⟩
  simp only [Code.after, update_self]; exact ⟨(h.tracks hx).1, T⟩
/-- The notes change for p alone, and its session stays. -/
structure Quiet (p : Party) (N N' : Notes) : Prop where
  others : ∀ q ≠ p, N'.party q = N.party q ∧ N'.approvals q = N.approvals q
  fixed : N'.names = N.names ∧ N'.link = N.link ∧ N'.sealed = N.sealed ∧ N'.kept = N.kept
  session : (N'.party p).session = (N.party p).session
  ids : (N.party p).session ≠ none → ∀ t < (N.party p).attempts.length, (N'.party p).id t = (N.party p).id t
/-- The call f of p is the program prog, which asks nothing, once the batches κ count as finished. -/
def Stays (O : Oracles) (K : Keys) (G : MState → Prop) (g : State) (p : Party) (κ : List (Bytes × Party))
    (f : nunatak.party.Party → Result (Except Abort α × nunatak.party.Party × List nunatak.party.Approval))
    (prog : Notes → Run α) : Prop :=
  ∀ x N st, g.party p = some x → Holds O K G g N st p → ∃ e x' l N', f x = ok (e, x', l) ∧
    (prog N).run.run { N with kept := κ } = pure (e, N') ∧
    Holds O K G (after { g with kept := κ } p [] [] x x' l g.signs) N' st p ∧ Quiet p { N with kept := κ } N'
theorem safe_stays {f} {prog : Notes → Run α} (D : Stays O K G g p κ f prog) (more : ∀ y ∈ g.kept, y ∈ κ) (S : Sane O c K G g) :
    Sane O c K G (act c p [] (fun _ _ _ => []) { g with kept := κ } f).2 := by
  have S' : Sane O c K G { g with kept := κ } := ⟨S.1, fun q hq => let ⟨_, st, h⟩ := S.2 q hq; ⟨_, st, h.kept_more more⟩⟩
  by_cases hp : Honest c p
  swap; rw [act_none (.inr hp)]; exact S'
  cases hx : g.party p with
  | none => rw [act_none (.inl (by exact hx))]; exact S'
  | some x =>
    obtain ⟨N, st, h⟩ := S.2 p hp
    obtain ⟨e, x', l, N', run, -, h', -⟩ := D x N st hx h
    rw [act_eq hp (by exact hx) run]
    refine ⟨S.1, fun q hq => ?_⟩
    by_cases d : q = p
    · subst d; exact ⟨N', st, h'⟩
    · obtain ⟨N₁, st₁, h₁⟩ := S'.2 q hq
      exact ⟨N₁, st₁, h₁.other d⟩
theorem inv_quiet (I : Inv O c K G g N st) (hp : Honest c p) (hx : g.party p = some x)
    (h' : Holds O K G (after g p [] [] x x' l g.signs) N' st p) (Q : Quiet p N N') :
    Inv O c K G (after g p [] [] x x' l g.signs) N' st := by
  have T := ((I.holds p hp).tracks hx).2
  have ses (q) : (N'.party q).session = (N.party q).session := by
    by_cases d : q = p
    exacts [d ▸ Q.session, by rw [(Q.others q d).1]]
  refine ⟨I.whole, fun q hq => ?_, fun q hq => ?_, ⟨Q.fixed.1 ▸ I.links.ids, by rw [Q.fixed.1, Q.fixed.2.2.1]; exact I.links.sealed,
    fun q z hz => ?_, I.links.log.moves (.refl st) (fun j i s => ?_) (more := []) rfl fun _ y => by cases y⟩,
    fun j r f i m hi e => List.mem_append_right _ (I.took j r f i m hi e), fun q z hz => I.signs q z (ses q ▸ hz)⟩
  · by_cases d : q = p
    · exact d ▸ h'
    · exact ((I.holds q hq).other d).notes (Q.others q d).1 (Q.others q d).2 Q.fixed.1 Q.fixed.2.1 Q.fixed.2.2.2
  · have d : q ≠ p := by rintro rfl; exact hq hp
    rw [(Q.others q d).1, (Q.others q d).2]
    simpa [after, d] using I.corrupt q hq
  · rw [ses] at hz
    refine ⟨(I.links.shaped q z hz).1, fun u hu t ht => ?_⟩
    have := (I.links.shaped q z hz).2 u hu t ht
    by_cases d : q = p
    · subst d; rwa [Q.ids (by rw [Option.mem_def.1 hz]; simp) t ((T.2.session z hz).2.2.2.2 u hu t ht).1]
    · rwa [(Q.others q d).1]
  · obtain ⟨r, f, s⟩ := s
    exact ⟨r, f, List.mem_append_right _ s⟩
theorem matched_stays {f} {prog : Notes → Run α} (D : Stays O K G g p κ f prog) (more : ∀ y ∈ g.kept, y ∈ κ)
    (I : Inv O c K G g N st) : Sim (fun r r' => r.1 = r'.1.1 ∧ Inv O c K G r.2 r'.1.2 r'.2) (·.1.2.forged = true)
      (pure (act c p [] (fun _ _ _ => []) { g with kept := κ } f))
      ((play c K.a.1 p { N with kept := κ } (prog N)).serve (model c K) st) := by
  unfold play
  have I' := I.kept_more more
  by_cases hp : Honest c p
  swap; rw [act_none (.inr hp), if_neg fun y => hp y.2]; exact .ret ⟨rfl, I'⟩
  have h := I.holds p hp
  cases hx : g.party p with
  | none =>
    have w := h.party
    rw [hx] at w
    rw [act_none (.inl (by exact hx)), if_neg fun y => w.1 y.1]; exact .ret ⟨rfl, I'⟩
  | some x =>
    obtain ⟨e, x', l, N', run, E, h', Q⟩ := D x N st hx h
    rw [act_eq hp (by exact hx) run, if_pos ⟨(h.tracks hx).1, hp⟩, E]
    exact .ret ⟨rfl, inv_quiet I' hp hx h' Q⟩

theorem said_of {β γ : Type} {r : core.result.Result β Abort} {e : Except Abort γ} {f : β → γ} {rel : β → γ → Prop}
    (h : Gives r e rel) (hf : ∀ a b, rel a b → f a = b) : said f r = e := by
  cases r <;> cases e <;> simp only [Gives] at h
  exacts [congrArg _ (hf _ _ h), congrArg _ h]
theorem dropPlan_ids (plan) (n : Note) : ∀ m' ∈ (dropPlan plan n).nonces, ∃ m ∈ n.nonces, m.id = m'.id := fun _ hm =>
  List.mem_map.1 ((mild_dropPlan plan n).2.2 ▸ List.mem_map_of_mem (f := NonceNote.id) hm)
/-- A change of p's note, and then the party forgets. -/
theorem quiet_forget {f : Note → Note} (a : (f (N.party p)).session = (N.party p).session)
    (b : ∀ t < (N.party p).attempts.length, (f (N.party p)).id t = (N.party p).id t) :
    Quiet p N (N.upd p fun n => (f n).forget) :=
  ⟨fun q d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by rw [upd_party, (forget_sub _).2.2.1]; exact a,
    fun y t ht => by rw [upd_party, (forget_sub _).2.2.2 (a ▸ y)]; exact b t ht⟩
variable [nunatak.Ext] (P : Called O K)
include P
theorem forget_runs (T : Tracks O K p x N st) :
    ∃ x', nunatak.party.Party.forget x = ok x' ∧ Tracks O K p x' (N.upd p Note.forget) st := by
  obtain ⟨x', run, -, -, e, N', s₁, Y, -, T', -⟩ := WP.spec_imp_exists (P p ⟨0, false⟩ x N st T).forget
  rw [yields_iff, sem_change', pure_inj] at Y
  cases Y
  exact ⟨x', run, T'⟩
theorem drop_runs (plan) (T : Tracks O K p x N st) : ∃ x₁ x', nunatak.party.Party.drop_plan x plan = ok x₁ ∧
    nunatak.party.Party.forget x₁ = ok x' ∧ Tracks O K p x' (N.upd p fun n => (dropPlan plan n).forget) st := by
  obtain ⟨x₁, run, -, -, e, N', s₁, Y, -, T', -⟩ := WP.spec_imp_exists ((P p ⟨0, false⟩ x N st T).drop plan)
  rw [yields_iff, sem_change', pure_inj] at Y
  cases Y
  obtain ⟨x', run', T''⟩ := forget_runs P T'
  exact ⟨x₁, x', run, run', by rwa [upd_upd] at T''⟩
omit [nunatak.Ext] P in
theorem Holds.known_drop (h : Holds O K G g N st p) (plan) : let n := (dropPlan plan { N.party p with working := none }).forget
    (∀ b ∈ n.batches, (b.1, p) ∈ g.kept) ∧ ∀ m ∈ n.nonces, (m.id.1, p) ∈ g.kept :=
  ⟨fun b hb => h.known.1 b ((forget_sub (dropPlan plan { N.party p with working := none })).1 b hb), fun m hm => by
    obtain ⟨m₀, a, e⟩ := dropPlan_ids plan _ m ((forget_sub _).2.1 m hm); exact e ▸ h.known.2 m₀ a⟩
omit [nunatak.Ext] P in
theorem Holds.kept_eq (h : Holds O K G g N st p) : { N with kept := g.kept } = N := by rw [← h.kept]
theorem stays_drop (plan) : Stays O K G g p g.kept (fun x => do
      let x ← nunatak.party.Party.drop_plan { x with preparing := none } plan
      let x ← nunatak.party.Party.forget x
      ok (.ok (), x, g.approvals p)) fun _ => change p fun n => (dropPlan plan { n with working := none }).forget := by
  intro x N st hx h
  obtain ⟨x₁, x', run, run', T⟩ := drop_runs P plan (Tracks.work (h.tracks hx).2 none)
  rw [upd_upd] at T
  rw [h.kept_eq]
  exact ⟨_, x', _, N.upd p fun n => (dropPlan plan { n with working := none }).forget, by simp only [run, run', bind_tc_ok], rfl,
    h.after hx T rfl rfl rfl h.approvals (by rw [upd_party]; exact h.known_drop plan), quiet_forget rfl fun _ _ => rfl⟩
omit [nunatak.Ext] P in
theorem stays_work (y) : Stays O K G g p g.kept (fun x => ok (.ok (), { x with preparing := y }, g.approvals p))
    fun _ => change p ({ · with working := y.map workOf }) := by
  intro x N st hx h
  rw [h.kept_eq]
  exact ⟨_, _, _, N.upd p ({ · with working := y.map workOf }), rfl, rfl, h.after hx (Tracks.work (h.tracks hx).2 y) rfl rfl rfl h.approvals (by rw [upd_party]; exact h.known),
    fun q d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by rw [upd_party], fun _ _ _ => by rw [upd_party]; rfl⟩
theorem stays_approve (roles) (ctx msg : Slice U8) (short : msg.val.length < 2 ^ 29) : Stays O K G g p g.kept (fun x => do
      let r ← nunatak.party.Party.approve x roles ctx msg
      ok (said (fun _ => ()) r, x, g.approvals p ++ match r with | .Ok y => [y] | .Err _ => [])) (fun N => do
      if ¬ Valid roles ∨ roles.second.val ≠ p ∨ 255 < ctx.val.length then throw .Malformed
      let l := N.approvals p ++ [((formatted (bytes ctx.val) (bytes msg.val), roles), false)]
      modify fun N => { N with approvals := update N.approvals p l }) := by
  intro x N st hx h
  have T := (h.tracks hx).2
  obtain ⟨r, run, E⟩ := WP.spec_imp_exists ((P p ⟨0, false⟩ x N st T).approve roles ctx msg short)
  rw [h.kept_eq]
  by_cases long : ¬ Valid roles ∨ roles.second.val ≠ p ∨ 255 < ctx.val.length
  · rw [if_neg fun y => long.elim (· y.1) fun z => z.elim (· y.2.1) (by omega)] at E
    cases r <;> simp only [Gives] at E
    subst E
    exact ⟨.error .Malformed, x, g.approvals p, N, by simp only [run, bind_tc_ok, List.append_nil]; rfl,
      by simp only [if_pos long]; rfl, h.after hx T rfl rfl rfl h.approvals h.known,
      fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩
  · rw [if_pos ⟨by_contra fun y => long (.inl y), by_contra fun y => long (.inr (.inl y)),
      by by_contra y; exact long (.inr (.inr (by omega)))⟩] at E
    cases r <;> simp only [Gives] at E
    rename_i y
    have len : y.formatted.val.length = ctx.val.length + msg.val.length + 2 := by
      have := congrArg List.length E.1; simp [formatted] at this; omega
    have few : ctx.val.length ≤ 255 := by by_contra z; exact long (.inr (.inr (by omega)))
    refine ⟨.ok (), x, g.approvals p ++ [y], { N with
      approvals := update N.approvals p (N.approvals p ++ [((formatted (bytes ctx.val) (bytes msg.val), roles), false)]) },
      by simp only [run, bind_tc_ok]; rfl, by simp only [if_neg long]; rfl,
      h.after hx (Tracks.notes T rfl rfl rfl) rfl rfl rfl ⟨by simp [← h.approvals.1, E.1, E.2.1, E.2.2.2.1], fun z hz => ?_⟩ h.known,
      fun q d => ⟨rfl, update_of_ne d _ _⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact h.approvals.2 z hz
    · obtain rfl : z = y := by simpa using hz
      exact ⟨by omega, List.ne_nil_of_length_pos (by omega), E.2.2.1 ▸ T.1.key.1.2.1.2.2.2.2,
        fun J ne => E.2.2.2.2 ▸ (T.1.pieces J ne).2⟩

end Refine.Nunatak.Code
