import Refine.Nunatak.Proof.Game.Hold
/-! # A call of a party as a move of the game -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

theorem value_ok {α : Type} (a : α) : value (ok a) = some a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  rw [value, dif_pos h]
  exact congrArg some (by simpa using h.choose_spec.symm)
variable {c : Corruption} {K : Keys} {G : MState → Prop} {g : State} {N N' N₁ : Notes} {st s₁ s₂ : MState} {p : Party}
  {x x' : nunatak.party.Party} {O : Oracles} {t : ℕ}
theorem nameOf_eq (T : Tracks O K p x N st) (ht : t < x.attempts.val.length) : nameOf x t = some ((N.party p).id t) := by
  obtain ⟨b, hb, -⟩ := T.1.attempts t _ (List.getElem?_eq_getElem ht)
  have m : Marks x (N.party p) := T.1.marks
  have e : (N.party p).batches = _ := (congrArg (·.1) m.1).symm
  simp [nameOf, Note.id, m.get (List.getElem?_eq_getElem ht), ht, e, marks, Option.mem_def.1 hb]
theorem used_iff (T : Tracks O K p x N st) (ht : t < (N.party p).attempts.length) :
    Used x t ↔ (N.party p).attempts[t]!.used = true := by
  have m : Marks x (N.party p) := T.1.marks
  have ht := m.length.1 ▸ ht
  rw [m.get (List.getElem?_eq_getElem ht)]; simp [Used, ht]
theorem Grows.at {n₀ n : Note} (h : Grows n₀ n) (t : ℕ) : n.attempts[t]!.nonce = n₀.attempts[t]!.nonce ∧ n.id t = n₀.id t := by
  have := congrArg (·[t]?) h.attempts
  simp only [List.getElem?_map] at this
  have e : n.attempts[t]!.batch = n₀.attempts[t]!.batch ∧ n.attempts[t]!.number = n₀.attempts[t]!.number ∧
      n.attempts[t]!.nonce = n₀.attempts[t]!.nonce := by
    simp only [List.getElem!_eq_getElem?_getD]
    cases a : n.attempts[t]? <;> cases b : n₀.attempts[t]? <;> simp_all
  exact ⟨e.2.2, by simp only [Note.id, e.1, e.2.1, h.batches]⟩
/-- A nonce that the notes show spent before the party forgets is spent or gone in the party. -/
theorem spent_of (T : Tracks O K p x N st) (T' : Tracks O K p x' N' s₂) (ht : t < x.attempts.val.length)
    (gr : Grows (N.party p) (N₁.party p)) (f : Faded p N₁ N') (h : (N₁.party p).spent t = true) : Spent x x' t := by
  have m : Marks x (N.party p) := T.1.marks
  obtain ⟨a, r, k, i, P⟩ := T.2.placed (m.length.1 ▸ ht)
  have e : (N.party p).nonces = _ := (congrArg (·.2.1) m.1).symm
  have y := P.note
  have ids := congrArg (·[(N.party p).attempts[t]!.nonce]?) gr.ids
  simp only [List.getElem?_map, y, Option.map_some, Option.map_eq_some_iff] at ids
  obtain ⟨a₁, h₁, e₁⟩ := ids
  simp only [Note.spent, (gr.at t).1, h₁, Option.elim] at h
  rw [m.get (List.getElem?_eq_getElem ht), e] at y
  simp only [marks, List.getElem?_map, Option.map_eq_some_iff] at y
  obtain ⟨b, hb, rfl⟩ := y
  refine ⟨_, List.getElem?_eq_getElem ht, b, hb, fun n' hn same => ?_⟩
  obtain ⟨m₁, mem, i₁, s₁⟩ := f.sub.2.2.2.2 ⟨oldName n'.name, n'.roles, n'.spent, n'.busy⟩ (by
    rw [← show _ = (N'.party p).nonces from congrArg (·.2.1) T'.1.marks.1]; exact List.mem_map_of_mem hn)
  have := List.inj_on_of_nodup_map (gr.ids ▸ T.2.apart.2.1) mem (List.mem_of_getElem? h₁) (by rw [e₁, i₁, same])
  exact s₁ (this ▸ h)
theorem inFlight_of (T : Tracks O K p x N st) (h : Flying (N.party p) t) : InFlight x t := by
  obtain ⟨u, hu, e⟩ := h
  have s := T.1.session
  split at s
  · rename_i y z hy hz
    simp only [Note.steps, hz, Option.elim] at hu
    obtain ⟨a, la, rfl⟩ := List.getElem_of_mem hu
    have r := (List.forall₂_iff_get.1 s.steps).2 a (s.steps.length_eq ▸ la) la
    refine ⟨y, hy, _, List.get_mem _ ⟨a, s.steps.length_eq ▸ la⟩, ?_⟩
    have := StepRel.attempt (p := p) (N := N) (x := x) r
    revert this
    generalize y.steps.val.get _ = v
    intro this
    simp only [List.get_eq_getElem, e] at this
    cases v <;> simp_all [Step.attempt]
  · rename_i hz; simp [Note.steps, hz] at hu
  · exact s.elim
theorem mem_named (T : Tracks O K p x N st) {P : ℕ → Prop} (ht : t < (N.party p).attempts.length) (y : P t) :
    (N.party p).id t ∈ named x P := by
  have len : x.attempts.val.length = (N.party p).attempts.length := (show Marks x _ from T.1.marks).length.1.symm
  exact List.mem_filterMap.2 ⟨t, List.mem_filter.2 ⟨List.mem_range.2 (len ▸ ht), by simpa using y⟩, nameOf_eq T (len ▸ ht)⟩
theorem exists_honest (c : Corruption) : ∃ p, Honest c p :=
  ⟨c.party + 1, fun h => absurd h.2 ((by decide : ∀ a : Fin 3, a ≠ a + 1) _)⟩
/-- The state after a call that returns and takes the attempts tk. -/
def after (g : State) (p : Party) (msg : Bytes) (tk : List Name) (x x' : nunatak.party.Party) (l : List nunatak.party.Approval)
    (signs : Party → Bytes) : State :=
  { g with
    party := update g.party p (some x'), approvals := update g.approvals p l, signs := signs
    took := tk.map (·, p, msg) ++ g.took,
    spent := (named x fun t => (InFlight x t ∨ ∃ id ∈ nameOf x t, id ∈ tk) ∧ Spent x x' t ∧ msg ≠ []).map (·, p) ++ g.spent }
theorem act_eq {α : Type} {msg takes f} {e : Except Abort α} {l} (hp : Honest c p) (hx : g.party p = some x)
    (run : f x = ok (e, x', l)) : act c p msg takes g f = (some e, after g p msg (takes e.toBool x x') x x' l g.signs) := by
  simp only [act, hx, if_neg hp, run, value_ok]; rfl
theorem act_none {α : Type} {msg takes} {f : _ → Result (Except Abort α × _)} (h : g.party p = none ∨ ¬ Honest c p) :
    act c p msg takes g f = (none, g) := by
  unfold act
  split
  · rfl
  · rename_i e; rw [if_pos (not_not.1 (h.resolve_left (by simp [e])))]
/-- A call changes no name, link, record or finished batch of the game. -/
theorem act_fixed {α : Type} (msg takes) (f : _ → Result (Except Abort α × _)) : let g' := (act c p msg takes g f).2
    g'.names = g.names ∧ g'.link = g.link ∧ g'.records = g.records ∧ g'.kept = g.kept ∧ g'.signs = g.signs := by
  unfold act; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Holds.other {q msg tk l signs} (h : Holds O K G g N st q) (d : q ≠ p) :
    Holds O K G (after g p msg tk x x' l signs) N st q :=
  ⟨h.names, h.kept, h.ground, h.near, h.roles, by simpa [after, d] using h.approvals, by simpa [after, d] using h.party,
    h.known, h.pristine⟩
theorem Holds.tracks (h : Holds O K G g N st p) (hx : g.party p = some x) : Alive K ∧ Tracks O K p x N st := by
  have := h.party; rwa [hx] at this
/-- What a call gives when it runs against alone. -/
structure Ran (O : Oracles) (K : Keys) (p : Party) (x' : nunatak.party.Party) (l : List nunatak.party.Approval)
    (N N' : Notes) (st s₁ : MState) : Prop where
  tracks : Tracks O K p x' N' s₁
  shrinks : Shrinks p N N'
  alike : Alike st s₁
  approvals : Approved K p l (N'.approvals p)
theorem sane_after {msg tk l signs} (firm : Firm G) (S : Sane O c K G g) (hx : g.party p = some x) (h : Holds O K G g N st p)
    (R : Ran O K p x' l N N' st s₁) : Sane O c K G (after g p msg tk x x' l signs) := by
  refine ⟨S.1, fun q hq => ?_⟩
  by_cases d : q = p
  · subst d
    exact ⟨N', _, h.call firm hx (by simp [after]) ⟨rfl, rfl, rfl, rfl⟩ (Tracks.graft (h.tracks hx).2 R.tracks R.shrinks R.alike)
      R.shrinks (graft_alike R.alike) (graft_unheld R.alike) (by simpa [after] using R.approvals)⟩
  · obtain ⟨N₁, st₁, h₁⟩ := S.2 q hq
    exact ⟨N₁, st₁, h₁.other d⟩
theorem Tracks.logEq (T : Tracks O K p x N s₁) (e : LogEq s₁ s₂) : Tracks O K p x N s₂ := by
  refine ⟨?_, T.2.logEq e⟩
  rw [e.symm.eq]
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := T.1
  refine ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, ?_⟩
  split at a₈
  exacts [⟨a₈.notes, a₈.key, a₈.batches, a₈.steps⟩, trivial, a₈.elim]
theorem getElem!_attempt {M : Names} {id : Name} (h : M.attempt id < M.attempts.length) : M.attempts[M.attempt id]! = id := by
  simp [Names.attempt] at h ⊢
  simp [h]
theorem inv_after {msg msg' tk l signs} {A : Prop} (firm : Firm G) (I : Inv O c K G g N st) (hp : Honest c p)
    (hx : g.party p = some x) (R : Ran O K p x' l N N' st s₁) (e : LogEq s₁ s₂) (S : Since c K p A msg' (Spent' g) N st N₁ s₂)
    (f : Faded p N₁ N') (same : A → msg' = msg ∧ msg ≠ [])
    (taken : ∀ t, Taken (N.party p) (N₁.party p) t → (N.party p).id t ∈ tk)
    (sg : ∀ q, ∀ z ∈ (N'.party q).session, z.width ≠ 0 → z.msg = signs q ∧ z.msg ≠ []) :
    Inv O c K G (after g p msg tk x x' l signs) N' s₂ := by
  have h := I.holds p hp
  have T := (h.tracks hx).2
  have T' := Tracks.logEq R.tracks e
  have len : x.attempts.val.length = (N.party p).attempts.length := (show Marks x _ from T.1.marks).length.1.symm
  have named {t} (ht : t < (N.party p).attempts.length) : g.names.attempts[N.names.attempt ((N.party p).id t)]! = (N.party p).id t := by
    obtain ⟨m, r, k, i, P⟩ := T.2.placed ht
    have := (List.getElem?_eq_some_iff.1 (find_iff.1 P.find).1).1
    rw [← h.names.1]; exact getElem!_attempt (T.2.names.2.2.2.2.2 ▸ this)
  have others (q) (d : q ≠ p) : N'.party q = N.party q ∧ N'.approvals q = N.approvals q :=
    ⟨(f.sub.2.2.2.1 q d).trans (S.others q d).1, by rw [f.sub.2.2.1]; exact (S.others q d).2⟩
  have L := S.links.faded f
  refine ⟨I.whole, fun q hq => ?_, fun q hq => ?_, ⟨L.ids, L.sealed, L.shaped, ?_⟩, fun j r f i m u v => ?_, sg⟩
  · by_cases d : q = p
    · subst d
      exact h.call firm hx (by simp [after]) ⟨rfl, rfl, rfl, rfl⟩ T' R.shrinks S.frame.alike
        ⟨S.unheld.1, fun j r y z => S.unheld.2 j r y fun t ht => z _ (id_mem T.2 ht)⟩ (by simpa [after] using R.approvals)
    · have h₁ := I.holds q hq
      obtain ⟨o₁, o₂⟩ := others q d
      refine Holds.other ⟨⟨R.shrinks.names.1.trans h₁.names.1, R.shrinks.names.2.trans h₁.names.2⟩, R.shrinks.kept.trans h₁.kept,
        firm _ _ h₁.ground S.frame.alike, h₁.near.alike S.frame.alike, roles_alike h₁.roles S.frame.alike, o₂ ▸ h₁.approvals, ?_,
        o₁ ▸ h₁.known, fun id y => ?_⟩ d
      · have P := h₁.party
        split at P
        · exact absurd (h.tracks hx).1 P.1
        · exact ⟨P.1, S.frame.tracks d P.2 o₁ R.shrinks.names.1 R.shrinks.names.2⟩
      · obtain ⟨a, b⟩ := h₁.pristine id y
        refine ⟨fun k' hk i z => ?_, fun r' hr i z => ?_⟩
        · obtain ⟨k, e₀, -⟩ := (forall₂_get? S.frame.alike.nonces).2 _ hk
          obtain ⟨k₁, e₁, u, v⟩ := S.frame.nonces _ k e₀
          obtain rfl : k₁ = k' := Option.some.inj (e₁.symm.trans hk)
          obtain ⟨v₁, v₂⟩ := v i (by rw [← u.1, z]; exact d)
          rw [v₁, v₂]; exact a k e₀ i (u.1 ▸ z)
        · obtain ⟨r, e₀, -⟩ := (forall₂_get? S.frame.alike.attempts).2 _ hr
          obtain ⟨r₁, e₁, u, v⟩ := S.frame.attempts _ r e₀
          obtain rfl : r₁ = r' := Option.some.inj (e₁.symm.trans hr)
          rw [(v i (by rw [← u.1, z]; exact d)).1]; exact b r e₀ i (u.1 ▸ z)
  · have d : q ≠ p := by rintro rfl; exact hq hp
    obtain ⟨o₁, o₂⟩ := others q d
    rw [o₁, o₂]; simpa [after, d] using I.corrupt q hq
  · refine L.log.moves (.refl _) (fun j i y => ?_) (more := []) rfl fun _ y => by cases y
    rcases y with ⟨r, f, y⟩ | ⟨a, ⟨r, fr, ro⟩, t, ht, rfl, y, z⟩
    · exact ⟨r, f, List.mem_append_right _ y⟩
    · obtain ⟨r₀, k₀, f₀, -, z₀, -⟩ := h.near.back (show st.find _ = some (r.1, r.2) from fr)
      refine ⟨(r₀, k₀), f₀, List.mem_append_left _ (List.mem_map.2 ⟨_, mem_named T ht
        ⟨y.imp (inFlight_of T) fun w => ⟨_, nameOf_eq T (len ▸ ht), taken t w⟩, spent_of T T' (len ▸ ht) S.grows f z,
          (same a).2⟩, ?_⟩)⟩
      exact Prod.ext (named ht).symm (by rw [← z₀, ro])
  · obtain ⟨f₁, f₂⟩ := find_iff.1 (show s₂.find j = some (r.1, r.2) from f)
    obtain ⟨r₀, e₀⟩ := S.frame.back f₁
    obtain ⟨r₁, e₁, a₁, a₂⟩ := S.frame.attempts j r₀ e₀
    obtain rfl : r₁ = r.1 := Option.some.inj (e₁.symm.trans f₁)
    obtain ⟨k₀, e₂, b₁⟩ := (forall₂_get? S.frame.alike.nonces).2 _ f₂
    have f₀ : st.find j = some (r₀, k₀) := find_iff.2 ⟨e₀, a₁.2.1 ▸ e₂⟩
    have ro : r₀.batch.roles = k₀.roles := h.roles j _ f₀
    have old (y : r₀.message i = some m) : _ ∈ (after g p msg tk x x' l signs).took :=
      List.mem_append_right _ (b₁.1 ▸ I.took j _ f₀ i m (b₁.1 ▸ u) y)
    by_cases d : r₀.batch.roles (roleOf i) = p
    · rcases S.took j _ f₁ i m (a₁.1 ▸ d) v with ⟨r₂, e₃, y⟩ | ⟨a, rfl, t, rfl, k⟩
      · exact old (Option.some.inj (e₀.symm.trans e₃) ▸ y)
      · refine List.mem_append_left _ (List.mem_map.2 ⟨_, taken t k, ?_⟩)
        exact Prod.ext (named k.1).symm (Prod.ext (by rw [b₁.1, ← ro, d]) (same a).1.symm)
    · exact old ((a₂ i d).1 ▸ v)

end Refine.Nunatak.Code
