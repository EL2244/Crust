import Refine.Nunatak.Proof.Game.State
import Refine.Nunatak.Proof.Game.Step
/-! # Holds across a call -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {s s' s'' : MState}
theorem Alike.refl (s : MState) : Alike s s := ⟨rfl, List.forall₂_same.2 fun k _ => .refl k, List.forall₂_same.2 fun r _ => .refl r⟩
theorem forall₂_trans {α : Type} {R : α → α → Prop} (t : ∀ a b c, R a b → R b c → R a c) {l l' l'' : List α}
    (h : List.Forall₂ R l l') (h' : List.Forall₂ R l' l'') : List.Forall₂ R l l'' := by
  induction h generalizing l'' with
  | nil => exact h'
  | cons a _ ih => cases h' with | cons b r => exact .cons (t _ _ _ a b) (ih r)
theorem Alike.trans (h : Alike s s') (h' : Alike s' s'') : Alike s s'' :=
  ⟨h'.batches.trans h.batches,
    forall₂_trans (fun _ _ _ x y => ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩) h.nonces h'.nonces,
    forall₂_trans (fun _ _ _ ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ =>
      ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩) h.attempts h'.attempts⟩
theorem forall₂_get? {α : Type} {R : α → α → Prop} {l l' : List α} (h : List.Forall₂ R l l') {a : ℕ} :
    (∀ x, l[a]? = some x → ∃ y, l'[a]? = some y ∧ R x y) ∧ ∀ y, l'[a]? = some y → ∃ x, l[a]? = some x ∧ R x y := by
  have e := h.length_eq
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨_, List.getElem?_eq_getElem (e ▸ b), (List.forall₂_iff_get.1 h).2 a b (e ▸ b)⟩
  · obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    exact ⟨_, List.getElem?_eq_getElem (e ▸ b), (List.forall₂_iff_get.1 h).2 a (e ▸ b) b⟩
theorem forall₂_of_get? {α : Type} {R : α → α → Prop} {l l' : List α} (e : l'.length = l.length)
    (h : ∀ a : ℕ, ∀ x ∈ l[a]?, ∃ y ∈ l'[a]?, R x y) : List.Forall₂ R l l' :=
  List.forall₂_iff_get.2 ⟨e.symm, fun a b c => by
    obtain ⟨y, hy, r⟩ := h a _ (List.getElem?_eq_getElem b)
    rw [Option.mem_def, List.getElem?_eq_getElem c] at hy
    obtain rfl := Option.some.inj hy
    exact r⟩
theorem Frame.alike {p} (h : Frame p s s') : Alike s s' :=
  ⟨h.batches, forall₂_of_get? h.lengths.1 fun a k e => (h.nonces a k e).imp fun _ x => ⟨x.1, x.2.1⟩,
    forall₂_of_get? h.lengths.2 fun a k e => (h.attempts a k e).imp fun _ x => ⟨x.1, x.2.1⟩⟩
theorem alike_put {j r k r' k'} (f : s.find j = some (r, k)) (a : SameR r r') (b : SameN k k') (more) :
    Alike s (s.put j r' k' more) := by
  have h := Nunatak.Keeps.put f a b more (some j) fun x => absurd rfl x
  exact ⟨rfl, forall₂_of_get? (by simp [State.put]) h.nonces,
    forall₂_of_get? (by simp [State.put]) fun x y e => (h.attempts x y e).imp fun _ z => ⟨z.1, z.2.1⟩⟩
theorem alike_end (s : MState) (p) : Alike s (s.endSession p) := (Frame.endSession s p).alike
theorem alike_abort (s : MState) (c ρ i) : Alike s (s.abort c ρ i) := by unfold State.abort; split; exacts [.refl s, alike_end s _]
/-- A step of the model that draws nothing keeps the values of the records. -/
theorem model_alike {c K x a} (e : model c K x s = pure (a, s')) : Alike s s' := by
  have put {j r k r' k' more} (f : s.find j = some (r, k)) (a : SameR r r' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (b : SameN k k' := by exact ⟨rfl, rfl, rfl⟩) : Alike s (s.put j r' k' more) := alike_put f a b more
  rcases x with x | x
  · exact x.elim
  have d (pk m) : ∃ y, digest world.hash pk m = pure y := ⟨_, rfl⟩
  have ch (mu w) : ∃ y, challengeOf world.hash mu w = pure y := ⟨_, rfl⟩
  choose d₁ d using d
  choose ch₁ ch using ch
  cases x <;> simp only [model, Protocol.parties, logEntry_eq, accepts_eq, d, ch, pure_bind] at e
  case batch => cases e
  case abandon => cases e; exact alike_end s _
  all_goals
    repeat' split at e
    all_goals first
      | cases e; exact .refl _
      | cases e; exact alike_abort _ _ _ _
      | cases e; exact put ‹_›
      | cases e; exact (put ‹_›).trans (alike_abort _ _ _ _)
      | cases e
theorem alone_alike {α : Type} {K} (p : Below α) {a} (e : p.serve (alone K) s = pure (a, s')) : Alike s s' := by
  induction p generalizing s with
  | ret b => cases e; exact .refl _
  | draw => cases e
  | ask x k ih =>
    obtain ⟨⟨r, s₁⟩, e₁, e₂⟩ := bind_eq_pure e
    exact (model_alike e₁).trans (ih r e₂)
theorem roles_alike (h : ∀ j, ∀ r ∈ s.find j, r.1.batch.roles = r.2.roles) (a : Alike s s') :
    ∀ j, ∀ r ∈ s'.find j, r.1.batch.roles = r.2.roles := fun j r f => by
  obtain ⟨f₁, f₂⟩ := find_iff.1 (show s'.find j = some (r.1, r.2) from f)
  obtain ⟨r₀, e, y⟩ := (forall₂_get? a.attempts).2 _ f₁
  obtain ⟨k₀, e', z⟩ := (forall₂_get? a.nonces).2 _ f₂
  rw [y.1, z.1]; exact h j (r₀, k₀) (find_iff.2 ⟨e, y.2.1 ▸ e'⟩)
theorem Alike.near (a : Alike s s') : Near s s' :=
  ⟨a.nonces.imp fun _ _ x => ⟨x.1, x.2.1⟩, a.attempts.imp fun _ _ x => ⟨x.2.1, x.2.2.1⟩⟩
theorem Near.alike (h : Near s s') (a : Alike s' s'') : Near s s'' :=
  ⟨forall₂_trans (fun _ _ _ x y => ⟨y.1.trans x.1, y.2.trans x.2⟩) h.nonces a.near.nonces,
    forall₂_trans (fun _ _ _ x y => ⟨y.1.trans x.1, y.2.trans x.2⟩) h.attempts a.near.attempts⟩
theorem Near.back (h : Near s s') {j r k} (f : s'.find j = some (r, k)) :
    ∃ r₀ k₀, s.find j = some (r₀, k₀) ∧ r.P = r₀.P ∧ k.roles = k₀.roles ∧ k.X = k₀.X := by
  obtain ⟨f₁, f₂⟩ := find_iff.1 f
  obtain ⟨r₀, e₀, y⟩ := (forall₂_get? h.attempts).2 _ f₁
  obtain ⟨k₀, e₁, z⟩ := (forall₂_get? h.nonces).2 _ f₂
  exact ⟨r₀, k₀, find_iff.2 ⟨e₀, y.1 ▸ e₁⟩, y.2, z⟩
theorem Listed.alike {M link} (h : Listed M link s) (a : Alike s s') : Listed M link s' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.names
  refine ⟨⟨a₁, a₂, a₃, a.batches ▸ a₄, a₅.trans (List.ext_getElem? fun x => ?_), a.attempts.length_eq ▸ a₆⟩, h.count,
    fun sid hs => ?_, h.origin, roles_alike h.roles a, fun r hr => ?_, h.sizes⟩
  · simp only [List.getElem?_map]
    cases o : s.nonces[x]? with
    | none => rw [List.getElem?_eq_none (a.nonces.length_eq ▸ List.getElem?_eq_none_iff.1 o)]
    | some k => obtain ⟨k', e', y⟩ := (forall₂_get? a.nonces).1 k o; rw [e']; simp [y.1]
  · obtain ⟨b₁, b₂, roles, plan, B, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := h.batch sid hs
    refine ⟨b₁, b₂, roles, plan, B, c₁, a.batches ▸ c₂, c₃, c₄, c₅, c₆, c₇, fun t x hx => ?_⟩
    obtain ⟨r, hr, d₁, d₂⟩ := c₈ t x hx
    obtain ⟨r', e, y⟩ := (forall₂_get? a.attempts).1 r hr
    exact ⟨r', e, y.1.trans d₁, y.2.1.trans d₂⟩
  · obtain ⟨x, hx⟩ := List.getElem?_of_mem hr
    obtain ⟨r₀, e, y⟩ := (forall₂_get? a.attempts).2 _ hx
    rw [y.2.1, ← a.nonces.length_eq]; exact h.found r₀ (List.mem_of_getElem? e)

theorem ground_firm (g : State) : Firm g.ground := fun _ _ h a => ⟨h.1.trans a, h.2.alike a⟩

/-- The names, the links and the finished batches stay, and p holds no new batch or nonce. -/
structure Shrinks (p : Party) (N N' : Notes) : Prop where
  names : N'.names = N.names ∧ N'.link = N.link
  kept : N'.kept = N.kept
  batches : ∀ b ∈ (N'.party p).batches, b ∈ (N.party p).batches
  nonces : ∀ m' ∈ (N'.party p).nonces, ∃ m ∈ (N.party p).nonces, m.id = m'.id
theorem forget_sub (n : Note) : (∀ b ∈ n.forget.batches, b ∈ n.batches) ∧ (∀ m ∈ n.forget.nonces, m ∈ n.nonces) ∧
    n.forget.session = n.session ∧ (n.session ≠ none → n.forget = n) := by
  unfold Note.forget
  split
  · exact ⟨fun _ => id, fun _ => id, rfl, fun _ => rfl⟩
  · rename_i e
    refine ⟨fun b hb => ?_, fun m hm => (List.mem_filter.1 hm).1, rfl, fun x => absurd (.inl ?_) e⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hy).1
    · exact Option.isSome_iff_ne_none.2 x
/-- With no session left, p has forgotten records or spent more nonces. -/
def Faded (p : Party) (N N' : Notes) : Prop := N' = N ∨ ∃ n : Note, N' = N.upd p (fun _ => n) ∧ n.session = none ∧
  ∀ m' ∈ n.nonces, ∃ m ∈ (N.party p).nonces, m.id = m'.id ∧ (m.spent = true → m'.spent = true)
theorem Forgot.faded {p N N'} (h : Forgot p N N') : Faded p N N' := by
  rcases h with rfl | rfl
  · exact .inl rfl
  by_cases e : (N.party p).session = none
  · exact .inr ⟨_, rfl, (forget_sub _).2.2.1.trans e, fun m hm => ⟨m, (forget_sub _).2.1 m hm, rfl, id⟩⟩
  · exact .inl (by simp [Notes.upd, (forget_sub _).2.2.2 e])
theorem Faded.sub {p N N'} (h : Faded p N N') : N'.names = N.names ∧ N'.link = N.link ∧
    N'.approvals = N.approvals ∧ (∀ q ≠ p, N'.party q = N.party q) ∧
    ∀ m' ∈ (N'.party p).nonces, ∃ m ∈ (N.party p).nonces, m.id = m'.id ∧ (m.spent = true → m'.spent = true) := by
  rcases h with rfl | ⟨n, rfl, -, b⟩
  · exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun m x => ⟨m, x, rfl, id⟩⟩
  · exact ⟨rfl, rfl, rfl, fun q d => upd_party_ne _ _ _ d, by rw [upd_party]; exact b⟩
theorem Links.faded {c K S p N N' st} (h : Links c K S N st) (f : Faded p N N') : Links c K S N' st := by
  rcases f with rfl | ⟨n, rfl, a, -⟩
  · exact h
  refine ⟨h.ids, h.sealed, fun q z hz => ?_, h.log⟩
  by_cases d : q = p
  · subst d; rw [upd_party, a] at hz; cases hz
  · rw [upd_party_ne _ _ _ d] at hz ⊢; exact h.shaped q z hz
/-- What every run of a call leaves alone in the notes. Only approval w.2 of party w.1 may change. -/
structure Even (w : Party × ℕ) (N N' : Notes) : Prop where
  party : ∀ p, Shrinks p N N'
  approvals : (∀ p ≠ w.1, N'.approvals p = N.approvals p) ∧ (N'.approvals w.1).length = (N.approvals w.1).length ∧
    ∀ k ≠ w.2, (N'.approvals w.1)[k]? = (N.approvals w.1)[k]?
theorem Shrinks.upd {p q N N₁} {f : Note → Note} (h : Shrinks q N N₁) (a : ∀ n, ∀ b ∈ (f n).batches, b ∈ n.batches)
    (b : ∀ n, ∀ m' ∈ (f n).nonces, ∃ m ∈ n.nonces, m.id = m'.id) : Shrinks q N (N₁.upd p f) := by
  by_cases e : q = p
  · subst e
    refine ⟨h.names, h.kept, fun x hx => h.batches x (a _ x (by rwa [upd_party] at hx)), fun m' hm => ?_⟩
    obtain ⟨m, x, y⟩ := b _ m' (by rwa [upd_party] at hm)
    exact y ▸ h.nonces m x
  · exact ⟨h.names, h.kept, by rw [upd_party_ne _ _ _ e]; exact h.batches, by rw [upd_party_ne _ _ _ e]; exact h.nonces⟩
theorem even_plain (w N) : Plain w fun N' _ => Even w N N' := by
  refine ⟨fun N₁ N₂ _ t i => ⟨fun p => ?_, ?_⟩, fun _ _ _ _ => id⟩
  · obtain ⟨-, a, b⟩ := t.party p
    have h := i.party p
    refine ⟨⟨t.names.1.trans h.names.1, t.names.2.1.trans h.names.2⟩, t.names.2.2.trans h.kept, a ▸ h.batches, fun m hm => ?_⟩
    obtain ⟨m₁, x, y⟩ : ∃ m₁ ∈ (N₁.party p).nonces, m₁.id = m.id := List.mem_map.1 (b ▸ List.mem_map_of_mem (f := NonceNote.id) hm)
    exact y ▸ h.nonces m₁ x
  · rcases t.approvals with e | e <;> rw [e]
    · exact i.approvals
    · exact ⟨fun p d => by rw [update_of_ne d]; exact i.approvals.1 p d, by simpa using i.approvals.2.1,
        fun k d => by simpa [List.getElem?_modify, Ne.symm d] using i.approvals.2.2 k d⟩
theorem even_pays (w N) : Pays false fun N' _ => Even w N N' := fun N₁ _ p t _ i => ⟨Nat.zero_le _, fun q =>
  (i.party q).upd (fun _ _ => id) fun n m hm => List.mem_map.1 (((mild_mark t (f := ({ · with busy := true })) fun _ => rfl)
    { n with attempts := n.attempts.modify t ({ · with used := true }) }).2.2 ▸ List.mem_map_of_mem (f := NonceNote.id) hm),
  i.approvals⟩
theorem even_forgets (w N) : Forgets fun N' _ => Even w N N' := fun _ _ _ i =>
  ⟨fun q => (i.party q).upd (fun n => (forget_sub n).1) fun n m hm => ⟨m, (forget_sub n).2.1 m hm, rfl⟩, i.approvals⟩
theorem even_of {α : Type} {w N} {prog : Run α} (k : Keeps false (fun N' _ => Even w N N') (fun N' _ => Even w N N') prog)
    {h st e N' st'} (E : sem h prog N st = pure ((e, N'), st')) : Even w N N' := by
  have := leaves_serve (k N 0 ⟨fun _ => ⟨⟨rfl, rfl⟩, rfl, fun _ => id, fun m x => ⟨m, x, rfl⟩⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩).leaves h st
  unfold sem at E
  rw [E] at this
  exact this
/-- The records that p does not hold stay as they were. -/
def Unheld (p : Party) (N : Notes) (st st' : MState) : Prop :=
  (∀ a : ℕ, ∀ k ∈ st.nonces[a]?, (∀ m ∈ (N.party p).nonces, N.names.nonce m.id ≠ a) → st'.nonces[a]? = some k) ∧
    ∀ j : ℕ, ∀ r ∈ st.attempts[j]?, (∀ id : Name, id.1 ∈ (N.party p).batches.map (·.1) → N.names.attempt id ≠ j) →
      st'.attempts[j]? = some r
variable {c : Corruption} {K : Keys} {G : MState → Prop} {O : Oracles} {g g' : State} {N N' : Notes} {st st' : MState} {p : Party}
theorem id_mem {n M t} (S : Sound p n M st) (ht : t < n.attempts.length) : (n.id t).1 ∈ n.batches.map (·.1) := by
  obtain ⟨m, r, k, i, Q⟩ := S.placed ht
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 Q.roles.1
  simp only [Note.id, hb, Option.elim]
  exact List.mem_map_of_mem (List.mem_of_getElem? hb)
theorem Holds.call (h : Holds O K G g N st p) (firm : Firm G) {x x'} (hx : g.party p = some x) (hx' : g'.party p = some x')
    (fixed : g'.names = g.names ∧ g'.link = g.link ∧ g'.records = g.records ∧ g'.kept = g.kept)
    (T : Tracks O K p x' N' st') (sh : Shrinks p N N') (alike : Alike st st') (unheld : Unheld p N st st')
    (ap : Approved K p (g'.approvals p) (N'.approvals p)) : Holds O K G g' N' st' p := by
  have P := h.party
  rw [hx] at P
  obtain ⟨f₁, f₂, f₃, f₄⟩ := fixed
  refine ⟨⟨f₁ ▸ sh.names.1.trans h.names.1, f₂ ▸ sh.names.2.trans h.names.2⟩, f₄ ▸ sh.kept.trans h.kept, firm _ _ h.ground alike,
    f₃ ▸ h.near.alike alike, roles_alike h.roles alike, ap, ?_,
    ⟨fun b hb => f₄ ▸ h.known.1 b (sh.batches b hb), fun m hm => ?_⟩, fun id d => ?_⟩
  · rw [hx']; exact ⟨P.1, T⟩
  · obtain ⟨m₀, a, b⟩ := sh.nonces m hm; rw [f₄, ← b]; exact h.known.2 m₀ a
  · rw [f₄] at d
    obtain ⟨a, b⟩ := h.pristine id d
    rw [f₁]
    have S := P.2.2
    refine ⟨fun k' hk => ?_, fun r' hr => ?_⟩
    · obtain ⟨k, e, -⟩ := (forall₂_get? alike.nonces).2 _ hk
      rw [unheld.1 _ k e fun m hm y => d ?_] at hk
      · exact Option.some.inj hk ▸ a k e
      have l : N.names.nonce m.id < (N.names.nonces.map (·.1)).length := by
        have := congrArg List.length S.names.2.2.2.2.1
        have := (List.getElem?_eq_some_iff.1 e).1
        simp only [List.length_map] at *; omega
      rw [← h.names.1] at y
      exact idxOf_inj l y ▸ h.known.2 m hm
    · obtain ⟨r, e, -⟩ := (forall₂_get? alike.attempts).2 _ hr
      rw [unheld.2 _ r e fun id' hid y => d ?_] at hr
      · exact Option.some.inj hr ▸ b r e
      have l : N.names.attempt id' < N.names.attempts.length := by
        have := (List.getElem?_eq_some_iff.1 e).1
        have := S.names.2.2.2.2.2; omega
      rw [← h.names.1] at y
      obtain ⟨b₀, hb, e₀⟩ := List.mem_map.1 hid
      rw [← idxOf_inj l y, ← e₀]; exact h.known.1 b₀ hb

/-- The state st' with the records that p does not hold taken from st. -/
def graft (p : Party) (N : Notes) (st st' : MState) : MState := { st' with
  nonces := st'.nonces.mapIdx fun a k => if ∃ m ∈ (N.party p).nonces, N.names.nonce m.id = a then k else (st.nonces[a]?).getD k
  attempts := st'.attempts.mapIdx fun j r =>
    if ∃ id : Name, id.1 ∈ (N.party p).batches.map (·.1) ∧ N.names.attempt id = j then r else (st.attempts[j]?).getD r }
theorem graft_alike (a : Alike st st') : Alike st (graft p N st st') := by
  refine ⟨a.batches, forall₂_of_get? (by simp [graft, a.nonces.length_eq]) fun x k e => ?_,
    forall₂_of_get? (by simp [graft, a.attempts.length_eq]) fun x r e => ?_⟩
  · obtain ⟨k', e', y⟩ := (forall₂_get? a.nonces).1 k e
    refine ⟨_, by simp only [graft, Option.mem_def, List.getElem?_mapIdx, e', Option.map_some]; rfl, ?_⟩
    split
    exacts [y, by rw [Option.mem_def.1 e]; exact .refl k]
  · obtain ⟨r', e', y⟩ := (forall₂_get? a.attempts).1 r e
    refine ⟨_, by simp only [graft, Option.mem_def, List.getElem?_mapIdx, e', Option.map_some]; rfl, ?_⟩
    split
    exacts [y, by rw [Option.mem_def.1 e]; exact .refl r]
theorem graft_unheld (a : Alike st st') : Unheld p N st (graft p N st st') := by
  refine ⟨fun x k e o => ?_, fun x r e o => ?_⟩
  · obtain ⟨k', e', -⟩ := (forall₂_get? a.nonces).1 k e
    simp only [graft, List.getElem?_mapIdx, e', Option.map_some, Option.mem_def.1 e]
    rw [if_neg fun ⟨m, b, d⟩ => o m b d]; rfl
  · obtain ⟨r', e', -⟩ := (forall₂_get? a.attempts).1 r e
    simp only [graft, List.getElem?_mapIdx, e', Option.map_some, Option.mem_def.1 e]
    rw [if_neg fun ⟨m, b, d⟩ => o m b d]; rfl
theorem Tracks.graft {x x'} (T₀ : Tracks O K p x N st) (T : Tracks O K p x' N' st') (calm : Shrinks p N N')
    (a : Alike st st') : Tracks O K p x' N' (graft p N st st') := by
  have S := T.2
  have nonce {m} (hm : m ∈ (N'.party p).nonces) :
      (Code.graft p N st st').nonces[N'.names.nonce m.id]? = st'.nonces[N'.names.nonce m.id]? := by
    obtain ⟨m₀, b, d⟩ := calm.nonces m hm
    simp only [Code.graft, List.getElem?_mapIdx]
    rw [show (fun k => if ∃ m₁ ∈ (N.party p).nonces, N.names.nonce m₁.id = N'.names.nonce m.id then k else _) = id from
      funext fun k => if_pos ⟨m₀, b, by rw [d, calm.names.1]⟩, Option.map_id]; rfl
  have attempt {t} (ht : t < (N'.party p).attempts.length) : (Code.graft p N st st').attempts[N'.names.attempt ((N'.party p).id t)]? =
      st'.attempts[N'.names.attempt ((N'.party p).id t)]? := by
    simp only [Code.graft, List.getElem?_mapIdx]
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (id_mem S ht)
    rw [show (fun k => if ∃ u : Name, u.1 ∈ (N.party p).batches.map (·.1) ∧ N.names.attempt u =
      N'.names.attempt ((N'.party p).id t) then k else _) = id from funext fun k => if_pos ⟨_,
        List.mem_map.2 ⟨b, calm.batches b hb, e⟩, by rw [calm.names.1]⟩, Option.map_id]; rfl
  have find {t} (ht : t < (N'.party p).attempts.length) : (Code.graft p N st st').find (N'.names.attempt ((N'.party p).id t)) =
      st'.find (N'.names.attempt ((N'.party p).id t)) := by
    obtain ⟨m, r, k, i, P⟩ := S.placed ht
    obtain ⟨f₁, f₂⟩ := find_iff.1 P.find
    rw [P.find]
    exact find_iff.2 ⟨(attempt ht).trans f₁, by rw [P.nonce, nonce (List.mem_of_getElem? P.note), ← P.nonce]; exact f₂⟩
  have A := graft_alike (p := p) (N := N) a
  have M := T.1
  have mk := (show Marks x' (N'.party p) from M.marks)
  refine ⟨⟨M.number, M.pieces, M.key, M.marks, M.batches, fun m hm => ?_, fun t m hm => ?_, ?_⟩,
    ⟨?_, S.apart, S.counts, fun m hm => (nonce hm).symm ▸ S.nonces m hm, fun t b hb => ?_, fun z hz => ?_, fun b k hk i j u v => ?_⟩⟩
  · have : (⟨oldName m.name, m.roles, m.spent, m.busy⟩ : NonceNote) ∈ (N'.party p).nonces := by
      rw [← show _ = (N'.party p).nonces from congrArg (·.2.1) M.marks.1]; exact List.mem_map_of_mem hm
    rw [show (Code.graft p N st st').nonces[N'.names.nonce (oldName m.name)]? = _ from nonce this]; exact M.nonces m hm
  · rw [attempt (mk.length.1 ▸ (List.getElem?_eq_some_iff.1 hm).1)]; exact M.attempts t m hm
  · have s := M.session
    split at s
    · rename_i y z _ hz
      refine ⟨s.notes, s.key, s.batches, List.forall₂_iff_get.2 ⟨s.steps.length_eq, fun i b d => ?_⟩⟩
      refine ((List.forall₂_iff_get.1 s.steps).2 i b d).imp id fun ⟨t, ht, w⟩ => ⟨t, ht, ?_⟩
      rw [find ((S.session z hz).2.2.2.2 _ (List.get_mem _ _) t ht).1]; exact w
    · trivial
    · exact s.elim
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := S.names
    obtain ⟨-, -, -, -, b₅, -⟩ := T₀.2.names
    refine ⟨a₁, a₂, a₃, a₄, ?_, by simpa [Code.graft] using a₆⟩
    rw [calm.names.1, b₅]
    refine List.ext_getElem? fun y => ?_
    simp only [List.getElem?_map]
    cases o : st.nonces[y]? with
    | none => rw [List.getElem?_eq_none (A.nonces.length_eq ▸ List.getElem?_eq_none_iff.1 o)]
    | some k => obtain ⟨k', e', w⟩ := (forall₂_get? A.nonces).1 k o; rw [e']; simp [w.1]
  · rw [attempt (List.getElem?_eq_some_iff.1 hb).1]; exact S.attempts t b hb
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := S.session z hz
    exact ⟨a₁, a₂, a₃, a₄, fun u hu t ht => by rw [find (a₅ u hu t ht).1]; exact a₅ u hu t ht⟩
  · by_cases e : ∃ m ∈ (N.party p).nonces, N.names.nonce m.id = b
    · have hk' : st'.nonces[b]? = some k := by
        simp only [Code.graft, Option.mem_def, List.getElem?_mapIdx, if_pos e] at hk
        simpa using hk
      obtain ⟨z, hz, w, hw, t, ht, rfl, g⟩ := S.live _ k hk' i j u v
      exact ⟨z, hz, w, hw, t, ht, rfl, attempt ((S.session z hz).2.2.2.2 w hw t ht).1 ▸ g⟩
    · obtain ⟨k₀, e₀, -⟩ := (forall₂_get? A.nonces).2 k hk
      obtain rfl : k₀ = k := Option.some.inj (((graft_unheld a).1 b k₀ e₀ fun m x y => e ⟨m, x, y⟩).symm.trans hk)
      obtain ⟨z, hz, w, hw, t, ht, rfl, g⟩ := T₀.2.live b _ e₀ i j u v
      obtain ⟨m, r, k, i', P⟩ := T₀.2.placed ((T₀.2.session z hz).2.2.2.2 w hw t ht).1
      exact absurd ⟨m, List.mem_of_getElem? P.note, by simpa [(find_iff.1 P.find).1, P.nonce] using g⟩ e
/-- Another party's relation stays. -/
theorem Frame.tracks {x p'} (h : Frame p st st') (d : p' ≠ p) (T : Tracks O K p' x N st) (e : N'.party p' = N.party p')
    (names : N'.names = N.names) (link : N'.link = N.link) : Tracks O K p' x N' st' := by
  refine ⟨?_, e ▸ names ▸ h.sound d T.2⟩
  have B : Base O K p' x N' st' := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := T.1.base
    refine ⟨a₁, a₂, a₃, e ▸ a₄, by simpa only [names, link, h.batches] using a₅, fun m hm => ?_, fun t m hm => ?_⟩
    · obtain ⟨k, hk, i, w⟩ := a₆ m hm
      obtain ⟨k', e', ⟨s₁, s₂, s₃⟩, -⟩ := h.nonces _ k hk
      exact ⟨k', names ▸ e', i, s₁ ▸ w.roles, by rw [s₁, s₂]; exact w.pieces, s₃ ▸ w.rounding⟩
    · obtain ⟨b, hb, r, hr, u, w⟩ := a₇ t m hm
      obtain ⟨r', e', ⟨s₁, -, s₃, s₄, s₅, s₆, s₇⟩, -⟩ := h.attempts _ r hr
      refine ⟨b, hb, r', e ▸ names ▸ e', by simpa only [names, s₁, h.batches] using u, fun i hi => ?_⟩
      have w := w i (s₁ ▸ hi)
      exact ⟨by simpa only [s₁, s₃] using w.pieces, by simpa only [s₁, s₄] using w.eta, by simpa only [s₁, s₆] using w.key,
        by simpa only [s₅] using w.masked, by simpa only [s₇] using w.tags⟩
  refine ⟨B.number, B.pieces, B.key, B.marks, B.batches, B.nonces, B.attempts, ?_⟩
  have s := T.1.session
  rw [e]
  split at s
  · rename_i y z _ hz
    refine ⟨s.notes, s.key, link ▸ s.batches, List.forall₂_iff_get.2 ⟨s.steps.length_eq, fun i b f => ?_⟩⟩
    refine ((List.forall₂_iff_get.1 s.steps).2 i b f).imp id fun ⟨t, ht, ⟨r, k⟩, g, H⟩ => ⟨t, ht, ?_⟩
    obtain ⟨r', k', g', a₁, a₂, -, a₄⟩ := h.find g
    refine ⟨(r', k'), by rw [e, names]; exact g', ?_⟩
    rw [e]
    obtain ⟨m, r₀, k₀, i₀, P⟩ := T.2.placed ((T.2.session z hz).2.2.2.2 _ (List.get_mem _ _) t ht).1
    obtain ⟨rfl, rfl⟩ : r₀ = r ∧ k₀ = k := by simpa [P.find] using g
    have F := (T.2.flight hz (List.get_mem _ _) ht P).1
    have ro := P.roles.2.2.1
    revert H F
    generalize y.steps.val.get ⟨i, b⟩ = u₁, z.steps.get ⟨i, f⟩ = u₂
    intro H F
    cases u₁ <;> cases u₂ <;> simp only [HasStep] at H ⊢
    · exact ⟨H.1, H.2.1, IsStarted.same a₁ a₂ H.2.2⟩
    · obtain ⟨b₁, b₂, ch, b₃, b₄⟩ := H
      exact ⟨b₁, b₂, ch, (a₄ 0 (ro ▸ F.1.trans_ne d)).2.1 ▸ b₃, IsOpened.same a₁ a₂ b₄⟩
    · obtain ⟨b₁, b₂, ch, b₃, b₄⟩ := H
      exact ⟨b₁, b₂, ch, (a₄ 1 (ro ▸ F.1.trans_ne d)).2.1 ▸ b₃, IsAnswered.same a₁ a₂ b₄⟩
  · trivial
  · exact s.elim

end Refine.Nunatak.Code
