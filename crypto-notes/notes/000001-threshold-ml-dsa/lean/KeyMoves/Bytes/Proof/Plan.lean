import KeyMoves.Bytes.Proof.TrLogic

/-! # What is shown for each act -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
/-- The reads of the signer, which the functionality answers. -/
def readsKey : Act (On T) → Bool | .point .. | .piece .. | .stream .. | .link .. => true | _ => false
namespace Case
variable (X : Case F) (C : Picks (On T)) (i : Bool)
/-- The terms that each part of a move may name. -/
def Calm (s : State (On T)) (tr : List (State (On T))) (σ : Term T) : Prop := X.Sound s tr σ ∧ ¬ Prompt σ ∧ ∀ k, σ ≠ .seal k
instance (s tr) : Easy (X.Calm s tr) := ⟨fun σ e => by cases σ <;> first | exact ⟨trivial, id, nofun⟩ | cases e | (rename_i w; cases w <;> first | exact ⟨trivial, id, nofun⟩ | cases e)⟩
/-- A test on bytes and its reading. -/
def Tied (b : Book F) : Need T → Need T → Prop
  | .tag k w, .tag k' w' => X.Word b w w' ∧ X.Under b k w' k' ∧ (Term.hash w').plain = true
  | .sig K j w, .sig K' j' w' => K' = X.G.com K ∧ j' = j ∧ X.Word b w w' ∧ (Term.hash w').plain = true
  | _, _ => False
/-- Code that signs nothing and leaves a book with `A`, also if it refuses. -/
def Tries (S : Term T → Prop) (u : Store F) (c : Code F Unit) (A : Book F → Prop) : Prop :=
  X.Wf u → X.Good (X.run c u).2.book → X.Next S u (X.run c u).2 ∧ A (X.run c u).2.book
/-- Before the act `x`, whose strings the translator has looked up in `b₀`. -/
structure Start (k : ℕ → T.V) (u : Store F) (s s' : State (On T)) (tr : List (State (On T))) (b₀ : Book F) (x : Act (On T)) : Prop where
  base : X.Base C k u s s' tr
  mode : u.mode = {}
  kept : X.Kept u.book b₀ x.strings
  le : b₀ ≤ u.book
  «open» : ∀ σ, b₀.Has σ → X.Open s' σ
  wire : Wire x
/-- After the act `y`, which began with the store `u` in the state `s'` on symbols and named terms in `S` beside calm ones. -/
structure Post (u : Store F) (s' : State (On T)) (tr : List (State (On T))) (y : Act (On T)) (S : List (Val (On T)) × State (On T) → Term T → Prop) (v : Store F)
    (a : List (Val (On T)) × List ℕ × State (On T)) (c : List (Val (On T)) × State (On T)) : Prop where
  vals : a.1 = c.1
  rel : X.Rel v.book a.2.2 c.2
  sealed : ∀ z ∈ c.2.bound, z ∈ v.book.sealed
  sound : ∀ σ, S c σ → X.Sound c.2 (s' :: tr) σ
  linked : (∀ k, ¬ S c (.cap k)) ∨ X.Linked c.2 v
  sigs : ∀ z ∈ c.2.logs.sigs.drop s'.logs.sigs.length, ∃ w, z.2 = X.G.H w ∧ v.book.Has (.hash w)
  signed : v.signed = (X.signs (c.2.logs.sigs.drop s'.logs.sigs.length) u.signed).2
  form : ∃ l, a.2.1 = Tr.join y l (X.signs (c.2.logs.sigs.drop s'.logs.sigs.length) u.signed).1 ∧ ∀ e, (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
    X.Says C i v.book c.2 e (Tr.form X.G s'.veil c.2.veil y) fun l' e' => l' = l ∧ ∀ σ, S c σ → v.book.Has σ → Prompt σ → e'.book.Has σ
/-- The step itself, for the tests `N` and the act `y'` that the translator makes of `y`. -/
def Steps (k : ℕ → T.V) (u : Store F) (s s' : State (On T)) (tr : List (State (On T))) (x y y' : Act (On T)) (ev : Proofs) (N : List (Need T)) : Prop :=
  ((∀ n ∈ N, X.Pass u.signed ev n) → ∀ n ∈ N, X.Proved s' n) → ∃ S, X.Done (X.Calm s' tr) S u (step X.G.P C k x ev s)
    (if (∀ n ∈ N, X.Pass u.signed ev n) ∧ ¬ Tr.Capped (F := F) s'.veil y then val X.t (KeyMoves.step X.G.D (X.G.picks C) k y' s') else none) (X.Post C i u s' tr y' S)
/-- The parts of a move with an act: the tests, the pads ahead of it, and the step. -/
def StepOk (x : Act (On T)) : Prop := ∀ k u s s' tr b₀ ev, X.Start C k u s s' tr b₀ x → let y := b₀.act X.G s'.veil x
  ∃ (o : Option (List (Need T))) (P : Term T → Prop) (A : Book F → Prop) (M : Book F → Act (On T) → Desk F → Prop),
    X.Sim (X.Calm s' tr) u (needs X.G.P s x) o (fun v => List.Forall₂ (X.Tied v.book)) ∧ (o.getD []).length ≤ 256 + x.strings.length ∧
    (∀ b e (v : View T), v.state = s'.veil → u.book ≤ b → X.Fine b → (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
      X.Says C i b s' e (Tr.needs X.G v y) fun l _ => l = o.getD []) ∧
    (∀ σ, P σ → X.Sound s' tr σ ∧ ∀ k, σ ≠ .cap k) ∧
    (∀ u₁, X.Next (X.Calm s' tr) u u₁ → X.Tries (fun σ => X.Calm s' tr σ ∨ P σ) u₁ (pads' X.G.P s x) A) ∧
    (∀ b e (v : View T), v.state = s'.veil → u.book ≤ b → X.Fine b → A b → (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
      X.Says C i b s' e (Tr.mend X.G v x y) fun y' e' => M b y' e' ∧ ∀ σ, P σ → b.Has σ → Prompt σ → e'.book.Has σ) ∧
    (∀ b y' e, M b y' e → y'.handed = x.handed ∧ readsKey y' = readsKey x) ∧
    ∀ u₁ y' e, X.Base C k u₁ s s' tr → u.book ≤ u₁.book → u₁.mode = modeOf X.G s x u₁.book → A u₁.book → M u₁.book y' e → X.Pub u₁.book e s' →
      X.Steps C i k u₁ s s' tr x y y' ev (o.getD [])
/-- A read of the signer in the ideal world. -/
def ReadOk (x : Act (On T)) : Prop := ∀ k u s s' m m' tr b₀ ev, X.Start C 0 u s s' tr b₀ x → X.Named u.book m m' →
  X.Sim (X.Calm s' tr) u (idealStep X.G.P C k x ev (s, m)) (val X.t (KeyMoves.idealStep X.G.D (X.G.picks C) k (b₀.act X.G s'.veil x) (s', m')))
    fun v a c => a.1 = c.1 ∧ a.2.1 = [] ∧ a.2.2.1 = s ∧ c.2.1 = s' ∧ X.Named v.book a.2.2.2 c.2.2

variable {X C i} {x : Act (On T)}
/-- The acts with other tests than `heeds`, or with pads ahead. -/
def special : Act (On T) → Bool | .openCoins .. | .admit .. | .holdBare .. | .holdPadded .. | .file .. | .roots .. | .answer .. => true | _ => false
theorem Tied.up {b b' : Book F} {n n'} (h : X.Tied b n n') (le : b ≤ b') : X.Tied b' n n' := by
  cases n <;> cases n' <;> first | exact h | exact ⟨h.1.up le, h.2.1.up le, h.2.2⟩ | exact ⟨h.1, h.2.1, h.2.2.1.up le, h.2.2.2⟩
theorem Tries.pure {S u} : X.Tries S u (pure ()) fun _ => True := fun w g => ⟨.refl w g, trivial⟩
theorem act_shape (b : Book F) (s) (x : Act (On T)) : (b.act X.G s x).handed = x.handed ∧ readsKey (b.act X.G s x) = readsKey x := by cases x <;> exact ⟨rfl, rfl⟩
theorem StepOk.heeding (hx : special x = false) (h : ∀ k u s s' tr b₀ ev, X.Start C k u s s' tr b₀ x → let y := b₀.act X.G s'.veil x
    List.Forall₂ (X.Tied u.book) (heeds F.design s x) (heeds X.G.D s'.veil y) ∧ (heeds X.G.D s'.veil y).length ≤ 256 + x.strings.length ∧
    ∀ u₁, X.Base C k u₁ s s' tr → u.book ≤ u₁.book → u₁.mode = modeOf X.G s x u₁.book → X.Steps C i k u₁ s s' tr x y y ev (heeds X.G.D s'.veil y)) :
    X.StepOk C i x := fun k u s s' tr b₀ ev st => by
  obtain ⟨a, l, c⟩ := h k u s s' tr b₀ ev st
  have e : needs (F := F) X.G.P s x = pure (heeds F.design s x) ∧ pads' (F := F) X.G.P s x = pure () ∧
      ∀ v : View T, Tr.needs X.G v (b₀.act X.G s'.veil x) = pure (heeds X.G.D v.state (b₀.act X.G s'.veil x)) ∧
        Tr.mend X.G v x (b₀.act X.G s'.veil x) = pure (b₀.act X.G s'.veil x) := by
    cases x <;> first | exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩ | cases hx
  refine ⟨some (heeds X.G.D s'.veil (b₀.act X.G s'.veil x)), fun _ => False, fun _ => True, fun _ y' _ => y' = b₀.act X.G s'.veil x, e.1 ▸ Sim.pure a, l,
    fun b e' v hv _ _ _ => ?_, nofun, fun u₁ _ => e.2.1 ▸ Tries.pure, fun b e' v _ _ _ _ _ => ?_, fun _ _ _ e => e ▸ act_shape .., fun u₁ y' _ b le m _ e _ => e ▸ c u₁ b le m⟩
  · rw [(e.2.2 v).1, hv]; exact .pure fun _ _ => rfl
  · rw [(e.2.2 v).2]; exact .pure fun _ _ => ⟨rfl, nofun⟩
/-- The acts with no test at all. -/
def untested : Act (On T) → Bool
  | .openCoins .. | .admit .. | .holdBare .. | .holdPadded .. | .file .. | .roots .. | .hear .. | .openCoin .. | .openShare .. | .echoShare .. | .passOffset ..
  | .store .. | .answer .. => false
  | _ => true
theorem StepOk.untested (hx : untested x = true) (h : ∀ k u u₁ s s' tr b₀ ev, X.Start C k u s s' tr b₀ x → X.Base C k u₁ s s' tr → u.book ≤ u₁.book →
    u₁.mode = modeOf X.G s x u₁.book → let y := b₀.act X.G s'.veil x
    ∃ S, X.Done (X.Calm s' tr) S u₁ (step X.G.P C k x ev s) (if ¬ Tr.Capped (F := F) s'.veil y then val X.t (KeyMoves.step X.G.D (X.G.picks C) k y s') else none)
      (X.Post C i u₁ s' tr y S)) : X.StepOk C i x := by
  refine .heeding (by cases x <;> first | rfl | cases hx) fun k u s s' tr b₀ ev st => ?_
  have e : heeds F.design s x = [] ∧ heeds X.G.D s'.veil (b₀.act X.G s'.veil x) = [] := by cases x <;> first | exact ⟨rfl, rfl⟩ | cases hx
  dsimp only
  rw [e.1, e.2]
  exact ⟨.nil, Nat.zero_le _, fun u₁ b le m _ => by simpa using h k u u₁ s s' tr b₀ ev st b le m⟩
/-- The acts whose strings are the new tags. -/
def tagsOnly : Act (On T) → Bool
  | .invite .. | .openCoins .. | .disclose .. | .complain .. | .showSeed .. | .send .. | .roots .. | .deal .. | .bind .. | .ask .. | .answer .. | .drawSalt .. => false
  | _ => true
/-- The end of an act that names calm terms only, binds no cell, and sends new tags and signatures. -/
theorem Post.tags {k u v s s' tr y a c} (hy : tagsOnly y = true) (b : X.Base C k u s s' tr) (_w : X.Wf v) (f : X.Fine v.book) (le : u.book ≤ v.book) (vals : a.1 = c.1)
    (rel : X.Rel v.book a.2.2 c.2) (bound : c.2.bound = s'.bound) {t : List (KeyMoves.Key (On T) × ℕ)} (tags : c.2.logs.tags = s'.logs.tags ++ t)
    (ht : ∀ z ∈ t, v.book.Has (.mac z.1 z.2)) {l : List (Place × ℕ)} (sigs : c.2.logs.sigs = s'.logs.sigs ++ l) (hl : ∀ z ∈ l, ∃ w, z.2 = X.G.H w ∧ v.book.Has (.hash w))
    (signed : v.signed = (X.signs l u.signed).2) (out : a.2.1 = (t.map fun z => X.str (.mac z.1 z.2)) ++ (X.signs l u.signed).1) :
    X.Post C i u s' tr y (fun _ _ => False) v a c := by
  have d : c.2.logs.sigs.drop s'.logs.sigs.length = l := by rw [sigs, List.drop_left]
  refine ⟨vals, rel, fun z m => le.2 ((b.sealed z).2 (bound ▸ m)), nofun, .inl nofun, d ▸ hl, d ▸ signed, t.map fun z => X.str (.mac z.1 z.2), ?_, fun e _ => ?_⟩
  · rw [d, out]; cases y <;> first | rfl | cases hy
  · have : Tr.form X.G s'.veil c.2.veil y = Tr.macs X.G t := by
      rw [← show c.2.logs.tags.drop s'.logs.tags.length = t by rw [tags, List.drop_left]]
      cases y <;> first | rfl | cases hy
    rw [this]
    exact (Says.macs f fun z m => ⟨ht z m, .inr (.inl (tags ▸ List.mem_append_right _ m))⟩).mono fun _ _ _ q => ⟨q, nofun⟩
end Case

end KeyMoves.Bytes
