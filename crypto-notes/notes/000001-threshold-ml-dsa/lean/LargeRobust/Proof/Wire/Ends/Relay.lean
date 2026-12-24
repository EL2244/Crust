import LargeRobust.Proof.Wire.Ends.Learned
import LargeRobust.Proof.Wire.Ends.Kin
import LargeRobust.Proof.Wire.Ends.Rules

/-! # The game of the caller beside the made messages is at most the game of the translator -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial ENNReal
open LargeTables (Profile Listing)
open LargeTables.Signer.Ruled (withHash)
open Core (Third Firm)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State W} {M M' : Notes W} {j : p.Party}
  {v : View W} {α β : Type}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt pick

variable (R C C' key) in
/-- The notes M of the board and M' of the translator. -/
structure Notes₂ (s : State W) (M M' : Notes W) : Prop where
  (alive : ¬ s.dead) (book : M'.book = s.book) (names : M'.names = s.names) (sent : M.sent = M'.sent) (pads : M.pads = M'.pads) (set : M.set = M'.set)
  (facts : ∀ l, Facts R C key s.book s.vault l (M'.values l)) (fixed : ∀ u v, M'.pads u v ≠ none → Fixable C C' s u v)
variable (R C C' g key) in
def Link (s : State W) (M M' : Notes W) : Prop := Good C C' g key s ∧ Notes₂ R C C' key s M M'
variable (R C C' Q g key) in
def Alike₂ (c : Out' W (α × State W)) (M : Notes W) (c' : Relay R (α × Notes W)) (s : State W) : Prop :=
  Twin (fun r r' => r.1.1 = r'.1.1 ∧ Link R C C' g key r.1.2 r.2 r'.1.2 ∧ r'.2 = (r.1.2.book, r.1.2.vault)) (c.serve (lean R C C') M) (relayed g C C' Q key c' (s.book, s.vault))
theorem like_pure (h : Link R C C' g key s M M') (a : α) : Alike₂ R C C' Q g key (pure (a, s)) M (pure (a, M')) s := Twin.pure ⟨rfl, h, rfl⟩
theorem pass_det {x : Call W} (hx : Det x) (M' : Notes W) (s : State W) : (relayed (R := R) g C C' Q key (M'.pass x) (s.book, s.vault)).Same
    (pure ((hx.cast (s.run C C' key x).1, { M' with book := (s.run C C' key x).2.book }), (s.run C C' key x).2.book, s.vault)) := by
  rw [Notes.pass, relayed_map, relayed, serve_call]
  simp only [steps]
  rw [law_det (tested_true g _) hx, PMF.pure_map]
  exact (same_pure _).map _
theorem like_det {x : Call W} {c₀ : Relay R (Option (Shown W) × Notes W)} (e : (relayed g C C' Q key c₀ (s.book, s.vault)).Same
      (pure (((s.run C C' key x).1, { M' with book := (s.run C C' key x).2.book }), (s.run C C' key x).2.book, s.vault))) {c : Out' W (α × State W)} {f}
    (h : Alike₂ R C C' Q g key c M (f ((s.run C C' key x).1, { M' with book := (s.run C C' key x).2.book })) (s.run C C' key x).2) :
    Alike₂ R C C' Q g key c M (c₀ >>= f) s := Twin.of_same (.refl _) (by rw [relayed_bind]; exact e.left _) h
omit [Fintype W.E] in
theorem ask_names (l) : (s.ask C C' key l).names = s.names := rfl
attribute [local irreducible] State.run
theorem Notes₂.kin (h : Notes₂ R C C' key s M M') (x) (b) : Kin { knowing M s.names x with book := b } M' (Fixable C C' s) { knowing M s.names x with book := b } M' :=
  ⟨h.sent, h.pads, h.set, ⟨rfl, h.names⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h.fixed⟩
theorem Notes₂.of_kin (h : Notes₂ R C C' key s M M') {a M₁ M₂} (n : a.names = s.names) (k : Kin a M' (Fixable C C' s) M₁ M₂) : Notes₂ R C C' key s M₁ M₂ :=
  ⟨h.alive, k.book.2.trans h.book, k.names.2.trans n, k.sent, k.pads, k.set, k.values.2 ▸ h.facts, k.fixed⟩
theorem Notes₂.reads (h : Notes₂ R C C' key s M M') {u b v'} (l : v'.list = v.list) (e : u = .list ∨ u = .number ∨ v' = v) (f : Fixable C C' s u v') :
    Reads { knowing M s.names (vals R key s.vault v) with book := b } M' u v' := by
  cases u
  · exact (((h.facts _).coin f).trans (by rw [l]; rfl)).symm
  · exact (((h.facts _).coin f).trans (by rw [l]; rfl)).symm
  all_goals
    obtain rfl : v' = v := by simpa using e
    exact (((h.facts _).judged.2 f.1 (s.names.down C' v') rfl f.2.1).1.trans (by rw [vals_down]; rfl)).symm
theorem onward_some {a : Shown W} {u : State W → Out' W (Sent W × State W)} : State.onward (some a, s) u = (fun y => (some y.1, y.2)) <$> u s := if_pos rfl
theorem onward_some' {a : Shown W} {u : Notes W → Relay R (Option (Sent W) × Notes W)} : Notes.onward (some a, M) u = u M := if_pos rfl
theorem like_eq {c : Out' W (α × State W)} {c' c'' : Relay R (α × Notes W)} (e : c' = c'') (h : Alike₂ R C C' Q g key c M c'' s) : Alike₂ R C C' Q g key c M c' s := e ▸ h
theorem list_eq (l b) : ((fun y => (some ({ terms := y.1 } : Sent W), y.2)) <$> M.say C C' .list { list := l } j b : Relay R _) =
    (fun y => (some y.1, y.2)) <$> lift (saying C C' M (base W l) j b) := by rw [saying, if_pos rfl, lift_map, lift_say, Functor.map_map]
theorem say_book {u b} {f : _ → Relay R α} : M.say C C' u v j b >>= f = M.say C C' u v j b >>= fun r => f (r.1, { r.2 with book := M.book }) := by
  rw [Notes.say]; dsimp only; rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; rfl
theorem number_eq (t : v.toss ≠ none) (w : v.poly = none) : (if v.chal = none then pure (some {}, M) else do
      let (t, M) ← M.say C C' .number v j (M.book.Agreed C v)
      let M ← if M.book.Agreed C v then M.reveal C C' v else pure M
      pure (some { terms := t, tag := ← look (.tagged v j), wrap := ← look (.wrapped v j) }, M) : Relay R (Option (Sent W) × Notes W)) =
    (fun y => (some y.1, y.2)) <$> lift (saying C C' M v j (M.book.Agreed C v)) := by
  rw [saying, if_neg t, if_pos w]
  by_cases c : v.chal = none
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c, lift_bind, lift_say, _root_.map_bind, say_book, say_book (f := fun _ => _ <$> _)]
  refine bind_congr fun _ => ?_
  dsimp only
  rw [lift_ite]; split_ifs <;> simp only [lift_bind, lift_pure, lift_reveal, _root_.map_bind, map_pure] <;> rfl
theorem release_eq (t : v.toss ≠ none) (c : v.chal ≠ none) (w : v.poly ≠ none) (l) (hl : l = v.list) (b) : (do
      let (t, M) ← M.say C C' .release v j b; let (t', M) ← M.say C C' .refusal v j b
      let M ← if b ∧ (M.values l).bit then M.reveal C C' v else pure M
      pure (some { terms := t, refusal := t', tag := ← look (.tagged v j), lock := ← look (.locked v j) }, M) : Relay R (Option (Sent W) × Notes W)) =
    (fun y => (some y.1, y.2)) <$> lift (saying C C' M v j b) := by
  subst hl
  rw [saying, if_neg t, if_neg c, if_neg w, lift_bind, lift_say, _root_.map_bind]
  refine bind_congr fun _ => ?_
  dsimp only
  rw [lift_bind, lift_say, _root_.map_bind]
  refine bind_congr fun _ => ?_
  rw [lift_ite]; split_ifs <;> simp only [lift_bind, lift_pure, lift_reveal, _root_.map_bind, map_pure] <;> rfl
theorem like_send (h : Link R C C' g key s M M') {last} (sh : v.toss = none → v.poly = none) (lt : last → ∀ u, (v.toss = none → u = .list) → (v.toss ≠ none → v.poly = none → u = .number) →
      (v.poly ≠ none → u = .release ∨ u = .refusal) → Fixable C C' s u v) (sw : last → v.toss ≠ none → v.chal ≠ none → v.poly = none → s.book.Showed v) :
    Alike₂ R C C' Q g key ((fun y => (some y.1, y.2)) <$> s.sends R key v j last) M ((fun y => (some y.1, y.2)) <$> lift (saying C C' M' v j last)) s := by
  simp only [Alike₂, State.sends, post, serve_map, serve_call, lean, relayed_map, relayed_lift, Functor.map_map]
  refine Twin.map (((h.2.kin (vals R key s.vault v) M.book).saying (fun u z a b c => h.2.reads rfl (.inr (.inr rfl)) (z.elim (lt · u a b c) id)) (fun l t c => ?_) sh).mono
    fun r r' z => ⟨congrArg some z.1, ⟨h.1, h.2.of_kin rfl z.2⟩, rfl⟩)
  split_ifs with w
  · exact ((h.2.facts _).number v rfl (sw l t c w) c).symm
  · have f := lt l .release (fun z => (t z).elim) (fun _ z => (w z).elim) fun _ => .inl rfl
    have := ((h.2.facts _).judged.2 f.1 (s.names.down C' v) rfl f.2.1).2
    rw [vals_down] at this; exact fun b => (this b).symm
theorem like_bare (h : Link R C C' g key s M M') {o : Opening} (e₁ : ∀ x ∈ (o.uses v).1, Fixable C C' s x.1 x.2) (e₂ : ∀ x ∈ (o.uses v).2, Fixable C C' s x v)
    (c : o = .second → v.poly = none ∧ Coined s.book v.list ∧ (v.chal ≠ none → (M'.values v.list).number = (vals R key s.vault v).number))
    (b : o = .third → ((M'.values v.list).bit ↔ (vals R key s.vault v).bit)) (r : o = .fourth ∨ o = .long → v.poly ≠ none ∧ (M'.values v.list).response = (vals R key s.vault v).response) :
    Alike₂ R C C' Q g key ((fun y => (some y.1, y.2)) <$> s.bares R C' key o v j) M (M'.baring C C' o v j) s := by
  simp only [Alike₂, State.bares, post, serve_map, serve_call, lean, showing, onCells_map, ← lift_baring (X := Bytes ⊕ Call W), relayed_lift, Functor.map_map]
  refine Twin.map (((h.2.kin (vals R key s.vault v) _).baring ?_ (fun x e => ⟨h.2.reads ?_ ?_ (e₁ x e), e₁ x e⟩) (fun x e => ⟨h.2.reads rfl (.inr (.inr rfl)) (e₂ x e), e₂ x e, ?_⟩)
    fun y => ?_).mono fun r r' z => ⟨z.2.1.symm.trans z.1, ⟨h.1, h.2.of_kin rfl z.2.2⟩, rfl⟩)
  · rw [h.2.book]; simp [knowing]
  · cases o <;> cases e <;> rfl
  · cases o <;> cases e; exacts [.inl rfl, .inr (.inr rfl)]
  · cases o
    case second =>
      rw [if_pos (c rfl).1]; refine ((c rfl).2.2 fun z => ?_).symm
      simp [Opening.uses, z] at e
    case fourth => rw [if_neg (r (.inl rfl)).1]; exact (r (.inl rfl)).2.symm
    all_goals cases e
  · cases o <;> simp only [Opening.cut, points, knowing]
    · rw [(h.2.facts _).coin (c rfl).2.1]; split_ifs with z; exacts [rfl, by rw [(c rfl).2.2 z]; rfl]
    · simp only [b rfl]; congr!
    · rw [(r (.inl rfl)).2]
    · rw [(r (.inr rfl)).2]
theorem like_vote (h : Link R C C' g key s M M') {w} : Alike₂ R C C' Q g key ((fun y => (some y.1, y.2)) <$> s.votes w j) M (M'.voting C w j) s := by
  simp only [Alike₂, State.votes, post, serve_map, serve_call, lean, Notes.voting, onCells_map, ← lift_voting (X := Bytes ⊕ Call W), relayed_map, relayed_lift, Functor.map_map]
  exact Twin.maps _ fun _ => ⟨rfl, h, rfl⟩
theorem like_count (h : Link R C C' g key s M M') {w G t u} {f : Finset p.Party → Relay R (Option (Sent W) × Notes W)} (k : ∀ G', Alike₂ R C C' Q g key (u G') M (f G') s) :
    Alike₂ R C C' Q g key (s.counting C C' w j G t u) M (M'.counted C C' w j G t >>= f) s := by
  simp only [Alike₂, State.counting, post, serve_seq, serve_call, lean, Notes.counted, onCells_map, ← lift_counted (X := Bytes ⊕ Call W), relayed_bind, relayed_map, relayed_lift,
    bind_map_left, h.2.book, h.2.names]
  refine Twin.same _ fun G' => ?_
  rw [if_pos fun i m => (mem_filter.1 m).2]
  have e : {i ∈ G' | i ∈ C ∨ i = j ∨ i ∈ s.voted C' w} = {i ∈ G' | i ∈ C ∨ i = j ∨ s.names.downVote C' w ∈ s.book.votes i} := by simp [State.voted]
  convert k {i ∈ G' | i ∈ C ∨ i = j ∨ i ∈ s.voted C' w} using 1
  rw [Alike₂, e]
theorem like_key (h : Link R C C' g key s M M') {k P u} {f : Relay R (Option (Sent W) × Notes W)} (y : P → Alike₂ R C C' Q g key u M f s)
    (n : ¬ P → Alike₂ R C C' Q g key (pure (none, s)) M f s) : Alike₂ R C C' Q g key (s.keying v j k P u) M (do if k = (← look (.key v j)) then f else pure (none, M')) s := by
  simp only [Alike₂, State.keying, post, serve_seq, serve_call, lean, onCells_map, ← lift_look (X := Bytes ⊕ Call W), relayed_bind, relayed_lift, bind_map_left]
  refine Twin.same _ fun b => ?_
  by_cases e : k = b
  · by_cases z : P
    · rw [if_pos ⟨e, z⟩, if_pos z, if_pos e]; exact y z
    · rw [if_neg fun w => z w.2, if_pos e]; exact n z
  · rw [if_neg fun w => e w.1, if_neg e]; exact like_pure h _
theorem like_no (h : Link R C C' g key s M M') {u} : Alike₂ R C C' Q g key (pure (none, s)) M (Notes.onward (none, M') u) s := like_pure h _
section
variable (ok : Bounded W C C')
include ok
theorem Notes₂.next (h : Notes₂ R C C' key s M M') (hs : s.book.Sound C) {s' : State W} {M₂ : Notes W} (q : Next C s.book s'.book) (m : More s.names s'.names)
    (f : ∀ l, Facts R C key s'.book s'.vault l (M₂.values l)) (n : M₂.names = s'.names) (a : s'.dead = s.dead := by rfl) (b : M₂.book = s'.book := by rfl)
    (c : M₂.sent = M'.sent := by rfl) (d : M₂.pads = M'.pads := by rfl) (e : M₂.set = M'.set := by rfl) : Notes₂ R C C' key s' M M₂ :=
  ⟨a ▸ h.alive, b, n, h.sent.trans c.symm, h.pads.trans d.symm, h.set.trans e.symm, f, fun u v z => (h.fixed u v (d ▸ z)).up hs ok q m⟩
/-- A step that keeps records and opened views. -/
theorem Notes₂.still (h : Notes₂ R C C' key s M M') (c : Core C C' g key s.book s.vault) (bk : Backed C s.book) {B V} (q : Next C s.book B ∧ Core C C' g key B V)
    (k : Kept s.book.made s.vault V) (a : B.records = s.book.records) (b : B.opened = s.book.opened) :
    Notes₂ R C C' key { s with book := B, vault := V } M { M' with book := B } :=
  h.next ok c.sound q.1 .refl (fun l => (h.facts l).same c q.2 ok q.1 k bk a b rfl rfl .rfl (.inl rfl)) h.names
theorem Notes₂.learn (h : Notes₂ R C C' key s M M') (c : Core C C' g key s.book s.vault) (bk : Backed C s.book) (l) (z : Option (Vec 5 Fq))
    (e : ∀ Z ∈ z, ∀ v, v.list = l → Third C s.book v → Z = (vals R key s.vault v).response) (o) (ho : o.getD {} = { response := z }) :
    Notes₂ R C C' key s M (M'.learn (R := R) l o) := by
  refine h.next ok c.sound (.quiet .same) .refl (fun l' => ?_) h.names rfl h.book
  simp only [Notes.learn, ho, update_apply]; split_ifs with w
  · subst w
    refine (h.facts l').same c c ok (.quiet .same) .refl bk rfl rfl rfl rfl (by simp) ?_
    rcases z with _ | Z; exacts [.inl rfl, .inr (e Z rfl)]
  · exact h.facts l'
theorem Link.refused (h : Link R C C' g key s M M') (l) : Link R C C' g key s M (Notes.learn (R := R) { M' with book := s.book } l none) :=
  ⟨h.1, Notes₂.learn (M' := { M' with book := s.book }) ok { h.2 with book := rfl } h.1.toCore h.1.asked l none nofun none rfl⟩
theorem like_ask {vs} (h : Notes₂ R C C' key s M { M' with values := vs }) {x₀} (hv : M'.values = update vs v.list x₀) (e₀ : x₀.coin = (vs v.list).coin ∧ x₀.number = (vs v.list).number ∧
      x₀.response = (vs v.list).response ∧ (x₀.bit → (vals R key s.vault v).bit ∨ (vs v.list).bit) ∧ ((vs v.list).bit → x₀.bit))
    (a : Almost C C' g key s v.list) (hk : s.book.key ≠ none) (t : Third C s.book v) {c : Out' W (α × State W)} {f}
    (k : ∀ M', Link R C C' g key (s.ask C C' key v.list) M M' → Asked (s.ask C C' key v.list).book v.list → Alike₂ R C C' Q g key c M (f M') (s.ask C C' key v.list)) :
    Alike₂ R C C' Q g key c M (M'.asking v.list >>= f) s := by
  rw [Notes.asking, bind_map_left]
  refine like_det (x := .ask v.list.coin) (pass_det (x := .ask v.list.coin) trivial M' s) ?_
  obtain ⟨gd, q, -⟩ := a.ask ok hk t
  have F := h.facts v.list
  obtain ⟨r, x₁, x₂, ⟨w, e⟩ | ⟨w, z, z₁, z₂, e⟩⟩ := run_ask a.toCore ok hk t <;> simp only [State.ask, e] at gd q k ⊢
  · have as : Asked s.book v.list := ⟨r, x₁, x₂, w⟩
    refine k _ ⟨gd, h.next ok a.sound (.quiet .same) .refl (fun l => ?_) h.names⟩ as
    simp only [Notes.learn, Det.cast, hv, update_self, update_idem, update_apply]; split_ifs with y
    · subst y
      have := (F.judged.2 as v rfl t).1
      exact F.same a.toCore a.toCore ok (.quiet .same) .refl a.asked rfl rfl e₀.1 e₀.2.1 ⟨fun b => (e₀.2.2.2.1 (b.resolve_left id)).elim this.2 id, fun b => .inr (e₀.2.2.2.2 b)⟩
        (.inl e₀.2.2.1)
    · exact h.facts l
  · have rc (m) : (s.book.note { r with passed := some z.isSome }).records m = if m = v.list.coin then some _ else s.book.records m := note_records.trans (by rw [← x₂])
    have as : Asked (s.book.note { r with passed := some z.isSome }) v.list := ⟨_, (rc _).trans (if_pos rfl), x₂, nofun⟩
    have no : ¬ (vs v.list).bit := F.judged.1 fun ⟨r', y₁, _, y₃⟩ => by cases x₁.symm.trans y₁; exact y₃ w
    refine k _ ⟨gd, h.next ok a.sound q .refl ?_ h.names⟩ as
    simp only [Notes.learn, Det.cast, hv, update_self, update_idem]
    refine facts_at a.toCore gd.toCore ok q .refl a.asked h.facts (fun n x y => ?_) (fun _ => .inl) (F.mk' a.toCore ok .refl (fun _ => .inl ⟨.inl ⟨r, x₁, x₂⟩, e₀.1⟩)
      (fun u _ y _ => .inl ⟨(showed_ask x₁ (by rw [x₂]) u).1 y, e₀.2.1⟩) ⟨fun n => (n as).elim, fun _ u y t' => ?_⟩)
    · rw [rc] at y; split_ifs at y; exacts [by cases y; exact .inr x₂, .inl y]
    · obtain rfl := a.third_one ok t t' y
      refine ⟨⟨fun b => b.elim z₁.1 fun b => (e₀.2.2.2.1 b).resolve_right no, fun b => .inl (z₁.2 b)⟩, fun b => ?_⟩
      obtain ⟨Z, rfl⟩ := Option.ne_none_iff_exists'.1 (z₁.2 b); exact z₂ Z rfl
variable (h : Link R C C' g key s M M')
include h
theorem like_onward {x : Call W} {c₀ : Relay R (Option (Shown W) × Notes W)} (e : (relayed g C C' Q key c₀ (s.book, s.vault)).Same
      (pure (((s.run C C' key x).1, { M' with book := (s.run C C' key x).2.book }), (s.run C C' key x).2.book, s.vault))) (hx : Det x) {P a B u}
    (E : Either (s.run C C' key x) s P a B) {f : Option (Shown W) × Notes W → Relay R (Option (Sent W) × Notes W)}
    (no : Alike₂ R C C' Q g key (pure (none, s)) M (f (none, { M' with book := s.book })) s)
    (yes : s.book.key ≠ none → P → Next C s.book B ∧ Core C C' g key B s.vault →
      Alike₂ R C C' Q g key ((fun y => (some y.1, y.2)) <$> u { s with book := B }) M (f (some a, { M' with book := B })) { s with book := B }) :
    Alike₂ R C C' Q g key (State.onward (s.run C C' key x) u) M (c₀ >>= f) s := by
  refine like_det e ?_
  rcases E with ⟨E, -⟩ | ⟨k, z, E⟩ <;> rw [E]
  exacts [no, by rw [onward_some]; exact yes k z (Either.core E h.1.toCore ok hx)]
omit ok in
theorem Link.book : Link R C C' g key s M { M' with book := s.book } := ⟨h.1, { h.2 with book := rfl }⟩
theorem Link.still {B} (gd : Good C C' g key { s with book := B }) (q : Next C s.book B ∧ Core C C' g key B s.vault) (a : B.records = s.book.records) (b : B.opened = s.book.opened) :
    Link R C C' g key { s with book := B } M { M' with book := B } := ⟨gd, h.2.still ok h.1.toCore h.1.asked q .refl a b⟩
theorem like_hold (j y x) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.hold j y x)) M (M'.move C C' (.hold j y x)) s := by
  rw [State.act, Notes.move, ← bind_pure_comp]
  refine like_det (x := .hold j y) (pass_det (x := .hold j y) trivial M' s) ?_
  rcases run_hold (C := C) (C' := C') (key := key) (s := s) (j := j) y with ⟨E, -⟩ | ⟨-, z, E⟩ <;> rw [E]
  · exact like_pure h.book _
  · have c := Either.core E h.1.toCore ok
    exact Twin.pure ⟨rfl, ⟨h.1.hold ok c, h.2.next ok h.1.sound c.1 (more_named s.names y x) (h.2.still ok h.1.toCore h.1.asked c .refl rfl rfl).facts
      (congrArg (named · y x) h.2.names)⟩, rfl⟩
theorem like_list (j l) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.list j l)) M (M'.move C C' (.list j l)) s := by
  simp only [State.act, Notes.move]
  refine like_onward (x := .list j l) ok h (pass_det (x := .list j l) trivial M' s) trivial (run_list l) (like_no (h.refused ok l)) fun _ z c => ?_
  have gd := h.1.list ok z c rfl
  refine like_eq (onward_some'.trans (list_eq ..)) ?_
  by_cases w : (s.book.listed j l).Agreed C (base W l)
  · simp only [if_pos w] at c gd ⊢
    have rc (m) : (s.book.completed j l (s.vault.base.coins l.coin)).records m = if m = l.coin then some _ else s.book.records m := note_records (B := s.book.listed j l)
    have un := h.1.sound.untossed ok z w
    have l₁ : Notes₂ R C C' key { s with book := s.book.completed j l (s.vault.base.coins l.coin) } M (Notes.learn (R := R)
        { M' with book := s.book.completed j l (s.vault.base.coins l.coin) } l (some { toss := some (s.vault.base.coins l.coin) })) := by
      refine h.2.next ok h.1.sound c.1 .refl (facts_at h.1.toCore c.2 ok c.1 .refl h.1.asked h.2.facts (fun n x y => ?_) (fun _ => .inl)
        ((h.2.facts l).mk' h.1.toCore ok .refl (fun _ => .inr rfl) (fun u _ y _ => .inl ⟨(showed_complete un u).1 y, rfl⟩)
        ((h.2.facts l).judged.up h.1.toCore c.2 ok c.1 .refl h.1.asked (fun ⟨r, y₁, _, y₃⟩ => ?_) (by simp) (.inl rfl)))) h.2.names
      · rw [rc] at y; split_ifs at y; exacts [by cases y; exact .inr rfl, .inl y]
      · rw [rc, if_pos rfl] at y₁; cases y₁; exact (y₃ rfl).elim
    refine like_send ⟨gd, l₁⟩ (fun _ => rfl) (fun _ u a _ _ => ?_) fun _ t => (t rfl).elim
    rw [a rfl]; exact .inl ⟨_, (rc _).trans (if_pos rfl), rfl⟩
  · simp only [if_neg w] at c gd ⊢
    have l₁ := h.still ok gd c rfl rfl
    exact like_send ⟨gd, l₁.2.learn ok c.2 gd.asked l none nofun (some {}) rfl⟩ (fun _ => rfl) (fun b => (w b).elim) fun b => (w b).elim
theorem like_number (j n t y) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.number j n t y)) M (M'.move C C' (.number j n t y)) s := by
  simp only [State.act, Notes.move, Alike₂]
  rw [relayed_bind, Notes.pass, relayed_map, relayed, serve_call, serve_seq, serve_sample, bind_map_left, bind_map_left]
  refine Twin.bind (Rel := fun r r' => r ∈ (s.law g C C' Q key (.number j n t)).support ∧ r' = ((r.1, r.2.book), r.2.book, r.2.vault))
    (Twin.draws (coupled_self _ fun a e => ⟨(PMF.mem_support_map_iff ..).2 ⟨a, e, rfl⟩, rfl⟩)) ?_
  rintro r _ ⟨hr, rfl⟩
  by_cases a : s.book.key ≠ none ∧ ∃ v, s.book.Numbers j n v
  swap
  · rw [State.law, number_refused a, lawWith_pure, PMF.pure_map] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact like_pure h.book _
  obtain ⟨hk, v, a⟩ := a
  obtain ⟨B₁, V, e, c, k, -⟩ := h.1.law ok _ hr
  obtain ⟨μ, w⟩ := law_number' (C := C) (C' := C') (Q := Q) (g := g) (key := key) (x := t) hk a
  rw [w] at hr
  obtain ⟨⟨π, V'⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨rfl, rfl, -⟩ := State.mk.inj e
  have hs := h.1.sound
  obtain ⟨e₀, e₁, e₂, -⟩ := afterNumber_eq (C := C) (key := key) (V := V') (B := s.book) (j := j) (n := n) (v := v.tossed t π) (t := t)
  obtain ⟨x₁, x₂, -⟩ := hs.held j n v a.list
  have np : (v.tossed t π).poly = none := by rw [hs.numbers_base a]; rfl
  have ls : (afterNumber C key V' s.book j n (v.tossed t π) t).2.lists j n = some (v.tossed t π) := by rw [e₂, send_lists, if_pos ⟨rfl, x₁.symm⟩]
  have gd := h.1.number ok (y := y) a c
  obtain ⟨sh, e₀⟩ := Option.isSome_iff_exists.1 e₀
  simp only [e₀, onward_some, onward_some', ls, Option.elim_some]
  rw [number_eq (v := v.tossed t π) (Option.some_ne_none t) np]
  have F := h.2.facts v.list
  unfold afterNumber at e₀ c gd ⊢
  by_cases w : s.book.Open C j n (v.tossed t π)
  · simp only [if_pos w] at e₀ c gd ⊢; cases e₀
    have l₁ := (h.2.still ok h.1.toCore h.1.asked c k rfl rfl).learn ok c.2 gd.asked v.list none nofun (some {}) rfl
    have l₂ : Notes₂ R C C' key { s with book := s.book.send j (v.tossed t π), vault := V', names := s.names.name (v.tossed t π) y } M
        { Notes.learn (R := R) { M' with book := s.book.send j (v.tossed t π) } v.list (some {}) with names := M'.names.name (v.tossed t π) y } :=
      l₁.next ok c.2.sound (.quiet .same) (more_name ..) l₁.facts (by rw [h.2.names])
    refine like_send ⟨gd, l₂⟩ nofun (fun b u _ z _ => ?_) fun b _ z _ => ?_
    · obtain ⟨r, x⟩ := gd.full.listed j v.list (c.1.grows.called j (hs.views j v x₂).2.1) fun i m => (gd.sound.views i _ (b i m)).2.1
      rw [z nofun np]; exact .inl ⟨r, x⟩
    · obtain ⟨r, y', x⟩ := gd.full.numbered j _ (send_called.2 (.inl ⟨rfl, rfl⟩)) np z b
      exact .inr ⟨_, r, y', x⟩
  · simp only [if_neg w] at e₀ c gd ⊢; cases e₀
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun z => w (.inl z)
    obtain ⟨y₁, y₂⟩ := hs.aligned ok a hr (not_not.1 fun z => w (.inr (.inr z)))
    have cn := (hs.records n r hr).coin
    simp only [hr, Option.getD_some] at c gd ⊢
    have rc (m y') : (s.book.numbered j (v.tossed t π) r t y').records m = if m = n then some _ else s.book.records m :=
      (note_records (B := s.book.send j _)).trans (by rw [← cn]; rfl)
    generalize hy : V'.value key (v.tossed t π).attempt (v.tossed t π).kit ((v.tossed t π).chal.getD 0) = y' at c gd ⊢
    have l₁ : Notes₂ R C C' key { s with book := s.book.numbered j (v.tossed t π) r t y', vault := V', names := s.names.name (v.tossed t π) y } M
        { Notes.learn (R := R) { M' with book := s.book.numbered j (v.tossed t π) r t y' } v.list (some { value := some y' }) with names := M'.names.name (v.tossed t π) y } := by
      refine h.2.next ok hs c.1 (more_name ..) (facts_at h.1.toCore c.2 ok c.1 k h.1.asked h.2.facts (fun m x z => ?_) (fun _ => .inl)
        (F.mk' h.1.toCore ok k (fun _ => .inl ⟨.inl ⟨r, x₁ ▸ hr, y₁⟩, rfl⟩) (fun u l z _ => ?_) (F.judged.up h.1.toCore c.2 ok c.1 k h.1.asked (fun ⟨r', z₁, z₂, z₃⟩ => ?_)
        (by simp) (.inl rfl)))) (by rw [h.2.names])
      · rw [rc] at z; split_ifs at z; exacts [by cases z; exact .inr y₁, .inl z]
      · rw [c.2.sound.showed_one ok ((showed_numbered hr cn y₂ _).2 (.inl rfl)) z (l ▸ .refl _)]; exact .inr hy.symm
      · rw [rc, if_pos x₁] at z₁; cases z₁; exact ⟨r, x₁ ▸ hr, y₁, z₃⟩
    refine like_send ⟨gd, l₁⟩ nofun (fun _ u _ z _ => ?_) fun _ _ _ _ => (showed_numbered hr cn y₂ _).2 (.inl rfl)
    rw [z nofun np]; exact .inl ⟨_, (rc ..).trans (if_pos x₁), y₁⟩
theorem like_release (j n P k) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.release j n P k)) M (M'.move C C' (.release j n P k)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  rcases ho : s.book.lists j n with _ | v
  · exact like_pure h _
  simp only [Option.elim_some]
  split_ifs with a
  swap; · exact like_pure h _
  refine like_key h (fun _ => like_onward (x := .release j n ((s.names.down C' (v.third P)).poly.getD 0)) ok h (pass_det (x := .release j n ((s.names.down C' (v.third P)).poly.getD 0)) trivial _ s) trivial (run_release ho _) (like_no h.book) fun hk ⟨c, t, _⟩ q => ?_) fun z => like_det (x := .release j n ((s.names.down C' (v.third P)).poly.getD 0)) (pass_det (x := .release j n ((s.names.down C' (v.third P)).poly.getD 0)) trivial _ s) ?_
  swap
  · rcases run_release (C := C) (C' := C') (key := key) ho _ with ⟨E, -⟩ | ⟨-, ⟨_, t, -⟩, -⟩
    exacts [by rw [E]; exact like_no h.book, (z t.keyed).elim]
  obtain ⟨al, gd⟩ := h.1.release ok t q
  have l₁ := h.2.still ok h.1.toCore h.1.asked q .refl rfl rfl
  have tn : (v.third P).toss ≠ none := ((q.2.sound.views j _ (send_called.2 (.inl ⟨rfl, rfl⟩))).2.2.1.third nofun).1
  refine like_eq onward_some' ?_
  by_cases l : (s.book.send j (s.names.down C' (v.third P))).Agreed C (s.names.down C' (v.third P))
  · have th : Third C (s.book.send j (s.names.down C' (v.third P))) (s.names.down C' (v.third P)) := ⟨nofun, .inl ⟨⟨j, send_called.2 (.inl ⟨rfl, rfl⟩)⟩, l⟩⟩
    erw [if_pos l, if_pos l]
    refine like_ask (v := s.names.down C' (v.third P)) ok l₁ (update_eq_self ..).symm ⟨rfl, rfl, rfl, .inr, id⟩ al hk th fun M₂ z as => ?_
    obtain ⟨-, y, B₁, w, -⟩ := Almost.ask (v := s.names.down C' (v.third P)) al ok hk th
    refine like_eq (release_eq (v := v.third P) tn a.1 nofun _ rfl _) ?_
    refine like_send z (fun x => (tn x).elim) (fun _ u _ _ x => ?_) fun _ _ _ => nofun
    have kn : Known s.names (v.third P) := al.later j (s.names.down C' (v.third P)) (.inl ⟨send_called.2 (.inl ⟨rfl, rfl⟩), tn⟩)
    rcases x nofun with rfl | rfl <;> exact ⟨as, by rw [ask_names]; exact Third.up th y.grows, by rw [ask_names]; exact kn⟩
  · erw [if_neg l, if_neg l, pure_bind]
    refine like_eq (release_eq (v := v.third P) tn a.1 nofun _ rfl _) ?_
    exact like_send ⟨gd l, l₁⟩ (fun x => (tn x).elim) (fun b => (l b).elim) fun b => (l b).elim
theorem like_burn (j v G t y) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.burn j v G t y)) M (M'.move C C' (.burn j v G t y)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  have h' : Link R C C' g key { s with names := s.names.name v y } M { (⟨s.book, s.names, vs, a₁, a₂, a₃⟩ : Notes W) with names := s.names.name v y } :=
    ⟨h.1.names (more_name ..), h.2.next ok h.1.sound (.quiet .same) (more_name ..) h.2.facts rfl rfl h.2.book⟩
  simp only [State.act, Notes.move]
  refine like_count h' fun G' => ?_
  refine like_onward (x := .burn j ((s.names.name v y).down C' v) G') ok h' (pass_det (x := .burn j ((s.names.name v y).down C' v) G') trivial _ _) trivial run_burn ?_ fun _ z c => ?_
  · exact (like_no h'.book)
  exact like_eq onward_some' (like_vote (h'.still ok (h'.1.burn (v := (s.names.name v y).down C' v) ok (known_name _ v y) (h'.1.burn_marks ok z) c) c rfl rfl))
theorem like_pass (j v P) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.pass j v P)) M (M'.move C C' (.pass j v P)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  exact like_onward (x := .pass j (s.names.down C' v) (s.names.downBit C' v P)) ok h (pass_det (x := .pass j (s.names.down C' v) (s.names.downBit C' v P)) trivial _ s) trivial (run_pass _) (like_no h.book) fun _ _ c => like_eq onward_some' (like_vote (h.still ok (h.1.vote ok (fun _ e => by cases e) c) c rfl rfl))
theorem like_show (j n k) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.show j n k)) M (M'.move C C' (.show j n k)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  rcases ho : s.book.lists j n with _ | v
  · exact like_pure h _
  simp only [Option.elim_some, show (s.names.up C' v).poly ≠ none ↔ v.poly ≠ none by simp [Names.up]]
  split_ifs with a
  swap; · exact like_pure h _
  refine like_key h (fun _ => like_onward (x := .show j n) ok h (pass_det (x := .show j n) trivial _ s) trivial (run_show ho) (like_no h.book) fun _ _ c => like_eq onward_some' (like_vote (h.still ok (h.1.vote ok (fun _ e => by cases e) c) c rfl rfl)))
    fun z => like_det (x := .show j n) (pass_det (x := .show j n) trivial _ s) ?_
  rcases run_show (C := C) (C' := C') (key := key) ho with ⟨E, -⟩ | ⟨-, t, -⟩
  exacts [by rw [E]; exact like_no h.book, (z t.2).elim]
theorem like_dispute (j v G t) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.dispute j v G t)) M (M'.move C C' (.dispute j v G t)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  refine like_count h fun G' => ?_
  refine like_onward (x := .dispute j (s.names.down C' v) G') ok h (pass_det (x := .dispute j (s.names.down C' v) G') trivial _ s) trivial run_dispute ?_ fun hk z c => ?_
  · exact (like_no (h.refused ok _))
  have q : s.book.Quorum C (.burn (s.names.down C' v)) := ⟨_, z.2⟩
  have F := h.2.facts v.list
  refine like_eq onward_some' ?_
  by_cases w : v.poly = none
  · simp only [down_poly, w, if_true, down_none w] at c q ⊢
    have gd := h.1.still ok c rfl rfl rfl (fun _ _ => id) fun _ _ => .inl
    have co : Coined { s.book with opened := insert v s.book.opened } v.list := .inr ⟨v, .inl rfl, rfl⟩
    have l₁ : Notes₂ R C C' key { s with book := { s.book with opened := insert v s.book.opened } } M (Notes.learn (R := R) { (⟨s.book, s.names, vs, a₁, a₂, a₃⟩ : Notes W) with book := { s.book with opened := insert v s.book.opened } }
        v.list (some { toss := some (s.vault.base.coins v.list.coin), value := v.chal.map (s.vault.value key v.attempt v.kit) })) := by
      refine h.2.next ok h.1.sound c.1 .refl (facts_at h.1.toCore c.2 ok c.1 .refl h.1.asked h.2.facts (fun _ _ => .inl) (fun u e => e.symm.imp_right (by rintro rfl; rfl))
        (F.mk' h.1.toCore ok .refl (fun _ => .inr rfl) (fun u l y x => .inr ?_) (F.judged.up h.1.toCore c.2 ok c.1 .refl h.1.asked id (by simp) (.inl rfl)))) h.2.names
      obtain rfl := c.2.sound.showed_one ok (.inl (.inl rfl)) y (l ▸ .refl _)
      obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 x
      simp only [vals, e]; rfl
    refine like_bare ⟨gd, l₁⟩ (by rintro _ ⟨⟩; exact co) (fun x e => ?_) (fun _ => ⟨w, co, (l₁.facts _).number v rfl (.inl (.inl rfl))⟩) nofun (by simp)
    simp only [Opening.uses] at e; split_ifs at e <;> cases e; exact co
  · simp only [down_poly, w, if_false] at c ⊢
    have al := h.1.tells ok c
    have th : Third C _ (s.names.down C' v) := ⟨mt down_poly.1 w, .inr (Quorum.up q c.1.grows)⟩
    have l₁ := h.2.still ok h.1.toCore h.1.asked c .refl rfl rfl
    refine like_ask (v := s.names.down C' v) (vs := vs) (M' := Notes.learn (R := R) ⟨_, s.names, vs, a₁, a₂, a₃⟩ v.list (some { bit := s.vault.Bit v.kit (s.names.down C' v).number }))
      ok l₁ rfl ⟨rfl, rfl, rfl, id, .inr⟩ al hk th fun M₂ y as => ?_
    obtain ⟨-, nx, B₁, e, -⟩ := Almost.ask (v := s.names.down C' v) al ok hk th
    have := ((y.2.facts _).judged.2 as (s.names.down C' v) rfl (Third.up th nx.grows)).1
    rw [vals_down] at this
    exact like_bare y (by rintro _ ⟨⟩; exact ⟨as, by rw [ask_names]; exact Third.up th nx.grows, by rw [ask_names]; exact (burnt_facts h.1 z.1).2.1⟩) nofun nofun (fun _ => this) (by simp)
theorem like_finish (j v P G t) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.finish j v P G t)) M (M'.move C C' (.finish j v P G t)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  refine like_count h fun G' => ?_
  refine like_onward (x := .finish j (s.names.down C' v) (s.names.downBit C' v P) G') ok h (pass_det (x := .finish j (s.names.down C' v) (s.names.downBit C' v P) G') trivial _ s) trivial (run_finish _) ?_ fun hk z c => ?_
  · exact (like_no (h.refused ok _))
  have l₁ := h.still ok (h.1.still ok c rfl rfl rfl (fun _ _ => id) fun _ _ => .inl) c rfl rfl
  have th : Third C s.book (s.names.down C' v) := ⟨(h.1.pass_burn ok ⟨_, z.2.2⟩).2, .inr (h.1.pass_burn ok ⟨_, z.2.2⟩).1⟩
  refine like_eq onward_some' ?_
  refine like_bare ⟨l₁.1, l₁.2.learn ok c.2 l₁.1.asked v.list (some (respond key s.vault (s.names.down C' v))) (by
    rintro _ ⟨⟩ u l t; rw [c.2.third_one ok (v := s.names.down C' v) th t l]; rfl) _ rfl⟩ nofun ?_ nofun nofun fun _ => ⟨mt down_poly.2 th.1, by simp [Notes.learn]; rfl⟩
  rintro _ ⟨⟩; exact ⟨h.1.told j (s.names.down C' v) (h.1.sound.passes j _ _ z.1).1, th, (burnt_facts h.1 z.2.1).2.1⟩
theorem like_help (j v G t) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.help j v G t)) M (M'.move C C' (.help j v G t)) s := by
  obtain ⟨B', N', vs, a₁, a₂, a₃⟩ := M'
  obtain rfl : N' = s.names := h.2.names
  obtain rfl : B' = s.book := h.2.book
  simp only [State.act, Notes.move]
  refine like_count h fun G' => ?_
  refine like_onward (x := .help j (s.names.down C' v) G') ok h (pass_det (x := .help j (s.names.down C' v) G') trivial _ s) trivial run_help ?_ fun hk z c => ?_
  · exact (like_no (h.refused ok _))
  have l₁ := h.still ok (h.1.help ok z c) c rfl rfl
  obtain ⟨i, m⟩ := honest_one ok.few z.votes.1
  have f := c.2.firm_unlock ok (v := s.names.down C' v) (z.votes.2 i m)
  refine like_eq onward_some' ?_
  refine like_bare ⟨l₁.1, l₁.2.learn ok c.2 l₁.1.asked v.list (some (respond key s.vault (s.names.down C' v))) ?_ _ rfl⟩ nofun nofun nofun nofun
    fun _ => ⟨mt down_poly.2 z.poly, by simp [Notes.learn]; rfl⟩
  rintro _ ⟨⟩ u l t
  obtain ⟨r, y, -, -, x₁, -, x₃, -⟩ := c.2.third_true ok t
  have := c.2.firm_one ok f (c.2.firm_numbered ok x₁ x₃) ((show u.second.list = _ from l) ▸ .refl _)
  simp only [vals, respond, View.attempt, l, show u.chal = v.chal from (congrArg View.chal this :)]; rfl
theorem like_call (x) : Alike₂ R C C' Q g key (s.act R g C C' Q key (.call x)) M (M'.move C C' (.call x)) s := by
  simp only [State.act, Notes.move]
  split_ifs with hx
  swap; · exact like_pure h _
  rw [Alike₂, Notes.pass, relayed_map, relayed, serve_call, serve_sample]
  refine Twin.map (Twin.draws (coupled_self _ fun a e => ?_))
  obtain ⟨B₁, V, e₁, c, k, z⟩ := h.1.law (Q := Q) ok x ((PMF.mem_support_map_iff ..).2 ⟨a, e, rfl⟩)
  obtain ⟨rfl, rfl, -⟩ := State.mk.inj e₁
  exact ⟨rfl, ⟨(z hx).2, h.2.still ok h.1.toCore h.1.asked c k (z hx).1.records (z hx).1.opened⟩, rfl⟩
theorem like_move (x : Move W) : Alike₂ R C C' Q g key (s.act R g C C' Q key x) M (M'.move C C' x) s := by
  cases x
  case hash z =>
    have e : ((M'.set z).elim (look (.hash z)) pure : Relay R _) = lift ((M'.set z).elim (look (.hash z)) pure) := by rw [lift_elim, lift_look]; rfl
    simp only [Alike₂, State.act, Notes.move, post, serve_map, serve_call, lean, onCells_map, h.2.set, e, relayed_map, relayed_lift, Functor.map_map]
    exact Twin.maps _ fun _ => ⟨rfl, h, rfl⟩
  exacts [like_hold ok h _ _ _, like_list ok h _ _, like_number ok h _ _ _ _, like_release ok h _ _ _ _, like_burn ok h _ _ _ _ _, like_dispute ok h _ _ _ _, like_pass ok h _ _ _,
    like_finish ok h _ _ _ _ _, like_show ok h _ _ _, like_help ok h _ _ _ _, like_call ok h _]
end
theorem lean_le (ok : Bounded W C C') (A : Player W (Bytes × Sig)) :
    win (lean R C C') {} (outer R g C C' Q A) ≤ fixed (V := fun _ => Out) g (LargeRobust.game C C' Q (translate R C C' A)) True := by
  rw [fixed_translated, win_outer]
  refine mean_mono _ fun key _ => score_twin (fun u t => Link R C C' g key u.1 u.2 t.1 ∧ t.2 = (u.1.book, u.1.vault)) (fun x u t h => ?_)
    ⟨⟨.first, id, rfl, rfl, rfl, rfl, rfl, fun l => ⟨by simp [Coined], by simp [Showed], by simp, by simp [Asked]⟩, by simp⟩, rfl⟩ A
    (fun _ _ => by split_ifs; exacts [le_rfl, last_le ..]) fun a u t h => by rw [if_neg h.1.2.alive, h.2]
  obtain ⟨s, M⟩ := u; obtain ⟨M', _⟩ := t; obtain ⟨h, rfl⟩ := h
  rcases x with x | x
  · exact Twin.pure ⟨rfl, h, rfl⟩
  · simp only [beside, host, State.move, if_neg h.2.alive, translated]
    exact Twin.map (like_move ok h x)

end LargeRobust.Wire.Ends
