import Pingo.Game.Wire.Steps
import Pingo.Game.Inner.Ledger.Lookup

/-! # Pingo: what the calls of an honest folding leave true -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- A call of the proof of `j` on the content `ct`. -/
def Folds (ct : Dig) (j : Place Γ) : Inner Γ → Prop
  | .prove c _ p | .weights c p _ | .coin c p _ => c = ct ∧ p = j
  | _ => False
/-- Such a call, a guess or a read. -/
def Moves (ct : Dig) (j : Place Γ) : Inner Γ → Prop
  | .prove c _ p | .weights c p _ | .coin c p _ => c = ct ∧ p = j
  | .tryLeaf .. | .trySd .. | .tryTurn .. | .tryGate .. | .tryKey .. | .read .. => True
  | _ => False
theorem Folds.moves {ct : Dig} {j : Place Γ} {x : Inner Γ} (f : Folds ct j x) : Moves ct j x := by
  cases x <;> first | exact f | exact f.elim
theorem tries_moves {x : Inner Γ} (f : tries x) (ct : Dig) (j : Place Γ) : Moves ct j x := by
  cases x <;> first | exact f | exact f.elim
theorem Moves.about {ct : Dig} {j : Place Γ} {x : Inner Γ} (f : Moves ct j x) {l : Ledger Γ} {y} (e : Ledger.about l x = some y) :
    (l.place ct).map (·.1, j) = some y := by
  cases x with
  | prove c k p => obtain ⟨rfl, rfl⟩ := f; exact e
  | weights c p w => obtain ⟨rfl, rfl⟩ := f; exact e
  | coin c p w => obtain ⟨rfl, rfl⟩ := f; exact e
  | tryLeaf | trySd | tryTurn | tryGate | tryKey | read => cases e
  | _ => exact f.elim
/-- The ledger `l'` is `l` with such calls in front. -/
structure Agree (ct : Dig) (j : Place Γ) (l l' : Ledger Γ) : Prop where
  layout : l'.layout = l.layout
  listed : l'.listed = l.listed
  place : l'.place = l.place
  scene : l'.scene = l.scene
  twist : l'.twist = l.twist
  scored : l'.scored = l.scored
  tossed : l'.tossed = l.tossed
  about : Ledger.about l' = Ledger.about l
  has : ∀ y, ¬ Moves ct j y → (l'.Has y ↔ l.Has y)
  got : ∀ y, ¬ Moves ct j y → l'.got y = l.got y
  proved : ∀ c p, ¬ (c = ct ∧ p = j) → l'.proved c p = l.proved c p
  weighed : ∀ c p, ¬ (c = ct ∧ p = j) → l'.weighed c p = l.weighed c p
  folded : ∀ c p, ¬ (c = ct ∧ p = j) → l'.folded c p = l.folded c p
  keeps : ∀ c p y, l.proved c p = some y → l'.proved c p = some y
  mem : ∀ e ∈ l', e ∈ l ∨ Moves ct j e.1
theorem Agree.refl (ct : Dig) (j : Place Γ) (l : Ledger Γ) : Agree ct j l l :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => .rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => id, fun _ => .inl⟩
theorem Agree.trans {ct : Dig} {j : Place Γ} {l l' l'' : Ledger Γ} (A : Agree ct j l l') (B : Agree ct j l' l'') : Agree ct j l l'' :=
  ⟨B.layout.trans A.layout, B.listed.trans A.listed, B.place.trans A.place, B.scene.trans A.scene, B.twist.trans A.twist,
    B.scored.trans A.scored, B.tossed.trans A.tossed, B.about.trans A.about, fun y n => (B.has y n).trans (A.has y n),
    fun y n => (B.got y n).trans (A.got y n), fun c p n => (B.proved c p n).trans (A.proved c p n),
    fun c p n => (B.weighed c p n).trans (A.weighed c p n), fun c p n => (B.folded c p n).trans (A.folded c p n),
    fun c p y e => B.keeps c p y (A.keeps c p y e), fun e m => (B.mem e m).elim (A.mem e) .inr⟩
theorem tries_agree {x : Inner Γ} (f : tries x) (a : x.Ans) (l : Ledger Γ) (ct : Dig) (j : Place Γ) : Agree ct j l (⟨x, a⟩ :: l) := by
  have ne : ∀ y, ¬ Moves ct j y → y ≠ x := fun y h e => h (e ▸ tries_moves f ct j)
  have has : ∀ y, ¬ Moves ct j y → (Ledger.Has (⟨x, a⟩ :: l) y ↔ l.Has y) := fun y h => by simp [ne y h]
  have got : ∀ y, ¬ Moves ct j y → Ledger.got (⟨x, a⟩ :: l) y = l.got y := fun y h => Ledger.got_skip (ne y h)
  have mem : ∀ e ∈ (⟨x, a⟩ :: l : Ledger Γ), e ∈ l ∨ Moves ct j e.1 := fun e m =>
    (List.mem_cons.1 m).elim (fun e => .inr (e ▸ tries_moves f ct j)) .inl
  cases x
  all_goals first
    | exact f.elim
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has, got, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => h, mem⟩
theorem quiet_agree {C : Finset (Party Γ)} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') (ct : Dig) (j : Place Γ) :
    Agree ct j s.ledger s'.ledger := by
  obtain ⟨l, e, t⟩ := q.ledger
  rw [e]; clear e
  induction l with
  | nil => exact .refl ..
  | cons x l ih => exact (ih fun e m => t e (List.mem_cons_of_mem _ m)).trans (tries_agree (t x List.mem_cons_self) x.2 _ ct j)
theorem quiet_folds {C : Finset (Party Γ)} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') (ct : Dig) (j : Place Γ) :
    s'.ledger.proved ct j = s.ledger.proved ct j ∧ s'.ledger.weighed ct j = s.ledger.weighed ct j ∧
      s'.ledger.folded ct j = s.ledger.folded ct j ∧ ∀ k, s'.ledger.Has (.prove ct k j) ↔ s.ledger.Has (.prove ct k j) := by
  obtain ⟨c, ne⟩ := exists_ne ct
  have A := quiet_agree q c j
  have n : ¬ (ct = c ∧ j = j) := fun e => ne e.1.symm
  exact ⟨A.proved _ _ n, A.weighed _ _ n, A.folded _ _ n, fun k => A.has _ n⟩

theorem Folds.agree {ct : Dig} {j : Place Γ} {x : Inner Γ} (f : Folds ct j x) (a : x.Ans) {l : Ledger Γ} {C T pick}
    (al : Ledger.Allows C T l pick x) :
    Agree ct j l (⟨x, a⟩ :: l) := by
  have ne : ∀ y, ¬ Moves ct j y → y ≠ x := fun y h e => h (e ▸ f.moves)
  have mem : ∀ e ∈ (⟨x, a⟩ :: l : Ledger Γ), e ∈ l ∨ Moves ct j e.1 := fun e m =>
    (List.mem_cons.1 m).elim (fun e => .inr (e ▸ f.moves)) .inl
  have has : ∀ y, ¬ Moves ct j y → (Ledger.Has (⟨x, a⟩ :: l) y ↔ l.Has y) := fun y h => by simp [ne y h]
  have got : ∀ y, ¬ Moves ct j y → Ledger.got (⟨x, a⟩ :: l) y = l.got y := fun y h => Ledger.got_skip (ne y h)
  cases x with
  | prove c k p =>
    obtain ⟨rfl, rfl⟩ := f
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has, got,
      fun c p h => Ledger.proved_other fun e => h (by cases e; exact ⟨rfl, rfl⟩), fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun c p y h => (Ledger.proved_other fun e => by cases e; exact al.1 _ ⟨_, Ledger.proved_mem h⟩).trans h, mem⟩
  | weights c p w =>
    obtain ⟨rfl, rfl⟩ := f
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has, got, fun _ _ _ => rfl,
      fun c p h => (Ledger.weighed_hit ..).trans (if_neg fun e => h (by cases e; exact ⟨rfl, rfl⟩)), fun _ _ _ => rfl, fun _ _ _ h => h, mem⟩
  | coin c p w =>
    obtain ⟨rfl, rfl⟩ := f
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, has, got, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun c p h => (Ledger.folded_hit ..).trans (if_neg fun e => h (by cases e; exact ⟨rfl, rfl⟩)), fun _ _ _ h => h, mem⟩
  | _ => exact f.elim

/-- The state after such a call, with the table `T`. -/
def moved (s : Mir Γ) (l : Ledger Γ) (T : Tab (Ora.Ans (Γ := Γ))) (K : List (Other Γ)) (bad : Prop)
    (vals : Dig → Place Γ → Option (Relation.Public × Shared ℤ))
    (vecs : Dig → Place Γ → (ℕ → F) × (ℕ → F)) : Mir Γ :=
  ⟨{ s.book with table := T, calls := K }, l, s.foul, { s.truth with vals := vals, vecs := vecs, bad := bad }⟩

variable {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ} {ct : Dig} {j : Place Γ}
  {l : Ledger Γ} {T : Tab (Ora.Ans (Γ := Γ))} {K : List (Other Γ)} {bad : Prop} {vals : Dig → Place Γ → Option (Relation.Public × Shared ℤ)}
  {vecs : Dig → Place Γ → (ℕ → F) × (ℕ → F)}
namespace Agree
variable (A : Agree ct j s.ledger l)
include A
theorem released (vw p) : (moved s l T K bad vals vecs).Released C vw p ↔ s.Released C vw p := by
  simp only [Mir.Released, moved, A.scene, A.place, A.has (.part ..) id]
theorem waits (y) : (moved s l T K bad vals vecs).Waits C y ↔ s.Waits C y := by
  cases y <;> simp only [Mir.Waits, A.released]
  simp only [moved, A.scene, A.place]
theorem made (y) : (moved s l T K bad vals vecs).Made y ↔ s.Made y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;>
    simp only [Mir.Made, moved, A.layout, A.listed, A.scene, A.place, A.has (.leaf ..) id, A.has (.commit ..) id]
theorem opened (pid b p) : l.Opened pid b p ↔ s.ledger.Opened pid b p := by
  simp only [Ledger.Opened, A.place, A.has (.opens ..) id]
theorem tossedOn (lst) : l.Tossed C lst ↔ s.ledger.Tossed C lst := by
  simp only [Ledger.Tossed, A.listed, A.layout, A.has (.point ..) id]
theorem hit (y) (ne : ∀ pid b k i salt v, y ≠ .digest (.leaf pid b k i salt v)) : (moved s l T K bad vals vecs).Hit C y ↔ s.Hit C y := by
  rcases y with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | exact (ne _ _ _ _ _ _ rfl).elim | skip
  all_goals simp only [Mir.Hit, A.released]
  all_goals simp only [moved, A.layout, A.listed, A.scene, A.place, A.has (.gate ..) id, A.has (.commit ..) id, A.opened, A.tossedOn]
theorem hit_le (y) (e : (moved s l T K bad vals vecs).Hit C y) : s.Hit C y := by
  by_cases ne : ∀ pid b k i salt v, y ≠ .digest (.leaf pid b k i salt v)
  · exact (A.hit y ne).1 e
  · push_neg at ne
    obtain ⟨pid, b, k, i, salt, v, rfl⟩ := ne
    simp only [Mir.Hit, moved, A.layout, A.place] at e ⊢
    obtain ⟨Y, hY, p, hp, ha, n⟩ := e
    exact ⟨Y, hY, p, hp, ha, fun ⟨c, y, h1, h2⟩ => n ⟨c, y, h1, A.keeps _ _ _ h2⟩⟩
theorem own {pid b c k p x} (n : ¬ (c = ct ∧ p = j)) (o : s.ledger.Own pid b c k p x) : l.Own pid b c k p x := by
  simpa only [Ledger.Own, A.twist, A.scored, A.got (.kappa ..) id, A.proved _ _ n, A.weighed _ _ n, A.folded _ _ n] using o
end Agree

theorem Folds.unowned {x : Inner Γ} (f : Folds ct j x) {T pick} (a : Ledger.Allows C T s.ledger pick x) (pid b k y) :
    ¬ s.ledger.Own pid b ct k j y := fun o => by
  cases x with
  | prove c k p => obtain ⟨rfl, rfl⟩ := f; exact a.1 _ ⟨_, Ledger.proved_mem o.2.2.1⟩
  | weights c p w => obtain ⟨rfl, rfl⟩ := f; exact absurd (o.2.2.2.1.symm.trans a.2) (by simp)
  | coin c p w => obtain ⟨rfl, rfl⟩ := f; have := a.2.1; rw [o.2.2.2.2] at this; simp at this
  | _ => exact f.elim
theorem Folds.about {x : Inner Γ} (f : Folds ct j x) (l : Ledger Γ) : Ledger.about l x = (l.place ct).map (·.1, j) := by
  cases x with
  | prove c k p => obtain ⟨rfl, rfl⟩ := f; rfl
  | weights c p w => obtain ⟨rfl, rfl⟩ := f; rfl
  | coin c p w => obtain ⟨rfl, rfl⟩ := f; rfl
  | _ => exact f.elim

theorem names_fold (N : Names g C key s L h) {x : Inner Γ} {a : x.Ans} (f : Folds ct j x)
    (al : Ledger.Allows C s.truth.tapes s.ledger s.truth.pick x) (ow : ∀ y ∈ s.ledger.place ct, h.owner y.1 j ≠ none)
    (va : ∀ k y, Ledger.proved (⟨x, a⟩ :: s.ledger) ct j = some (k, y) → ∀ z ∈ s.ledger.place ct, ∃ a ∈ s.truth.att z.1 z.2.1 k j,
      a.salt = y.1 ∧ y.2.1 = maskedLeaf s.truth.tapes z.2.2 z.1 z.2.1 j a) :
    Names g C key (moved s (⟨x, a⟩ :: s.ledger) T K bad vals vecs) L h := by
  have A := f.agree a al
  refine ⟨N.clean, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N.msgs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [moved, A.layout] using N.started
  · simpa only [moved, A.layout] using N.layout
  · simpa only [moved, A.layout] using N.owner
  · intro e he y hy
    simp only [moved, A.about] at he hy
    rcases List.mem_cons.1 he with rfl | he
    · rw [f.about] at hy
      obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 hy
      exact ow z hz
    · exact N.about e he y hy
  · simpa only [moved, A.layout] using N.passed
  · intro pid d m
    simp only [moved, A.layout] at m ⊢
    rcases List.mem_cons.1 m with e | m
    · cases e; exact f.elim
    · exact N.coins pid d m
  · simpa only [moved, A.got (.coins _) id] using N.held
  · simpa only [moved, A.layout, A.listed] using N.listed
  · simpa only [moved, A.layout, A.listed, A.has (.point ..) id] using N.point
  · simpa only [moved, A.layout, A.listed, A.has (.point ..) id] using N.ready
  · simpa only [moved, A.layout] using N.late
  · simpa only [moved, A.layout, A.listed, A.has (.point ..) id, A.tossed] using N.live
  · simpa only [moved, A.layout, A.tossed] using N.tossed
  · simpa only [moved, A.has (.commit ..) id] using N.quiet
  · simpa only [moved, A.place] using N.content
  · simpa only [moved, A.place, A.has (.bind ..) id] using N.bound
  · simpa only [moved, A.has (.gate ..) id] using N.gated
  · simpa only [moved, A.place, A.has (.bind ..) id, A.has (.reply ..) id] using N.replied
  · simpa only [moved, A.place, A.has (.bind ..) id, A.has (.opens ..) id] using N.opened
  · simpa only [moved, A.place, A.has (.opens ..) id] using N.closed
  · simpa only [moved, A.place, A.has (.opens ..) id] using N.picks
  · simpa only [moved, A.place, A.layout, A.scored] using N.scored
  · simpa only [moved, A.place, A.scene, A.got (.coins _) id] using N.viewed
  · intro vw p r
    simp only [moved, A.place, A.scene, A.has (.respond ..) id] at r ⊢
    obtain ⟨y, hy, z, hz, q, e, o⟩ := N.respond vw p r
    exact ⟨y, hy, z, hz, q, e, A.own (fun ⟨e1, e2⟩ => f.unowned al _ _ _ _ (e1 ▸ e2 ▸ o)) o⟩
  · simpa only [moved, A.place, A.scene, A.has (.respond ..) id, A.has (.part ..) id, A.has (.bind ..) id] using N.part
  · intro e l' m
    rcases List.suffix_cons_iff.1 m with m | m
    · cases m; exact ⟨_, al⟩
    · exact N.lawful e l' m
  · intro c p k y e
    simp only [moved, A.place] at e ⊢
    by_cases n : c = ct ∧ p = j
    · obtain ⟨rfl, rfl⟩ := n; exact va k y e
    · exact N.vals c p k y (A.proved c p n ▸ e)

namespace Agree
variable (A : Agree ct j s.ledger l)
include A
theorem tabs (B : Tabs g C key s L) (grows : ∀ z a, s.book.table z = some a → T z = some a)
    (new : ∀ z a, T z = some a → s.book.table z = some a ∨
      L.Has z a ∧ ∃ y, z = .other y ∧ s.Made y ∧ ¬ (moved s l T s.book.calls bad vals vecs).Hit C y)
    (shown : ∀ y a, L.Has (.other y) a → s.Hit C y → (moved s l T s.book.calls bad vals vecs).Hit C y ∨ T (.other y) = some a) :
    Tabs g C key (moved s l T s.book.calls bad vals vecs) L := by
  refine ⟨B.mints, B.hashes, B.once, fun z a e => (new z a e).elim (B.table z a) (·.1), fun z a e => ?_, fun y e => ?_,
    fun y e => ?_, ?_, ?_, fun pid b k i salt v d e1 e2 => ?_, ?_, ?_, fun pid b k i sd u e1 e2 => ?_, ?_,
    fun c p i x u e1 e2 => ?_, ?_, ?_, fun vw i x u e1 e2 => ?_, fun lst x d a tr e1 e2 => B.turnOnly lst x d a tr e1 (A.hit_le _ e2)⟩
  · rcases B.covered z a e with e' | ⟨y, rfl, e' | e'⟩
    · exact .inl (grows z a e')
    · exact (shown y a e e').elim (fun x => .inr ⟨y, rfl, .inl x⟩) .inl
    · exact .inr ⟨y, rfl, .inr ((A.waits y).2 e')⟩
  · show T (.other y) = none
    rcases e' : T (.other y) with _ | a
    · rfl
    · rcases new _ a e' with x | ⟨-, y', x, -, n⟩
      · rw [B.missed y (A.hit_le y e)] at x; cases x
      · cases x; exact (n e).elim
  · obtain ⟨a, e'⟩ := Option.ne_none_iff_exists'.1 e
    rcases new _ a e' with x | ⟨-, y', x, m, -⟩
    · exact (B.calls y (x ▸ Option.some_ne_none a)).imp id (A.made y).2
    · cases x; exact .inr ((A.made y).2 m)
  · simpa only [moved, A.has (.leaf ..) id] using B.att
  · simpa only [moved, A.layout] using B.leaf
  · simpa only [moved, A.layout] using B.leafOnly pid b k i salt v d e1 (A.hit_le _ e2)
  · simpa only [moved, A.layout, A.has (.commit ..) id] using B.cm
  · simpa only [moved, A.layout, A.twist] using B.pad
  · simpa only [moved, A.layout, A.twist] using B.padOnly pid b k i sd u e1 (A.hit_le _ e2)
  · simpa only [moved, A.place] using B.cover
  · simpa only [moved, A.place] using B.coverOnly c p i x u e1 (A.hit_le _ e2)
  · simpa only [moved, A.has (.gate ..) id] using B.gate
  · simpa only [moved, A.place, A.scene, A.has (.respond ..) id] using B.lock
  · simpa only [moved, A.place, A.scene] using B.lockOnly vw i x u e1 (A.hit_le _ e2)
/-- If no proof is new, the tables stay as they are. -/
theorem tabs_same (B : Tabs g C key s L) (e : l.proved ct j = s.ledger.proved ct j) :
    Tabs g C key (moved s l s.book.table s.book.calls bad vals vecs) L := by
  have pr : l.proved = s.ledger.proved := funext₂ fun c p => by
    by_cases n : c = ct ∧ p = j
    · obtain ⟨rfl, rfl⟩ := n; exact e
    · exact A.proved c p n
  refine A.tabs B (fun _ _ => id) (fun _ _ => .inl) fun y a _ x => .inl ?_
  by_cases ne : ∀ pid b k i salt v, y ≠ .digest (.leaf pid b k i salt v)
  · exact (A.hit y ne).2 x
  · push_neg at ne
    obtain ⟨pid, b, k, i, salt, v, rfl⟩ := ne
    simpa only [Mir.Hit, moved, A.layout, A.place, pr] using x
theorem shut (B : Shut C s) : Shut C (moved s l T K bad vals vecs) := by simpa only [Shut, moved, A.place] using B
theorem silent {p c} (B : Mute s p c) : Mute (moved s l T K bad vals vecs) p c := by
  simpa only [Mute, moved, A.scene, A.has (.respond ..) id, A.has (.part ..) id] using B
theorem bound {Y p pid b c} (B : Bound s Y p pid b c) : Bound (moved s l T K bad vals vecs) Y p pid b c := by
  simpa only [Bound, moved, A.place, A.has (.bind ..) id] using B
theorem twisted {Y p pid tr b} (B : Twisted s L Y p pid tr b) : Twisted (moved s l T K bad vals vecs) L Y p pid tr b := by
  simpa only [Twisted, moved, A.twist, A.has (.commit ..) id] using B
theorem block {Y p pid tr b u} (n : ¬ (s.ledger.place ct = some (pid, b, Y) ∧ p = j)) (B : BlockOk g s L Y p pid tr b u) :
    BlockOk g (moved s l T K bad vals vecs) L Y p pid tr b u := by
  cases u with
  | scored x c r =>
    have n' : ¬ (c = ct ∧ p = j) := fun e => n ⟨e.1 ▸ B.2.2.1.1, e.2⟩
    simpa only [BlockOk, Leaves, Twisted, Bound, moved, A.place, A.twist, A.scored, A.has (.leaf ..) id, A.has (.commit ..) id,
      A.has (.bind ..) id, A.has (.prove c _ p) n'] using B
  | proved c k y o π =>
    have n' : ¬ (c = ct ∧ p = j) := fun e => n ⟨e.1 ▸ B.2.2.1.1, e.2⟩
    simpa only [BlockOk, Mute, Twisted, Bound, moved, A.place, A.twist, A.scored, A.scene, A.has (.commit ..) id,
      A.has (.bind ..) id, A.has (.respond ..) id, A.has (.part ..) id, A.proved _ _ n', A.weighed _ _ n', A.folded _ _ n'] using B
  | _ =>
    simpa only [BlockOk, Leaves, Unbound, Mute, Twisted, Bound, moved, A.place, A.twist, A.scored, A.scene, A.has (.leaf ..) id,
      A.has (.commit ..) id, A.has (.bind ..) id, A.has (.respond ..) id, A.has (.part ..) id] using B
theorem same {p part c} (B : Match C s p part c) : Match C (moved s l T K bad vals vecs) p part c := by
  refine ⟨B.pub, fun i hi => ⟨(B.state i hi).1, (B.state i hi).2.1, (B.state i hi).2.2.1, fun n => ?_⟩, B.shared, B.corrupt, B.begun,
    B.approved, B.quiet⟩
  have := (B.state i hi).2.2.2 n
  show VaultOk _ ((s.book.desk i).pool n) _
  rcases e : (s.book.desk i).pool n with _ | ⟨Y, p, u⟩
  · rw [e] at this; exact this
  · rw [e] at this
    cases u <;> first | exact this | simpa only [VaultOk, moved, A.has (.commit ..) id] using this
theorem stage {n Y p u} (ne : ∀ y ∈ s.ledger.place ct, ¬ (y.1 ∈ pidOf u ∧ p = j)) (B : StageOk g s L h n Y p u) :
    StageOk g (moved s l T K bad vals vecs) L h n Y p u := by
  have bl : ∀ pid ∈ pidOf u, ∀ tr b v, BlockOk g s L Y p pid tr b v →
      BlockOk g (moved s l T K bad vals vecs) L Y p pid tr b v := fun pid hp tr b v =>
    A.block fun e => ne _ e.1 ⟨hp, e.2⟩
  cases u with
  | named _ => exact B
  | ended => trivial
  | started pid =>
    refine ⟨B.1, A.layout ▸ B.2.1, B.2.2.1, B.2.2.2.1, fun e he => ?_⟩
    simp only [moved, A.about] at he ⊢
    rcases A.mem e he with he | he
    · exact B.2.2.2.2 e he
    · intro e
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (he.about e)
      cases e; exact ne y hy ⟨rfl, rfl⟩
  | rooted y own =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := B
    refine ⟨b1, A.layout ▸ b2, b3, b4, ?_, ?_, fun b hb => ⟨bl _ rfl _ _ _ (b7 b hb).1, (b7 b hb).2⟩⟩
    · simpa only [Kappas, moved, A.got (.kappa ..) id] using b5
    · simpa only [moved, A.listed, A.has (.point ..) id] using b6
  | tossed y m lst v =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := B
    refine ⟨b1, A.layout ▸ b2, b3, b4, ?_, b6, b7, A.listed ▸ b8, (A.has (.point ..) id).2 b9, b10,
      fun b hb => ⟨bl _ rfl _ _ _ (b11 b hb).1, (b11 b hb).2⟩⟩
    simpa only [Kappas, moved, A.got (.kappa ..) id] using b5
  | ready y m tr =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := B
    refine ⟨b1, A.layout ▸ b2, b3, b4, ?_, b6, b7, fun b hb => bl _ rfl _ _ _ (b8 b hb)⟩
    simpa only [Kappas, moved, A.got (.kappa ..) id] using b5
end Agree
end Pingo.Game.Prove
