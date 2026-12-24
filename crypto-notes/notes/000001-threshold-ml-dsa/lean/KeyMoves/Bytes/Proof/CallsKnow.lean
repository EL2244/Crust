import KeyMoves.Bytes.Proof.CallsKit
import KeyMoves.Bytes.Proof.RepairFacts

/-! # What the adversary hands in reads as keys that it knows, and the readings stay -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {b c : Book F} {s s' : State (On T)} {e e₁ : Desk F} {u : Store F} {k : ℕ → T.V} {tr : List (State (On T))}
  {v : View T} {x d : ℕ} {κ : KeyMoves.Key (On T)}

theorem Pub.key (h : X.Pub b e s') : s'.Knows X.G.D (e.book.key X.G x) := by
  unfold Book.key; split
  exacts [h.open _ (find_has ‹_›), rfl]
theorem Pub.salts (h : X.Pub b e s') (w : KeyMoves.Word (On T)) : X.Sound s' tr (.hash (e.book.word X.G w)) := by
  cases w <;> try trivial
  intro nc m
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
  unfold Book.nonce; split
  exacts [.inr (h.open (.nonce ..) (find_has ‹_›)), .inl (Nat.le_add_right ..)]
theorem got_same {σ} (le : b ≤ c) (h : c.Has σ → b.Has σ) : c.got σ = b.got σ := by
  rcases a : b.got σ with _ | r
  · exact Option.not_isSome_iff_eq_none.1 fun m => by simpa [Book.Has, a] using h m
  · exact le.1 σ r a
theorem Wf.word (w : X.Wf u) (f : X.Fine u.book) {y} (h : u.book.Has (.hash y)) : ∃ z, u.book.word X.G z = y := by
  obtain ⟨o, -, a⟩ := w.called h
  have := a _ le_rfl f
  cases o <;> simp only [Book.term] at this <;> (repeat' split at this) <;> cases this
  exact ⟨_, rfl⟩
theorem Wf.aim (w : X.Wf u) (f : X.Fine u.book) {y} (h : u.book.Has (.hash y)) (a : X.G.aim (X.G.H y) = some κ) :
    κ = .common ∨ ∃ z p, κ = (u.book.ct X.G z).secret ∨ κ = (u.book.ct X.G z).open p := by
  obtain ⟨z, rfl⟩ := w.word f h
  have recv (K j z) : ∃ z' p, X.G.recv K j (u.book.ct X.G z) = (u.book.ct X.G z').secret ∨ X.G.recv K j (u.book.ct X.G z) = (u.book.ct X.G z').open p := by
    unfold Scene.recv; split
    exacts [⟨z, _, .inr rfl⟩, ⟨z, 0, .inl rfl⟩]
  cases z <;> simp only [Scene.aim, Scene.word_H, Book.word, reduceCtorEq, Option.some.injEq] at a <;> subst a
  case answer q _ _ =>
    split
    exacts [.inr ⟨q.ct, 0, .inl rfl⟩, .inl rfl]
  all_goals exact .inr (recv ..)
variable (C i) in
theorem Says.label (f : X.Fine b) : X.Says C i b s e (Tr.label X.G x d) fun b₀ e' =>
    b₀ = e'.book ∧ X.Noted b b₀ [x, d] [x] [] ∧ ∀ κ, X.G.aim (b₀.name X.G d) = some κ → (κ, x) ∈ X.guess := fun y tr a o l n => by
  simp only [Tr.label, reply_bind] at n ⊢
  obtain ⟨tr₁, a₁, s₁, l₁, q₁⟩ := Says.note (l := [x, d]) (l' := [x]) (g := []) f y tr a o l (reply_notes _ _ n)
  obtain ⟨tr₂, a₂, s₂, l₂, q₂⟩ := Says.note f _ tr₁ a₁ (o.trans l₁.shows) (l.trans l₁.le) n
  exact ⟨tr₂, a₂, s₁.trans s₂, ⟨l₁.le.trans l₂.le, l₁.shows.trans l₂.shows, l₂.named.trans l₁.named, l₂.keys.trans l₁.keys⟩, q₂.1, q₁.2,
    fun κ m => q₂.2.guess (List.mem_map.2 ⟨κ, Option.mem_toList.2 m, rfl⟩)⟩
theorem Still.label : X.Still C i (Tr.label X.G x d) := (Still.note ..).bind fun _ => .note ..

variable (h : X.Before C k u s s' tr v e) (le : e.book ≤ e₁.book) (pub : X.Pub u.book e₁ s')
include h le pub
theorem base_same {z p} (a : κ = (u.book.ct X.G z).secret ∨ κ = (u.book.ct X.G z).open p) (n : ¬ X.G.IsSlot κ) :
    X.Stays u.book (·.base X.G κ) (e₁.book.base X.G κ) := fun c l g => by
  have cap : c.got (.cap (u.book.ct X.G z).secret) = e₁.book.got (.cap (u.book.ct X.G z).secret) := got_same (pub.book.trans l) fun m => by
    rcases Fine.ct_cases (X := X) (b := u.book) z with a | ⟨_, _, _, _, _, -, a, a'⟩
    · rw [a] at m; obtain ⟨_, _, _, _, m⟩ := (g.shape _ m).1; cases m
    · rw [a']; exact (h.prompt _ (h.base.fine.find_has a) trivial).up le
  have own (n : ¬ X.G.IsSlot (u.book.ct X.G z).secret) : c.base X.G (u.book.ct X.G z).secret = e₁.book.base X.G (u.book.ct X.G z).secret := by
    rcases Fine.ct_cases (X := X) (b := u.book) z with a | ⟨_, _, _, _, _, -, -, a⟩ <;> rw [a] at cap n ⊢
    · rfl
    · simp only [Book.base, if_neg n, cap]
  rcases a with rfl | rfl
  · exact own n
  unfold Ct.open at n ⊢
  split
  · exact own (by rwa [if_pos ‹_›] at n)
  · simp only [Book.base]
    split; swap; · rfl
    split
    exacts [rfl, by rw [cap]]
theorem under_stays (q : X.Noted u.book e₁.book [x, d] [x] [])
    (g : ∀ κ, X.G.aim (e₁.book.name X.G d) = some κ → (κ, x) ∈ X.guess) :
    X.Stays u.book (·.under X.G x (e₁.book.name X.G d)) (e₁.book.under X.G x (e₁.book.name X.G d)) := fun c l f => by
  simp only [Book.under]
  split
  · rename_i κ a
    by_cases n : X.G.IsSlot κ
    · have none : e₁.book.base X.G κ = none := by
        cases κ <;> first | exact n.elim | simp only [Book.base, if_pos n, Option.not_isSome_iff_eq_none.1 (pub.sec _), Option.map_none]
      rw [none, if_neg (show ¬ Option.none = some x from nofun)]
      refine if_neg fun b => f.guess _ (g κ a) ?_
      cases κ <;> try exact n.elim
      simp only [Book.base, if_pos n, Option.map_eq_some_iff] at b
      obtain ⟨r, b, b'⟩ := b
      rwa [f.got _ r b] at b'
    · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 fun e : X.G.word (e₁.book.name X.G d) = none => by simp [Scene.aim, e] at a
      replace e := X.G.word_some e
      have m := (h.base.fine.name_eq.1 (((q.kept.mono (l' := [d]) (by simp)).name _ le_rfl h.base.fine).trans e)).1
      rcases h.base.wf.aim h.base.fine m (e ▸ a) with rfl | ⟨z, p, a⟩
      · rfl
      · rw [show c.base X.G κ = _ from base_same h le pub a n c l f]
  · rw [show c.sum X.G x = _ from q.sums x (by simp) c l f, show c.key X.G x = _ from (q.kept.mono (l' := [x]) (by simp)).key c l f]
omit le in
theorem under_known (n : ℕ) : s'.Knows X.G.D (e₁.book.under X.G x n) := by
  unfold Book.under
  split
  · rename_i κ aim
    split; swap; · rfl
    rename_i a
    cases κ
    case own | common | stray => rfl
    case kept p K j m =>
      simp only [Book.base] at a
      split at a
      · simp [Option.not_isSome_iff_eq_none.1 (pub.sec _)] at a
      rename_i free
      obtain ⟨r, a, -⟩ := Option.map_eq_some_iff.1 a
      have has : u.book.Has (.cap (.kept p K j m)) := pub.has (Option.isSome_iff_exists.2 ⟨r, a⟩)
      obtain ⟨-, ok, -, line⟩ := h.base.sound _ has _ _ _ _ rfl
      obtain ⟨_, K₀, _, _, e⟩ := (h.base.fine.shape _ has).1
      cases e
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (show (K₀.line j).isSome by simpa using line)
      have := X.G.unowned (X.G.com_ok.1 ok) (Option.eq_none_iff_forall_ne_some.2 fun q o => free (by simp [Scene.IsSlot, Scene.host, X.G.owner_iff.1 o])) hy
      simp [State.Knows, knows, hy, this]
    all_goals cases a
  · split; swap; · exact pub.key
    unfold Book.sum
    split; swap; · rfl
    obtain ⟨-, _, _, ⟨r, a, -⟩, ⟨r', a', -⟩, -⟩ := ‹∃ z : KeyMoves.Key (On T) × KeyMoves.Key (On T), e₁.book.Sums X.G z.1 z.2 x›.choose_spec
    have k₁ := pub.open _ (Option.isSome_iff_exists.2 ⟨r, a⟩); have k₂ := pub.open _ (Option.isSome_iff_exists.2 ⟨r', a'⟩)
    simp only [Open, State.Knows] at k₁ k₂
    simp [State.Knows, knows, k₁, k₂]
end Case

end KeyMoves.Bytes
