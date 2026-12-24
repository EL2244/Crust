import RobustTables.Proof.Blame.OrdersRound

/-! # Blame with accounts as messages: plain orders, the requests of a list, and the first order -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Ordering
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
  {Z : Y.Cheats C} {b : Keys Y} {N : Y.Net Z.σ} {N' : X.Net (cheats C' Z (extras g) b).σ}

/-- An answer that is one move. -/
theorem acts_one {x : X.Move} {f : x.Reply → Option α} {a} (h : Acts C' Q key g (Option.join <$> passed (f <$> Firm.play x)) u a u') :
    ∃ r, Step C' Q key g (.inr (.move x)) u r u' ∧ a = r.bind f := by
  obtain ⟨o, ⟨r, w, s, h⟩, rfl⟩ := path_map.1 h
  cases r <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, s, rfl⟩
theorem list_called {a : X.Fixed} {B₀ B : Book p} {V U : Vault p} {j l y} (h : Path (Vaults key a) (Book.step C C' Q (.list j l) B₀) V (some y, B) U) :
    ({ list := l } : View p) ∈ B.called j := by
  unfold Book.step at h
  split at h
  · simp only [Book.act] at h
    split at h
    · split at h
      · obtain ⟨_, -, e⟩ := path_map.1 h
        rw [(Prod.mk.inj e).2]
        simp only [Book.note, Book.send, update_self, Set.mem_insert_iff, true_or]
      · rw [(Prod.mk.inj h.1).2]
        simp only [Book.note, Book.send, update_self, Set.mem_insert_iff, true_or]
    · exact nomatch (Prod.mk.inj h.1).1
  · exact nomatch (Prod.mk.inj h.1).1
/-- A party that answers List holds points for all its items. -/
theorem list_laid {a : X.Fixed} {s t : X.State} {j l n r} (h : Moves C C' Q key a (.inr (.late (.call (.list j l) n))) s r t) (i : Sane C key t) (e : r.2 ≠ none) :
    Laid t.2.1.desk l := by
  obtain ⟨F, W, V⟩ := s
  have h₀ : Plays C C' Q key a (Firm.play (.late (.call (.list j l) n))) (F, W, V) r t :=
    (path_call (x := Sum.inr (.late (.call (.list j l) n))) (R := Two (fun _ => Out) Firm.Move.Reply)).2 h
  have h' := ((plays_late (x := .call (.list j l) n) (by simp) (by simp)).1 h₀).2
  clear h h₀
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨r, r'⟩ := r
  by_cases c : W.desk.Admits (.list j l) ∧ X.Allows (.list j l)
  swap
  · simp only [Firm.step, if_neg c, mem_fixed_pure, Prod.mk.injEq] at h'
    exact (e h'.1.2).elim
  obtain ⟨y, B, U, h₁, h₂⟩ := (mem_step_call c).1 h'
  clear h'
  cases y with
  | none =>
    simp only [Core.note, Desk.note, Prod.mk.injEq] at h₂
    exact (e h₂.1.2).elim
  | some y =>
    simp only [Core.note, Desk.note, Prod.mk.injEq] at h₂
    obtain ⟨_, -, -, rfl, -⟩ := h₂
    exact (i.called j { list := l } (list_called h₁)).1
theorem honest_among (k : Kit Y C C' ε) {S : Finset p.Party} (h : #S = p.T) : ∃ j, j ∈ S \ C := by
  have a := card_le_card k.fine.sub
  have := k.fine.card; have := k.fine.ok.holders.2.1; have := le_card_sdiff C S
  exact card_pos.1 (by omega)
/-- A move of a signer counts. -/
theorem counted (k : Kit Y C C' ε) {x : Call p} {n r} (l : Grows u u') (s : Step C' Q key g (.inr (.move (.late (.call x n)))) u' r u'') :
    u.count.2.2 + 1 ≤ u''.count.2.2 := by
  rw [(k.recorded p X Y C C' Q ε key g k.fine k.ok _ u' r u'' s).1]
  exact Nat.succ_le_succ l.count.2.2
theorem fits_does {M s F told} {x : Y.Deed C} (h : Fitting M s F told (.inr x)) : Safely (Fitting M s F told) (fun _ => True) (Ledger.does x) := ⟨h, fun _ => trivial⟩
/-- The part of the first order that the cheaters carry out fits. -/
theorem key_fits (k : Kit Y C C' ε) (r s told) : Safely (Fitting N.fixed s N.front told) (fun a => ∃ o T, a.2 = { N with own := o, asked := T })
    (clerk Z (.hear .key r) N) := by
  refine (k.tells p X Y C Z _ N s told).bind ?_
  rintro ⟨_, _⟩ ⟨o, T, rfl⟩
  refine (Safely.forM fun j _ => (fits_does (x := .secret j) trivial).map fun _ _ => trivial).bind fun _ _ => ?_
  refine (k.tells p X Y C Z .fix { N with own := o, asked := T } s told).bind ?_
  rintro ⟨y, _⟩ ⟨o', T', rfl⟩
  exact (fits_does (x := .fix y.1 y.2) trivial).bind fun _ _ => ⟨o', T', rfl⟩
/-- After it the streams are named, and the cheaters hold their keys. -/
theorem key_held (k : Kit Y C C' ε) {r a} {N' : X.Net (cheats C' Z (extras g) b).σ} (m : Mid key D N u N' v) (h : Acts C' Q key g (clerk Z (.hear .key r) N) u a u') :
    u'.Bad ∨ u'.oath.fixed ≠ none ∧ ∀ j ∈ C, j ∈ u'.book.shown := by
  have along := along_of k.inside p X Y C C' Q ε key g k.fine k.ok
  have small := k.small p X Y C C' Q ε key g k.fine k.ok
  have tells (w) (M : Y.Net Z.σ) (F s) (e : M.front = F) : Safely (Fitting M.fixed s F fun _ => False)
      (fun r => ∃ o T, r.2 = { M with own := o, asked := T }) (Ledger.tell Z w M) := by subst e; exact k.tells p X Y C Z w M s _
  obtain ⟨⟨_, M⟩, u₁, h₁, h⟩ := path_bind.1 h
  obtain ⟨_, u₂, h₂, h⟩ := path_bind.1 h
  obtain ⟨⟨y, M'⟩, u₃, h₃, h⟩ := path_bind.1 h
  obtain ⟨_, u₄, h₄, -, rfl⟩ := path_bind.1 h
  obtain ⟨-, e₄, fix⟩ := (small u₃ u').2.2.2.2.2 _ _ _ (acts_does h₄)
  obtain bad | ⟨⟨o, T, rfl⟩, i₁, -, -, f₁⟩ := along _ _ _ N.fixed u.state (fun _ => False) u _ u₁ (tells _ N _ _ m.front) m.inv (.refl _) m.named h₁
  · exact .inl (k.acts h₄ (k.acts h₃ (k.acts h₂ bad)))
  have two := path_forM (I := fun l w => w.Bad ∨ Upheld C' key g w ∧ w.front = u.front ∧ ∀ j ∈ C, j ∈ l ∨ j ∈ w.book.shown) (fun j l w w' i s => ?_) h₂
    (.inr ⟨i₁, f₁, fun j hj => .inl (mem_toList.2 hj)⟩)
  swap
  · obtain ⟨z, s, -⟩ := path_map.1 s
    obtain bad | ⟨i, f, shown⟩ := i
    · exact .inl (k.acts s bad)
    obtain ⟨l', i'⟩ := k.keeps p X Y C C' Q ε key g k.fine k.ok (.inr (.secret j)) w z w' trivial i trivial (acts_does s)
    obtain ⟨e, -, -, now⟩ := (small w w').2.2.2.2.1 j z (acts_does s)
    refine i'.imp_right fun i' => ⟨i', (congrArg (·.1.1) e).trans f, fun x hx => ?_⟩
    rcases shown x hx with c | c
    · exact (List.mem_cons.1 c).elim (fun c => .inr (c ▸ now (c ▸ hx))) .inl
    · exact .inr (l'.shown c)
  obtain bad | ⟨i₂, f₂, shown⟩ := two
  · exact .inl (k.acts h₄ (k.acts h₃ bad))
  obtain bad | ⟨-, -, l₃, -⟩ := along _ _ _ N.fixed u₂.state (fun _ => False) u₂ _ u₃
    (tells .fix { N with own := o, asked := T } _ _ (m.front.trans f₂.symm)) i₂ (.refl _) (f₂ ▸ m.named) h₃
  · exact .inl (k.acts h₄ bad)
  refine .inr ⟨fix, fun j hj => ?_⟩
  rw [show u'.book = u₃.book from congrArg (·.2.1) e₄]
  exact l₃.shown ((shown j hj).resolve_left List.not_mem_nil)
/-- A reply to the call for the key shows that a key stands. -/
theorem keyed_of {a : X.Fixed} {s t : X.State} {r} (h : Plays C C' Q key a (Firm.signers .key) s r t) (e : r.1 ≠ none) : t.2.1.desk.book.key ≠ none := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨y, B, U, h₁, h₂⟩ := (mem_step_call (x := .key) ⟨trivial, trivial⟩).1 ((plays_late (x := .call .key fun _ => {}) (by simp) (by simp)).1 h).2
  have h₂ : (r, t.2) = _ := h₂
  rw [show t.2.1.desk.book = B from congrArg (·.2.1.desk.book) h₂]
  rw [show r.1 = y from congrArg (·.1.1) h₂] at e
  unfold Book.step at h₁
  split at h₁
  · next w hw => obtain ⟨e', -⟩ := h₁; cases e'; simp [hw]
  · dsimp only at h₁
    split at h₁
    · obtain ⟨e', -⟩ := h₁; cases e'; exact (e rfl).elim
    · obtain ⟨_, -, e'⟩ := path_map.1 h₁; cases e'; exact e
end Ordering
open Ordering
variable (outer : Outer) (inside : Inside) (tells : Tells) (owns : Owns) (keeps : Blame.Keeps) (recorded : Recorded) (moves : OnMoves) (small : OnSmall)
include outer inside tells owns keeps recorded moves small

theorem plain_of : Plain := fun p X Y C C' Q ε key g fine ok Z b x l n hx =>
  have k : Kit Y C C' ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small⟩
  alike k (fun _ _ t => t.own) fun N u N' v t => ((Mid.of_tied (N := N) (u := u) t).easy k hx t.ready.key).mono fun _ _ _ _ ⟨e, m, w⟩ =>
    ⟨e, fun o => Mid.tied (N := N) (u := u) t m w o (by have : u.count.2.2 ≤ _ := w.count.2.2; omega)⟩

theorem requests_of : Requests := fun p X Y C C' Q ε key g fine ok Z b n => by
  have k : Kit Y C C' ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small⟩
  refine ⟨fun l card => alike k (fun _ _ t => t.own) fun N u N' v t => ?_, fun l S c toss D more card => alike k (fun _ _ t => t.own) fun N u N' v t => ?_⟩
  · obtain ⟨j, hj⟩ := honest_among k card
    refine ((Mid.of_tied (N := N) (u := u) t).round k (r := .list l) (P := fun _ a u' => u.count.2.2 + 1 ≤ u'.count.2.2 ∧ (a ≠ none → Laid u'.state.2.1.desk l)) (by simp)
      (fun _ _ _ _ e w => ⟨e.1.trans w.count.2.2, fun a => laid_later w.later (e.2 a)⟩) fun j _ u₁ a u' i w i' s => ?_).mono ?_
    · obtain ⟨r, s', rfl⟩ := acts_one s
      refine ⟨counted k w s', fun e => ?_⟩
      obtain ⟨-, y, rfl, mv⟩ := ((moves p X Y C C' Q ε key g fine ok u₁ u' i).2.1 _ r s').2.2.2 ⟨id, fun _ _ _ e => by cases e⟩
      exact list_laid mv i'.sane fun c => e (by rw [Option.bind_some, c]; rfl)
    · rintro a u' a' v' ⟨e, m, w, facts⟩
      have c := (facts j hj).1
      refine ⟨e, fun o => ⟨Mid.tied (N := N) (u := u) t m w o (by omega), fun all => ?_⟩⟩
      have t' := Mid.tied (N := N) (u := u) (n' := n + 1) t m w o (by omega)
      exact ⟨t'.inv, t'.ready, t'.near, t'.own, t'.held, t'.front, t'.named, t'.off, fun x hx => by
        cases hx; exact (facts j hj).2 (all j (mem_sdiff.1 hj).1)⟩
  · obtain ⟨j, hj⟩ := honest_among k card
    refine ((Mid.of_tied (N := N) (u := u) t).round k (r := .step c toss D more) (P := fun _ _ u' => u.count.2.2 + 1 ≤ u'.count.2.2) (by simp)
      (fun _ _ _ _ e w => e.trans w.count.2.2) fun j _ u₁ a u' i w i' s => ?_).mono ?_
    · obtain ⟨r, s, -⟩ := acts_one s
      exact counted k w s
    · rintro a u' a' v' ⟨e, m, w, facts⟩
      have c := facts j hj
      exact ⟨e, fun o => Mid.tied (N := N) (u := u) t m w o (by omega)⟩

theorem first_of (starts : Starts) : First := fun p X Y C C' Q ε key g fine ok Z b hb => by
  have k : Kit Y C C' ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small⟩
  refine alike k ?_ ?_
  · rintro _ _ ⟨-, rfl⟩
    exact ⟨rfl, nofun, nofun, fun _ => ⟨rfl, nofun⟩⟩
  rintro N u N' v ⟨e, e'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  have m : Mid key 0 ({ own := Z.start } : Y.Net Z.σ) (.start b) ({ own := (cheats C' Z (extras g) b).start } : X.Net (cheats C' Z (extras g) b).σ) (0, {}, {}, {}) :=
    ⟨starts p X Y C C' Q ε key g fine ok b hb, ⟨rfl, le_rfl, le_rfl, by simp [Sim.start]⟩, rfl, rfl, rfl, fun _ e => (e rfl).elim, empty_subset _⟩
  have e₁ (N : Y.Net Z.σ) : Ledger.network Z (.inr .key) N = (do
      let r ← Ledger.signers .key
      let a ← clerk Z (.hear .key r) N
      let y ← Ledger.naming Z none a.2
      pure (r, y.2)) := by simp only [Ledger.network, Ledger.aloud, clerk, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  have e₂ (N : X.Net (cheats C' Z (extras g) b).σ) : Firm.network C (cheats C' Z (extras g) b) (.inr .key) N = (do
      let r ← Firm.signers .key
      let a ← Firm.tell (cheats C' Z (extras g) b) (.hear .key r.1) N
      let y ← Firm.naming (cheats C' Z (extras g) b) none a.2
      pure (r.1, y.2)) := by simp only [Firm.network, Firm.aloud, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [e₁, e₂]
  refine (m.signers k .key).bind k ?_
  rintro _ u₁ r v₁ ⟨rfl, m₁, -, s⟩
  refine (Pair.bad (R := fun a u' a' v' => Mid key 0 a.2 u' a'.2 v' ∧ Grows u₁ u' ∧ u'.oath.fixed ≠ none ∧ ∀ j ∈ C, j ∈ u'.book.shown)
    ((m₁.clerk k (w := .hear .key r.1) (f := id) (id_map _).symm (key_fits k _ _ _)).path.mono ?_)).bind k ?_
  · rintro ⟨_, M⟩ u₂ a' v₂ ⟨⟨⟨o, T, rfl⟩, -, e₂, e₃, i, n, l, f⟩, acts⟩
    exact (key_held k m₁ acts).imp_right fun h => ⟨⟨i, n, e₂, e₃.trans m₁.fixed, f ▸ m₁.front, f ▸ m₁.named, m₁.off⟩, l, h⟩
  rintro a u₂ a' v₂ ⟨m₂, l₂, fix, shown⟩
  refine (m₂.naming k (y := none) nofun fun _ => fix).bind k ?_
  rintro y u₃ y' v₃ ⟨-, m₃, l₃, named⟩
  refine .pure ⟨rfl, fun o => ⟨m₃.off, fun c => ⟨m₃.inv, ⟨keyed_later (keyed_of s c) (grows_trans l₂ l₃), named, fun j hj => l₃.shown (shown j hj)⟩,
    ⟨m₃.near.state, m₃.near.hash, m₃.near.tries, m₃.near.others.trans (by dsimp only; omega)⟩, o, m₃.held, m₃.front, m₃.named, m₃.off, nofun⟩⟩⟩

end RobustTables.Blame
