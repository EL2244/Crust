import LargeTables.Proof.Join.Sim.Quiet

/-! # Turns that give or store the key -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {dealer : Bool}
variable {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w : Stock F.rings}

/-- The stock after the points of C' on the key are named. -/
def sharedBy (C' : Finset p.Party) (key : KeyOnly.Key) (y : p.Party → Wire.KeyPoints F.rings) (w : Stock F.rings) : Stock F.rings :=
  if w.desk.book.key ≠ none ∧ ¬ w.shared then
    { w with shared := True, desk := { w.desk with mine := fun j => { w.desk.mine j with key := keyPoints C' key.2 y j } } } else w
theorem wired_share (y) : wiredAll C C' N ν key [.share y] w = pure (sharedBy C' key y w) := rfl
theorem sameAt_key {m m' : Mine F.rings} {y : Item} (h : SameAt m m' y) (k k') : SameAt { m with key := k } { m' with key := k' } y := by cases y <;> exact h
theorem Link.wireKey (h : Link C C' X key dealer s f d D w) : w.desk.book.key = some key.pub := by rw [h.desk]; rfl

variable (ok : Setup F X C C') (hK : KeyTest key.2) (h : Link C C' X key dealer s f d D w)
include ok hK h
theorem Link.shows : Goal C C' N X ν key dealer .key (s, f, d) (right C C' N X ν key dealer (star C' dealer key) .key (({ s with desk := D }, f), w)) := by
  refine of_moves h ?_
  have sk : shownKey key = some key.pub := if_pos hK
  cases dealer
  · exact Paired.pure (.inl ⟨rfl, fun _ => .inl ⟨D, rfl, h⟩⟩)
  · refine Paired.pure (.inl ⟨rfl, fun mv => .inl ⟨{ D with book := { D.book with key := shownKey key } }, rfl, ?_⟩⟩)
    have k' : (if KeyTest key.2 then some key.pub else none) = some key.pub := sk
    exact ⟨h.reach.step ok rewrites_star mv, rfl, fun e => by simp [sk] at e, fun k e => by simpa [k'] using e.symm, h.desk, h.listed, h.made,
      fun j kid a => ⟨by simp [k'], (h.stored j kid a).2⟩, h.marks, h.shared, h.future, h.drawn⟩
omit hK
theorem Link.share (y r) : Goal C C' N X ν key dealer (.share y r) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.share y r) (({ s with desk := D }, f), w)) := by
  have q (l : List Entry) (g : Entry → p.Party → F.short.P) : (l.forM fun e => port (F.runPorts.store e (g e)) : F.Code F.setting.Both (Both.Ans _) _).Calls loud 0 := by
    induction l with
    | nil => trivial
    | cons a l ih => exact quiet_bind (port_quiet _ rfl) fun _ => ih
  cases dealer
  · exact h.even ok trivial (Paired.pure (.inl (even_same _)))
  by_cases c : s.desk.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid
  · have c' : D.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid := h.copy ▸ c
    have ns : ¬ w.shared := fun a => let ⟨j, kid, e⟩ := h.shared.1 a; c.2 j kid e
    refine of_moves h ?_
    let u (s : F.Home) : F.Home :=
      { s with stage := fun _ => .stored none, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' key.2 y j } } }
    let g (e : Entry) := F.short.fill univ C' (fun _ => (Sum.elim key.2.1 key.2.2 e : ℤ)) (r e)
    have e₁ (ν) (s : F.Home) (c : s.desk.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid) : code C C' N ν key true (.share y r) s =
      ((univ : Finset Entry).toList.forM fun e => port (F.runPorts.store e (g e))) >>= fun _ => pure ((), u s) := if_pos c
    have e₂ : Over.right C C' N X ν key true (star C' true key) (.share y r) (({ s with desk := D }, f), w) = (fun o => (o.1, o.2, sharedBy C' key y w)) <$>
        playedO C C' N X (star C' true key) (.share y r) ({ s with desk := D }, f) := by
      simp only [Over.right]; rw [if_pos ⟨trivial, c'.1⟩, wired_share, pure_bind]
    rw [e₂, middle_eq, played_eq, Functor.map_map, e₁ _ s c, e₁ _ { s with desk := D } c']
    refine Paired.map ((lift (Rel₀ := fun a b => a = ((), u s) ∧ b = ((), u { s with desk := D })) (quiet_bind (q _ _) fun _ => Prog.Calls.pure _ _)
      (Paired.after _ fun _ => Paired.pure (.inl ⟨rfl, rfl⟩)) f d).mono ?_ fun _ e => e)
    rintro ⟨_, _⟩ ⟨_, f₂⟩ ⟨⟨rfl, rfl⟩, rfl⟩
    refine .inl ⟨rfl, fun mv => .inl ⟨_, rfl, ?_⟩⟩
    have gr := h.reach.grows ok rewrites_star mv
    have e : sharedBy C' key y w = { w with shared := True, desk := { w.desk with mine := fun j => { w.desk.mine j with key := keyPoints C' key.2 y j } } } :=
      if_pos ⟨by simp [h.wireKey], ns⟩
    rw [e]
    refine ⟨h.reach.step ok rewrites_star mv, h.copy, h.blank, h.pub, by rw [h.desk]; rfl, h.listed, h.made, fun _ _ _ => ⟨c.1, rfl⟩,
      fun j z a => ?_, ⟨fun _ => ?_, fun _ => trivial⟩, nofun, h.drawn.grows ok h.reach gr⟩
    · obtain ⟨⟨kid, e⟩, -⟩ := h.marks j z a; exact absurd e (c.2 j kid)
    · obtain ⟨j, -⟩ : ∃ j, j ∉ C := exists_honest ok
      exact ⟨j, none, rfl⟩
  · have c' : ¬ (D.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid) := h.copy ▸ c
    have e : wiredAll C C' N ν key (if true = true ∧ D.book.key ≠ none then [.share y] else []) w = pure w := by
      split_ifs with a
      · rw [wired_share, sharedBy, if_neg]
        exact fun b => c' ⟨a.2, fun j kid e => b.2 (h.shared.2 ⟨j, kid, e⟩)⟩
      · rfl
    have e₁ (ν) (s : F.Home) (c : ¬ (s.desk.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid)) : code C C' N ν key true (.share y r) s = pure ((), s) := if_neg c
    have := h.even (ν := ν) (N := N) ok (x := .share y r) (by rw [e₁ _ s c]; trivial)
      (by rw [e₁ _ s c, e₁ _ { s with desk := D } c']; exact Paired.pure (.inl (even_same _)))
    change Goal C C' N X ν key true _ _ (wiredAll C C' N ν key (if true = true ∧ D.book.key ≠ none then [.share y] else []) w >>= _)
    rw [e, pure_bind]; exact this
/-- A holder stores the key. -/
theorem Link.store {j l o₁ o₂ own k} (hs : s.stage j = .listed l o₁ o₂ own) (n : l.number ≠ 1 ∧ l.number ≠ 2 ∧ l.number ≠ 3)
    (mv : Moves C C' N X (star C' dealer key) (shownKey key) (s, f) (storedAt s j l.first k (keyOf o₁ o₂), f₂))
    (sound : Sound key dealer f₂ (storedAt s j l.first k (keyOf o₁ o₂))) :
    Link C C' X key dealer (storedAt s j l.first k (keyOf o₁ o₂)) f₂ d (storedAt { s with desk := D } j l.first k (keyOf o₁ o₂)).desk
      (sharedBy C' key (fun c => keyOf (f.outs c l.first) (f.outs c (l.second.getD l.first))) w) := by
  have st := h.reach.2.stage j
  rw [show (s, f).1.stage j = _ from hs] at st
  obtain ⟨nd, first, rfl, len, -, rest⟩ := st
  obtain rfl : dealer = false := by cases dealer; exacts [rfl, by simp [Over.star] at nd]
  rw [if_neg n.1] at rest
  obtain ⟨g, v, sec, -, second, rfl, -, -, -, seeded, -⟩ := rest
  have gr := h.reach.grows ok rewrites_star mv
  have a := first.passed h.reach.1; have b := second.passed h.reach.1
  have tru := h.reach.key_true ok (h.reach.sound_of ok rewrites_star rfl mv sound) (seeded (by omega)) a b
  rw [sec, Option.getD_some]
  obtain ⟨μ, e, hμ, same⟩ : ∃ μ : p.Party → Mine F.rings, sharedBy C' key (fun c => keyOf (f.outs c l.first) (f.outs c g)) w =
      { w with shared := True, desk := { w.desk with mine := μ } } ∧ (∀ i, (μ i).key = keyOf (f.outs i l.first) (f.outs i g)) ∧
      ∀ i z m, SameAt (w.desk.mine i) m z → SameAt (μ i) m z := by
    by_cases sh : w.shared
    · obtain ⟨g', o', g₂', a', b', c⟩ := h.future sh rfl
      obtain rfl := h.reach.one_first ok a a'; obtain ⟨-, -, rfl⟩ := h.reach.one_second ok b b'
      exact ⟨w.desk.mine, by rw [sharedBy, if_neg fun e => e.2 sh, ← eq_true sh], c, fun _ _ _ e => e⟩
    · exact ⟨_, if_pos ⟨by simp [h.wireKey], sh⟩, fun i => (tru i).symm, fun _ _ m e => sameAt_key e _ m.key⟩
  rw [e]
  have pk := (sound.resolve_left (by simp)).2.2
  refine ⟨h.reach.step ok rewrites_star mv, by simp only [Over.storedAt, h.copy], fun e => by simp [Over.storedAt] at e, fun k' e => (pk k' e).1, by rw [h.desk]; rfl,
    h.listed, h.made, fun i kid e => ⟨by simp [Over.storedAt], ?_⟩, fun i z m => ?_, ⟨fun _ => ⟨j, some l.first, by simp [Over.storedAt, Home.at]⟩, fun _ => trivial⟩,
    fun _ _ => future_grows ok h.reach gr ⟨_, _, _, a, b, hμ⟩, h.drawn.grows ok h.reach gr⟩
  · by_cases hi : i = j
    · subst hi; simp only [Over.storedAt, update_self]; exact hμ i
    · simp only [Over.storedAt, Home.at, update_of_ne hi] at e ⊢
      obtain ⟨-, g', o', g₂', -, a', b', c⟩ := (h.reach.2.made rfl).2.2 i kid e
      obtain rfl := h.reach.one_first ok a (a'.passed h.reach.1); obtain ⟨-, -, rfl⟩ := h.reach.one_second ok b (b'.passed h.reach.1)
      exact (hμ i).trans c.symm
  · obtain ⟨⟨kid, e⟩, c, g', n', u, ps, rn⟩ := h.marks i z m
    have hi : i ≠ j := fun e' => by rw [e', hs] at e; cases e
    exact ⟨⟨kid, (gr.stored i kid e).1⟩, by simp only [Over.storedAt, update_of_ne hi]; exact same _ _ _ c, g', n', u, gr.passed i n' g' ps, rn⟩

end LargeTables.Run.Sim
