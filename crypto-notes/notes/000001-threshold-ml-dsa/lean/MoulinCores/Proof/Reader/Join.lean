import MoulinCores.Proof.Reader.Decay

/-! # Requests, joins and passes -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p}

theorem Inv.propose (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) (r₀ : Request p) : Inv C { B with requests := B.requests ++ [r₀] } s := by
  set B' : Book p := { B with requests := B.requests ++ [r₀] }
  have up {n r} (e : B.At n r) : B'.At n r := by
    have : n < B.requests.length := (List.getElem?_eq_some_iff.1 e).1
    exact (List.getElem?_append_left this).trans e
  have upT {a r} (e : B.Tries a r) : B'.Tries a r := ⟨up e.1, e.2⟩
  have upU {n c} (e : B.Under n c) : B'.Under n c := by
    obtain ⟨r, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact (up e').under
  have upF {y c} (e : B.Stays y c) : B'.Stays y c := let ⟨r, a, b⟩ := e; ⟨r, up a, b⟩
  obtain ⟨hs, hl, hm⟩ := h
  have down {n r l} (e : B'.At n r) (e' : B.status l n ≠ .idle) : B.At n r := by
    obtain ⟨r', a, -⟩ := hs.joined l n e'; rwa [e.unique (up a)]
  have downP {n r l} (e : B'.At n r) (e' : B.status l n = .passed) : B.At n r := down (l := l) e (by simp [e'])
  refine ⟨{ hs with
    joined := fun l n e => ?_, passed := fun l n e => ?_, splits := fun n x e => ?_, spoiled := fun n e => ?_, shown := fun β e => ?_
    pending := fun l a r b ha e => ?_, phase := fun j a ph v e => ?_, opens := fun a s j v e => ?_, releases := fun a j v e => ?_
    once := fun a a' j r r' e e' x x' => ?_, agreed := fun a v e => ?_, signed := fun a r m e x => ?_
    born := fun m e => let ⟨r, a, b⟩ := hs.born m e; ⟨r, up a, b⟩ },
    { hl with
      plan := fun a e => ?_, settled := fun a => ?_, tops := fun a b e => ?_, byAttempt := fun β a c e => ?_
      complete := fun a r b w e x => ?_, tested := fun m e => ?_ },
    ⟨fun a e => ?_, fun a r w e x => ?_, fun κ e => ?_⟩⟩
  · obtain ⟨r, a, b, c⟩ := hs.joined l n e
    exact ⟨r, up a, b, fun y hy => ⟨(c y hy).1, (c y hy).2.1, upF (c y hy).2.2⟩⟩
  · exact ⟨(hs.passed l n e).1, fun i r x => (hs.passed l n e).2 i r ⟨downP x.1 e, x.2⟩⟩
  · obtain ⟨r, a, b⟩ := hs.splits n x e; exact ⟨r, up a, b⟩
  · obtain ⟨r, a, b⟩ := hs.spoiled n e; exact ⟨r, up a, b⟩
  · obtain ⟨a, r, x, y, z⟩ := hs.shown β e; exact ⟨a, r, x, upT y, z⟩
  · have e' : B.status l a.1 ≠ .idle := by rcases e with e | e <;> simp [show B.status l a.1 = _ from e]
    obtain ⟨x, y⟩ := hs.pending l a r b ⟨down ha.1 e', ha.2⟩ e
    refine ⟨x, fun a' r' u w => ?_⟩
    by_contra o
    exact o (y a' r' (downP u (hs.opens_passed o)) w)
  · obtain ⟨x, ⟨r, y⟩, z⟩ := hs.phase j a ph v e; exact ⟨x, ⟨r, upT y⟩, z⟩
  · obtain ⟨a, b, c, d, r, f, g, i⟩ := hs.opens a s j v e
    exact ⟨a, b, c, d, r, upT f, g, fun e => ⟨(i e).1, upF (i e).2⟩⟩
  · obtain ⟨a, r, f, g⟩ := hs.releases a j v e; exact ⟨a, r, upT f, g⟩
  · exact hs.once a a' j r r' e e' (downP x (hs.releases_passed e)) (downP x' (hs.releases_passed e'))
  · obtain ⟨r, a, b⟩ := hs.agreed a v e; exact ⟨r, up a, b⟩
  · obtain ⟨l, hl⟩ := exists_honest ok hC r
    exact hs.signed a r m (downP e (hs.tops a l (by rw [show B.tops a l = _ from x l hl]; simp))) x
  · obtain ⟨r, a, b⟩ := hl.plan a e; exact ⟨r, upT a, b⟩
  · refine (hl.settled a).trans ⟨fun ⟨r, m, x, y⟩ => ⟨r, m, up x, y⟩, fun ⟨r, m, e, x⟩ => ⟨r, m, ?_, x⟩⟩
    obtain ⟨l, hl⟩ := exists_honest ok hC r
    exact downP e (hs.tops a l (by rw [show B.tops a l = _ from x l hl]; simp))
  · obtain ⟨r, a, b⟩ := hl.tops a b e; exact ⟨r, up a, b⟩
  · obtain ⟨r, a, b⟩ := hl.byAttempt β a c e; exact ⟨r, up a, b⟩
  · obtain ⟨l, hl'⟩ := exists_honest_opener ok hC r.crew b
    exact hl.complete a r b w (downP e (hs.opens_passed (by rw [show B.opens a _ l = _ from x l hl']; simp))) x
  · obtain ⟨a, r, x, y, z⟩ := hl.tested m e; exact ⟨a, r, x, up y, z⟩
  · obtain ⟨r, a, b⟩ := hm.masks a e; exact ⟨r, up a, b⟩
  · obtain ⟨l, hl'⟩ := exists_honest ok hC r
    exact hm.complete a r w (downP e (hs.opens_passed (by rw [show B.opens a _ l = _ from x l hl']; simp))) x
  · obtain ⟨c, a, b⟩ := hm.spent κ e; exact ⟨c, upU a, b⟩

theorem Inv.join (h : Inv C B s) {j n r} (hn : B.At n r) (hj : j ∈ r.honest C) (hi : B.status j n = .idle)
    (hf : ∀ y, r.Carries y → B.Free j r.crew y) : Inv C ((B.mark j r.Carries (.locked n)).setStatus j n .joined) s := by
  set B' := (B.mark j r.Carries (.locked n)).setStatus j n .joined
  have st (l m) : B'.status l m = if l = j ∧ m = n then .joined else B.status l m := Book.setStatus_status ..
  have hd (l y) : B'.held l y = if l = j ∧ r.Carries y then some (.locked n) else B.held l y := Book.mark_held ..
  have pa {l m} : B.status l m = .passed ↔ B'.status l m = .passed := by rw [st]; grind
  have fin {l y} (f : B.Final l y) : B'.Final l y := by
    refine ⟨pa.1 f.1, ?_⟩
    have := f.2; have := fun e => (hf y e).1
    rw [hd]; grind
  obtain ⟨hs', hl, hm⟩ := h
  refine ⟨{ hs' with
    joined := fun l m e => ?_, passed := fun l n e => hs'.passed l n (pa.2 e), spoiled := fun n e => ?_, held := fun l y e => ?_
    pending := fun l a r b ha e => ?_, phase := fun j a ph v e => ?_, tops := fun a j e => pa.1 (hs'.tops a j e)
    opens := fun a s j v e => ?_, releases := fun a j v e => ?_ },
    { hl with begun := fun a e => (hl.begun a e).imp fun l => pa.1 },
    { hm with spent := fun κ e => (hm.spent κ e).imp fun c hc => ⟨hc.1, fun l e => fin (hc.2 l e)⟩ }⟩
  · by_cases x : l = j ∧ m = n
    · obtain ⟨rfl, rfl⟩ := x
      refine ⟨r, hn, hj, fun y hy => ?_⟩
      have := hs'.held l y (by simp [(hf y hy).1])
      exact ⟨pa.1 this.1, this.2, (hf y hy).2⟩
    · obtain ⟨r, a, b, c⟩ := hs'.joined l m (by rwa [st, if_neg x] at e)
      exact ⟨r, a, b, fun y hy => ⟨pa.1 (c y hy).1, (c y hy).2⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := hs'.spoiled n e
    exact ⟨r, a, b, fun l e => by have := c l e; rw [st]; grind, fun l e => d l (pa.2 e)⟩
  · have : B.held l y ≠ none := by
      have := fun e => (hf y e).1
      rw [hd] at e; grind
    exact ⟨pa.1 (hs'.held l y this).1, (hs'.held l y this).2⟩
  · by_cases x : l = j ∧ a.1 = n
    · obtain ⟨rfl, rfl⟩ := x
      obtain rfl : r = _ := Book.At.unique (B := B) ha.1 hn
      have nf : ¬ B.Final l (.block (r.blockAt a.1 a.2 b)) ∧ (¬ r.Carries (.block (r.blockAt a.1 a.2 b)) →
          B.held l (.block (r.blockAt a.1 a.2 b)) = none) := by
        rcases Request.block_cases (n := a.1) ha.2.1 ha.2.2 b with ⟨-, e⟩ | e
        · refine ⟨fun f => ?_, fun _ => ?_⟩
          · have := f.1; rw [e.batch, hi] at this; cases this
          by_contra o
          have := (hs'.held l _ o).1; rw [e.batch, hi] at this; cases this
        · exact ⟨fun f => by have := f.2; simp [(hf _ e).1] at this, fun o => (o e).elim⟩
      refine ⟨by have := nf.2; rw [hd]; grind, fun a' r' u w => ?_⟩
      by_contra o
      obtain ⟨v, o⟩ := Option.ne_none_iff_exists'.1 o
      obtain ⟨-, -, -, -, r'', f, g, -⟩ := hs'.opens a' _ l v o
      obtain rfl : r'' = r' := f.1.unique u
      exact nf.1 (w ▸ g b rfl)
    · obtain ⟨y, z⟩ := hs'.pending l a r b ha (by rwa [st, if_neg x] at e)
      refine ⟨?_, z⟩
      have := fun e => (hf (.block (r.blockAt a.1 a.2 b)) e).1
      rw [hd]; grind
  · obtain ⟨a, b⟩ := hs'.phase j a ph v e
    exact ⟨pa.1 a, b⟩
  · obtain ⟨a, b, c, d, r, f, g, i⟩ := hs'.opens a s j v e
    exact ⟨a, b, c, d, r, f, fun b e => fin (g b e), fun e => ⟨fin (i e).1, (i e).2⟩⟩
  · obtain ⟨a, r, f, g⟩ := hs'.releases a j v e
    exact ⟨a, r, f, fin g⟩

theorem Book.pass_status (B : Book p) (n r j l m) : (B.pass n r j).status l m = if l = j ∧ m = n then .passed else B.status l m :=
  Book.setStatus_status ..
theorem Book.pass_held (B : Book p) (n r j l y) : (B.pass n r j).held l y = B.held l y ∨
    l = j ∧ (r.New n y ∨ B.held j y = some (.locked n)) := by
  by_cases e : l = j
  · subst e
    simp only [Book.pass, update_self]
    split_ifs with a b
    · obtain ⟨i, a, c⟩ := a; exact .inr ⟨trivial, a.2.2 y c⟩
    · exact .inr ⟨trivial, b⟩
    · exact .inl rfl
  · simp [Book.pass, e]
theorem Book.pass_phase (B : Book p) (n r j l a) : (B.pass n r j).phase l a = B.phase l a ∨
    l = j ∧ a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size ∧ (B.pass n r j).phase l a = some (.ready, { msg := [] }) := by
  by_cases e : l = j
  · subst e
    simp only [Book.pass, update_self]
    split_ifs with a
    · exact .inr ⟨trivial, a.1, a.2.1, a.2.2.1, rfl⟩
    · exact .inl rfl
  · simp [Book.pass, e]

theorem Inv.pass (h : Inv C B s) {j n r} {points : ℕ → Split p} (hn : B.At n r) (hj : B.status j n = .joined) (hp : n ∉ B.spoiled)
    (hmade : ∀ y, r.New n y → y ∈ B.made) (hr : r.program = .attempts → ∀ i < r.size, (n, i) ∈ B.rounded)
    (hu : r.program = .nonces → ∀ i < r.size, ∑ l ∈ r.honest C, (points i).unit l = 1) :
    Inv C { B.pass n r j with splits := update B.splits n (some ((B.splits n).getD points)) } s := by
  set B' : Book p := { B.pass n r j with splits := update B.splits n (some ((B.splits n).getD points)) }
  have st (l m) : B'.status l m = if l = j ∧ m = n then .passed else B.status l m := B.pass_status n r j l m
  have hd (l y) : B'.held l y = B.held l y ∨ l = j ∧ (r.New n y ∨ B.held j y = some (.locked n)) := B.pass_held n r j l y
  have pa {l m} (e : B.status l m = .passed) : B'.status l m = .passed := by rw [st]; grind
  have fin {l y} (f : B.Final l y) : B'.Final l y := by
    refine ⟨pa f.1, ?_⟩
    have := f.2; have := f.1; have := hd l y; have := Request.New.batch (r := r) (n := n) (y := y)
    grind
  obtain ⟨hs', hl, hm⟩ := h
  refine ⟨{ hs' with
    joined := fun l m e => ?_, passed := fun l m e => ?_, splits := fun m x e => ?_, spoiled := fun m e => ?_, held := fun l y e => ?_
    pending := fun l a r b ha e => ?_, phase := fun l a ph v e => ?_, tops := fun a j e => pa (hs'.tops a j e)
    opens := fun a s j v e => ?_, releases := fun a j v e => ?_ },
    { hl with begun := fun a e => (hl.begun a e).imp fun l => pa },
    { hm with spent := fun κ e => (hm.spent κ e).imp fun c hc => ⟨hc.1, fun l e => fin (hc.2 l e)⟩ }⟩
  · obtain ⟨r, a, b, c⟩ := hs'.joined l m (by rw [st] at e; grind)
    exact ⟨r, a, b, fun y hy => ⟨pa (c y hy).1, (c y hy).2⟩⟩
  · by_cases x : m = n
    · subst x
      refine ⟨by simp [B'], fun i r' y => ?_⟩
      obtain rfl : r' = r := y.1.unique hn
      exact hr y.2.1 i y.2.2
    · obtain ⟨y, z⟩ := hs'.passed l m (by rw [st] at e; grind)
      exact ⟨by simpa [B', x] using y, z⟩
  · by_cases y : m = n
    · subst y
      have e : (B.splits m).getD points = x := by simpa [B'] using e
      cases z : B.splits m with
      | none => exact ⟨r, hn, by rw [← e, z]; exact hu⟩
      | some w => exact hs'.splits m x (by rw [← e, z]; rfl)
    · exact hs'.splits m x (by simpa [B', y] using e)
  · obtain ⟨r, a, b, c, d⟩ := hs'.spoiled m e
    have : m ≠ n := fun x => hp (x ▸ e)
    exact ⟨r, a, b, fun l e => by have := c l e; rw [st]; grind, fun l => by have := d l; rw [st]; grind⟩
  · rcases hd l y with x | ⟨rfl, x | x⟩
    · have := hs'.held l y (x ▸ e); exact ⟨pa this.1, this.2⟩
    · exact ⟨by rw [st, x.batch]; simp, hmade y x⟩
    · have := hs'.held l y (by simp [x]); exact ⟨pa this.1, this.2⟩
  · have x : ¬ (l = j ∧ a.1 = n) := by rw [st] at e; grind
    have e' : B.status l a.1 = .joined ∨ B.status l a.1 = .failed := by rwa [st, if_neg x] at e
    obtain ⟨y, z⟩ := hs'.pending l a r b ha e'
    refine ⟨?_, z⟩
    rcases hd l (.block (r.blockAt a.1 a.2 b)) with w | ⟨rfl, w | w⟩
    · rwa [w]
    · exfalso
      rcases Request.block_cases (n := a.1) ha.2.1 ha.2.2 b with ⟨-, u⟩ | u
      · exact x ⟨rfl, u.batch.symm.trans w.batch⟩
      · have := (hs'.carried ha.1 (l := l) (by grind) u).1
        rw [w.batch, hj] at this; cases this
    · grind
  · rcases B.pass_phase n r j l a with x | ⟨rfl, rfl, x, y, z⟩
    · obtain ⟨a, b⟩ := hs'.phase l a ph v (x ▸ e); exact ⟨pa a, b⟩
    · obtain ⟨rfl, rfl⟩ : Phase.ready = ph ∧ ({ msg := [] } : View) = v := by simpa using z.symm.trans e
      refine ⟨by rw [st]; simp, ⟨r, hn, x, y⟩, ?_, ?_, fun t => ?_⟩ <;> by_contra o
      · have := hs'.releases_passed o; rw [hj] at this; cases this
      · have := hs'.tops _ _ o; rw [hj] at this; cases this
      · have := hs'.opens_passed o; rw [hj] at this; cases this
  · obtain ⟨a, b, c, d, r, f, g, i⟩ := hs'.opens a s j v e
    exact ⟨a, b, c, d, r, f, fun b e => fin (g b e), fun e => ⟨fin (i e).1, (i e).2⟩⟩
  · obtain ⟨a, r, f, g⟩ := hs'.releases a j v e
    exact ⟨a, r, f, fin g⟩

end MoulinCores
