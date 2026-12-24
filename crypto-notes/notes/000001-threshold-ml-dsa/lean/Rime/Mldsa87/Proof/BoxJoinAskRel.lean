import Rime.Mldsa87.Proof.BoxJoinRel
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {g : (z : Sp W) → SV W Cn z} {s : Front ρ W (Wait ρ W)} {k : Relay ρ W} {t : Ideal.State ρ W.qC} {n tk : Fin W.qC} {mu : Dig}
  {i : Fin ρ.n} {a : Slot ρ W}
abbrev anew (s : Front ρ W (Wait ρ W)) (b : Book ρ W) (q : At W → Option (Open ρ)) : Front ρ W (Wait ρ W) :=
  ⟨s.k, s.asked, s.img, s.shares, s.lost, b, s.x.img, q⟩
theorem usedOf_free (hm : s.book.may n tk mu = some (i, a)) : usedOf s tk i = none := by
  obtain ⟨-, hs, hi, hn, -⟩ := Book.may_iff.1 hm
  simp only [usedOf, hs, hi, hn, if_false, ite_self]
theorem usedOf_step (ok : s.book.Ok) (hm : s.book.may n tk mu = some (i, a)) {b : Book ρ W} (q) (hs : b.slots = s.book.slots)
    (ha : b.asked = insert n s.book.asked) (r : Option (Fin ρ.K → Bool))
    (hd : b.said = update s.book.said n (r.map (.inl (tk, mu), ·))) (tk' : Fin W.qC) (j : Fin ρ.n) :
    usedOf (anew s b q) tk' j = if tk' = tk ∧ j = i ∧ (a.full s.x.img tk).isSome then
      r.elim (if n = tk then some none else none) fun _ => some (some mu) else usedOf s tk' j := by
  obtain ⟨ht, -, hl⟩ := ok.may_seat hm
  obtain ⟨-, e, hi, hn, -⟩ := Book.may_iff.1 hm
  by_cases c : tk' = tk ∧ j = i ∧ (a.full s.x.img tk).isSome
  · obtain ⟨rfl, rfl, c⟩ := c
    simp only [usedOf, hs, e, c, hi, ha, hd, mem_insert_self, update_self, and_self, if_true, ← hl]
    cases r <;> simp
  rw [if_neg c]
  simp only [usedOf, hs, ha, hd]
  rcases e' : s.book.slots tk' with _ | a'
  · rfl
  dsimp only
  by_cases f : (a'.full s.x.img tk').isSome
  swap
  · rw [if_neg f, if_neg f]
  rw [if_pos f, if_pos f]
  rcases e'' : a'.mates j with _ | m
  · rfl
  dsimp only
  by_cases x : m = n
  swap
  · simp only [mem_insert, x, false_or, update_of_ne x]
  subst x
  have hj := ok.mate tk' a' j m e' e''
  rw [ht] at hj
  obtain ⟨rfl, hS⟩ := Prod.mk.inj (Option.some.inj hj)
  have ne : tk' ≠ tk := fun y => c ⟨y, rfl, by subst y; rw [e] at e'; cases e'; exact f⟩
  have nl : ¬ Leads i a'.S := fun y => by
    obtain ⟨i', -, l', m'⟩ := ok.slot tk' a' e'
    cases y.unique l'
    exact ne ((Option.some.inj (m'.symm.trans e'')).trans (hl.2 (hS ▸ y)))
  simp only [mem_insert_self, hn, if_true, if_false, update_self]
  cases r <;> simp [nl, ne.symm]
theorem usedOf_iff (ok : s.book.Ok) (e : s.book.slots tk = some a) (f : (a.full s.x.img tk).isSome) (j : Fin ρ.n) :
    usedOf s tk j = some (some mu) ↔ ∃ m f, a.mates j = some m ∧ s.book.said m = some (.inl (tk, mu), f) := by
  simp only [usedOf, e, f, if_true]
  rcases a.mates j with _ | m
  · simp
  dsimp only
  rcases x : s.book.said m with _ | ⟨⟨tk', mu'⟩ | ct, f'⟩
  · simp [x]
  · have := ok.said m _ x
    simp only [this, if_true, Option.some.injEq, exists_and_left, exists_eq_left', x, Prod.mk.injEq, Sum.inl.injEq, exists_eq_right']
    split_ifs with y <;> simp [y]
  · simp [x]
theorem released_mono {b b' : Book ρ W} (hn : b.said n = none) {r} (hd : b'.said = update b.said n r) {a c j}
    (h : b.Released a c j) : b'.Released a c j := fun i hi => by
  obtain ⟨m, hm, f, e, y⟩ := h i hi
  exact ⟨m, hm, f, by rw [hd, update_of_ne fun x => by rw [x, hn] at e; cases e]; exact e, y⟩
theorem PlanOk.after (ok : s.book.Ok) (hm : s.book.may n tk mu = some (i, a)) {b : Book ρ W} (q') (hs : b.slots = s.book.slots) {r}
    (hd : b.said = update s.book.said n r) {c q} (h : PlanOk O g s c q) : PlanOk O g (anew s b q') c q := by
  obtain ⟨a', u, e, f, x, y⟩ := h
  exact ⟨a', u, hs ▸ e, f, x, fun j => ⟨(y j).1, fun z => (y j).2 fun v =>
    z (released_mono (ok.said_none (Book.may_iff.1 hm).2.2.2.1) hd v)⟩⟩
theorem Rel.after (h : Rel C' O g s (k, t)) (hm : s.book.may n tk mu = some (i, a)) {b kb : Book ρ W} {q U G}
    (e₁ : b.next = s.book.next) (e₂ : b.toks = s.book.toks) (e₃ : b.slots = s.book.slots) (e₄ : b.asked = insert n s.book.asked)
    (ok : b.Ok) (hk : kb = { b with given := [] }) (hU : ∀ tk j, U tk j = usedOf (anew s b q) tk j) (hG : G = b.given)
    (hp : ∀ c y, q c = some y → PlanOk O g (anew s b q) c y)
    (hd : ∀ n c f, b.said n = some (.inl c, f) → ∀ a, b.slots c.1 = some a → (a.full s.x.img c.1).isSome →
      ∃ y, q c = some y ∧ ∃ j, a.mates j = some n ∧ f = fun k => (y k).1 j) :
    Rel C' O g (anew s b q) ({ k with book := kb }, { t with used := U, given := G }) :=
  { h with
    full := fun x => h.full (e₁ ▸ x)
    book := hk
    ok := ok
    kinds := fun m j S x => h.kinds m j S (e₂ ▸ x)
    slots := fun m a' x => by
      obtain ⟨j, S, y, z⟩ := h.slots m a' (e₃ ▸ x); exact ⟨j, S, (congrFun e₂ m).trans y, z⟩
    noslot := fun m x => h.noslot m (e₃ ▸ x)
    used := hU
    given := hG
    plans := hp
    leadAsked := fun m j S x l y => by
      show (b.slots m).isSome
      rw [e₃]
      rcases mem_insert.1 (e₄ ▸ y) with rfl | y
      · obtain ⟨ht, -, hl⟩ := h.ok.may_seat hm
        cases ((congrFun e₂ m).symm.trans x).symm.trans ht
        rw [hl.2 l, (Book.may_iff.1 hm).2.1]; rfl
      · exact h.leadAsked m j S (e₂ ▸ x) l y
    said := hd }
theorem Rel.stop (h : Rel C' O g s (k, t)) (hm : s.book.may n tk mu = some (i, a)) {U}
    (hU : U = if (a.full s.x.img tk).isSome ∧ n = tk then update t.used tk (update (t.used tk) i (some none)) else t.used) :
    Rel C' O g { s with book := s.book.stop n } ({ k with book := k.book.stop n }, { t with used := U }) := by
  have z := h.ok.said_none (Book.may_iff.1 hm).2.2.2.1
  have hd : (s.book.stop n).said = update s.book.said n ((none : Option (Fin ρ.K → Bool)).map (.inl (tk, mu), ·)) := by
    rw [Option.map_none, ← z, update_eq_self]; rfl
  refine h.after (q := s.x.plan) hm rfl rfl rfl rfl (h.ok.stop (by rw [(h.ok.may_seat hm).1]; rfl))
    (by rw [show k.book = _ from h.book]; rfl) (fun tk' j => ?_) h.given
    (fun c y x => (h.plans c y x).after (b := s.book.stop n) h.ok hm _ rfl hd) h.said
  have u (tk j) : t.used tk j = usedOf s tk j := h.used tk j
  rw [usedOf_step (b := s.book.stop n) h.ok hm _ rfl rfl none hd, hU, ← u]
  by_cases c : tk' = tk ∧ j = i
  · obtain ⟨rfl, rfl⟩ := c
    have := (u tk' j).trans (usedOf_free hm)
    by_cases f : (a.full s.x.img tk').isSome <;> by_cases y : n = tk' <;> simp [f, y, this]
  · rw [if_neg (show ¬ (tk' = tk ∧ j = i ∧ (a.full s.x.img tk).isSome) from fun y => c ⟨y.1, y.2.1⟩)]
    split_ifs
    · by_cases y : tk' = tk
      · subst y; rw [update_self, update_of_ne fun y => c ⟨rfl, y⟩]
      · rw [update_of_ne y]
    · rfl
theorem Rel.note (h : Rel C' O g s (k, t)) (hm : s.book.may n tk mu = some (i, a)) (nf : ¬ (a.full s.x.img tk).isSome) (f) :
    Rel C' O g { s with book := s.book.note n (.inl (tk, mu)) f } ({ k with book := k.book.note n (.inl (tk, mu)) f }, t) := by
  have hd : (s.book.note n (.inl (tk, mu)) f).said = update s.book.said n ((some f).map (.inl (tk, mu), ·)) := rfl
  refine h.after (q := s.x.plan) (U := t.used) (G := t.given) hm rfl rfl rfl rfl (h.ok.note_on hm f)
    (by rw [show k.book = _ from h.book]; rfl) (fun tk' j => ?_) h.given
    (fun c y x => (h.plans c y x).after (b := s.book.note n (.inl (tk, mu)) f) h.ok hm _ rfl hd) fun m c f' x a' y z => ?_
  · rw [usedOf_step (b := s.book.note n (.inl (tk, mu)) f) h.ok hm _ rfl rfl (some f) hd, if_neg fun y => nf (And.right (And.right y))]
    exact h.used tk' j
  · by_cases e : m = n
    · subst e
      rw [hd, update_self] at x; cases x
      cases (Book.may_iff.1 hm).2.1.symm.trans y
      exact (nf z).elim
    · rw [hd, update_of_ne e] at x; exact h.said m c f' x a' y z
end Rime.Mldsa87.Box.Join
