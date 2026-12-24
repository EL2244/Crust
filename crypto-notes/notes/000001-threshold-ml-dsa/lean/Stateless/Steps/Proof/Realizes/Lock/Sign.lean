import Stateless.Steps.Proof.Realizes.Lock.SignValues
/-! # The hooks of the two games on steps 5 to 9 -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Stateless.Sessions (Item Poly Tag Book Session Claims Finals Values label send6 send7 send8 send9 Takes6 Takes7 Takes8
  Sound9 Opens UpTo Pass7 Starts)
open Stateless.Sessions.Reads (opens_send7)

/-! ## Programs on the book -/
section Book
variable {α β : Type} {p : OptionT (StateM Book) α} {b b' : Book}
theorem book_some {f : α → OptionT (StateM Book) β} {a : α} (h : p.run b = (some a, b')) : (p >>= f).run b = (f a).run b' := by
  show (match p.run b with | (o, s) => (match o with | some a => (f a).run | none => pure none : StateM Book _) s) = _
  rw [h]
theorem book_none {f : α → OptionT (StateM Book) β} (h : p.run b = (none, b')) : (p >>= f).run b = (none, b') := by
  show (match p.run b with | (o, s) => (match o with | some a => (f a).run | none => pure none : StateM Book _) s) = _
  rw [h]; rfl
theorem book_map {f : α → β} {o : Option α} (h : p.run b = (o, b')) : (f <$> p).run b = (o.map f, b') := by
  rw [← bind_pure_comp]
  cases o
  exacts [book_none h, book_some h]
theorem want_pos {c : Prop} (h : c) : (Fix.want c).run b = (some (), b) := by unfold Fix.want; rw [if_pos h]; rfl
theorem want_neg {c : Prop} (h : ¬ c) : (Fix.want c).run b = (none, b) := by unfold Fix.want; rw [if_neg h]; rfl
end Book

/-! ## The facts of a reply are those of the game of sessions -/
section Facts
variable {H : Bytes → Out} {pk : PK} {t : Vec 6 Fq} {s : Sess} {v : Values} {d d' : Item → Poly → Tag} {f : Known}
/-- The fact is a failure in the set `fs`. -/
def FailIn (fs : Set Sessions.Fact) (f : Known) : Prop := factOf f ∈ fs ∧ ∀ ν g, f ≠ .rounded ν g
theorem mem_failedFacts {i : Item} (h : f ∈ failedFacts i) :
    (factOf f = .failedAttempt i ∨ (factOf f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023)) ∧ ∀ ν g, f ≠ .rounded ν g := by
  unfold failedFacts at h
  split_ifs at h with c <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl
    exacts [⟨.inl rfl, nofun⟩, ⟨.inr ⟨rfl, c⟩, nofun⟩]
  · subst h; exact ⟨.inl rfl, nofun⟩
theorem mem_facts7 {m6 : Claims} (h : f ∈ facts7 s (moveClaims d (send7 H pk t v s.S m6))) :
    FailIn (Sessions.facts7 H pk t v s.S m6) f := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
  obtain ⟨a, c⟩ := of_decide_eq_true (List.mem_filter.1 hi).2
  rw [isSome_move] at a
  rw [opens_move, opens_send7] at c
  have u : UpTo s.S (Pass7 H pk t v s.S m6) i := by
    by_contra n; rw [show send7 H pk t v s.S m6 i = none from if_neg n] at a; cases a
  exact ⟨⟨i, u, fun k => c ⟨u, k⟩, (mem_failedFacts h).1⟩, (mem_failedFacts h).2⟩
theorem mem_facts8 {m7 : Claims} (h : f ∈ facts8 s m7 (moveFinals d (send8 v s.S (moveClaims d' m7)))) :
    FailIn (Sessions.facts8 v s.S (moveClaims d' m7)) f := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  split_ifs at h with a c
  · rw [← opens_move (d := d')] at a
    exact ⟨⟨i, a.1, .inl ⟨a.2, (mem_failedFacts h).1⟩⟩, (mem_failedFacts h).2⟩
  · obtain ⟨cl, c⟩ := none_moveF.1 c
    obtain rfl := List.mem_singleton.1 h
    exact ⟨⟨i, (mem_send8 c).1, .inr ⟨rfl, (mem_send8 c).2.1, (mem_send8 c).2.2.2 rfl⟩⟩, nofun⟩
  · cases h
theorem mem_facts9 {m6 : Claims} {m8 : Finals} (w : Formed8 s.S (moveClaims d (send7 H pk t v s.S m6)) m8)
    (k : Takes8 H pk t v s.S m6 (moveFinals d' m8)) (h : f ∈ facts9 s m8) :
    FailIn (Sessions.facts9 H pk t v s.S m6 (moveFinals d' m8)) f := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
  split_ifs at h with c
  · obtain ⟨cl, c⟩ := c
    obtain rfl := List.mem_singleton.1 h
    have o := (w i _ c).2.1
    rw [opens_move, opens_send7] at o
    exact ⟨⟨i, rfl, o.1, o.2, (forall_moveF.1 (k i o.1 o.2).1 _ c).2.resolve_right fun e => nomatch e.2⟩, nofun⟩
  · cases h
end Facts

namespace Fix
variable {P : Setup} {X : Fix P} {b b' : Book} {x x' : Ctx} {o : Rounded} {m : Shown} {S : Session}
theorem FactOK.give {e l fs f} (h : FailIn fs f) : X.FactOK (b.give e l fs) e l f :=
  ⟨.inr ⟨rfl, rfl, h.1⟩, fun _ _ e => absurd e (h.2 _ _)⟩
theorem Cookied.rfl : Cookied b b := ⟨Eq.refl _, Eq.refl _, subset_rfl⟩
theorem Cookied.give {e l fs} (h : Cookied b b') : Cookied b (b'.give e l fs) := ⟨h.1, h.2.1, h.2.2.trans Set.subset_union_left⟩

/-! ## The asks to the game of sessions -/
theorem ask6 (p : S ∈ b.passed) (h : S.E₂ ≠ X.J) :
    (OptionT.mk (X.ask (.step6 S))).run b = (some (send6 (X.values (muOf X.H X.pk S.msg)) S), b) :=
  congrArg (·, b) (if_pos ⟨p, h⟩)
theorem ask7 (p : S ∈ b.passed) (h : S.E₁ ≠ X.J) {m6 m6' : Claims} {v} (hv : v = X.values (muOf X.H X.pk S.msg))
    (e : m6' = if S.E₂ = X.J then m6 else send6 v S) : (OptionT.mk (X.ask (.step7 S m6))).run b =
      if Takes6 v S m6' then (some (send7 X.H X.pk X.t v S m6'),
        b.give S.E₁ (S.label X.H X.pk) (Sessions.facts7 X.H X.pk X.t v S m6')) else (none, b) := by
  subst hv e; exact if_congr (by simp only [p, h, ne_eq, not_false_eq_true, true_and]) rfl rfl
theorem ask8 (p : S ∈ b.passed) (h : S.E₂ ≠ X.J) {m7 m7' : Claims} {v} (hv : v = X.values (muOf X.H X.pk S.msg))
    (e : m7' = if S.E₁ = X.J then m7 else send7 X.H X.pk X.t v S (send6 v S)) : (OptionT.mk (X.ask (.step8 S m7))).run b =
      if Takes7 X.H X.pk X.t v S m7' then (some (send8 v S m7'),
        b.give S.E₂ (S.label X.H X.pk) (Sessions.facts8 v S m7')) else (none, b) := by
  subst hv e; exact if_congr (by simp only [p, h, ne_eq, not_false_eq_true, true_and]) rfl rfl
theorem ask9 (p : S ∈ b.passed) (h : S.E₁ ≠ X.J) {m6 m6' : Claims} {m8 m8' : Finals} {v} (hv : v = X.values (muOf X.H X.pk S.msg))
    (e : m6' = if S.E₂ = X.J then m6 else send6 v S) (e' : m8' = if S.E₂ = X.J then m8 else send8 v S (send7 X.H X.pk X.t v S m6'))
    (k : Takes6 v S m6') : (OptionT.mk (X.ask (.step9 S m6 m8))).run b =
      if Takes8 X.H X.pk X.t v S m6' m8' ∧ Sound9 X.H X.A X.pk X.t v S m6' m8' then (some (send9 X.H X.A X.pk X.t v S m6' m8'),
        b.give S.E₁ (S.label X.H X.pk) (Sessions.facts9 X.H X.pk X.t v S m6' m8')) else (none, b) := by
  subst hv e e'; exact if_congr (by simp only [p, h, k, ne_eq, not_false_eq_true, true_and]) rfl rfl

variable {m6 m7 : Claims} {m8 : Finals}
/-! ## The simulator's steps, by the place of `J` -/
section Sim
variable (s : x.sess.S = S)
include s
theorem sim6 : X.sim (.step6 x m o) b = (moveClaims (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step6 S))).run b := by
  subst s; rfl
theorem sim7_held (e : S.E₂ = X.J) : X.sim (.step7 x m o m6) b =
    (moveClaims (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step7 S (moveClaims (X.shift x m) m6)))).run b := by
  subst s; simp only [sim, if_pos e, pure_bind]
theorem sim7 (e : S.E₂ ≠ X.J) : X.sim (.step7 x m o m6) b = (OptionT.mk (X.ask (.step6 S)) >>= fun a => want (m6 = a) >>= fun _ =>
    moveClaims (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step7 S m6))).run b := by
  subst s; simp only [sim, if_neg e, pure_bind]
theorem sim8_held (e : S.E₁ = X.J) : X.sim (.step8 x m o m7) b =
    (moveFinals (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step8 S (moveClaims (X.shift x m) m7)))).run b := by
  subst s; simp only [sim, if_pos e, pure_bind]
theorem sim8 (e : S.E₁ ≠ X.J) : X.sim (.step8 x m o m7) b = (OptionT.mk (X.ask (.step7 S fun _ => none)) >>= fun a =>
    want (m7 = a) >>= fun _ => moveFinals (dealerErrors X.A X.J X.n x) <$> OptionT.mk (X.ask (.step8 S m7))).run b := by
  subst s; simp only [sim, if_neg e, pure_bind]
theorem sim9_held (e : S.E₂ = X.J) : X.sim (.step9 x m o m6 m8) b =
    (OptionT.mk (X.ask (.step9 S (moveClaims (X.shift x m) m6) (moveFinals (X.shift x m) m8)))).run b := by
  subst s; simp only [sim, if_pos e]
theorem sim9 (e : S.E₂ ≠ X.J) : X.sim (.step9 x m o m6 m8) b = (OptionT.mk (X.ask (.step8 S fun _ => none)) >>= fun a =>
    want (m8 = a) >>= fun _ => OptionT.mk (X.ask (.step9 S m6 m8))).run b := by
  subst s; simp only [sim, if_neg e]
end Sim

/-! ## The last ask of each step -/
section Last
variable {s : Sess} {u v : Values} {d d' sh : Item → Poly → Tag} (hv : v = X.values (muOf X.H X.pk s.S.msg)) (c : Cookied b b')
  (p : s.S ∈ b.passed)
include hv c p
theorem last7 (k : Mirrors s.S s.S.E₁ s.S.E₂ u v d sh) (j : s.S.E₁ ≠ X.J) {m6' : Claims}
    (e : moveClaims sh m6 = if s.S.E₂ = X.J then m6' else send6 v s.S) {r}
    (hr : r = (moveClaims d <$> OptionT.mk (X.ask (.step7 s.S m6'))).run b') :
    r.1 = (if Takes6 u s.S m6 then some (send7 X.H X.pk X.t u s.S m6) else none) ∧ Cookied b r.2 ∧
      ∀ m7 ∈ r.1, (∀ f ∈ facts7 s m7, X.FactOK r.2 s.S.E₁ (s.S.label X.H X.pk) f) ∧
        m7 = moveClaims d (send7 X.H X.pk X.t v s.S (moveClaims sh m6)) := by
  have a := ask7 (c.1 ▸ p) j hv e
  rw [k.takes6, k.send7]
  split_ifs at a ⊢ <;> rw [hr, book_map a]
  · refine ⟨rfl, c.give, fun m7 h => ?_⟩
    obtain rfl := Option.some.inj h
    exact ⟨fun f hf => .give (mem_facts7 hf), rfl⟩
  · exact ⟨rfl, c, nofun⟩
theorem last8 (k : Mirrors s.S s.S.E₂ s.S.E₁ u v d sh) (ne : s.S.E₁ ≠ s.S.E₂) (j : s.S.E₂ ≠ X.J) {m7' : Claims}
    (e : moveClaims sh m7 = if s.S.E₁ = X.J then m7' else send7 X.H X.pk X.t v s.S (send6 v s.S)) {r}
    (hr : r = (moveFinals d <$> OptionT.mk (X.ask (.step8 s.S m7'))).run b') :
    r.1 = (if Takes7 X.H X.pk X.t u s.S m7 then some (send8 u s.S m7) else none) ∧ Cookied b r.2 ∧
      ∀ m8 ∈ r.1, (∀ f ∈ facts8 s m7 m8, X.FactOK r.2 s.S.E₂ (s.S.label X.H X.pk) f) ∧
        Takes7 X.H X.pk X.t v s.S (moveClaims sh m7) ∧ m8 = moveFinals d (send8 v s.S (moveClaims sh m7)) := by
  have a := ask8 (c.1 ▸ p) j hv e
  rw [k.takes7, k.send8 _ ne]
  split_ifs at a ⊢ with t <;> rw [hr, book_map a]
  · refine ⟨rfl, c.give, fun m8 h => ?_⟩
    obtain rfl := Option.some.inj h
    exact ⟨fun f hf => .give (mem_facts8 hf), t, rfl⟩
  · exact ⟨rfl, c, nofun⟩
theorem last9 (k : Mirrors s.S s.S.E₁ s.S.E₂ u v d sh) (j : s.S.E₁ ≠ X.J) {m6' : Claims} {m8' : Finals}
    (e : moveClaims sh m6 = if s.S.E₂ = X.J then m6' else send6 v s.S)
    (e' : moveFinals sh m8 = if s.S.E₂ = X.J then m8' else send8 v s.S (send7 X.H X.pk X.t v s.S (moveClaims sh m6)))
    (t : Takes6 u s.S m6) (w : Formed8 s.S (send7 X.H X.pk X.t u s.S m6) m8) {r}
    (hr : r = (OptionT.mk (X.ask (.step9 s.S m6' m8'))).run b') :
    r.1 = (if Takes8 X.H X.pk X.t u s.S m6 m8 ∧ Sound9 X.H X.A X.pk X.t u s.S m6 m8 then
      some (send9 X.H X.A X.pk X.t u s.S m6 m8) else none) ∧ Cookied b r.2 ∧
      (r.1.isSome → ∀ f ∈ facts9 s m8, X.FactOK r.2 s.S.E₁ (s.S.label X.H X.pk) f) := by
  have a := ask9 (c.1 ▸ p) j hv e e' ((k.takes6 _).1 t)
  rw [k.send7] at w
  rw [k.takes8, k.sound9, k.send9]
  split_ifs at a ⊢ with t <;> rw [hr, a]
  exacts [⟨rfl, c.give, fun _ f hf => .give (mem_facts9 w t.1 hf)⟩, ⟨rfl, c, nofun⟩]
end Last

/-! ## The steps -/
section Steps
variable (hX : X.Ok) (h : X.Agree b x x' o m)
include hX h
theorem Agree.first (e : x.me = 1) : x.sess.S.E₁ ≠ X.J ∧ Mirrors x.sess.S x.sess.S.E₁ x.sess.S.E₂ (X.own x o)
    (X.values (muOf X.H X.pk x.sess.S.msg)) (dealerErrors X.A X.J X.n x') (if x.sess.S.E₂ = X.J then X.shift x' m else 0) := by
  have k := h.mirrors hX
  have j := h.honest
  unfold moveOf at k
  rw [h.same.1, h.same.2.1, e] at k; rw [e] at j
  exact ⟨j, k⟩
theorem Agree.second (e : x.me = 2) : x.sess.S.E₂ ≠ X.J ∧ Mirrors x.sess.S x.sess.S.E₂ x.sess.S.E₁ (X.own x o)
    (X.values (muOf X.H X.pk x.sess.S.msg)) (dealerErrors X.A X.J X.n x') (if x.sess.S.E₁ = X.J then X.shift x' m else 0) := by
  have k := h.mirrors hX
  have j := h.honest
  unfold moveOf at k
  rw [h.same.1, h.same.2.1, e] at k; rw [e] at j
  exact ⟨j, k⟩
end Steps

end Fix
end Stateless.Steps.Ops
