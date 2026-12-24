import KeyMoves.Proof.Steps

/-! # What one step does to keys, sharings, claims and requests that places hold -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {s s' : State T} {x : Act T} {p q n : ℕ}

theorem put_keep {X : Type} (f : Local T → X) {y : Local T} (h : f y = f (s.place p)) : f ((s.put p y).place q) = f (s.place q) := by
  rw [State.put_place]; split
  · subst q; exact h
  · rfl
theorem put_or {X : Type} (f : Local T → X) {y : Local T} {P : Prop} (h : q = p → P) : f ((s.put p y).place q) = f (s.place q) ∨ P := by
  by_cases e : q = p
  · exact .inr (h e)
  · exact .inl (by rw [State.put_ne _ e])

theorem Did.birthsBy (d : Did D C k s x s') {g b} (e : s'.births g = some b) :
    s.births g = some b ∨ b.zero.length = b.degree D + 1 ∧ b.zero.head? = some 0 := by
  cases d <;> first | exact .inl e | skip
  case bear g' b' _ len zero =>
    simp only [update_apply] at e; split at e
    · cases e; exact .inr ⟨len, zero⟩
    · exact .inl e
theorem Did.gensBy (d : Did D C k s x s') {σ G} (e : s'.gens σ = some G) : s.gens σ = some G ∨ s'.place = s.place ∧ s'.past = s.past ∧
    ∀ j ∈ G.first.all, Sound D s G.first j → ∃ x ∈ G.first.line j, ((s.place x.1).firsts G.kid).map (·.1) = some G.key := by
  cases d <;> first | exact .inl e | skip
  case publish σ' G' _ held =>
    simp only [update_apply] at e; split at e
    · cases e; exact .inr ⟨rfl, rfl, held⟩
    · exact .inl e

theorem Did.firsts_eq (d : Did D C k s x s') (p) : (s'.place p).firsts = (s.place p).firsts ∨
    (∃ g b j, s.Sits D p b.K j ∧ s.births g = some b ∧ (b.kind = if D.large b.K.setting.profile then .pairs else .whole) ∧
      (s'.place p).firsts = update (s.place p).firsts (b.kid D g) (some (g, b.point D C (k g) j))) ∨
    (∃ R, (s'.place p).firsts = update (s.place p).firsts R none ∧ p ∈ s'.past.lost) ∨
    ((s'.place p).firsts = fun _ => none) ∧ ((s'.place p).gone = true ∨ ∃ G, s.gens (D.home p).1 = some G ∧ (s'.place p).gen = some G ∧
      ∀ y ∈ (s.place p).firsts G.kid, y.1 = G.key ∧ (s'.place p).rows = [(G.kid, ⟨y.2, none⟩)]) := by
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.firsts) rfl) | skip
  case keepFirst _ g j b sits birth _ kind _ => exact put_or (·.firsts) fun e => by subst e; exact .inl ⟨g, b, j, sits, birth, kind, by simp⟩
  case genesisFirst _ G j v gens _ _ _ _ first =>
    exact put_or (·.firsts) fun e => by subst e; exact .inr (.inr ⟨by simp, .inr ⟨G, gens, by simp, by simp [first]⟩⟩)
  case genesisLater _ G gens _ _ _ _ _ first =>
    exact put_or (·.firsts) fun e => by subst e; exact .inr (.inr ⟨by simp, .inr ⟨G, gens, by simp, by simp [first]⟩⟩)
  case erase => exact put_or (·.firsts) fun e => by subst e; exact .inr (.inr ⟨by simp, .inl (by simp)⟩)
  case lose _ R => exact put_or (·.firsts) fun e => by subst e; exact .inr (.inl ⟨R, by simp, by simp⟩)

/-- A row is stored at the end of a resharing or of a repair. -/
def RowFrom (D : Design T) (s : State T) (p : ℕ) (K : Com T) (j : ℕ) (G : Genesis T) (sh : Sheet T) : Prop :=
  (∃ n r Q, s.Live D p n r ∧ r.step = 7 ∧ r.Rows sh.old K ∧ r.me = ⟨true, j⟩ ∧ Q ⊆ r.sets.1 ∧ sh.old.threshold ≤ #Q ∧
    (∀ i ∈ Q, r.Hears D s 10 ⟨false, i⟩ (.vec sh.offset)) ∧ sh = ⟨r.rid, sh.old, K, r.sets.2, r.seals, r.coin, r.rows, sh.offset, G.key⟩) ∨
  s.Sits D p K j ∧ ∃ X : Finset ℕ, K.f + 1 ≤ #X ∧ ∀ j ∈ X, (K, j, D.H (.sheet sh), G.key) ∈ (s.place p).claims
/-- The place stores a sharing in this step. -/
def Keeps (D : Design T) (s s' : State T) (p : ℕ) (K : Com T) (j : ℕ) (G : Genesis T) (y : T.Name × Stored T) : Prop :=
  s'.past.stored = (p, K, j, y.1, G.key) :: s.past.stored ∧ (s'.place p).gen = some G ∧ (
    ((s.place p).gen = none ∧ (s.place p).seat = some (K, j) ∧ (s.place p).firsts G.kid = some (G.key, y.2.point) ∧ y.1 = G.kid ∧ y.2.row = none ∧
      (s'.place p).rows = [y]) ∨
    (s.place p).gen = some G ∧ (s.place p).rows.lookup y.1 = none ∧ (s'.place p).rows = (s.place p).rows ++ [y] ∧
      ∃ row sh, y = (D.H (.sheet sh), ⟨sh.offset + (row 0).1, some (row, sh)⟩) ∧ sh.key = G.key ∧ RowFrom D s p K j G sh)
theorem keeps_withRow {K j G row sh} {y : Local T} (h : y.rows = (s.place p).rows) (h' : y.gen = (s.place p).gen) (gen : (s.place p).gen = some G)
    (free : (s.place p).rows.lookup (D.H (.sheet sh)) = none) (key : sh.key = G.key) (e : RowFrom D s p K j G sh) :
    Keeps D s (s.withRow D p y K j row sh) p K j G (D.H (.sheet sh), ⟨sh.offset + (row 0).1, some (row, sh)⟩) :=
  ⟨by rw [← key]; rfl, by simp [State.withRow, h', gen], .inr ⟨gen, free, by simp [State.withRow, h], _, _, rfl, key, e⟩⟩
theorem Did.keeps (d : Did D C k s x s') : (∃ p K j G y, Keeps D s s' p K j G y ∧ ∀ q ≠ p, s'.place q = s.place q) ∨ s'.past.stored = s.past.stored ∧
    ∀ p, (s'.place p).rows = (s.place p).rows ∨ (s'.place p).rows.Sublist (s.place p).rows ∧ ((s'.place p).gone = true ∨ p ∈ s'.past.lost) := by
  cases d <;> first | exact .inr ⟨rfl, fun _ => .inl rfl⟩ | exact .inr ⟨rfl, fun _ => .inl (put_keep (·.rows) rfl)⟩ | skip
  case genesisFirst p G j v gens _ gen _ seat first =>
    exact .inl ⟨p, _, j, G, (G.kid, ⟨v, none⟩), ⟨rfl, by simp, .inl ⟨gen, seat, first, rfl, rfl, by simp⟩⟩, fun q e => State.put_ne _ e⟩
  case store p n offset Q r old new G sh live step rows gen me sub size heard sheet free =>
    refine .inl ⟨p, new, r.me.index, G, _, keeps_withRow rfl rfl gen free (by rw [sheet]) ?_, fun q e => State.put_ne _ e⟩
    subst sheet; exact .inl ⟨n, r, Q, live, step, rows, by rw [← me], sub, size, heard, rfl⟩
  case mend p sh X Q K u G member key many claims _ _ free =>
    exact .inl ⟨p, K, u, G, _, keeps_withRow rfl rfl member.gen free key (.inr ⟨member.toSits, X, many, claims⟩), fun q e => State.put_ne _ e⟩
  case erase => exact .inr ⟨rfl, fun _ => put_or (·.rows) fun e => by subst e; simp⟩
  case lose => exact .inr ⟨rfl, fun _ => put_or (·.rows) fun e => by subst e; simp⟩

theorem Did.askedBy (d : Did D C k s x s') {y j} (e : (s'.place p).asked n = some (y, j)) : (s.place p).asked n = some (y, j) ∨
    ∃ own u G, s.Member D p own u G ∧ y.K.Ok D ∧ (y.K.line j).isSome ∧ y.asker = (if y.K = own then u else 0) ∧ y.ct = (s.place p).toward p y.K j := by
  refine Or.elim (a := (s'.place p).asked = (s.place p).asked) ?_ (fun h => .inl (h ▸ e)) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.asked) rfl) | skip
  case ask _ K j' names own u G q member ok line request =>
    refine put_or (·.asked) fun e' => ?_
    subst e'; simp only [State.put_self, update_apply] at e; split at e
    · cases e; subst request; exact .inr ⟨own, u, G, member, ok, line, rfl, rfl⟩
    · exact .inl e
  all_goals refine put_or (·.asked) fun e' => ?_
  all_goals subst e'; simp only [State.put_self, update_apply] at e
  case file =>
    split at e
    · cases e
    · exact .inl e
  all_goals cases e
theorem Did.claimsBy (d : Did D C k s x s') {y} (e : y ∈ (s'.place p).claims) : y ∈ (s.place p).claims ∨
    ∃ n q a K u G, s.Member D p K u G ∧ (s.place p).asked n = some (q, y.2.1) ∧ s.Tagged D q.ct.secret (.answer q (a.ct.map fun _ => p) a) ∧
      y.1 = q.K ∧ (y.1, y.2.2) ∈ a.claims := by
  refine Or.elim (a := (s'.place p).claims = (s.place p).claims) ?_ (fun h => .inl (h ▸ e)) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.claims) rfl) | skip
  case file _ n a K u G q j cells member asked tagged _ own _ _ =>
    refine put_or (·.claims) fun e' => ?_
    subst e'; simp only [State.put_self] at e
    refine (List.mem_append.1 e).imp_right fun e => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 e
    exact ⟨n, q, a, K, u, G, member, asked, tagged, own z hz, hz⟩
  case erase => exact put_or (·.claims) fun e' => by subst e'; simp at e
/-- A place is gone, and a committee is a trigger, by an erasure alone. -/
theorem Did.erases (d : Did D C k s x s') : (s'.past.triggers = s.past.triggers ∧ ∀ p, (s'.place p).gone = (s.place p).gone) ∨
    ∃ p K' R Q K j G, s.Member D p K j G ∧ After (voters G.first ((s.chain K.setting).take (s.place p).view)) K K' ∧ K'.Ok D ∧ K'.threshold ≤ #Q ∧
      (∀ j ∈ Q, (K', j, R, G.key) ∈ (s.place p).claims) ∧ s'.past.triggers = (K.setting, K') :: s.past.triggers ∧ ∀ q ≠ p, s'.place q = s.place q := by
  cases d <;> first | exact .inl ⟨rfl, fun _ => rfl⟩ | exact .inl ⟨rfl, fun _ => put_keep (·.gone) rfl⟩ | skip
  case erase p K' R Q K j G member after ok size claims => exact .inr ⟨p, K', R, Q, K, j, G, member, after, ok, size, claims, rfl, fun q e => State.put_ne _ e⟩

end KeyMoves
