import KeyMoves.Proof.Hops
import KeyMoves.Proof.Named

/-! # On true points and shifts the named values are the real ones -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type} {t : Pos T → Val T} {st s s' : State T} {tr : List (State T)}
  {nm : Named T} {p q j l : ℕ} {K K' : Com T} {G G' : Genesis T}

/-- The name of a stored sharing fixes its committee and key. -/
theorem Trace.sharing_name (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) (hs' : s' ∈ tr) (a : s.Member D p K j G) (a' : s'.Member D q K' l G')
    {name row row'} (e : (s.place p).rows.lookup name = some row) (e' : (s'.place q).rows.lookup name = some row') : K' = K ∧ G'.key = G.key := by
  have form {s p K j G row} (hs : s ∈ tr) (a : s.Member D p K j G) (e : (s.place p).rows.lookup name = some row) :
      (∃ sh, name = D.H (.sheet sh) ∧ sh.new = K ∧ sh.key = G.key) ∨ ∃ kind L heard list, name = D.H (.first G.key (suOf D K kind L heard list)) := by
    obtain ⟨v, _ | ⟨row, sh⟩⟩ := row
    · obtain ⟨-, b, -, c, rfl, -⟩ := h.stored_first hH hs (mem_of_lookup e) a.seat a.gen; exact .inr ⟨_, _, _, _, c⟩
    · obtain ⟨b, -, c, d, -⟩ := h.stored_row hH hs (mem_of_lookup e) a.seat a.gen; exact .inl ⟨sh, b, c, d⟩
  rcases form hs a e with ⟨sh, rfl, rfl, b⟩ | ⟨_, _, _, _, rfl⟩ <;> rcases form hs' a' e' with ⟨sh', c, rfl, d⟩ | ⟨_, _, _, _, c⟩ <;>
    simp only [suOf, hH.eq_iff, reduceCtorEq, Word.sheet.injEq, Word.first.injEq, Word.su.injEq, Word.rid.injEq, Task.setup.injEq] at c
  · subst c; exact ⟨rfl, d.symm.trans b⟩
  · exact ⟨c.2.1.1.1.symm, c.1.symm⟩
theorem Trace.at_eq (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).seat = some (K, j)) : D.at p = D.rings K.setting.profile := by
  rw [Design.at, ← (h.seat_ok hs e).2.2.1]
theorem point_true (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k tr) (h₁ : RowsTrue D C k tr) (hs : s ∈ tr) (a : s.Member D p K j G) {name row y}
    (e : (s.place p).rows.lookup name = some row) (hy : Pointed D C tr name y) :
    (D.at p).through (insert 0 (C.plus K)) (fun u => if u = 0 then k G.key else y u) ((D.at p).pt j) = row.point := by
  obtain ⟨s', hs', q, K', l, G', row', a', e', rfl⟩ := hy
  obtain ⟨rfl, g⟩ := h.sharing_name hD.names hs hs' a a' e e'
  obtain ⟨F, deg, zero, F'⟩ := h₁ K' name G.key
  have adm := (h.seat_ok hs a.seat).2.2.2
  obtain ⟨-, sub, card⟩ := hC.plus K' adm
  have lines := adm.1.lines sub
  rw [(F' s hs p j a.seat).1 _ (.inl ⟨G, a.gen, rfl, row, e, rfl⟩), h.at_eq hs a.seat,
    ← (hD.rings _).through_deg lines.insert_zero (by rw [card_insert_of_notMem lines.zero]; omega) deg]
  refine Rings.through_congr _ (fun u hu => ?_) _
  split_ifs with z
  · rw [z, (hD.rings _).zero, zero]
  · rw [(F' s' hs' q l a'.seat).2 G' a'.gen g row' e' u ((mem_insert.1 hu).resolve_left z), h.at_eq hs' a'.seat]
theorem sum_but_one {X M : Type} [DecidableEq X] [AddCommGroup M] {l : List X} (hl : l.Nodup) {a : X} (ha : a ∈ l) (f : X → M) :
    (l.map f).sum = f a + ((l.filter (· ≠ a)).map f).sum := by
  rw [← List.sum_toFinset f hl, ← List.sum_toFinset f (hl.filter _), ← add_sum_erase _ f (List.mem_toFinset.2 ha)]
  congr 2; ext b; simp [and_comm]
theorem piece_true (hH : Injective D.H) (h : Trace D C k (st :: tr)) (h₂ : LoadsTrue D k t (st :: tr)) (hs : s ∈ st :: tr) {kid w x U v}
    (e : (s.place p).works kid = some w) (a : s.Admits D p w.su x j) (hG : (s.place p).gen = some G) (hU : U ∈ (D.forest x.K x.kind x.L).family) (nj : j ∉ U)
    (hv : Pieced D C t (st :: tr) kid v) : v.1 = w.shift ∧ (if U = C.star D x.K x.kind x.L then
      k G.key - v.1 - (((D.forest x.K x.kind x.L).members.filter (· ≠ C.star D x.K x.kind x.L)).map v.2).sum else v.2 U) =
      (t (some (x.node U), D.H (.seed w.su U w.use))).1.1 := by
  obtain ⟨s', hs', q, w', x', l, z, e', a', hz, sh, pc⟩ := hv
  obtain ⟨rfl, -⟩ := h.work_eq hH hs hs' e e'
  obtain ⟨x₀, pair, g⟩ := h.agreed_at hH hs a
  obtain ⟨b1, b2, b3, -, node, -⟩ := g.at hs a
  obtain ⟨c1, c2, c3, -⟩ := g.at hs' a'
  have true_ := h₂ s hs p kid w' e x a.setup G hG
  have named := g.named s hs (h.admitted hs a.setup a.admitted) x b1 b3
  have seeds := g.seeded h hz
  rw [c1, c2, c3] at pc; rw [b1, b2, b3] at hU true_ ⊢
  have mem : U ∈ (D.forest x₀.K x₀.kind x₀.L).members := Layout.mem_members.2 ⟨g.fits.2.2.2.2.2.1 U hU, hU⟩
  refine ⟨sh, ?_⟩
  split_ifs with eq
  · rw [sum_but_one (l := Layout.members _) (g.fits.2.2.2.2.1.filter _) mem, named U hU, ← node U hU nj] at true_
    rw [← true_, sh, ← eq, List.map_congr_left (f := v.2) (g := fun X => (t (some (namedSeeds D s w'.su x X), D.H (.seed w'.su X w'.use))).1.1) fun X hX => by
      obtain ⟨m, ne⟩ := List.mem_filter.1 hX
      have f := (Layout.mem_members.1 m).2
      rw [pc X m (eq ▸ by simpa using ne), seeds X f, named X f]]
    abel
  · rw [pc U mem eq, seeds U hU, node U hU nj]

theorem real_mid_step (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (h₁ : RowsTrue D C k (st :: tr)) (h₂ : LoadsTrue D k t (st :: tr))
    (hs : s ∈ st :: tr) (hn : nm.From D C t (st :: tr)) (x : Act T) :
    (val t (midStep D C k k false x (s, nm))).map (fun r => (r.1, r.2.1)) = val t (step D C k x s) := by
  cases x
  case point p name =>
    simp only [midStep, idealStep, step, val_bind, val_some?, val_pure, Option.map_bind, Function.comp_def, Option.map_some]
    refine Option.bind_congr fun ⟨K, j, G⟩ a => Option.bind_congr fun row b => ?_
    have m := (Can.of_val a).member
    rw [point_true hD hC h h₁ hs m b (from_getD (hn.points _) ⟨s, hs, p, K, j, G, row, m, b, rfl⟩)]
  case piece p kid U =>
    simp only [midStep, val_piece, step, val_bind, val_some?, val_pure, val_read, Option.bind_some]
    rcases e : (s.place p).works kid with _ | w
    · simp
    rcases e' : val t (s.seed D p w.su U) with _ | ⟨x, y⟩
    · simp [e']
    obtain ⟨j, a, f, hU, nj⟩ := (Can.of_val e').seed
    obtain ⟨K, b⟩ := a.sits
    obtain ⟨G, hG, -⟩ := h.work_ok hD.names hs e b.seat
    have m : val t (s.member D p) = some (K, j, G) := by simp [State.member, State.seat, b.named, b.gone, b.seat, Option.mem_def.1 hG]
    simp only at f hU; subst f
    obtain ⟨c, d⟩ := piece_true hD.names h h₂ hs e a hG hU nj (hn.pieced hs e a)
    simp only [m, e', Option.bind_some, Option.map_some, d]; rw [c]
  case stream p su U use =>
    simp only [midStep, step, val_bind, val_pure, val_read, Option.map_bind, Function.comp_def, Option.map_some, Option.bind_some, Bool.false_eq_true, if_false]
    refine Option.bind_congr fun ⟨x, y⟩ a => Option.bind_congr fun _ _ => ?_
    obtain ⟨j, a, f, hU, nj⟩ := (Can.of_val a).seed
    obtain ⟨x₀, pair, g⟩ := h.agreed_at hD.names hs a
    obtain ⟨b1, b2, b3, -, node, -⟩ := g.at hs a
    simp only at f hU b1 b2 b3 node; rw [f, b1, b2, b3] at hU
    rw [g.seeded h (hn.seeded hs a) U hU, node U hU nj]
  all_goals simp only [midStep, val_map, Option.map_map, Function.comp_def, Option.map_id', Bool.false_eq_true, if_false]
theorem states_suffix {xs ys : List (Act T)} (h : ys <:+ xs) : states D C k t ys <:+ states D C k t xs := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact List.suffix_rfl
  | cons a l ih => exact ih.trans (List.suffix_cons _ _)

theorem real_mid (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {t} {xs : List (Act T)} (h₁ : RowsTrue D C k (states D C k t xs)) (h₂ : LoadsTrue D k t (states D C k t xs)) :
    replies (mid D C k k false) ({}, {}) t xs = replies (real D C k) {} t xs := by
  suffices ∀ ys, ys <:+ xs → replies (mid D C k k false) ({}, {}) t ys = replies (real D C k) {} t ys from this xs List.suffix_rfl
  have h := (states_on D C k t xs).trace
  obtain ⟨tr, e⟩ := states_head D C k t xs
  intro ys hy
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    have hy' := (List.suffix_cons x ys).trans hy
    have sub := (states_suffix (D := D) (C := C) (k := k) (t := t) hy').subset
    have hn := (named_from (D := D) (C := C) (k := k) (k₀ := k) (own := false) (t := t) ys).mono sub
    have hs := sub (after_mem D C k t ys)
    have e' := stateAfter_mid D C k k false t ys
    rw [replies, replies, ih hy', stateAfter_real]
    generalize stateAfter (mid D C k k false) ({}, {}) t ys = z at hn e'
    obtain ⟨s, nm⟩ := z
    rw [e] at h h₁ h₂ hn hs
    rw [mid, real, tabVal_host t _ (plain_midStep ..), tabVal_host t _ (plain_step ..), ← e'] 
    rw [← e'] at hs
    rw [← real_mid_step hD hC h h₁ h₂ hs hn x]
    cases val t (midStep D C k k false x (s, nm)) <;> rfl

end KeyMoves
