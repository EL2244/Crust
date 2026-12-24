import MoulinCores.Proof.Engine.First.SendsValues

/-! # Answers and deposits -/
noncomputable section
namespace MoulinCores.Run.Sends
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame Over Core Client
open Wire.First (Lot Label Tag Twin Named tagKey tagOf)
open First (desk replies moved Deposits lot poolOf)
variable [D : Draws] {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}
  {N : Counts} {k₀ k : p.Party → F.Weights} {s s' : First.Copy F C C'} {V : Wire.Desk F.rings} {key : Key} {j : p.Party} {α : Type}
  {g : Wire.First.State F.rings} {m : Mem F} {T T' : Tab (YV F C C')}

theorem serve_after (q : Wire.First.Code F.rings α) (u) : (after q).serve (serviceT N X key) u = (·, u) <$> onFirst q := by
  rw [after, serve_via, onFirst, ← serve_still]
  congr 1; funext z u; rcases z with z | z <;> exact serve_call ..
theorem serve_send (r) (l : Label F.rings) (mo) : (send panel key s.base.toFront mo r j l).serve (serviceT N X key) ((s.base, V, g.vault, g.noise), k) =
    (·, ((s.base, V, g.vault, g.noise), k)) <$> (let a := l.attempt; let n := r.nonce a.2; let h := heldOf k s V key g.vault g.noise j a n l.kit
      onFirst (First.ownSend panel C C'.1 ((desk s.base.toFront mo).crew r l) (named C C' s.base.toFront mo r a n l.kit)
        (fun i => F.embQ (key.2.2 i)) h.points h.masks h.noise n j l)) := by
  simp only [send, serve_seq, serve_after]
  rw [extra, Client.core, serve_call]; rfl
section Game
variable {R : Wire.Rings p} (C₁ : Finset p.Party) (g : Wire.First.State R)
theorem move_answer (a j e) : Wire.First.move panel C C₁ N key (.answer a j e) g = match g.desk.book.releases a j, g.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ g.desk.answered then pure (none, g) else
      (fun m => (some m, { g with desk := { g.desk with answered := insert (a, j) g.desk.answered } })) <$> g.send panel C C₁ key r j (.answer a v e)
    | _, _ => pure (none, g) := by
  simp only [Wire.First.move, bind_pure_comp]; rfl
end Game
theorem copy_answer (a j e) : First.Copy.move panel N X (.answer a j e) s = (fun m => (m, if Option.isSome m then
    { s with more := { s.more with answered := insert (a, j) s.more.answered } } else s)) <$> First.relay (.inr (.answer a j e)) := rfl
theorem act_answer (f a j e) : act (C := C) (C' := C') panel N key f (.answer a j e) m = match f.desk.book.releases a j, f.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ m.more.answered then pure (none, m) else
      (fun x => (some x, { m with more := { m.more with answered := insert (a, j) m.more.answered } })) <$> send panel key f m.more r j (.answer a v e)
    | _, _ => pure (none, m) := rfl
variable [E : FirstDraws]
theorem codeE_move (x) : codeE panel N X key (.inr x) (s, g) = (fun r => (r.1.1, r.1.2, r.2)) <$> serveE panel N key (First.Copy.move panel N X x s) g := rfl
theorem serveE_move (x : Wire.First.Move F.rings) : serveE (C := C) (C' := C') panel N key (First.relay (.inr x)) g = onFirst (E.move panel C C'.1 N key x g) :=
  serve_call ..
theorem serveE_map {β : Type} (f : α → β) (q : First.Relay F C C' α) : serveE panel N key (f <$> q) g = (fun r => (f r.1, r.2)) <$> serveE panel N key q g :=
  serve_map ..
omit E in
theorem Tables.move (t : Tables k₀ k s T T') (h : ∀ l, padShift k s' l = padShift k s l) (h' : ∀ n, s.more.named n ≠ none → s'.more.named n ≠ none) :
    Tables k₀ k s' T T' := ⟨t.keys, t.other, fun l => ⟨h l ▸ (t.pads l).1, fun e => h' _ ((t.pads l).2 e)⟩⟩
omit E in
/-- A listed request shows that there is a key. -/
theorem has_key (fi : Fine s.base V) {n : ℕ} {r} (h : s.base.desk.book.requests[n]? = some r) : s.base.desk.book.key ≠ none := fun z => by
  have := fi.orders.2.1
  rw [fi.key z, List.length_nil, List.length_eq_zero_iff] at this
  simp [this] at h

theorem agree_answer (G : Given X) (tg : F.tagged) (a j e) : Client.Agree panel N X key k₀ (.answer a j e) := by
  rintro m ⟨⟨c, V, U, y⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fi
  obtain rfl : s.base = c := R.base
  obtain rfl : g.vault = U := R.vault
  obtain rfl : g.noise = y := R.noise
  have mo : s.more = m.more := R.more
  have bd : Boards s V g.desk := R.boards
  have rel : g.desk.book.releases = s.base.desk.book.releases := by rw [bd.book, fi.book]
  dsimp only
  rw [act_answer, codeE_move, copy_answer, serveE_map, serveE_move, E.other _ _ _ _ _ (.answer a j e) _ (fun _ _ _ _ z => by cases z), move_answer, rel,
    requests_eq bd fi, bd.answered, mo]
  rcases hv : s.base.desk.book.releases a j with _ | v
  · exact Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
  rcases hr : s.base.desk.book.requests[a.1]? with _ | r
  · exact Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
  dsimp only
  split_ifs with an
  · exact Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
  obtain ⟨hA, hK⟩ := R.owned.releases a j v hv
  have hk := (R.keyed (has_key fi hr)).2
  rw [serve_map, ← mo, serve_send, onFirst_map]
  simp only [Functor.map_map, lawWith_map]
  refine Coupled.map ((send_twins G tg bd fi R.owned hk (.answer a v e) hr hA (fun _ => hK) T T' R.tables).mono ?_ le_rfl le_rfl)
  rintro ⟨u, T₁⟩ ⟨u', T₂⟩ ⟨e', t⟩
  obtain rfl : u' = u := e'.trans (add_zero _)
  exact ⟨rfl, fun _ => ⟨rfl, { R with
    more := by simp only [mo]; rfl
    boards := { bd with answered := rfl }
    tables := Tables.move t (fun _ => rfl) fun _ h => h }⟩⟩

omit E in
theorem name_some (mo : First.More F) (n given n') (h : mo.named n' ≠ none) : (mo.name n given).named n' ≠ none := by
  by_cases e : n' = n
  · subst e; simp [First.More.name]
  · simpa [First.More.name, e] using h
omit E in
/-- The desks after a deposit. -/
theorem boards_name (bd : Boards s V g.desk) {n} (pa : Passed s.base n) (ky : s.base.desk.book.keyed) (given y) :
    Boards { s with more := { s.more.name n given with deposited := insert (j, y) s.more.deposited } } V
      { (g.desk.name none (s.naming n given)).name n (s.naming n given) with deposited := insert (j, y) g.desk.deposited } := by
  refine ⟨bd.book, bd.lead, bd.tested, bd.checked, bd.answered, congrArg (insert (j, y)) bd.deposited, fun n₁ o a b => ?_, ⟨fun h e => ?_, fun _ _ => ?_⟩,
    fun n₁ => ?_, fun l n₁ e => ⟨name_some _ _ _ _ (bd.passed l n₁ e).1, (bd.passed l n₁ e).2⟩⟩
  · obtain ⟨n', r, a₁, a₂, a₃, a₄, a₅, a₆⟩ := bd.pool n₁ o a b
    exact ⟨n', r, a₁, a₂, a₃, a₄, a₅, name_some _ _ _ _ a₆⟩
  · simp only [Wire.First.Desk.name, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, update_self, Option.some.injEq] at e
    rcases z : g.desk.named none with _ | h₀ <;> rw [z] at e <;> subst e
    · have k : ∀ u : F.rings.Holds, u = (s.naming n given 0).holds → u.s₁ = s.base.named.s₁ ∧ u.s₂ = s.base.named.s₂ ∧ u.gamma = s.base.named.gamma := by
        rintro _ rfl
        rw [naming_holds]
        rcases s.base.orders[n]? with _ | o
        · exact ⟨rfl, rfl, rfl⟩
        · simp only [Option.elim_some, holds]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨ky, rfl, rfl, k _ rfl⟩
    · exact bd.key.1 _ z
  · simp [Wire.First.Desk.name]
  · by_cases e : n₁ = n
    · subst e
      refine ⟨?_, fun _ => pa⟩
      simp only [Wire.First.Desk.name, First.More.name, update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, (bd.named n₁).1]
      rcases s.more.named n₁ with _ | x <;> rfl
    · simp only [Wire.First.Desk.name, First.More.name, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, Option.some.injEq, e]
      exact bd.named n₁
/-- The nonce and the kit that a deposit reads. -/
def lotOf (pool : ℕ → ℕ) : Lot → Name × Name | .pool n => (0, (n, 0)) | .kit κ => (0, κ) | .nonce ν => (ν, (pool ν.1, 0))
omit E in
theorem move_deposit {R : Wire.Rings p} (C₁ : Finset p.Party) (g : Wire.First.State R) (y named) {c} (h : g.desk.Deposits panel C j y c) :
    Wire.First.move panel C C₁ N key (.deposit j y named) g =
      let g' : Wire.First.State R := { g with desk := { (g.desk.name none named).name y.batch named with deposited := insert (j, y) g.desk.deposited } }
      let u := lotOf g.desk.pool y
      (fun d => (some d, g')) <$> Wire.First.give panel C C₁ c (g'.desk.points 0 u.1 u.2) (Wire.First.values key g' 0 u.1 u.2) u.2 j y := by
  have e : ∃ c, g.desk.Deposits panel C j y c := ⟨c, h⟩
  obtain rfl : c = e.choose := by
    have a := h.2.2.2; have b := e.choose_spec.2.2.2
    cases y
    · exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2
    · exact (Prod.mk.inj (Option.some.inj (a.1.symm.trans b.1))).2
    · exact (Prod.mk.inj (Option.some.inj (a.1.symm.trans b.1))).2
  rw [Wire.First.move, dif_pos e]
  cases y <;> rfl
omit E in
theorem act_deposit (f y given) : act (C := C) (C' := C') panel N key f (.deposit j y given) m = if h : ∃ c, Deposits panel C f m.more j y c then
      let m := { m with more := { m.more.name y.batch given with deposited := insert (j, y) m.more.deposited } }
      let u := lot (desk f m.more) y
      (fun d => (some d, m)) <$> after (First.ownGive panel C C'.1 h.choose (named C C' f m.more ⟨.kits, h.choose, 0, 0, fun _ _ => none⟩ 0 u.1 u.2)
        (helperPoints C' key f (m.helped j) j u.1 u.2) u.2 j y)
    else pure (none, m) := rfl
omit E in
theorem copy_deposit (y given) : First.Copy.move panel N X (.deposit j y given) s = if ∃ c, Deposits panel C s.base.toFront s.more j y c then
      (·, { s with more := { s.more.name y.batch given with deposited := insert (j, y) s.more.deposited } }) <$>
        First.relay (.inr (.deposit j y (s.naming y.batch given)))
    else pure (none, s) := rfl
theorem agree_deposit (G : Given X) (j y given) : Client.Agree panel N X key k₀ (.deposit j y given) := by
  rintro m ⟨⟨c, V, U, w⟩, k⟩ T ⟨⟨s, g⟩, T'⟩ R fi
  obtain rfl : s.base = c := R.base
  obtain rfl : g.vault = U := R.vault
  obtain rfl : g.noise = w := R.noise
  obtain ⟨mo, kept, helped, lost⟩ := m
  obtain rfl : s.more = mo := R.more
  have bd : Boards s V g.desk := R.boards
  dsimp only
  rw [codeE_move]
  by_cases h : ∃ c, Deposits panel C s.base.toFront s.more j y c
  swap
  · rw [act_deposit, copy_deposit, dif_neg h, if_neg h]; exact Coupled.pure ⟨rfl, fun _ => ⟨rfl, R⟩⟩
  obtain ⟨d₁, d₂, d₃, r, hr, hc, d₄⟩ := h.choose_spec
  obtain ⟨pa, o, ho, hh, made⟩ := R.taken j _ d₃
  obtain ⟨-, r', hr', e₁, e₂, e₃, e₄, -⟩ := fi.named _ o ho
  cases hr.symm.trans hr'
  have ky := has_key fi hr
  have prog {n : ℕ} {r : MoulinCores.Request p} (e : s.base.desk.book.requests[n]? = some r) : g.desk.program n = some (r.program, r.crew) := by
    rw [Wire.First.Desk.program, requests_eq bd fi, e]; rfl
  have pool (ν : Name) (e : y = .nonce ν) : (desk s.base.toFront s.more).pool ν.1 = g.desk.pool ν.1 ∧
      g.desk.program (g.desk.pool ν.1) = some (.kits, h.choose) ∧ g.desk.named (some (g.desk.pool ν.1)) ≠ none := by
    subst e
    obtain ⟨n', q, a₁, a₂, a₃, a₄, a₅, a₆⟩ := bd.pool _ o ho (e₁ ▸ (new_nonce d₄.1).1)
    refine ⟨?_, ?_, ?_⟩ <;> rw [show g.desk.pool ν.1 = n' from a₂]
    · simp only [desk, show s.base.orders[ν.1]? = some o from ho, Option.bind_some, a₁, Option.getD_some]
    · rw [prog a₃, a₄, a₅, ← e₂, hc]
    · rw [(bd.named n').1]; simpa using a₆
  have dep : g.desk.Deposits panel C j y h.choose := by
    refine ⟨d₁, bd.deposited ▸ d₂, by rw [bd.book, fi.book]; exact ky, ?_⟩
    cases y with
    | pool n => exact (prog hr).trans (by rw [d₄, hc])
    | kit κ => exact ⟨(prog hr).trans (by rw [(new_kit d₄).1, hc]), made r _ hr d₄⟩
    | nonce ν => exact ⟨(prog hr).trans (by rw [(new_nonce d₄.1).1, hc]), made r _ hr d₄.1, (pool ν rfl).2⟩
  rw [act_deposit, copy_deposit, dif_pos h, if_pos h, serveE_map, serveE_move, E.other _ _ _ _ _ (.deposit ..) _ (fun _ _ _ _ z => by cases z),
    move_deposit _ _ _ _ dep]
  have bd' := boards_name (j := j) bd pa (R.keyed ky).1 given y
  have lt : lot (desk s.base.toFront { s.more.name y.batch given with deposited := insert (j, y) s.more.deposited }) y =
      lotOf g.desk.pool y := by
    cases y with
    | nonce ν => exact congrArg (fun n => (ν, (n, 0))) (pool ν rfl).1
    | _ => rfl
  dsimp only
  rw [lt, serve_map, serve_after, onFirst_map]
  simp only [Functor.map_map, lawWith_map]
  obtain ⟨extra, he⟩ := Option.ne_none_iff_exists'.1 (show (s.more.name y.batch given).named y.batch ≠ none by simp [First.More.name])
  obtain ⟨-, -, -, -, k₅⟩ := at_key bd' (n := y.batch) (he ▸ Option.some_ne_none _)
  refine Coupled.map ((twins_give y (fun u => ?_) T T' R.tables).mono ?_ le_rfl le_rfl)
  rotate_left
  · rintro ⟨u, T₁⟩ ⟨u', T₂⟩ ⟨rfl, t⟩
    exact ⟨rfl, fun _ => ⟨rfl, { R with
      more := rfl
      boards := bd'
      tables := Tables.move t (fun _ => rfl) (name_some _ _ _) }⟩⟩
  refine own_products _ u ?_ ?_ ?_ y ?_ (fun e => ⟨?_, ?_⟩) ?_
  · exact (at_extra bd' _ _).1.symm
  · exact (at_extra bd' _ _).2.1.symm
  · exact (at_extra bd' _ _).2.2.symm
  rotate_left
  · exact (congrArg (· e |>.1) k₅).symm
  · simp only [helperPoints, Wire.First.Desk.points, k₅]; rfl
  rotate_left
  · rintro ⟨ν, rfl⟩ e
    have lt : ν.2 < F.most := by have := (new_nonce d₄.1).2; omega
    have has : o.Has .nonces ⟨ν.2, lt⟩ := ⟨e₁ ▸ (new_nonce d₄.1).1, e₃ ▸ (new_nonce d₄.1).2⟩
    simp only [Lot.batch] at he hh ho
    simp only [Fits, lotOf, Wire.First.Desk.points, at_named bd' he, naming_holds, ho, Option.elim_some, holds, lt, dite_true, helperPoints, hh, helperOf,
      if_pos has]
    exact ⟨rfl, AfterMessage.map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..⟩
  · rintro ⟨κ, rfl⟩
    have lt : κ.2 < F.most := by have := (new_kit d₄).2; omega
    have has : o.Has .kits ⟨κ.2, lt⟩ := ⟨e₁ ▸ (new_kit d₄).1, e₃ ▸ (new_kit d₄).2⟩
    simp only [Lot.batch] at he hh ho
    simp only [Fits, lotOf, Wire.First.Desk.points, at_named bd' he, naming_holds, ho, Option.elim_some, holds, lt, dite_true, helperPoints, hh, helperOf,
      if_pos has]
    refine ⟨⟨rfl, AfterMessage.map_fill _ _ _ G.frame.points.2 (F.isSlotP _) (G.frame.slots.2 _) ..⟩, fun e => ⟨rfl, ?_⟩⟩
    refine (AfterMessage.map_fill _ _ _ F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans ?_
    rw [apply_ite F.embE, map_one, map_zero]; rfl

end MoulinCores.Run.Sends
