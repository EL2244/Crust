import LargeTables.Proof.Join.Sim.Served
import LargeTables.Proof.Join.Sim.Desk
import LargeTables.Proof.Join.Sim.Draw
import LargeTables.Proof.Join.Keeps.Good

/-! # The relation between the middle game and the translator, and turns that leave the desks -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (X : F.Rules) (key : KeyOnly.Key) (dealer : Bool)

/-- The items of each batch, in the game on messages. -/
def Drawn (f : F.setting.Func) (d : F.Dg → Option (Items F)) (w : Stock F.rings) : Prop := ∀ g,
  (d g = none → ∀ z, Under F g z → z ∉ w.desk.book.made ∧ w.wires z = none) ∧ ∀ e, d g = some e → ∃ o m, Passed f o g ∧ size? o = some m ∧
    ∀ z ∈ o.items g, z ∈ w.desk.book.made ∧ w.wires z = some fun i mm => graft (target C' key f g o m e i) mm z
/-- The memory s with the functionality f and the values d, the desk D of the copy, and the stock w. -/
structure Link (s : F.Home) (f : F.setting.Func) (d : F.Dg → Option (Items F)) (D : Desk F.rings) (w : Stock F.rings) : Prop where
  reach : Reach C C' X (star C' dealer key) (shownKey key) (s, f)
  copy : D.book.key = s.desk.book.key
  blank : D.book.key = none → (∀ j y, D.book.mark j y = none) ∧ ∀ j n, D.book.lists j n = none
  pub : ∀ k ∈ s.desk.book.key, k = key.pub
  desk : w.desk = adjust { s.desk with book := { s.desk.book with key := some key.pub } } w.desk.book.made w.desk.book.keyed w.desk.mine
  listed : Listed s.desk.book
  made : s.desk.book.made = Set.univ
  stored : ∀ j kid, s.stage j = .stored kid → s.desk.book.key ≠ none ∧ (w.desk.mine j).key = (s.desk.mine j).key
  marks : ∀ j y, s.desk.book.mark j y ≠ none → (∃ kid, s.stage j = .stored kid) ∧ SameAt (w.desk.mine j) (s.desk.mine j) y ∧
    ∃ g n, Under F g y ∧ f.passed j n = some g ∧ s.runs j n = none
  shared : w.shared ↔ ∃ j kid, s.stage j = .stored kid
  future : w.shared → dealer = false → ∃ g o g₂, Passed f .first g ∧ Passed f (.second g o) g₂ ∧ ∀ j, (w.desk.mine j).key = keyOf (f.outs j g) (f.outs j g₂)
  drawn : Drawn C' key f d w
def Rel (m : Mid F) (r : Right F) : Prop := ∃ D, r.1 = ({ m.1 with desk := D }, m.2.1) ∧ Link C C' X key dealer m.1 m.2.1 m.2.2 D r.2
def Bad (m : Mid F) : Prop := Reach C C' X (star C' dealer key) (shownKey key) (m.1, m.2.1) ∧ ¬ Sound key dealer m.2.1 m.1

variable {C C' X key dealer} {N : ℕ} {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w : Stock F.rings}
theorem rewrites_star : Rewrites C' (star (F := F) C' dealer key).change := rewrites_setKey key
theorem passed_grows {M : Mode F} (h : Grows M (s, f) (s₂, f₂)) {o g} (a : Passed f o g) : Passed f₂ o g := by
  obtain ⟨rid, B, x, r, e, e'⟩ := a
  obtain ⟨B', r', -, -, -, same⟩ := h.records rid B r
  exact ⟨rid, B, x, same g e' ▸ r', e, e'⟩
theorem outputs_of (ok : Setup F X C C') (h : Reach C C' X (star C' dealer key) (shownKey key) (s, f)) {o g} (a : Passed f o g) : Outputs C' X f g o := by
  obtain ⟨rid, B, x, r, e, e'⟩ := a
  obtain ⟨v, y, m⟩ := h.filled ok rewrites_star r e'
  obtain ⟨⟨x', ex, pr⟩, -⟩ := h.1.record rid B r
  obtain rfl : (o, x) = x' := Sum.inl.inj (e.symm.trans ex)
  exact ⟨_, v, y, pr, m⟩
theorem made_grows (ok : Setup F X C C') (h : Reach C C' X (star C' dealer key) (shownKey key) (s, f)) {M : Mode F} (gr : Grows M (s, f) (s₂, f₂)) {o g}
    (a : Passed f o g) : f₂.made g = f.made g := by
  obtain ⟨P, v, y, -, m⟩ := outputs_of ok h a
  rw [m]; exact gr.made g _ m
theorem outs_congr {g} (e : f₂.made g = f.made g) (j) : f₂.outs j g = f.outs j g := by simp only [Func.outs, e]
theorem target_congr {g o m e} (h : f₂.made g = f.made g) : target C' key f₂ g o m e = target C' key f g o m e := by
  have a : ∀ j, f₂.outs j g = f.outs j g := outs_congr h
  have b : slotsAt f₂ g = slotsAt f g := by funext ρ x z; simp only [slotsAt, a]
  have c : itemSlots key.2 f₂ g m e = itemSlots key.2 f g m e := by
    funext ρ x; cases ρ <;> cases x <;> simp only [itemSlots, b]
  funext j; simp only [target, c]; congr 1; funext ρ x; simp only [refill, a]
theorem Drawn.grows (ok : Setup F X C C') (h : Reach C C' X (star C' dealer key) (shownKey key) (s, f)) {M : Mode F} (gr : Grows M (s, f) (s₂, f₂))
    (a : Drawn C' key f d w) : Drawn C' key f₂ d w := fun g => ⟨(a g).1, fun e he => by
  obtain ⟨o, m, ps, hm, all⟩ := (a g).2 e he
  refine ⟨o, m, passed_grows gr ps, hm, ?_⟩
  rw [target_congr (made_grows ok h gr ps)]; exact all⟩
theorem put_apply {G : Setting} {β : Type} (u : G.H → ℕ → β) (i n b j k) : Setting.put u i n b j k = if j = i ∧ k = n then b else u j k := by
  unfold Setting.put
  by_cases hj : j = i
  · subst hj; rw [update_self]; by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
  · simp [hj]
/-- A collected run stays collected. -/
theorem runs_none {M : Mode F} {k₀} (h : Reach C C' X M k₀ (s, f)) {s' : F.Home × F.setting.Func} (mv : Moves C C' N X M k₀ (s, f) s') {j n g}
    (a : f.passed j n = some g) (b : s.runs j n = none) : s'.1.runs j n = none := by
  generalize hs : (s, f) = u at mv
  cases mv with
  | start s' f' i x next y rid priv B _ _ _ _ salt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    obtain ⟨rid', B', jn, -⟩ := h.1.passed j n g a
    by_cases e : j = i ∧ n = s.salts i
    · obtain ⟨rfl, rfl⟩ := e
      rw [h.1.fresh j _ (.inr ⟨h.2.salts j, by rw [salt]; rfl⟩)] at jn; cases jn
    · exact (put_apply (G := F.setting) ..).trans ((if_neg e).trans b)
  | collect s' f' i k =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    refine (put_apply (G := F.setting) ..).trans ?_
    split_ifs; exacts [rfl, b]
  | same => cases hs; exact b
  | _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact b
theorem future_grows (ok : Setup F X C C') (h : Reach C C' X (star C' dealer key) (shownKey key) (s, f)) {M : Mode F} (gr : Grows M (s, f) (s₂, f₂))
    {T : p.Party → Wire.KeyPoints F.rings} (a : ∃ g o g₂, Passed f .first g ∧ Passed f (.second g o) g₂ ∧ ∀ j, T j = keyOf (f.outs j g) (f.outs j g₂)) :
    ∃ g o g₂, Passed f₂ .first g ∧ Passed f₂ (.second g o) g₂ ∧ ∀ j, T j = keyOf (f₂.outs j g) (f₂.outs j g₂) := by
  obtain ⟨g, o, g₂, a, b, c⟩ := a
  exact ⟨g, o, g₂, passed_grows gr a, passed_grows gr b, fun j => by rw [outs_congr (made_grows ok h gr a), outs_congr (made_grows ok h gr b)]; exact c j⟩
/-- A turn that leaves the desk and stores no key. -/
theorem Link.quiet (ok : Setup F X C C') (h : Link C C' X key dealer s f d D w) (mv : Moves C C' N X (star C' dealer key) (shownKey key) (s, f) (s₂, f₂))
    (e : s₂.desk = s.desk) (st : ∀ j kid, s₂.stage j = .stored kid → s.stage j = .stored kid) : Link C C' X key dealer s₂ f₂ d D w := by
  have gr := h.reach.grows ok rewrites_star mv
  refine ⟨h.reach.step ok rewrites_star mv, e ▸ h.copy, h.blank, e ▸ h.pub, e ▸ h.desk, e ▸ h.listed, e ▸ h.made, fun j kid a => e ▸ h.stored j kid (st j kid a),
    fun j y a => ?_, h.shared.trans ⟨fun ⟨j, kid, a⟩ => ⟨j, kid, (gr.stored j kid a).1⟩, fun ⟨j, kid, a⟩ => ⟨j, kid, st j kid a⟩⟩,
    fun a b => future_grows ok h.reach gr (h.future a b), h.drawn.grows ok h.reach gr⟩
  obtain ⟨⟨kid, b⟩, c, g, n, u, ps, rn⟩ := h.marks j y (e ▸ a)
  exact ⟨⟨kid, (gr.stored j kid b).1⟩, e ▸ c, g, n, u, gr.passed j n g ps, runs_none h.reach mv ps rn⟩
/-- Before the key no party has a mark or a list. -/
theorem Link.empty (h : Link C C' X key dealer s f d D w) (hk : s.desk.book.key = none) :
    (∀ j y, s.desk.book.mark j y = none) ∧ ∀ j n, s.desk.book.lists j n = none := by
  have a (j y) : s.desk.book.mark j y = none := by_contra fun m => let ⟨⟨kid, hst⟩, _⟩ := h.marks j y m; (h.stored j kid hst).1 hk
  refine ⟨a, fun j n => ?_⟩
  rcases e : s.desk.book.lists j n with _ | o
  · rfl
  · exact absurd (a j _) ((h.listed j n o e).2 (.coin o.view.list.coin) (by simp [Listing.all]))

end LargeTables.Run.Sim
