import LargeRobust.Proof.True
import LargeFew.Proof.Plan

/-! # The rules of the vault for large groups hold behind the adapter -/
noncomputable section
namespace LargeRobust
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position pickAt)
open LargeTables (Profile Listing Long)
open LargeTables.Signer (Seen₁ Seen Keeps)
open LargeTables.Signer.Using (Abides strongUser)
open OutsideTables (After Runs)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {k : Public} {u u' : Used W} {t : Link W} {s : Seen₁ p} {α : Type}
attribute [local irreducible] pickAt

/-- The adapter holds what has shown. -/
structure Holds (u : Used W) (t : Link W) : Prop where
  (coins : t.coins = u.coins) (values : t.values = fun κ => (u.values κ).map (·.2.2.1)) (verdicts : t.verdicts = u.verdicts)
variable (H k) in
def Entry (u : Used W) (s : Seen₁ p) (l : Listing p) : Prop := ∃ x y asked passed, u.coins l.coin = some x ∧ s.shifts (x, l, 0) = some y ∧
  s.lists l.coin = some ⟨l, [pickAt (p := p.base) H k l.msg (head l).commit y], asked, passed⟩ ∧ s.home (head l).kit = some (l.coin, 0) ∧
  (u.verdicts (head l).attempt = none → asked = 0 ∧ passed = none)
variable (H k) in
structure Linked (u : Used W) (s : Seen₁ p) : Prop where
  (covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ u.made) (faces : ∀ κ, s.faces κ ≠ none ↔ .kit κ ∈ u.made) (coins : ∀ n, n ∈ s.coins ↔ .coin n ∈ u.made)
  (commits : ∀ a, s.commits a ≠ none ↔ a ∈ u.committed) (tries : s.tries = u.tries) (shifts : ∀ z y, u.shifts z = some y → s.shifts z = some y)
  (back : ∀ n e, s.lists n = some e → u.lists n = some e.list) (entry : ∀ l, u.lists l.coin = some l → l.coin ∉ u.own → Entry H k u s l)
  masks : ∀ κ, s.masks κ = (u.values κ).bind fun z => if z.2.2.2 then some (z.1, z.2.1, W.tr z.2.2.1) else none
theorem Holds.valued (h : Holds u t) {a κ c y d} (e : u.values κ = none) : Holds (u.valued a κ c y d) { t with values := update t.values κ (some y) } :=
  ⟨h.coins, funext fun κ' => by simp only [Used.valued, h.values, update_apply, e]; split_ifs <;> rfl, h.verdicts⟩
theorem valued_old {a κ c y d z} (e : u.values κ = some z) : u.valued a κ c y d = u := by rw [Used.valued, e, Option.getD_some, ← e, update_eq_self]
theorem judged_old {a z} (e : u.verdicts a = some z) : u.judged a z = u := by rw [Used.judged, ← e, update_eq_self]
theorem tossed_old {n x} (e : u.coins n = some x) : u.tossed n x = u := by rw [Used.tossed, if_neg (by simp [e]), ← e, update_eq_self]
theorem at_head {l : Listing p} (h : l.positions.length = 1) : l.positions[0]? = some (head l) := by rw [one_position h]; rfl
section
variable (ok : W.Ok) (td : u.Tidy (H := H) (k := k)) (ht : Holds u t) (h : Linked H k u s)
include td h
theorem Linked.verdict {a κ c D} (l : u.Live H k a κ c D) (e : u.verdicts a = none) :
    Abides (strongUser Q H k) (fun z s => Linked H k (u.judged a z) s) (LargeTables.vault (.verdict a κ c D)) s := by
  obtain ⟨l, x, y, z, ⟨b₁, b₂, rfl, rfl⟩, x₁, x₂, rfl, x₄, x₅⟩ := l
  obtain ⟨x', y', asked, passed, e₁, e₂, e₃, e₄, e₅⟩ := h.entry l b₁ b₂
  cases x₁.symm.trans e₁; cases (h.shifts _ _ x₄).symm.trans e₂
  obtain ⟨rfl, rfl⟩ := e₅ e
  refine ⟨⟨by rw [h.masks, x₂]; rfl, ⟨l, [_], 0, none⟩, ⟨e₄, e₃, _, at_head (td.lists _ l b₁).2.1, rfl, rfl⟩, rfl, congrArg some x₅⟩, fun r _ ⟨o, _, g⟩ => g ▸ ?_⟩
  have ls (n) : (s.note (LargeTables.Ask.use (.verdict (head l).attempt (head l).kit c (W.tr y))) r o).lists n =
      if n = l.coin then (s.lists n).map fun e => { e with asked := e.asked + 1, passed := r.map fun _ => e.asked } else s.lists n := by
    simp [Seen.note, Seen.after, LargeTables.Ask.use, e₄, eq_comm]
  refine { h with back := fun n e z => ?_, entry := fun l' z z' => ?_ }
  · erw [ls] at z; split_ifs at z
    · obtain ⟨e', w, rfl⟩ := Option.map_eq_some_iff.1 z; exact h.back n e' w
    · exact h.back n e z
  · obtain ⟨x, y', asked, passed, f₁, f₂, f₃, f₄, f₅⟩ := h.entry l' z z'
    by_cases w : l'.coin = l.coin
    · cases (w ▸ z).symm.trans b₁
      exact ⟨x, y', _, _, f₁, f₂, (ls _).trans (by rw [if_pos rfl, f₃]; rfl), f₄, fun z => by simp [Used.judged] at z⟩
    · exact ⟨x, y', asked, passed, f₁, f₂, (ls _).trans ((if_neg w).trans f₃), f₄, fun z => f₅ (by
        by_contra n; exact some_up (Used.le_judged (by simp [e])).verdicts n z)⟩
include ok ht
theorem adapt_step {x : Ask W} (al : u.Allows Q H k x) :
    Abides (strongUser Q H k) (fun r s => ∃ u', u.Gives k x r.1 u' ∧ Holds u' r.2 ∧ Linked H k u' s) (adapt (.inr x) t) s := by
  have judge {a κ c D} (l : u.Live H k a κ c D) : Abides (strongUser Q H k) (fun r s => (∀ z ∈ u.verdicts a, r.1 = z) ∧ Holds (u.judged a r.1) r.2 ∧
      Linked H k (u.judged a r.1) s) (t.verdict a κ c D) s := by
    rw [Link.verdict, ht.verdicts]
    rcases e : u.verdicts a with _ | z
    · exact (Abides.map_iff _ _ _).2 ((h.verdict td l e).mono fun z _ w => ⟨nofun, ⟨ht.coins, ht.values, rfl⟩, w⟩)
    · exact ⟨fun _ w => Option.some.inj w, (judged_old e).symm ▸ ht, (judged_old e).symm ▸ h⟩
  cases x with
  | key => exact ⟨trivial, fun r _ ⟨_, g, e⟩ => ⟨u, ⟨g, rfl⟩, ht, e ▸ { h with }⟩⟩
  | nonce a => exact ⟨by_contra fun z => al ((h.covers a).1 z), fun _ _ ⟨_, _, e⟩ => ⟨_, rfl, { ht with }, e ▸ { h with
      covers := fun a' => by have := h.covers a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
      faces := fun _ => (h.faces _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp) }⟩⟩
  | kit a => exact ⟨by_contra fun z => al ((h.faces a).1 z), fun _ _ ⟨_, _, e⟩ => ⟨_, rfl, { ht with }, e ▸ { h with
      faces := fun a' => by have := h.faces a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
      covers := fun _ => (h.covers _).trans (by simp), coins := fun _ => (h.coins _).trans (by simp) }⟩⟩
  | coin a => exact ⟨fun z => al ((h.coins a).1 z), fun _ _ ⟨_, _, e⟩ => ⟨_, rfl, { ht with }, e ▸ { h with
      coins := fun a' => by have := h.coins a'; simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
      covers := fun _ => (h.covers _).trans (by simp), faces := fun _ => (h.faces _).trans (by simp) }⟩⟩
  | commit a D y => exact ⟨⟨(h.covers a).2 al.1, by_contra fun z => al.2.1 ((h.commits a).1 z), h.tries ▸ al.2.2.1, al.2.2.2,
      LargeTables.Signer.Using.wide ok.base al.2.2.2.1 y a⟩, fun _ _ ⟨_, _, e⟩ => ⟨_, rfl, { ht with }, e ▸ { h with
      commits := fun a' => by have := h.commits a'; by_cases z : a' = a <;> simp_all [Seen.note, Seen.after, LargeTables.Ask.use]
      tries := congrArg (· + 1) h.tries }⟩⟩
  | plus x l i =>
    refine ⟨trivial, fun y _ ⟨_, g, e⟩ => ⟨_, ⟨fun y' w => g y' (h.shifts _ _ w), rfl⟩, { ht with }, e ▸ { h with shifts := fun z y' w => ?_, entry := fun l' a b => ?_ }⟩⟩
    · show update s.shifts _ _ _ = _
      simp only [update_apply] at w ⊢; split_ifs at w ⊢; exacts [w, h.shifts _ _ w]
    · obtain ⟨x, y', asked, passed, f₁, f₂, f₃⟩ := h.entry l' a b
      exact ⟨x, y', asked, passed, f₁, Used.keep (f := s.shifts) g f₂, f₃⟩
  | complete l =>
    simp only [adapt]; rw [ht.coins]
    have other {l'} (a : (u.completed l default).lists l'.coin = some l') (ne : l'.coin ≠ l.coin) : u.lists l'.coin = some l' := (update_of_ne ne ..).symm.trans a
    have old (n e) (z : s.lists n = some e) : update u.lists l.coin (some l) n = some e.list := Used.keep (by simp [al.1]) (h.back n e z)
    rcases e : u.coins l.coin with _ | x
    swap
    · refine ⟨_, ⟨fun _ w => Option.some.inj (e.symm.trans w), rfl⟩, ⟨by rw [ht.coins, Used.completed, ← e, update_eq_self], ht.values, ht.verdicts⟩,
        { h with back := old, entry := fun l' a b => ?_ }⟩
      have ne : l'.coin ≠ l.coin := fun w => ((td.coins l.coin (by simp [e])).2.elim (· al.1) fun z => b (w ▸ z))
      obtain ⟨x', y', asked, passed, f₁, f₂⟩ := h.entry l' (other a ne) b
      exact ⟨x', y', asked, passed, (update_of_ne ne ..).trans f₁, f₂⟩
    have ps := one_position al.2.1
    refine ⟨⟨(h.coins _).2 (al.2.2.1 _ (coin_mem l)), by_contra fun z => ?_, by rw [al.2.1]; norm_num, by simp [MoulinTables.Listing.items, ps], fun x hx => ?_⟩,
      fun x _ ⟨o, ⟨len, g⟩, z⟩ => ⟨_, ⟨by simp [e], rfl⟩, ⟨rfl, ht.values, ht.verdicts⟩, z ▸ ?_⟩⟩
    · obtain ⟨y, z⟩ := Option.ne_none_iff_exists'.1 z; have := h.back _ y z; rw [al.1] at this; cases this
    · rw [ps, List.mem_singleton] at hx; subst hx
      refine ⟨(h.commits _).2 al.2.2.2.1, (h.faces _).2 (al.2.2.1 _ (kit_mem al.2.1)), by rw [h.masks, al.2.2.2.2.1 e]; rfl, fun n y i z w a b => ?_⟩
      have c := h.back n y w
      have one := (td.lists n _ c).2.1
      rw [one_position one] at a
      obtain rfl : z = head y.list := by rcases i with _ | i <;> simp_all
      exact (al.2.2.2.2.2 n _ c (b.elim (fun b => ⟨_, attempt_mem al.2.1, b ▸ attempt_mem one⟩) fun b => ⟨_, kit_mem al.2.1, b ▸ kit_mem one⟩)).elim
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 (len.trans al.2.1)
    obtain ⟨g₁, g₂⟩ := g 0 _ d (at_head al.2.1) rfl
    have sh (z y) (w : s.shifts z = some y) : (if z.1 = x ∧ z.2.1 = l then (([d][z.2.2]?).map (·.1)).or (s.shifts z) else s.shifts z) = some y := by
      split_ifs with a
      swap; · exact w
      obtain ⟨z₁, z₂, _ | i⟩ := z
      · obtain ⟨rfl, rfl⟩ := a; exact congrArg some (g₂ y w)
      · simpa using w
    refine { h with shifts := fun z y w => sh z y (h.shifts z y w), back := fun n y z => ?_, entry := fun l' a b => ?_ }
    · change update s.lists l.coin _ n = _ at z
      change update u.lists l.coin _ n = _
      rw [update_apply] at z ⊢; split_ifs at z ⊢; exacts [by cases z; rfl, h.back n y z]
    · by_cases w : l'.coin = l.coin
      · obtain rfl : l = l' := Option.some.inj ((update_self l.coin (some l) u.lists).symm.trans (by rw [w] at a; exact a))
        exact ⟨x, d.1, 0, none, update_self .., by simp [Seen.note, Seen.after, LargeTables.Ask.use, LargeTables.Ask.up],
          (update_self ..).trans (by rw [← g₁]; rfl), by
          show ((l.positions.map (·.kit)).idxOf? _).elim (s.home _) _ = _
          generalize head l = z at ps; simp [ps], fun _ => ⟨rfl, rfl⟩⟩
      · have a' := other a w
        obtain ⟨x', y', asked, passed, f₁, f₂, f₃, f₄, f₅⟩ := h.entry l' a' b
        have ne : (head l).kit ≠ (head l').kit := fun z => al.2.2.2.2.2 _ l' a' ⟨_, kit_mem al.2.1, z ▸ kit_mem (td.lists _ l' a').2.1⟩
        refine ⟨x', y', asked, passed, (update_of_ne w ..).trans f₁, sh _ _ f₂, (update_of_ne w ..).trans f₃, ?_, f₅⟩
        show ((l.positions.map (·.kit)).idxOf? _).elim (s.home _) _ = _
        rw [ps, List.idxOf?_eq_none_iff.2 (by simpa using ne.symm)]; exact f₄
  | toss n =>
    simp only [adapt]; rw [ht.coins]
    rcases e : u.coins n with _ | x
    · refine fun x => ⟨_, ⟨by simp [e], rfl⟩, ⟨rfl, ht.values, ht.verdicts⟩, { h with entry := fun l a b => ?_ }⟩
      simp only [Used.tossed, if_pos e, Set.mem_insert_iff, not_or] at b
      obtain ⟨x', y', asked, passed, f₁, f₂⟩ := h.entry l a b.2
      exact ⟨x', y', asked, passed, (update_of_ne b.1 ..).trans f₁, f₂⟩
    · exact ⟨_, ⟨fun _ w => Option.some.inj (e.symm.trans w), rfl⟩, (tossed_old e).symm ▸ ht, (tossed_old e).symm ▸ h⟩
  | number a κ c d =>
    simp only [adapt]; rw [show t.values κ = _ from congrFun ht.values κ]
    rcases e : u.values κ with _ | z
    swap; · exact ⟨_, ⟨fun _ w => by cases e.symm.trans w; rfl, rfl⟩, (valued_old e).symm ▸ ht, (valued_old e).symm ▸ h⟩
    have hv {y d} := ht.valued (a := a) (c := c) (y := y) (d := d) e
    intro y
    cases d
    · refine ⟨_, ⟨by simp [e], rfl⟩, hv, { h with masks := fun κ' => ?_ }⟩
      simp only [Used.valued, update_apply, h.masks]; split_ifs with w; exacts [by rw [w, e]; rfl, rfl]
    · obtain ⟨fit, l, b₁, b₂, rfl, rfl⟩ := al.2.2.2 e rfl
      obtain ⟨_, _, i₁, i₂, -, -, e₃, e₄, -⟩ := h.entry l b₁ b₂
      refine ⟨⟨fit, by rw [h.masks, e]; rfl, ⟨l, _, i₁, i₂⟩, 0, e₄, e₃, _, at_head (td.lists _ l b₁).2.1, rfl, rfl⟩, fun D _ ⟨_, _, g⟩ =>
        ⟨_, ⟨by simp [e], rfl⟩, hv, g ▸ { h with masks := fun κ' => ?_ }⟩⟩
      show update s.masks _ _ κ' = _
      simp only [Used.valued, update_apply, h.masks]; split_ifs with w
      exacts [by simp [e, tr_withTrace ok.one, LargeTables.Ask.up], rfl]
  | verdict a κ c D => exact (judge al).mono fun r _ z => ⟨_, ⟨z.1, rfl⟩, z.2⟩
  | bit a κ c D => exact (Abides.map_iff _ _ _).2 ((judge al).mono fun r _ z => ⟨_, ⟨r.1, z.1, .rfl, rfl⟩, z.2⟩)
  | response => exact ⟨u, rfl, ht, h⟩
  | onP j a κ c G P => exact ⟨u, ⟨fun z e => by simp only [ht.values, show u.values κ = some z from e]; rfl, rfl⟩, ht, h⟩
  | onB j a κ D G R => exact ⟨u, ⟨fun z e => by simp only [ht.verdicts, show u.verdicts a = some z from e]; rfl, rfl⟩, ht, h⟩
end
theorem abides_of (ok : W.Ok) {Φ : α → Used W → Prop} {c : Code W α} (r : Runs (ruled W Q H k) Φ c u) (td : u.Tidy (H := H) (k := k)) (ht : Holds u t)
    (h : Linked H k u s) : Abides (strongUser Q H k) (fun _ _ => True) (c.serve adapt t) s := by
  induction c generalizing u t s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (r b) td ht h
  | ask x f ih =>
    rcases x with x | x
    · rintro _ rfl; exact ih _ r td ht h
    · exact (Abides.bind_iff _ _ _).2 ((adapt_step ok td ht h r.1).mono fun y s ⟨u', g, a, b⟩ => ih _ (r.2 _ _ g) (td.next r.1 g) a b)
variable (C C' Q) in
/-- The adversary with its book and the adapter, and the flag of the game. -/
def adapted (A : Adversary W (Bytes × Sig)) : LargeTables.Code p ((Bytes × Sig) × Prop) :=
  (fun r => (r.1.1, r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed)) <$> (around C C' Q A).serve adapt {}
theorem keeps (ok : Bounded W C C') (A : Adversary W (Bytes × Sig)) (H k) : Keeps Q H k (adapted C C' Q A) {} :=
  Abides.keeps (P := fun _ _ => True) <| (Abides.map_iff _ _ _).2 <| abides_of ok.ok (around_ruled ok A) .first ⟨rfl, rfl, rfl⟩
    ⟨by simp, by simp, by simp, by simp, rfl, nofun, nofun, nofun, fun _ => rfl⟩

end LargeRobust
