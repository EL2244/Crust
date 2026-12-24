import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadySeats
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadySound` at the constants of ML-DSA-87.
/-! # A common view with strong weights is sound -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

/-- What holds while no call was stale. -/
structure Good (s : St Γ) (g : Ghost Γ) : Prop where
  apart : Apart s.2
  tossed : ∀ i id, ∀ p ∈ s.1.seats i id, 3 ≤ p.step → ∃ (sd : Party Γ.ρ → B32) (tr : Bytes), s.1.tr = some tr ∧
    (∀ l ∈ p.set, s.2.sec.table ((0, id, l), 0, sd l) = some (p.lines l).2.1) ∧
    s.2.toss.table (.toss tr p.order.sn id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, sd l))) = some p.seed
  viewed : ∀ i id, ∀ p ∈ s.1.seats i id, 5 ≤ p.step → ∃ sd : Party Γ.ρ → B32,
    (∀ l ∈ p.set, s.2.sec.table ((1, id, l), 0, sd l) = some (p.lines l).2.2) ∧
    s.2.toss.table (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, sd l))) = some (g.seed i id) ∧
    (∀ n < p.size, s.2.toss.table (.weights (g.seed i id) n) = some (g.weights i id n)) ∧
    s.2.toss.table (.view p.seed (g.seed i id) ((List.range p.size).map p.links)) = some (g.view i id)
  unmet : ∀ id, s.1.lists id = none → ∀ P ∈ s.2.1.coins id, ∀ L, Hold C s.1 id P.set L →
    ¬ ∃ sd : Party Γ.ρ → B32, ∀ l ∈ P.set, s.2.sec.table ((0, id, l), 0, sd l) = some (L l).2.1
  met : ∀ id, ∀ L ∈ s.1.lists id, ∃ P ∈ s.2.1.coins id, Hold C s.1 id P.set L ∧ ∃ (sd : Party Γ.ρ → B32) (tr : Bytes) (tag : Dig),
    s.1.tr = some tr ∧ s.2.toss.tags id = some tag ∧ (∀ l ∈ P.set, s.2.sec.table ((0, id, l), 0, sd l) = some (L l).2.1) ∧
    s.2.toss.table (.toss tr P.order.sn id (onSet P.set fun l => ((L l).1, (L l).2.1, sd l))) = some tag
  opened : ∀ i id, ∀ p ∈ s.1.seats i id, 6 ≤ p.step → g.hit ∨ Common C s g i id ∨
    ∀ x : Party Γ.ρ → Ext, (∀ l ∈ p.set, Opens s.2.sec (2, id, l) (p.commits l) (x l)) → ∑ l ∈ p.set, x l ≠ 0
  ready : s.2.toss.unready → g.hit ∨ Weak C s
variable {C}

theorem sum_signed {G : Type} [AddCommGroup G] (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Party Γ.ρ → G) :
    ∑ i ∈ S, signed S i (fun l => f (min i l) (max i l)) = 0 := by
  have e (i) (hi : i ∈ S) : signed S i (fun l => f (min i l) (max i l)) =
      ∑ l ∈ S, (if i < l then f i l else 0) - ∑ l ∈ S, if l < i then f l i else 0 := by
    rw [← sum_sub_distrib, signed, ← add_sum_erase _ _ hi]
    simp only [lt_self_iff_false, if_false, sub_self, zero_add]
    refine sum_congr rfl fun l hl => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with h | h
    · simp [h, h.le, h.not_gt]
    · simp [h, h.le, h.not_gt]
  rw [sum_congr rfl e, sum_sub_distrib, sum_comm, sub_self]
theorem onSet_iff {S : Finset (Party Γ.ρ)} {f g : Party Γ.ρ → α} : onSet S f = onSet S g ↔ ∀ l ∈ S, f l = g l :=
  ⟨fun h l hl => by simpa [onSet, hl] using congrFun h l, fun h => funext fun l => by by_cases k : l ∈ S <;> simp [onSet, k, h]⟩
theorem link_add (x y : Coin) (lam : Four) : (x + y).link lam = x.link lam + y.link lam := by
  funext j; simp only [Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
theorem link_sum (S : Finset (Party Γ.ρ)) (x : Party Γ.ρ → Coin) (lam : Four) : (∑ l ∈ S, x l).link lam = ∑ l ∈ S, (x l).link lam := by
  induction S using Finset.induction_on with
  | empty => funext j; simp [Coin.link]
  | insert a S h ih => rw [sum_insert h, sum_insert h, link_add, ih]
/-- The shares of the link and the cheaters' share sum to the true link. -/
theorem links_sum {s : St Γ} (hs : Seated C s) {id : B32} {P : Coins Γ} (hP : s.2.1.coins id = some P) {lam : Four}
    (all : ∀ l ∈ P.set \ C, ∃ q ∈ s.1.seats l id, 3 ≤ q.step ∧ q.lam = lam) (dealt : P.shares ≠ none) {n : ℕ} (hn : n < P.order.size) :
    ∑ l ∈ P.set \ C, (s.1.seats l id).elim 0 (fun q => (q.trip n).1) + (s.1.due C id P.set (named C s.2.1 id) n).link lam =
      (total P n).link lam := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 dealt
  have D := hs.coins id P hP
  have e (l) (hl : l ∈ P.set \ C) : (s.1.seats l id).elim 0 (fun q => (q.trip n).1) = Coin.link (v n l +
      signed (P.set \ C) l (fun m => (padAt s.2.keys id l n m).getD 0) + (s.1.seats l id).elim 0 (·.known n)) lam := by
    obtain ⟨q, hq, st, rfl⟩ := all l hl
    obtain ⟨P', hP', S⟩ := hs.seat l id q hq
    cases hP.symm.trans hP'
    rw [Option.mem_def.1 hq]
    simpa [hv] using S.trip st n (S.size ▸ hn)
  rw [sum_congr rfl e, ← link_sum, ← link_add]
  congr 1
  have z : ∑ l ∈ P.set \ C, signed (P.set \ C) l (fun m => (padAt s.2.keys id l n m).getD 0) = 0 :=
    sum_signed (P.set \ C) fun a b => (s.2.keys.hidden (.pads 0 id a b n)).getD 0
  have c : ∑ l ∈ P.set ∩ C, P.named n l = ∑ l ∈ P.set ∩ C, v n l :=
    sum_congr rfl fun l hl => (D.named v hv n hn l fun k => D.honest (k ▸ (mem_inter.1 hl).2)).symm
  simp only [sum_add_distrib, z, Up.due, named, hP, Option.elim, if_pos hn, total, hv, c]
  rw [← sum_sdiff (inter_subset_left (s₁ := P.set) (s₂ := C)), sdiff_inter_self_left]; abel
theorem Good.sound {s : St Γ} {g : Ghost Γ} (hs : Seated C s) (h : Good C s g) {i : Party Γ.ρ} {id : B32} {p : Seat Γ}
    (hp : s.1.seats i id = some p) (st : 5 ≤ p.step) (common : Common C s g i id) (strong : ¬ Weak C s) :
    s.1.Sound C id p (named C s.2.1 id) ∧ s.2.toss.tags id = some p.seed := by
  obtain ⟨P, hP, all, zero⟩ := common
  obtain ⟨P', hP', S⟩ := hs.seat i id p hp
  cases hP.symm.trans hP'
  have D := hs.coins id P hP
  obtain ⟨sd, tr, htr, pre, seed⟩ := h.tossed i id p hp (by omega)
  obtain ⟨sd', pre', seed', -, view⟩ := h.viewed i id p hp st
  have same (l) (hl : l ∈ P.set \ C) : ∃ q ∈ s.1.seats l id, 5 ≤ q.step ∧ q.seed = p.seed ∧ q.lam = p.lam ∧
      (∀ n < p.size, q.links n = p.links n) ∧ (∀ m ∈ P.set, q.lines m = p.lines m) ∧ q.own = p.lines l := by
    obtain ⟨q, hq, st', e⟩ := all l hl
    obtain ⟨P', hP', S'⟩ := hs.seat l id q hq
    cases hP.symm.trans hP'
    obtain ⟨sd₁, tr₁, htr₁, -, seed₁⟩ := h.tossed l id q hq (by omega)
    obtain ⟨sd₁', -, seed₁', -, view₁⟩ := h.viewed l id q hq st'
    cases htr.symm.trans htr₁
    have a := h.apart.toss _ _ _ _ _ view₁ view (congrArg some e) rfl
    simp only [Ora₂.view.injEq, S'.size.trans S.size.symm] at a
    obtain ⟨a₁, a₂, a₃⟩ := a
    have b := h.apart.toss _ _ _ _ _ seed₁' seed' (congrArg some a₂) rfl
    have c := h.apart.toss _ _ _ _ _ seed₁ seed (congrArg some a₁) rfl
    simp only [Ora₂.checkSeed.injEq, Ora₂.toss.injEq, S'.set, S.set, S'.order, S.order, onSet_iff, Prod.mk.injEq, true_and] at b c
    have lines (m) (hm : m ∈ P.set) : q.lines m = p.lines m := Prod.ext (c m hm).1 (Prod.ext (c m hm).2.1 (b.2 m hm).1)
    refine ⟨q, hq, st', a₁, Option.some.inj ((S'.link (by omega)).symm.trans (a₁ ▸ S.link (by omega))), fun n hn => ?_, lines,
      (S'.lines (by omega)).symm.trans (lines l S'.mem)⟩
    exact List.map_inj_left.1 a₃ n (List.mem_range.2 hn)
  have hold : Hold C s.1 id P.set p.lines := fun l hl =>
    let ⟨q, hq, a, _, _, _, b, _⟩ := same l hl; ⟨q, hq, by omega, onSet_iff.2 b⟩
  rcases hL : s.1.lists id with _ | L
  · exact absurd ⟨sd, S.set ▸ pre⟩ (h.unmet id hL P hP _ hold)
  obtain ⟨P', hP', hold', sd₂, tr₂, tag, htr₂, tags, pre₂, seed₂⟩ := h.met id L hL
  cases hP.symm.trans hP'
  cases htr.symm.trans htr₂
  obtain ⟨p', hp', -, eq⟩ := hold' i (mem_sdiff.2 ⟨S.mem, S.honest⟩)
  cases hp.symm.trans hp'
  have eq' := onSet_iff.1 eq
  refine ⟨⟨⟨L, hL, S.set ▸ eq.symm⟩, fun l hl => ?_, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨q, hq, a, b, -⟩ := same l (S.set ▸ hl); exact ⟨q, hq, by omega, b⟩
  · rw [S.set, links_sum hs hP (fun l hl => let ⟨q, hq, a, _, b, _⟩ := same l hl; ⟨q, hq, by omega, b⟩) S.dealt (S.size ▸ hn)]
    obtain ⟨q, hq, st', -, lam, links, lines, -⟩ := same P.last (mem_sdiff.2 ⟨D.last, D.honest⟩)
    obtain ⟨P', hP', S'⟩ := hs.seat _ id q hq
    cases hP.symm.trans hP'
    have size := S'.size.trans S.size.symm
    by_contra ne
    have ex : ∃ n < q.size, gap P q n ≠ 0 := ⟨n, size ▸ hn, fun e => ne (by rw [← links n hn, ← lam]; exact (sub_eq_zero.1 e).symm)⟩
    obtain ⟨sd₁, pre₁, seed₁, weights, -⟩ := h.viewed _ id q hq st'
    have sp := epsilon_spec ex
    refine strong ⟨id, _, _, ⟨P, hP, q, hq, fun l hl => ?_, ex, rfl⟩, ⟨sd₁, _, S'.set ▸ pre₁, S'.set ▸ seed₁, weights _ sp.1⟩,
      zero q hq _ sp.1⟩
    obtain ⟨q', hq', a, -, -, -, -, b⟩ := same l hl
    exact ⟨q', hq', by omega, by rw [b, lines l (mem_sdiff.1 hl).1]⟩
  · rw [tags, ← seed₂, ← seed, S.set, S.order]
    refine congrArg (β := Option Dig) (fun L => s.2.toss.table (.toss tr P.order.sn id L)) (onSet_iff.2 fun l hl => ?_)
    rw [← eq' l hl, (h.apart.table _ _ _ _ _ _ (pre₂ l hl) (eq' l hl ▸ pre l (S.set ▸ hl))).2]

end Glaze.Game.Hybrid.Links
