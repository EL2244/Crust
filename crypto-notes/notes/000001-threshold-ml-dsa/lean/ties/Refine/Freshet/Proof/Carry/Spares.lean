import Refine.Freshet.Proof.Carry.Spares.Shows
import Refine.Freshet.Proof.Carry.Show
/-! # The step that opens the spares and sends the columns -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Bridge (ofFn_get)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Frame
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}

namespace Spares
variable {g : Group} {d : Dealing.Deal Y.G} {N : Party Y → Notes Y} {p : Dealing.Process Y.G} {z x y : DealEchoed}
/-- The shift between the pads of the game and those of the reduction. -/
def gap (p : Dealing.Process Y.G) (d : Dealing.Deal Y.G) (j : Party Y) (i : Fin (36 * Y.G.V)) : Fq := (rowVals (columnAt p d j))[i.val]!
/-- The string of columns for party j, in the terms of the reduction. -/
theorem covered_eq (ok : Y.Ok) (hg : g.s = Y.s) (h : EchoedRel T a g κ l N p z x) (hx : x.Ok g) (hd : DealIs g y (N l).got d)
    (hy : y.counted = x.counted ∧ y.deal = x.deal) (sid : Bytes) (R : Fresh Y) (j : Party Y) : let key := x.held.links.out[j.val]!
    let v := pack (if j ∈ Y.C then addVals (rowVals (columnAt p d j)) (columnPad Y.O key (36 * Y.G.V)) else .ofFn ((shift (gap p d) R).pad j))
    x.covered (tabled a T κ sid [] 0 (padMark x.held.links.out fun j => if j ∈ Y.C then none else some (.ofFn (R.pad j)))) g
      (x.counted.take g.s.t) (j.val + 1) = if j = l ∨ j.val + 1 ∈ x.counted.take g.s.t then [] else v ++ stamp Y.O key v := by
  have me : j.val + 1 = x.session.me ↔ j = l := by rw [h.session.1, Fin.ext_iff]; exact Nat.succ_inj
  simp only [DealEchoed.covered, column_true ok hg h hx hd hy, (padded_spares g x).2.2.2, rowVals_length, me, Nat.add_sub_cancel]
  rw [padded_column (fun j' e => by rw [out_inj ok h e]) fun v hv => by split at hv <;> cases hv; exact List.length_ofFn]
  by_cases c : j ∈ Y.C
  · simp only [if_pos c, Option.getD_none]
  · simp only [if_neg c, Option.getD_some, add_ofFn (rowVals_length _)]; rfl
end Spares
open Spares

theorem follows_spares (tags) : Follows T a k (.ask κ l (.spares tags)) := by
  refine follows_offered trivial fun s t m grp h hg hl _ => ?_
  intro g p z offered
  have L : Lifts T a g κ l t m z p.read := lifts h hg κ hl
  obtain ⟨x, hp⟩ : ∃ x, p.read = .echoed x := by
    generalize p.read = x at offered
    cases x <;> first | exact ⟨_, rfl⟩ | exact offered.elim
  obtain ⟨y, hz, S, B⟩ : ∃ y, z = .echoed y ∧ EchoedRel T a g κ l (t.notes κ) (m.proc κ l) y x ∧ Before (m.proc κ l) true false := by
    rw [hp] at L
    generalize z = y at L
    cases y <;> first | exact ⟨_, rfl, L⟩ | exact L.elim
  have G : x.Ok g := by
    have G := good h hg κ l
    change (s.hall.proc κ l).read = _ at hp
    generalize s.hall.proc κ l = p at hp G
    cases p <;> cases hp
    exact G.2.1
  obtain ⟨d, hd, -, -, D, -, req, -, -, e1, e2⟩ := S.deal
  have F := facts h hg κ
  refine ⟨shift (gap (m.proc κ l) d), law_shift _, fun R p' r good' e sound v hv => .inr ?_⟩
  have genuine := (closed_sound sound).2.1
  obtain ⟨o1, o2, o3, -⟩ := padded_spares (T := T) (a := a) (κ := κ) (sid := (s.notes κ l).sid) (own := []) (pd := 0) (k := x.held.links.out)
    (pads := fun j => if j ∈ Y.C then none else some (.ofFn (R.pad j))) g x
  rw [hp] at e genuine
  change _ = next .gone (x.spares (tabled a T κ (s.notes κ l).sid [] 0
    (padMark x.held.links.out fun j => if j ∈ Y.C then none else some (.ofFn (R.pad j)))) g (bytes tags.val)) _ at e
  rw [spares_eq, o1, o2, o3] at e
  have same : gate Y.O g y (bytes tags.val) = gate Y.O g x (bytes tags.val) := by
    simp only [gate, S.session.2, S.held.same.2.2.1, S.same.2]
  have served : serves g κ l (shift (gap (m.proc κ l) d) R) t z (.spares tags) =
    shows g κ l (shift (gap (m.proc κ l) d) R) t y (.spares tags) (bytes tags.val) := by rw [hz]; rfl
  rw [served] at hv
  cases pass : gate Y.O g x (bytes tags.val) with
  | error err =>
    rw [pass] at e same
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    rw [shows, spares_eq, same] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
    exact ⟨rfl, refused h hg hl hp hz good' e' err⟩
  | ok _ =>
    rw [pass] at e same
    obtain ⟨e', rfl⟩ := Prod.mk.inj e
    have hold : x.held.links.hold Y.O g x.deal (bytes tags.val) = .ok () := by
      obtain ⟨_, -, c⟩ := Laying.bind_ok pass
      exact c
    have holds := holds_of_echoes F rfl hl (fun _ _ => rfl) S.held.out.1 e2 e1 hold (h.notes ▸ genuine)
    have base := base_mem h.ok rfl S G D ⟨rfl, rfl⟩
    obtain ⟨cols, ev, model, own, sent⟩ := below_shows hl (holds d hd) same (S.same.1 ▸ base) v hv
    have h1 : ∀ i ∈ Y.C, t.out κ i = none := fun i hi => (h.corrupt κ i hi).2
    have h2 : ∀ i, ∀ e ∈ (t.notes κ i).links l, t.out κ i = some (outOf T a.2 κ i) := fun i e he => (F.links i l e he).2.2.1
    rw [S.same.1, S.held.same.2.2.1] at sent
    have told : g.s.parties.map (x.covered (tabled a T κ (s.notes κ l).sid [] 0 (padMark x.held.links.out fun j =>
        if j ∈ Y.C then none else some (.ofFn (R.pad j)))) g (x.counted.take g.s.t)) = .ofFn cols :=
      (parties_map _).trans (congrArg List.ofFn (funext fun j => (covered_eq h.ok rfl S G D ⟨rfl, rfl⟩ _ R j).trans (sent j).1.symm))
    rw [shares_filled h.ok rfl S G D ⟨rfl, rfl⟩ h1 h2, S.same.1] at ev
    simp only [Except.map, told] at e' sound ⊢
    obtain ⟨v, m'⟩ := v
    dsimp only at ev model own sent ⊢
    subst ev
    generalize hr : (some (.ok (shares Y.O g x :: .ofFn cols, none)) : Told) = r at sound ⊢
    have cl : closed g T a s κ l (.spares tags) R p p' r = (none, { moved g T a s κ l (.spares tags) R p p' r with
        pads := update s.pads κ (update (s.pads κ) l fun j => .ofFn (R.pad j)) }) := by simp only [closed, hp, e']
    have reply (j : Party Y) : (replyOf r)[j.val + 1]! = cols j := by rw [← hr]; exact ofFn_get cols j
    refine ⟨rfl, by rw [cl], ?_⟩
    generalize hv' : ((_, r, none, 0, _) : Served Y) = v
    have kept : KeptAt κ l t v.2.2.2.2 := by
      rw [← hv']
      exact ⟨rfl, h.running, fun _ c => c, id, fun _ _ c => ⟨rfl, update_away _ _ c, update_away _ _ c, update_away _ _ c, rfl, rfl, rfl⟩⟩
    have st := stays_after (R := R) (R' := shift (gap (m.proc κ l) d) R) (p' := p') (r := r) h hg hl (c := .spares tags) trivial kept model
    have notes : (relayed g κ l (shift (gap (m.proc κ l) d) R) t z (.spares tags) v).notes κ l = { t.notes κ l with columns := cols } := by
      rw [relayed_notes, ← hv', hz, ← funext reply]; rfl
    have rest : let t' := relayed g κ l (shift (gap (m.proc κ l) d) R) t z (.spares tags) v
        t'.out = t.out ∧ t'.sent = t.sent ∧ t'.keys = t.keys ∧ t'.vouched = t.vouched ∧
        t'.filled κ l = (filled l (t.out κ) (spareVals T κ d) y).held.high ∧ (∀ j : Party Y, t'.parts κ l j = y.column g (x.counted.take g.s.t) (j + 1)) ∧
        ∀ j, t'.pads κ l j = subVals (.ofFn ((shift (gap (m.proc κ l) d) R).pad j)) (y.column g (x.counted.take g.s.t) (j + 1)) := by
      rw [← hv']; simp only [Frame.relayed, update_self, implies_true, and_self]
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rest
    have shape : sortAll Y.O g x.session.shape x.deal x.counted = sortAll Y.O g Y.shape x.deal x.counted := by
      obtain ⟨n, f, u, e⟩ := shape_eq h.ok κ
      rw [S.session.1]; dsimp only; rw [e]; rfl
    refine rel_after h hg hl (c := .spares tags) trivial good' sound kept model ?_ ?_
      ⟨st.named (by rw [notes]) (by rw [notes]), st.links (by rw [notes]) (by rw [notes]) (by rw [r1]), st.out (by rw [r1]),
        st.passes (by rw [notes]) (by rw [cl]; rfl), st.echoed (by rw [notes]) (by rewrite [notes]; exact fun _ c => c) (by rw [notes]) (by rw [notes]),
        st.decided (by rw [notes]) (.inl (by rw [notes])) (by rewrite [notes]; exact fun _ c => c) (by rw [notes]; exact fun _ c _ => c)
          (by rw [notes]) (by rw [notes]) (by rw [own]) (by rw [own]), fun j hj ne => ?_, st.finals (by rw [own]) (.inl (by rw [own])),
        st.unvoted (by rw [own]) (by rw [own]) (by rw [own]) (by rw [r2])⟩
      (fun b hb => by rw [← hv', ← hr] at hb; cases hb) (st.vouched (by rw [cl]; rfl) r4 (by rw [r3]) (by rw [own]))
    · rw [notes, noted, hp, e', h.notes, ← funext reply]; rfl
    · have first : v.1 = .spared ⟨y, sortAll Y.O g y.session.shape y.deal x.counted, x.counted.take g.s.t⟩ := by rw [← hv']
      rw [e', first]
      refine ⟨⟨by rw [own]; exact echoed_notes S notes fun i hi => relayed_notes_ne _ _ hi, ⟨by rw [S.session.2, S.same.2], rfl⟩, ⟨shape, rfl⟩,
        by rw [notes]; exact fun d c => model.holdsDeal (holds d c), fun i hi => ?_⟩, own ▸ B⟩
      obtain ⟨f1, f2⟩ := fill_points h.ok rfl S G D ⟨rfl, rfl⟩ h1 h2 hi
      have at_i : (sortAll Y.O g Y.shape x.deal x.counted)[i.val]! = sort Y.O g Y.shape x.deal (i.val + 1) :=
        Laying.sortAll_get _ (fun i hi => mem_parties.2 (G.2.2.1.2 i hi)) hi
      rw [r5, shape, at_i]
      exact ⟨f1, fun b hb => (f2 b hb).2.2⟩
    · rw [notes] at ne ⊢
      obtain ⟨c1, c2⟩ := sent j
      have go : ¬ (j = l ∨ j.val + 1 ∈ x.counted.take g.s.t) := fun c => ne (c1.trans (if_pos c))
      obtain ⟨e, he, -, key⟩ := S.held.out.2 j
      have part := column_part h.ok rfl S G D ⟨rfl, rfl⟩ j
      rw [if_neg go, if_neg hj, key] at c1
      refine ⟨d, e, .ofFn ((shift (gap (m.proc κ l) d) R).pad j), model.holdsDeal (holds d hd), fun c => go (.inr ((base j).1 c)), he,
        own ▸ fun b hb c => base_true h.ok rfl S G D ⟨rfl, rfl⟩ hb c, List.length_ofFn, c1, own ▸ c2 go hj, ?_, ?_, ?_, ?_, ?_⟩
      · rw [cl, own]; simp only [update_self]; exact sub_ofFn (rowVals_length _) _
      · rw [cl]; simp only [update_self, List.length_ofFn]
      · rw [r6, r7, part]; exact sub_sub (List.length_ofFn.trans (rowVals_length _).symm)
      · rw [r7, part, subVals, List.length_zipWith, List.length_ofFn, rowVals_length, min_self]
      · rw [r6, part, own]; exact funext₂ fun v c => ofVals_rowVals h.ok _ v c

end Refine.Freshet.Whole
