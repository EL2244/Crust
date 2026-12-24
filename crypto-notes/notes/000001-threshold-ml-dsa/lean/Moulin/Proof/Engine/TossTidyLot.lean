import Moulin.Proof.Engine.TossShapeCore
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Engine.TossUnder
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {w : World G} {e e' : Echo} {d d' : Digest G} {c : ℕ} {a : Run G}

theorem World.Tidy.run_of_tag (h : w.Tidy ρ) {τ : Tag G} (hτ : τ ∈ w.tags) (he : τ.echo ≠ .final) :
    ∃ c b r, w.runs[c]? = some b ∧ b.party = τ.party ∧ b.dg.1 = τ.dg.1 ∧ τ.dg.2 <:+ b.dg.2 ∧ τ.dg.2.getLast? = some r ∧
      b.dg.2.getLast? = some r ∧ r.nonces τ.party = .inl c ∧ c < ρ.nb := by
  have hl := h.length τ hτ he
  have hne : τ.dg.2 ≠ [] := by
    intro h0; rw [h0] at hl; split at hl <;> simp at hl
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne)
  obtain ⟨b, hb, hs, ht, hsuf⟩ := h.sane.tags τ hτ
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  have hbr : b.dg.2.getLast? = some r := (getLast_of_suffix hsuf hne).trans hr
  have hn := (h.sane.nonce c b hc r hbr).1
  have hlt : c < w.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  exact ⟨c, b, r, hc, hs, ht, hsuf, hr, hbr, hs ▸ hn, lt_of_lt_of_le hlt h.sane.length⟩
theorem lot_eq {j : Party G} {r : Common G} (hh : (honest d.1.old).head? = some j) (hr : d.2.getLast? = some r)
    (hn : r.nonces j = .inl c) (hc : c < ρ.nb) : lot ρ e d = (some ⟨c, hc⟩, e) := by
  have hj : j ∈ d.1.old ∨ j ∈ d.1.new := Or.inl (Finset.mem_sdiff.1 (mem_of_head_honest hh)).1
  simp [lot, lotOf, nonced, hh, hj, hr, hn, hc]
theorem World.Tidy.shows (h : w.Tidy ρ) (hh : w.Held e d) : w.Shows e d := by
  refine ⟨hh.2.1, hh.2.2, fun h4 => ?_⟩
  subst h4
  obtain ⟨i, hi⟩ := hh.2.1
  obtain ⟨τ, hτ, hs, hec, hd⟩ := World.isSome_tag.1 (hh.2.2 i hi)
  have hg : τ.echo ≠ .final := by rw [hec]; simp
  obtain ⟨c, b, r, hc, hbs, hbt, hsuf, hr, hbr, -, -⟩ := h.run_of_tag hτ hg
  have h2 : 2 ≤ τ.dg.2.length := by have := h.length τ hτ hg; rw [hec] at this; simpa using this
  have hb2 : 2 ≤ b.dg.2.length := le_trans h2 hsuf.length_le
  have hl := (h.late b (List.mem_of_getElem? hc) hb2).near
  have hrid : b.dg.rid = τ.dg.rid := Digest.rid_eq_iff.2 ⟨hbt, hbr.trans hr.symm⟩
  exact hl.of_near (hrid ▸ Digest.rid_of_near (Digest.near_of_held hd))
theorem World.Tidy.nonempty (hG : G.Ok) (h : w.Tidy ρ) (ha : a ∈ w.runs) {k} (hw : a.wait = some (some e, k))
    (hu : e = .four ∨ a.party ∈ a.dg.1.old) : e ≠ .final ∧ (e.pieces a.dg.1 \ G.C).Nonempty := by
  obtain ⟨left, -, hW, h4, -⟩ := h.waits a ha _ k hw
  have hg : e ≠ .final := (hW.late e rfl).1
  refine ⟨hg, ?_⟩
  obtain ⟨hok, hseat⟩ := h.sane.seat a ha
  by_cases h4' : e = .four
  · subst h4'; exact Task.new_honest hG hok (h4 rfl)
  · have ho : a.party ∈ a.dg.1.old := hu.resolve_left h4'
    have : e.pieces a.dg.1 = a.dg.1.old := by cases e <;> simp_all [Echo.pieces]
    rw [this]; exact ⟨a.party, Finset.mem_sdiff.2 ⟨ho, (Finset.mem_sdiff.1 hseat).2⟩⟩
theorem World.Tidy.held (hG : G.Ok) (h : w.Tidy ρ) (ha : a ∈ w.runs) {k} (hw : a.wait = some (some e, k))
    (hu : e = .four ∨ a.party ∈ a.dg.1.old) (ht : w.Tests a.party e a.dg) : w.Held e a.dg := by
  obtain ⟨hg, hne⟩ := h.nonempty hG ha hw hu
  replace ht : w.Tagged e a.dg := by
    rcases hu with rfl | hu
    exacts [(World.tests_four (h.sane.seat a ha).1).1 ht, ht.old hu]
  refine ⟨hg, hne, fun j hj => ht j ?_⟩
  simp only [Finset.mem_sdiff] at hj ⊢
  exact ⟨Echo.pieces_subset hg _ hj.1, hj.2⟩
theorem World.Tidy.lot_head (hG : G.Ok) (h : w.Tidy ρ) (hh : w.Held e d) :
    ∃ c b, ∃ hc : c < ρ.nb, w.runs[c]? = some b ∧ (honest d.1.old).head? = some b.party ∧ b.dg.rid.near = d.rid.near ∧
      ∀ e', lot ρ e' d = (some ⟨c, hc⟩, e') := by
  obtain ⟨he, hne, ht⟩ := hh
  have key : ∃ j τ, (honest d.1.old).head? = some j ∧ τ ∈ w.tags ∧ τ.party = j ∧ τ.echo ≠ .final ∧ τ.dg.rid.near = d.rid.near := by
    by_cases h4 : e = .four
    · subst h4
      obtain ⟨i, hi⟩ := hne
      obtain ⟨τ, hτ, -, hec, hd⟩ := World.isSome_tag.1 (ht i hi)
      obtain ⟨c, b, r, hc, -, hbt, -⟩ := h.run_of_tag hτ (by rw [hec]; simp)
      have hok := (h.sane.seat b (List.mem_of_getElem? hc)).1
      rw [hbt, Digest.fst_of_near (Digest.near_of_held hd)] at hok
      obtain ⟨j, hj⟩ := exists_head_honest (Task.old_honest hG hok)
      have hs1 := (h.shows ⟨he, ⟨i, hi⟩, ht⟩).2.2 rfl
      have hjm : j ∈ Echo.one.senders d.rid.1 \ G.C := by
        have := mem_of_head_honest hj
        simp only [Finset.mem_sdiff, Echo.senders, Digest.rid_fst, Finset.mem_union] at this ⊢
        exact ⟨Or.inl this.1, this.2⟩
      obtain ⟨τ', hτ', h1, h2, h3⟩ := World.nearTag_isSome.1 (hs1 j hjm)
      exact ⟨j, τ', hj, hτ', h1, by rw [h2]; simp, by simpa using Digest.rid_of_near h3⟩
    · have hT : e.Tossed := by cases e <;> simp_all [Echo.Tossed]
      rw [hT.pieces] at hne ht
      obtain ⟨j, hj⟩ := exists_head_honest hne
      obtain ⟨τ, hτ, hs, hec, hd⟩ := World.isSome_tag.1 (ht j (mem_of_head_honest hj))
      exact ⟨j, τ, hj, hτ, hs, by rw [hec]; exact he, Digest.rid_of_near (Digest.near_of_held hd)⟩
  obtain ⟨j, τ, hj, hτ, hs, he', hd⟩ := key
  obtain ⟨c, b, r, hc, hbs, hbt, -, hr, hbr, hn, hlt⟩ := h.run_of_tag hτ he'
  obtain ⟨r', hdr, hn', -⟩ := Digest.first_of_near hd ((Digest.getLast_rid _).trans hr)
  rw [Digest.getLast_rid] at hdr
  refine ⟨c, b, hlt, hc, by rw [hbs, hs]; exact hj, ?_, fun e' => lot_eq hj hdr (hn' ▸ hs ▸ hn) hlt⟩
  rw [← hd, Digest.rid_eq_iff.2 ⟨hbt, hbr.trans hr.symm⟩]
theorem World.Tidy.lot_inj (hG : G.Ok) (h : w.Tidy ρ) (hh : w.Held e d) (hh' : w.Held e' d') (hl : lot ρ e d = lot ρ e' d') :
    e = e' ∧ d.under e = d'.under e := by
  have he : e = e' := congrArg Prod.snd hl
  subst he
  obtain ⟨c, b, hc, hb, -, hrid, hlot⟩ := h.lot_head hG hh
  obtain ⟨c', b', hc', hb', -, hrid', hlot'⟩ := h.lot_head hG hh'
  rw [hlot, hlot'] at hl
  have hcc : c = c' := by simpa using hl
  subst hcc
  rw [hb] at hb'; cases hb'
  have hdd : d.rid.near = d'.rid.near := hrid.symm.trans hrid'
  have h1 : d.1 = d'.1 := Digest.fst_of_near (d := d.rid) (d' := d'.rid) hdd
  obtain ⟨i, hi⟩ := hh.2.1
  have hi' : i ∈ e.pieces d'.1 \ G.C := h1 ▸ hi
  obtain ⟨τ, hτ, hs, hec, hd⟩ := World.isSome_tag.1 (hh.2.2 i hi)
  obtain ⟨τ', hτ', hs', hec', hd'⟩ := World.isSome_tag.1 (hh'.2.2 i hi')
  have hg : τ.echo ≠ .final := hec ▸ hh.1
  have hne : τ.dg.2 ≠ [] := fun h0 => by have := h.length τ hτ hg; rw [h0] at this; split at this <;> simp at this
  obtain ⟨-, -, -, -, -, -, -, e7⟩ := h.sane.tags_near hτ hτ' (hs.trans hs'.symm) hne (by
    rw [Digest.rid_of_near (Digest.near_of_held hd), Digest.rid_of_near (Digest.near_of_held hd'), hdd])
  have e8 := h.once τ hτ τ' hτ' hg (hs.trans hs'.symm) (hec.trans hec'.symm) e7
  have hu : e = .four ∨ i ∈ d.1.old := by
    have := (mem_sdiff.1 hi).1; cases e <;> first | exact .inl rfl | exact .inr this
  exact ⟨rfl, (Digest.under_of_held (h1 ▸ hu) (hd'.symm.trans (e8 ▸ hd)).symm)⟩
theorem World.Tidy.lot_new (h : w.Tidy ρ) (ha : w.runs[c]? = some a) {e₀ k r got m k'} (hw : a.wait = some (e₀, k))
    (hr : w.Admits c a e₀ r) (hn : Next (k got).run (.inr (m, k'))) (hl : a.Leads) (he : m.echo = some e) (_ht : e.Tossed) :
    ∀ τ ∈ w.tags, τ.Leads → τ.echo.Tossed → lot ρ τ.echo τ.dg ≠ lot ρ e (a.dg.1, r :: a.dg.2) := by
  intro τ hτ hτl hτt hEq
  have hmem := List.mem_of_getElem? ha
  obtain ⟨left, -, hW, -, hT, -⟩ := h.waits a hmem e₀ k hw
  obtain ⟨left', -, hW', hout, -⟩ := (hW.steps got).next hn
  have hτe : τ.echo = e := congrArg Prod.snd hEq
  have hτg : τ.echo ≠ .final := by rcases hτt with h | h | h <;> simp [h]
  obtain ⟨c₁, b, r₁, hc₁, hbs, hbt, -, hr₁, hbr, hn₁, hlt₁⟩ := h.run_of_tag hτ hτg
  have hτlot : lot ρ τ.echo τ.dg = (some ⟨c₁, hlt₁⟩, τ.echo) := lot_eq hτl hr₁ hn₁ hlt₁
  have hlt : c < ρ.nb := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 ha).1 h.sane.length
  obtain ⟨r₀, hr₀, hn₀⟩ : ∃ r₀, (r :: a.dg.2).getLast? = some r₀ ∧ r₀.nonces a.party = .inl c := by
    by_cases h0 : a.dg.2 = []
    · exact ⟨r, by simp [h0], (hr.1 h0).1⟩
    · obtain ⟨r₀, hr₀⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 h0)
      exact ⟨r₀, by rw [List.getLast?_cons, hr₀]; rfl, (h.sane.nonce c a ha r₀ hr₀).1⟩
  have hnew : lot ρ e (a.dg.1, r :: a.dg.2) = (some ⟨c, hlt⟩, e) := lot_eq (d := (a.dg.1, r :: a.dg.2)) hl hr₀ hn₀ hlt
  rw [hτlot, hnew] at hEq
  have hcc : c₁ = c := by
    have := congrArg (fun x : Lot ρ => x.1.map Fin.val) hEq
    simpa using this
  subst hcc
  rw [ha] at hc₁; cases hc₁
  by_cases h1 : e = .one
  · have hn0 : a.dg.2.length = 0 := by
      have := hW'.one
      rw [he, h1] at this; simpa using this.1 rfl
    rw [List.length_eq_zero_iff.1 hn0] at hbr; simp at hbr
  · exact hT τ hτ hbs.symm (Digest.rid_eq_iff.2 ⟨hbt.symm, hr₁.trans hbr.symm⟩) (hτe ▸ (hout e he h1).1)
end Moulin.Engine
