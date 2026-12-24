import Ml87.Glaze.Moulin.Proof.Engine.RunWhole
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunBase
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunWholeRead
-- A copy of `MoulinUnaided.Proof.Shared.RunWhole`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {μ : Mode F} {π : Moulin.Engine.Task G → Trapdoor G} {w : World G}
theorem Reach.opened (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) : w.Opened := by
  induction h with
  | empty => exact opened_empty
  | step hr hm ih => exact ih.moves hr.sane (hμ _) hm.base
theorem Reach.heard {R : Prop} (h : Reach ρ S μ w) (hr : R → μ.read = fun w a => World.read (π a.dg.1) w a) :
    w.HeardOn ρ S π R := by
  induction h with
  | empty => exact heardOn_empty
  | step hw hm ih => exact ih.moves hw.sane hr hm.base (by rintro j t rfl; rfl)
theorem Reach.kept_late (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) (hk : a.kept.isSome) :
    2 ≤ a.dg.2.length := (h.opened hμ).kept a ha hk
theorem Reach.four_late (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) {k}
    (hw : a.wait = some (some .four, k)) : 2 ≤ a.dg.2.length := by
  have ho := h.opened hμ
  by_contra hl
  rcases Nat.lt_or_ge a.dg.2.length 1 with h0 | h1
  · have := (ho.zero a ha _ k hw (List.eq_nil_of_length_eq_zero (by omega))).1; simp at this
  · have := ho.one a ha _ k hw (by omega); simp at this
theorem Reach.tests_one (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) (hl : 2 ≤ a.dg.2.length) :
    w.Tests a.party .one a.dg.rid := (h.opened hμ).late a ha hl
theorem Reach.nearTagged_one (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs)
    (hl : 2 ≤ a.dg.2.length) : w.NearTagged .one a.dg.rid := (h.tests_one hμ ha hl).near
theorem Reach.rest_eq (h : Reach ρ S μ w) (hr : μ.read = fun w a => World.read (π a.dg.1) w a) {a : Run G}
    (ha : a ∈ w.runs) :
    a.rest = a.dg.2.getLast?.bind (w.read (π a.dg.1) a) := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  exact (h.heard (R := True) fun _ => hr).rest trivial c a hc
theorem Reach.whole (h : Reach ρ S μ w) (hμ : ∀ s, μ.Opening ρ s) (hr : μ.read = fun w a => World.read (π a.dg.1) w a)
    {a : Run G} (ha : a ∈ w.runs) (hl : a.Leads) (h2 : 2 ≤ a.dg.2.length) : a.rest.isSome := by
  have hs := h.sane
  have ho := h.opened hμ
  rw [h.rest_eq hr ha]
  obtain ⟨r, hr'⟩ : ∃ r, a.dg.2.getLast? = some r := Option.isSome_iff_exists.1 (by
    rw [List.getLast?_isSome]; intro e; rw [e] at h2; simp at h2)
  rw [hr', Option.bind_some]
  refine read_isSome hl fun i hi => ?_
  have ht := (ho.late a ha h2).old hl.old i (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 hi).1,
    (Finset.mem_sdiff.1 hi).2⟩)
  obtain ⟨τ, hτm, h1, h2', h3⟩ := (World.tag_isSome_old (d := (a.dg.1, a.dg.2.getLast?.toList)) (Finset.mem_sdiff.1 hi).1).1 ht
  obtain ⟨c', b, hb, hb1, hb2, hb3, hb4⟩ := ho.tag τ hτm h2' r (by rw [h3, hr']; rfl)
    (by rw [h1, h3]; exact (Finset.mem_sdiff.1 hi).1)
  have hn := (hs.nonce c' b hb r hb3).1
  refine ⟨b, ?_, by rw [hb1, h1], by rw [hb2, h3], fun e => by rw [← h1]; exact hb4 e⟩
  show b ∈ (r.nonces i).getLeft?.bind (w.runs[·]?)
  rw [← hb1.trans h1, hn]; exact hb
theorem Reach.reads (h : Reach ρ S μ w) (hr : μ.read = fun w a => World.read (π a.dg.1) w a) {a : Run G}
    (ha : a ∈ w.runs) (hπ : (π a.dg.1).Short a.dg.1.old) (hW : ∀ c ∈ a.dg.1.old ∩ G.C, ∀ g i,
      (S a.dg.1).W c g i = pos Q0 (∑ e, (π a.dg.1 c g).1 e * (S a.dg.1).Ae e i + (π a.dg.1 c g).2 i)) {k} (hk : a.rest = some k) :
    (scene ρ (S a.dg.1) a.dg.1).Reads a.party a.sums a.first k := by
  have hs := h.sane
  have hH := h.heard (R := True) fun _ => hr
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have hrest := hH.rest trivial c a hc
  rw [hk] at hrest
  obtain ⟨r, hr', hread⟩ : ∃ r, a.dg.2.getLast? = some r ∧ w.read (π a.dg.1) a r = some k := by
    cases hg : a.dg.2.getLast? with
    | none => rw [hg, Option.bind_none] at hrest; exact absurd hrest (by simp)
    | some r => rw [hg, Option.bind_some] at hrest; exact ⟨r, rfl, hrest.symm⟩
  obtain ⟨hl, hcond, hkk⟩ := read_some hread
  have hna := (hs.nonce c a hc r hr').1
  have hsum : a.sums = r.body.ring := by simp [Run.sums, hr']
  refine ⟨π a.dg.1, fun i => (named w r i).elim noSecret (·.x), fun i => (named w r i).elim 0 (·.first), hπ, hW, ?_, ?_, ?_⟩
  · rw [hkk, hsum]
    congr 1; funext i
    dsimp only
    cases named w r i <;> rfl
  · show (named w r a.party).elim 0 (·.first) = a.first
    simp [named, hna, hc]
  · intro i hi
    have hi' := Finset.mem_of_mem_erase hi
    have hij := Finset.ne_of_mem_erase hi
    obtain ⟨b, hb, hb1, hb2, hb3⟩ := hcond i hi'
    have hbn : named w r i = some b := hb
    obtain ⟨idx, hidx⟩ : ∃ idx, w.runs[idx]? = some b := by
      simp only [named] at hbn
      cases hn : (r.nonces i).getLeft? with
      | none => rw [hn] at hbn; cases hbn
      | some idx => rw [hn, Option.bind_some] at hbn; exact ⟨idx, hbn⟩
    have hbl : ¬ b.Leads := fun hbl => hij (by
      unfold Run.Leads at hbl hl
      rw [hb2] at hbl
      rw [← hb1]; exact Option.some.inj (hbl.symm.trans hl))
    obtain ⟨hx, hf⟩ := hH.member idx b hidx (by rw [hb1, hb2]; exact (Finset.mem_sdiff.1 hi').1) hbl
    simp only [hbn, Option.elim]
    rw [← hb1]
    refine ⟨hx, by rw [hf, hb2], fun e => ?_⟩
    rw [hsum, hb1]; exact hb3 e
end MoulinUnaided.Engine.Shared
