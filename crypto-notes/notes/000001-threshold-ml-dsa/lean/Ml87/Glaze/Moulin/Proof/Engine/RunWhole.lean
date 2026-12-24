import Ml87.Glaze.Moulin.Proof.Engine.RunWholeOpen
import Ml87.Glaze.Moulin.Proof.Engine.RunWholeRead
-- A copy of `Moulin.Proof.Engine.RunWhole`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {π : Trapdoor G} {w : World G}
theorem Reach.heard {R : Prop} (h : Reach ρ s μ w) (hr : R → μ.read = World.read π) : w.Heard ρ s π R := by
  induction h with
  | empty => exact heard_empty
  | step hw hm ih => exact ih.moves hw.sane hr hm
theorem Reach.kept_late (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) (hk : a.kept.isSome) :
    2 ≤ a.dg.2.length := (h.opened hμ).kept a ha hk
theorem Reach.four_late (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) {k}
    (hw : a.wait = some (some .four, k)) : 2 ≤ a.dg.2.length := by
  have ho := h.opened hμ
  by_contra hl
  rcases Nat.lt_or_ge a.dg.2.length 1 with h0 | h1
  · have := (ho.zero a ha _ k hw (List.eq_nil_of_length_eq_zero (by omega))).1; simp at this
  · have := ho.one a ha _ k hw (by omega); simp at this
theorem Reach.tests_one (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs) (hl : 2 ≤ a.dg.2.length) :
    w.Tests a.party .one a.dg.rid := (h.opened hμ).late a ha hl
theorem Reach.nearTagged_one (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) {a : Run G} (ha : a ∈ w.runs)
    (hl : 2 ≤ a.dg.2.length) : w.NearTagged .one a.dg.rid := (h.tests_one hμ ha hl).near
theorem Run.Leads.old {a : Run G} (h : a.Leads) : a.party ∈ a.dg.1.old := (mem_sdiff.1 (mem_of_head h)).1
theorem Reach.rest_eq (h : Reach ρ s μ w) (hr : μ.read = World.read π) {a : Run G} (ha : a ∈ w.runs) :
    a.rest = a.dg.2.getLast?.bind (w.read π a) := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  exact (h.heard (R := True) fun _ => hr).rest trivial c a hc
abbrev named (w : World G) (r : Common G) (i : Party G) : Option (Run G) := (r.nonces i).getLeft?.bind (w.runs[·]?)
theorem read_some {a : Run G} {r : Common G} {k : O × O} (h : w.read π a r = some k) : a.Leads ∧
    (∀ i ∈ a.dg.1.old \ G.C, ∃ b ∈ named w r i, b.party = i ∧ b.dg.1 = a.dg.1 ∧
      ∀ e, r.body.ring (.line (.ua i e)) = b.first (.line (.ua i e))) ∧
    k = readKeys π a.dg.1.old a.party r.body.ring (fun i => (named w r i).elim 0 (·.first)) fun i => (named w r i).elim 0 (·.x.w) := by
  unfold World.read at h
  dsimp only at h
  split_ifs at h with hc
  exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩
theorem read_isSome {a : Run G} {r : Common G} (hl : a.Leads) (hc : ∀ i ∈ a.dg.1.old \ G.C, ∃ b ∈ named w r i, b.party = i ∧
    b.dg.1 = a.dg.1 ∧ ∀ e, r.body.ring (.line (.ua i e)) = b.first (.line (.ua i e))) : (w.read π a r).isSome := by
  unfold World.read
  dsimp only
  rw [if_pos ⟨hl, hc⟩]; rfl
theorem Reach.whole (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) (hr : μ.read = World.read π) {a : Run G} (ha : a ∈ w.runs)
    (hl : a.Leads) (h2 : 2 ≤ a.dg.2.length) : a.rest.isSome := by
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
def noSecret : FirstDraws G := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem Reach.reads {s₀ : Crs G} (h : Reach ρ (s₀.withTrapdoor π) μ w) (hr : μ.read = World.read π) {a : Run G}
    (ha : a ∈ w.runs) (hπ : π.Short a.dg.1.old) {k} (hk : a.rest = some k) :
    (scene ρ (s₀.withTrapdoor π) a.dg.1).Reads a.party a.sums a.first k := by
  have hs := h.sane
  have hH := h.heard (R := True) fun _ => hr
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have hrest := hH.rest trivial c a hc
  rw [hk] at hrest
  obtain ⟨r, hr', hread⟩ : ∃ r, a.dg.2.getLast? = some r ∧ w.read π a r = some k := by
    cases hg : a.dg.2.getLast? with
    | none => rw [hg, Option.bind_none] at hrest; exact absurd hrest (by simp)
    | some r => rw [hg, Option.bind_some] at hrest; exact ⟨r, rfl, hrest.symm⟩
  obtain ⟨hl, hcond, hkk⟩ := read_some hread
  have hna := (hs.nonce c a hc r hr').1
  have hsum : a.sums = r.body.ring := by simp [Run.sums, hr']
  refine ⟨π, fun i => (named w r i).elim noSecret (·.x), fun i => (named w r i).elim 0 (·.first), hπ, ?_, ?_, ?_, ?_⟩
  · intro c' hc' g i
    have := c'.isLt; have := g.isLt
    have h32 : 32 * c'.val + g.val < 32 * G.n := by omega
    simp only [scene, Crs.withTrapdoor, (Finset.mem_inter.1 hc').2, h32, and_self, if_true]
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
end Moulin.Engine
