import ExactSeeds.SlotBatch.Proof.Joined.DeployOrder
import ExactSeeds.SlotBatch.Proof.Prep.ComputedDeals
/-! # One deployment serves all corrupt sets -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Move Prep
open SlotRuns (Engine)
open SeedEngine (Sets)

namespace Deploy
theorem get_move {N : ℕ} {D : Design N} (C : Finset D.base.H) (U : D.base.Sets) (π : D.Picker) (P : D.setting.Program) :
    (picker C U π).get (program (E := D.setting) C P) = (π.get P).map (order C U) := by
  have back : program (E := (forSets D C U).setting) D.base.corrupt (program (E := D.setting) C P) = P := program_back P
  simp only [picker, back]
  cases e : π.get P with
  | none => rfl
  | some y =>
    obtain ⟨ok, rfl⟩ := π.ok P y e
    exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true ⟨order_ok y ok, program_move y⟩⟩

variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G) (C : Finset G.H) (U : Sets G.H Γ.f)
theorem residues_move {E : SeedEngine.Setting} (C : Finset E.H) (c : E.Rg) :
    SeedEngine.residues ((setting E C).ring c).Λ = SeedEngine.residues (E.ring c).Λ := by cases c <;> rfl
theorem request_move (x b number) : (J.under C U).request x b number = J.request x b number := by
  have e : (J.under C U).order x = (J.order x).map (order _ _) := by
    change ((J.X.parse x).map _).bind _ = ((J.X.parse x).bind _).map _
    cases J.X.parse x with
    | none => rfl
    | some z => exact get_move _ _ J.π z.prog
  unfold Setup.request
  rw [e]
  cases J.order x <;> rfl
theorem term_move (n k) : (J.under C U).term n k = J.term n k := by
  have e : (J.under C U).X.perCall = J.X.perCall :=
    congrArg (14 * ·) (sum_congr rfl fun c _ => congrArg (fun m : ℕ => 1 / (m : ℝ)) (residues_move (E := J.E) _ c))
  unfold Setup.term SeedEngine.Setting.bound
  rw [e]; rfl
variable {J C U}
theorem fits_move {A k} (h : J.Fits A ∅ k) (within : C ⊆ U.1) : (J.under C U).Fits A C k := by
  have size : #(U.1.map J.holder.toEmbedding) = J.D.base.f := (card_map _).trans (U.2.trans h.sets.1.symm)
  have plus : (J.under C U).E.plus.1 = U.1.map J.holder.toEmbedding := congrArg Subtype.val (dif_pos size)
  refine ⟨design_ok h.design (plus.symm ▸ map_subset_map.2 within :), h.matrix, h.slots, ⟨h.sets.1, rfl, plus⟩, h.points, h.stands,
    ⟨h.rings.1, h.rings.2.1, h.rings.2.2.1, h.rings.2.2.2.1, fun c hc => (h.rings.2.2.2.2 c hc).trans_eq (residues_move (E := J.E) _ c).symm⟩,
    fun x z e => ?_⟩
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨wide, got, sh, sep, linked, targets⟩ := h.programs x z e'
  refine ⟨le_of_eq_of_le (congrArg Finset.card (congrArg (z.prog.targets.image z.salt ∪ ·) (filter_congr fun g _ => ?_))) wide, fun y => got ?_,
    shape (E := J.E) sh, separates (E := J.E) sep, linked, targets⟩
  · exact exists₂_congr fun s c => and_congr_left' (Eq.to_iff (congrArg (· = true) (Option.isSome_map ..)))
  · exact Option.map_eq_none_iff.1 ((get_move _ _ J.π z.prog).symm.trans y)
theorem runs_move {k} (h : G.Fits ∅ k) (within : C ⊆ U.1) : (toward G U).Fits C k :=
  let v := h.engine
  ⟨h.profile, ⟨v.bits, v.nodes, v.cut, v.weights, v.joined, v.folds, v.tops, v.lows, v.bands, v.releases,
    fun c x k => let ⟨s, p⟩ := v.packs c x k; ⟨⟨s.all, s.room, s.few, s.keys, s.anchors⟩, p⟩, v.coords, fun c D g y hy =>
      ⟨by cases c <;> exact (v.pos _ D g y hy).1, (v.pos c D g y hy).2⟩⟩, within, h.size⟩
end Deploy
open Deploy

theorem deploys : Deploys := fun Γ P k ok => by
  refine ⟨fun C U within => ⟨runs_move ok.1 within, fun A => ⟨fits_move (ok.2 A) within, fun n => term_move _ C U n k,
    request_move _ C U⟩, fun l n b s => ⟨fun A => ?_, ?_, s.slots⟩⟩, fun C few => ?_⟩
  · obtain ⟨p, r, c⟩ := s.batches A
    exact ⟨⟨p.two, p.odd, p.star, p.digest, p.mac⟩, r, c⟩
  · exact ⟨s.runs.two, s.runs.short, s.runs.long, s.runs.digest, s.runs.mac, s.runs.most⟩
  · obtain ⟨V, sub, card⟩ := exists_superset_card_eq few (P.G.plus.2.symm.trans_le (card_le_univ _))
    exact ⟨⟨V, card⟩, sub⟩
theorem deployed_of (hu : Unforgeable) : Deployed := fun H E Γ P Q L k n ε ok small d C U within =>
  let ⟨runs, batches, _⟩ := (deploys Γ P k ok).1 C U within
  ⟨fun A => Prep.Proof.deals _ _ (batches A).1.design, fun B keeps => hu H E Γ _ (P.under C U) _ C Q L k B n ε
    ⟨fun A => (batches A).1, runs, keeps, fun A => ((batches A).2.1 n).trans_le (small A)⟩ d⟩
theorem deployedAtDesign_of (hd : AtDesign) : DeployedAtDesign := fun X Γ P strong brief Q l n pre solver ok sized hQ C U within =>
  let ⟨runs, batches, sizes⟩ := (deploys Γ P _ ok).1 C U within
  ⟨fun A => Prep.Proof.deals _ _ (batches A).1.design, fun B keeps => hd X Γ _ (P.under C U) _ C strong brief Q l B n pre solver
    (fun A => (batches A).1) runs keeps (sizes l n brief sized) hQ⟩
end ExactSeeds.SlotBatch.Joined.Proof
