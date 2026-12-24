import ExactSeeds.SlotRuns.Witness.Engine
/-! An engine at the design's sizes for each choice of packed places, profiles for it, and the chance that a coin meets a node. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open SeedEngine (Sets)
open SlotRuns.Witness

theorem valid_plus {Γ : Profile} (G : Engine Γ) (h : G.Valid) (U : Sets (Fin Γ.N) Γ.f) : ({ G with plus := U } : Engine Γ).Valid :=
  ⟨h.bits, h.nodes, h.cut,
    fun s k c d hd hc => by cases c; exacts [h.weights s k .two d hd hc, h.weights s k .short d hd hc, h.weights s k .long d hd hc],
    h.joined, h.folds, h.tops, h.lows, h.bands, h.releases,
    fun c x hx => let ⟨s, p⟩ := h.packs c x hx; ⟨⟨s.all, s.room, s.few, s.keys, s.anchors⟩, p⟩, h.coords,
    fun c => by cases c; exacts [h.pos .two, h.pos .short, h.pos .long]⟩
theorem premisesMet : PremisesMet := fun Γ κ pack lever direct brief V hσ one fit sizes opens => by
  let X : Recipe Γ :=
    { κ, m := 8, one, deg := dvd_rfl, fit, brief, direct, w := Shares.Witness.byPairs _, admits := fun _ => True
      laid := ⟨⟨Layout.flat ⟨0, one⟩, trivial⟩⟩, blocks := Shares.Witness.blocks, levels := fun one => if one then 3 else 4
      packs := fun c x => pack ∧ Packable Γ c x ∧ (c = .long → lever), family := powersetCard (κ + 1) univ, lows := fun O _ => O }
  have online := V.online
  have good : X.Good := by
    refine ⟨fun _ one c hc => ?_, fun _ c hc L t _ => ?_, fun O k hO => ⟨⟨Subset.rfl, by show Γ.f < #O; omega⟩, fun late S sub h => ?_⟩,
      fun c x h => ⟨spare_of_all X (sizes h.1) rfl, h.2.1⟩⟩
    · cases c <;> cases one <;> simp_all [X, Shares.Witness.blocks]
    · rw [hσ]; exact entries_le L t c hc
    · split_ifs at h with p
      exacts [opens p.1 (p.2.2 rfl) late O k S sub h, Subset.antisymm sub h ▸ (V.opens O k).1]
  obtain ⟨U, -⟩ := X.fits V good ∅ (by simp)
  refine ⟨X.engine U, X.sized U, rfl, card_bits dvd_rfl, rfl, X.kappa_eq U, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => trivial, rfl,
    fun _ _ => Iff.rfl, X.pos_lt U, fun short => ?_, X.fits V good⟩
  obtain rfl : brief = true := short
  exact ⟨X.card_Vd U _, X.card_Vd U _, X.card_Vd U _⟩
theorem profilesMet : ProfilesMet := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨counted _ _ _ true, counted_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by norm_num [counted], by norm_num [counted], fun _ _ _ => Iff.rfl⟩
theorem nodeFigure : NodeFigure := fun Γ G z d => by
  have h2 : (2 : ℝ) ^ 256 ≤ Fintype.card (G.K .two) := by exact_mod_cast z.two
  have hd : (G.deep : ℝ) ≤ 4 := by exact_mod_cast d
  unfold Engine.nodeChance
  rw [z.short]
  calc _ ≤ 4 * (15 / 2 ^ 256 + 15 / ((1021 ^ 26 : ℕ) : ℝ)) := by gcongr
    _ < _ := by norm_num
end ExactSeeds.SlotRuns.Proof
