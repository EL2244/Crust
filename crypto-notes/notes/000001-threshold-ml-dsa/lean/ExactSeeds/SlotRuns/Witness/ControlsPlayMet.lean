import ExactSeeds.SlotRuns.Witness.ControlsPlay
import ExactSeeds.SlotRuns.Witness.ControlsApproval
import ExactSeeds.SlotRuns.Proof.Premises
/-! # The short programs at the sizes of the design -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Common Engine

/-- Among four holders on two slots, with holder 0 corrupt, an engine at the sizes of the design meets all premises. It admits all
layouts, has spare parties, and packs Fetch, and Top after a round of approval. -/
theorem four_met (ap : Bool) : ∃ G : Engine (four design ap), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧ 0 < G.most ∧ (∀ L, G.admits L) ∧
    G.Spare ∧ ∀ c x, G.packs c x ↔ Packable (four design ap) c x ∧ c ≠ .long := by
  obtain ⟨G, z, most, -, -, two, -, -, -, all, -, packs, -, -, fits⟩ := Proof.premisesMet (four design ap) 2 true false false false
    (four_valid ..) rfl (by decide) (by simp) (by simp) (by simp)
  obtain ⟨U, fits⟩ := fits {0} (by simp)
  have p (c x) : G.packs c x ↔ Packable (four design ap) c x ∧ c ≠ .long := by simpa using packs c x
  exact ⟨{ G with plus := U }, fits, ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩, two, most ▸ Nat.two_pow_pos 16, all,
    (fits.engine.packs .short (.fetch ⟨.low, ⟨0, (by decide : 0 < design.count .low)⟩⟩ ⟨0, (by decide : 0 < Part.low.height)⟩)
      ((p ..).2 ⟨trivial, nofun⟩)).1, p⟩

/-- **The premises of the claims hold together with a run that reaches a packed Top.** Among four holders on two slots, with holder 0
corrupt and a round of approval, there is an engine at the sizes of the design that meets all premises and packs Top. On it the short
program keeps to small counts, decodes Top to the bits of `w₁` in any slots, and has its message marked as signed with nothing released, in
every world and for every key. -/
theorem play_met : ∃ (G : Engine (four design true)) (a₀ : Fin G.most), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧ (∀ L, G.admits L) ∧
    (∀ k i, G.packs .two (.top k i)) ∧ ∀ (ρ : Rule) (x : Choices G ρ) (W : World) (a : Rho × Mat) (s : Pair),
      Counts.Bound ⟨1, 3, 1, 0, 3⟩ (x.play W a₀ (a, image a.2 s)) ∧
      Leaves (fun y => y.1 ≠ none ∧ y.2 = ([x.msg], [])) (G.onShares ρ W {0} 1 a s (x.play W a₀ (a, image a.2 s))) ∧
      ∀ hid, Leaves (fun y => y.1 = some fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i)
        (ends ρ W {0} 1 a s hid (x.play W a₀ (a, image a.2 s))) := by
  obtain ⟨G, fits, z, two, most, all, -, packs⟩ := four_met true
  have top (k i) : G.packs .two (.top k i) := (packs ..).2 ⟨rfl, nofun⟩
  exact ⟨G, ⟨0, most⟩, fits, z, two, all, top, fun _ x W a s => ⟨x.play_counts .., x.play_signs W a s fits.engine top fits.corrupt _ le_rfl,
    fun hid => bind_pure (ends ..) ▸ Shares.Witness.leaves_bind (x.play_top W a s hid fits.engine top fits.corrupt _ le_rfl) fun _ h => h.1⟩⟩

/-- The engine that packs Top too, and is otherwise the same. -/
@[reducible] def topPacked {Γ : Profile} (G : Engine Γ) : Engine Γ :=
  { G with packs := fun c x => G.packs c x ∨ ∃ k i, (⟨c, x⟩ : (c : Rg) × Place Γ.σ c) = ⟨.two, .top k i⟩ }
/-- On a valid engine with spare parties, this step breaks the rules exactly if there is no round of approval. -/
theorem topPacked_valid {Γ : Profile} {G : Engine Γ} (V : G.Valid) (spare : G.Spare) : (topPacked G).Valid ↔ Γ.approval = true := by
  refine ⟨fun h => (h.packs .two (.top 0 0) (.inr ⟨0, 0, rfl⟩)).2, fun h => ⟨V.bits, V.nodes, V.cut, V.weights, V.joined, V.folds, V.tops,
    fun O k o => ⟨(V.lows O k o).1, fun l S sub e => (V.lows O k o).2 l S sub (by simpa using e)⟩, V.bands, V.releases,
    fun c x p => ⟨⟨spare.all, spare.room, spare.few, spare.keys, spare.anchors⟩, ?_⟩, V.coords, V.pos⟩⟩
  rcases p with p | ⟨k, i, e⟩
  · exact (V.packs c x p).2
  · cases e; exact h
/-- The layout with all wires in one slot. -/
def oneSlot {S : Type} (n : S) : Layout S :=
  ⟨fun _ _ => n, fun _ _ => n, fun _ _ => n, fun _ _ => n, fun _ _ => n, fun _ => n, fun _ => n, fun _ => n⟩
/-- **The control on approval at the sizes of the design.** Among four holders on two slots, with holder 0 corrupt and no round of approval,
there is an engine at the sizes of the design that meets all premises and has spare parties. If it packs Top too, a request may put all wires
in one slot, and the program with two helpers then keeps to small counts and gets the bits of `w₁`, while no holder has approved a message,
the attempt has not settled and no message is signed. -/
theorem helpers_met : ∃ (G : Engine (four design false)) (a₀ : Fin G.most) (L : G.Lay), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧
    G.Spare ∧ ∀ (ρ : Rule) (x : Choices (topPacked G) ρ) (W : World) (a : Rho × Mat) (s : Pair), x.plan.attempts = [L] →
      Counts.Bound ⟨1, 2, 1, 0, 0⟩ (x.helpers W a₀ (a, image a.2 s)) ∧
      ∀ hid, Leaves (fun y => y.1 = some (fun k i => bitOf (tops (a.2.app (modq (y.2.2.values.nonce (0, 0)))) k) i) ∧
          (∀ j, (y.2.2.party j).approves = []) ∧ y.2.2.settled (0, 0) = none ∧ y.2.2.signed = [])
        (ends ρ W {0} 1 a s hid (x.helpers W a₀ (a, image a.2 s))) := by
  obtain ⟨G, fits, z, two, most, all, spare, -⟩ := four_met false
  exact ⟨G, ⟨0, most⟩, ⟨oneSlot G.base, all _⟩, fits, z, two, spare, fun _ x W a s e => ⟨x.helpers_counts .., fun hid =>
    x.helpers_top W a s hid ⟨fun k i => .inr ⟨k, i, rfl⟩, spare.keys, fits.engine.coords, fits.engine.pos .two⟩ two fits.corrupt most le_rfl
      (n := G.base) fun _ _ => by rw [e]; rfl⟩⟩
end ExactSeeds.SlotRuns.Witness
