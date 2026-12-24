import ExactSeeds.Robust.Witness.PointsPlay
import ExactSeeds.Robust.Witness.EngineRows
/-! # The short programs on points at the sizes of the design -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Common Engine
open Shares (Rg)
open Play (four)

/-- The bundles in the account of the first program are all elements that a party sends on the first view. -/
theorem Choices.bundles_all {G : Engine four} {ρ : Rule} (x : Choices G ρ) (t₀ : Vec 6 Fq) (l : 0 < G.most) (g g₀ : G.Dg) (c : Rg)
    (e : G.Elem c) : (x.view g g₀).Sends t₀ e ↔ (0, some e) ∈ Account.items (x.bundles t₀ ⟨0, l⟩ g g₀) c := by
  have top := x.view_top t₀ g g₀
  have only {b y} (h : (x.view g g₀).Holds t₀ b (.plain c y)) : ∃ e : c = .two, b = 0 ∧ ∃ k i, e ▸ y = .top k i := by
    cases c <;> cases y
    · exact ⟨rfl, x.active_zero h.2, _, _, rfl⟩
    all_goals simp [Sight.Holds, top] at h
  refine ⟨fun q => ?_, fun h => ?_⟩
  · rcases e with n | n | y | _ | _
    · obtain ⟨⟨⟨b, hb⟩, y⟩, hy⟩ := q
      obtain ⟨rfl, rfl, k, i, rfl⟩ := only (packs_of_mem hy).1
      simp only [Account.items, Choices.bundles, List.mem_map, mem_toList, mem_image]
      exact ⟨n, ⟨(k, i), by simp, (mem_filter.1 hy).2⟩, rfl⟩
    · obtain ⟨⟨b, y⟩, hy⟩ := q
      obtain ⟨h, s⟩ := (mem_filter.1 (mem_filter.1 hy).1).2
      obtain ⟨rfl, -, k, i, rfl⟩ := only h
      exact s.elim
    · obtain ⟨z, hz⟩ := q
      simp only [Sight.places] at hz
      split_ifs at hz with k
      · obtain ⟨rfl, -⟩ := only (mem_filter.1 hz).2.1
        cases k
      · cases hz
    · obtain ⟨_, -, h, -⟩ := q
      cases h
    · obtain ⟨_, -, h, -⟩ := q
      cases h
  · cases c
    · simp only [Account.items, Choices.bundles, List.mem_map, mem_toList, mem_image] at h
      obtain ⟨_, ⟨p, -, rfl⟩, e⟩ := h
      cases e
      exact ⟨_, top_mem top (x.view_active g g₀) p.1 p.2⟩
    all_goals cases h

/-- Among four holders on two slots, with holder 0 corrupt, an engine at the sizes of the design fits. It admits all layouts, and a bundle that
may have two slots has both. -/
theorem four_shaped : ∃ G : Engine four, G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ 0 < G.most ∧ G.cap = 6 * 256 * 4 ∧ (∀ L, G.admits L) ∧
    ∀ D h, ∀ y ∈ D, #(G.zone .two 2 D h (G.pos .two 2 D h y).1) = 2 := by
  obtain ⟨G, S⟩ := shaped_met Play.four_valid rfl 4 (6 * 256 * 4) 0 (by decide) (by decide)
  obtain ⟨U, fits⟩ := S.fits {0} (by decide)
  have z := S.sized.1
  refine ⟨{ G with corrupt := {0}, plus := U }, fits, ⟨z.two, z.short, z.long, z.dg, z.salt, z.most⟩, rfl,
    S.sized.2.1 ▸ Nat.two_pow_pos 16, S.caps.1, S.layouts, fun D h y hy => ?_⟩
  refine (congrArg card (eq_univ_of_forall fun s => ((S.bundles .two 2 D h y hy).1 s).2 ?_)).trans rfl
  rw [Nat.div_eq_of_lt s.2, Nat.div_eq_of_lt (h y).2]

/-- **The premises of the claims hold together with a run that reaches Top and an account that is answered.** Among four holders, with holder
0 corrupt, an engine at the sizes of the design fits. On it the first program keeps to small counts in every world and for every key. With
chance one it decodes Top to the bits of `w₁` from two honest messages, its account is cleared, its message is signed, and no pair is given. -/
theorem play_met : ∃ (G : Engine four) (a₀ : Fin G.most), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ (∀ L, G.admits L) ∧
    ∀ (ρ : Rule) (x : Choices G ρ) (W : World) (a : Rho × Mat) (s : Pair),
      Counts.Bound ⟨1, 0, 0, 0, 2, 1, 0, 0, 1, 2⟩ (x.play W a₀ (a, image a.2 s)) ∧
      Leaves (fun y => y.1.1 = some (Choices.highBits a.2 y.2.2.2) ∧ y.1.2 ∧ y.2.1 = [x.msg] ∧ y.2.2.1 = [])
        (G.onPoints ρ W 1 a s (x.play W a₀ (a, image a.2 s))) := by
  obtain ⟨G, fits, z, c, most, cap, all, -⟩ := four_shaped
  exact ⟨G, ⟨0, most⟩, fits, z, c, all, fun _ x W a s => ⟨x.play_counts .., x.play_signs W a s fits c most cap.ge le_rfl⟩⟩

/-- **Control: one slot more for Top, in the game.** Among four holders, with holder 0 corrupt, an engine at the sizes of the design fits. If its
bundles may have one slot more, it breaks the rule on bundles. A request may then put all bits of `w₁` in one slot, and the second program keeps
to small counts and gets these bits with chance one from one honest start among three online parties, while no message is signed. -/
theorem early_met : ∃ (G : Engine four) (a₀ : Fin G.most) (L : G.Lay), G.Fits ∧ G.Sized ∧ G.corrupt = {0} ∧ ¬ (wider G).Valid ∧
    ∀ (ρ : Rule) (x : Choices (wider G) ρ) (W : World) (a : Rho × Mat) (s : Pair) (m' : Bytes), x.lays = [L] →
      Counts.Bound ⟨1, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ (x.early W m' a₀ (a, image a.2 s)) ∧
      Leaves (fun y => y.1 = some (Choices.highBits a.2 y.2.2.2) ∧ y.2.1 = [])
        ((wider G).onPoints ρ W 1 a s (x.early W m' a₀ (a, image a.2 s))) := by
  obtain ⟨G, fits, z, c, most, -, all, two⟩ := four_shaped
  refine ⟨G, ⟨0, most⟩, ⟨⟨0, 0, 0, 0, 0⟩, all _⟩, fits, z, c, fun V => ?_, fun ρ x W a s m' e => ⟨x.early_counts .., ?_⟩⟩
  · have y : Fin G.most × Shares.Place four.σ .two := topAt ⟨0, most⟩ 0 0
    exact absurd ((two {y} 0 y (mem_singleton_self y)).ge.trans ((V.pos .two 1 {y} 0 Nat.one_pos).1 _)) (by decide)
  · rw [onPoints_eq]
    exact fun hid => leaves_bind (k := fun _ => pure _) (x.early_top W a s (bundled_wider fits.engine 3) two fits.corrupt c most le_rfl e
      (n := 0) (fun _ _ => rfl) m' hid) fun _ h => ⟨h.1, h.2.1⟩

/-- **Contrast.** On an engine that fits with holder 0 corrupt, the message of holder 1 on the first view of this run is uniform over the hidden
streams at all bundles of bits, whatever the values are. -/
theorem one_start_uniform {G : Engine four} {ρ : Rule} (F : G.Fits) (c : G.corrupt = {0}) (x : Choices G ρ) (A : Mat) (t₀ : Vec 6 Fq)
    (d : Dealt G) (known : G.Streams) (g g₀ : G.Dg) :
    (unif G.Streams).map (fun hid (y : {n // (x.view g g₀).Sends t₀ (.packed n : G.Elem .two)} × ({1} : Finset G.H)) =>
      speech A t₀ d (hid.mix known) (x.view g g₀) y.2 .two (.packed y.1)) = unif _ :=
  early_uniform (u := x.view g g₀) F (by decide : 2 * 1 < 3) (c ▸ (by decide : ({1} : Finset (Fin 4)) ⊆ {0, 1, 2} \ {0}))
    (c ▸ (by decide : #({1} : Finset (Fin 4)) + #(({0} : Finset (Fin 4)) ∩ {0, 1, 2}) ≤ 2 * 1)) A d known .two
end ExactSeeds.Robust.Witness.Controls
