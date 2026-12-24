import ExactSeeds.Robust.MainProgress
/-! # The claims on progress join at the design -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine

theorem chair_sizes (N d r c : ℕ) (hN : N ≤ 37) (hd : d ≤ 64) (hr : r ≤ 2 ^ 64) (hc : c ≤ 2 ^ 56) :
    1 + r * (N * (4 * N + 42) + 6) ≤ 2 ^ 100 ∧ (1 + r * (4 * N + 48)) * c + r * (2 * N * d + 38 * N + 66) ≤ 2 ^ 128 ∧
    (1 + r * (4 * N + 48)) * c + r * (2 * N * d + 38 * N + 66) + (1 + r * (N * (4 * N + 42) + 6)) * (N + d + 4) ≤ 2 ^ 128 := by
  have k : 1 + r * (N * (4 * N + 42) + 6) ≤ 1 + 2 ^ 64 * (37 * (4 * 37 + 42) + 6) := by gcongr
  have h : (1 + r * (4 * N + 48)) * c + r * (2 * N * d + 38 * N + 66) ≤ (1 + 2 ^ 64 * (4 * 37 + 48)) * 2 ^ 56 + 2 ^ 64 * (2 * 37 * 64 + 38 * 37 + 66) := by gcongr
  have q : (1 + r * (N * (4 * N + 42) + 6)) * (N + d + 4) ≤ (1 + 2 ^ 64 * (37 * (4 * 37 + 42) + 6)) * (37 + 64 + 4) := by gcongr
  exact ⟨k.trans (by norm_num), h.trans (by norm_num), (add_le_add h q).trans (by norm_num)⟩
/-- The claims join: at the design, up to 2^64 attempts and 2^56 calls of the cheaters in each act, a report is unfair with chance below 2^-119. -/
theorem progress_at_design (Γ : Profile) (V : Γ.Valid) (d : Γ.σ = design) (f : Γ.f ≤ 12) :
    ∃ G₀ : Engine Γ, G₀.Sized ∧ ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ plus, let G : Engine Γ := { G₀ with corrupt := C, plus := plus }
      G.Fits ∧ ∀ (H E) (ρ : Rule) (a : Rho × Mat) (s : Pair) known key (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) (c : ℕ),
        size s.1 ≤ 4 ∧ size s.2 ≤ 4 → runs ≤ 2 ^ 64 → c ≤ 2 ^ 56 → (∀ q x, (A.act q x).Calls (fun _ => true) c) →
        (∀ l, 2 * Γ.f + 1 ≤ #(next l).O ∧ Γ.admits (next l).msg ∧ ∀ g p, 0 ≤ (next l).named g p ∧ (next l).named g p ≤ Γ.f * 1023) →
        (((World.plain H E).env.law (G.onPoints ρ _ runs a s (beside H E A (chair H E (a, image a.2 s) known key next runs)))).toOuterMeasure
          {y | ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
            y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)}).toReal < 1 / 2 ^ 119 := by
  obtain ⟨G₀, sz, most, -, ⟨-, -, -, seven⟩, cuts, lv, all⟩ := caps_met Γ 1 V d f (by decide) (by decide)
  have dp : G₀.depth ≤ 64 := by omega
  refine ⟨G₀, sz, fun C hC => ?_⟩
  obtain ⟨plus, fits, serves⟩ := all C hC
  refine ⟨plus, ?_⟩
  intro G
  refine ⟨fits, ?_⟩
  intro H E ρ a s known key next runs A c short hr hc calls jobs
  have cnt := chair_counts H E Γ G ρ (a, image a.2 s) known key next runs A c V lv cuts calls
  have x := progress H E Γ G ρ runs a s known key next runs A _ _ _ ⟨fits, by show 0 < G₀.most; omega, serves, short, le_rfl, jobs⟩ cnt
  have N : Γ.N ≤ 37 := by have := V.holders; omega
  have dp' : G.depth ≤ 64 := dp
  obtain ⟨hk, hh, hq⟩ := chair_sizes Γ.N G.depth runs c N dp' hr hc
  have sz' : G.Sized := ⟨sz.two, sz.short, sz.long, sz.dg, sz.salt, sz.most⟩
  generalize (1 + runs * (4 * Γ.N + 48)) * c + runs * (2 * Γ.N * G.depth + 38 * Γ.N + 66) = h at x hh hq
  generalize 1 + runs * (Γ.N * (4 * Γ.N + 42) + 6) = k at x hk hq
  have z := slack_size Γ G ⟨h, h, h, h, k, k, k, k, k, k⟩ (h + k * (Γ.N + G.depth + 4)) V sz' ⟨hh, hh, hh, hh, hk, hk.trans (by norm_num), hk, hk, hk, hk⟩ (by positivity) (by exact_mod_cast hq)
  exact lt_of_le_of_lt x z
end ExactSeeds.Robust.Witness
