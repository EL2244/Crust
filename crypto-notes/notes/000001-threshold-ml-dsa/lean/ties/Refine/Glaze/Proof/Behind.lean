import Refine.Glaze.Proof.Once
import Refine.Glaze.Proof.Releases
import Refine.Glaze.Proof.History.Past
/-! # What lies behind a ready pool and behind a response -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical

theorem tossed : Tossed := by
  intro _ g K O ρ S h s a Γ κ p hp t ht
  obtain ⟨o, a1, -, ⟨l, a3, a4⟩, -⟩ := (a.moves S).past S.shaped p hp
  rw [History.ready_of ((a.reached.stands S).good p hp) (by rw [ht]; rfl)] at a4
  obtain ⟨t', ht', _, m₇, commits, rfl, ⟨_, m₆, _, _, _, rfl, ⟨_, m₅, seed, y, rho, pad, rfl, ⟨_, rfl, ⟨m₂, m₃, x, rfl, b1, b2, b3⟩,
    b4⟩, b5, b6, rfl, rfl, rfl⟩, b7, b8⟩, b9⟩ := a4
  obtain rfl : t = t' := Option.mem_unique ht ht'
  exact ⟨o, a1, b4, m₂, m₃, m₅, seed, m₆, m₇, x, y, rho, pad, commits, a3, b1, b2, b3, b5, b6, b7, b8, b9⟩

theorem behind : Behind := by
  intro _ g K O ρ S h s a msg out s' hm e
  have t := History.turn (a.reached.took S (a := .answer msg) hm e)
  obtain ⟨A, hA, -, -, -, -, -, -, -, seat⟩ := answered S a.reached hm e
  have gd := (a.reached.stands S).good
  have past := (a.moves S).past S.shaped
  generalize signerOf s = σ at t gd past hA ⊢
  generalize signerOf s' = σ' at t
  cases t with
  | early _ _ _ _ _ _ _ _ _ z => cases z
  | @answer _ _ p y links bd k sent hp hb hs e =>
    obtain ⟨rs, t, pick, h1, h2, h3⟩ := History.release_inv e
    obtain ⟨o, a1, -, -, -, a4⟩ := past p hp
    have b1 := (a4 _ hb).1
    have b2 := (gd p hp).state _ hb
    rw [hs] at b1 b2
    obtain ⟨t', ht', s₁, o₁, m₂, M, ps, m₃, s₃, s₄, o₄, lat, nonce, c1, c2, c3, c4, c5, c6, c7⟩ := b1
    obtain rfl : t = t' := Option.mem_unique h2 ht'
    exact ⟨⟨p, t, _, k, y, links, bd, sent, pick, rs⟩, ⟨hp, h2, rfl, hs, h3, h1⟩,
      by obtain rfl := Option.some.inj (hA.1.symm.trans hp); exact seat, o, a1, s₁, o₁, m₂, M, ps, m₃, s₃, s₄, o₄, lat,
      nonce, c1, c2, c3, c4, c5, c6, b2.2.2.2.2.2.1, c7⟩

end Refine.Glaze
