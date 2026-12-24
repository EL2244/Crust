import Gyre.Party.Statement.WideMore
import Gyre.Party.Bridge.Proof.Delivers
import Gyre.Party.Proof.Linked
import Gyre.Standard.Main
/-! # Wide masks on bytes: the further theorems -/
namespace Gyre.Party.WideMain
open Gyre.Party.Bridge Common Finset

theorem fair {p κ H E Ends enc₀ 𝒜 Q a F G L} (h : WidePremises p κ enc₀ 𝒜 Q a F G L) :
    Band.Keyed.Fair p enc enc₀ (mat E) H E (translator κ true H E Ends 𝒜) (callsOf p Q a F) (movesOf p a G) := by
  obtain ⟨h₀, hp, -, hT, hr, -, hb, -, hQ, ha, -⟩ := h
  exact ⟨hp, hT, hr, enc_injective, h₀, (countsFor true p κ H E Ends 𝒜 Q a F G hp hb).1, hQ, ha⟩
theorem down {p κ H E Ends enc₀ 𝒜 Q a F G L} (NG N) (h : WidePremises p κ enc₀ 𝒜 Q a F G L) : wideGame p κ H E Ends 𝒜 NG N ≤
    Gyre.Keyed.chance p.C False (Gyre.Keyed.Typed.client enc (mat E) Band.Engine.band H E NG N (translator κ true H E Ends 𝒜)) +
      twins (callsOf p Q a F) + Drawn.guessed p Q a := by
  obtain ⟨-, hp, hc, -, -, hs, hb, h64, -⟩ := h
  exact (Seeds.seeds p κ H E Ends true NG N 𝒜 Q a hp.1 h64 fun k => ⟨(hb k).1, (hb k).2.1⟩).trans
    (add_le_add_left (translatesFor true p κ H E Ends 𝒜 NG N Q a F G hp hc hs hb) _)
theorem shift {x y k o t u : ℝ} (h : x ≤ y + k + o + t + u) : x ≤ y + k + (o + t + u) := by linarith
theorem asks : WideAsks := fun p κ H E Ends enc₀ _ N _ _ _ _ L h =>
  (Band.Keyed.Main.unforgeable p (prims κ) enc enc₀ (mat E) H E _ 0 N _ _ L (fair (Ends := Ends) h) h.2.2.2.2.2.2.2.2.2.2).2
theorem highBits : WideHighBits := fun p κ H E Ends enc₀ 𝒜 NG N Q a F G L n pre R h => ⟨shift <| (down NG N h).trans (add_le_add_left (add_le_add_left
  (Band.Keyed.Main.fromHighBits p (prims κ) enc enc₀ (mat E) H E _ NG N _ _ L n pre R (fair (Ends := Ends) h) h.2.2.2.2.2.2.2.2.2.2).1 _) _),
  fun g => LowBits.Main.asks _ pre R n _ N (asks p κ H E Ends enc₀ 𝒜 N Q a F G L h g)⟩
theorem standard : WideStandard := fun p κ Ends enc₀ 𝒜 NG N Q a F G n _ _ pre R hb h => ⟨shift <|
  (wideUnforgeable p κ _ _ Ends enc₀ 𝒜 NG N Q a F G _ h).trans <| add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (sum_le_sum fun g _ => (Standard.toStandard hb pre R n N false _ (asks _ _ _ _ Ends _ _ N _ _ _ _ _ h g)).1) _) _) _) _) _,
  fun g => (Standard.toStandard hb pre R n N false _ (asks _ _ _ _ Ends _ _ N _ _ _ _ _ h g)).2⟩
theorem linked : WideLinked := fun p κ Ends enc₀ 𝒜 NG N Q Q' a F G n X b pre R hQ hb h =>
  ⟨(Linked.derives _ _ _ _ _ _ _ 𝒜 Q' hQ).trans (add_le_add (standard p κ Ends enc₀ _ NG N Q a F G n X b pre R hb h).1 le_rfl),
    (standard p κ Ends enc₀ _ NG N Q a F G n X b pre R hb h).2⟩
theorem verifies : Decodes := fun X b k m sig hb h =>
  ((Standard.Main.agrees ⟨0, 0, 0, 0, 0, ∅, fun _ _ => 0⟩ X b (.born ⟨∅, 0, 0, 0⟩ 0 (fun _ => none) [] k.rho k.t) m hb).1 sig h).1
theorem uniform : WideUniform := by
  intro Ω _ _ E hE p κ H Ends enc₀ 𝒜 NG N Q a F G L h
  have u := Band.Keyed.Main.uniformExpand Ω E hE p (fun ω => prims (κ ω)) enc enc₀ (fun ω => mat (E ω)) H
    (fun ω => translator (κ ω) true (H ω) (E ω) (Ends ω) (𝒜 ω)) NG N _ _ L (fun ω => fair (h ω)) (h (Classical.arbitrary Ω)).2.2.2.2.2.2.2.2.2.2
  have d := Finset.expect_le_expect (s := Finset.univ) fun ω _ => down (H := H ω) (E := E ω) (Ends := Ends ω) NG N (h ω)
  simp only [Finset.expect_add_distrib, Fintype.expect_const] at d u ⊢
  exact shift (d.trans (add_le_add_left (add_le_add_left u _) _))
end Gyre.Party.WideMain
