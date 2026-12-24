import Refine.ChainBoard.Statement.Authored
import Refine.ChainBoard.Proof.Boards
import Refine.ChainBoard.Proof.SimBase

/-! # Each entry of a block that passes is signed: the proof -/

namespace Refine.ChainBoard.Proof
open Spec

theorem applyAll_signed {h : ℕ} {l : List Entry} {s s' : Session} (ha : applyAll h s l = some s') :
    ∀ e ∈ l, s.rules.Authentic e ∧ ∀ x ∈ e.place, 1 ≤ x.2.2 ∧ x.2.2 ≤ s.rules.n := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u, hu, hl⟩ := applyAll_cons.1 ha
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨ad, au, -⟩ := apply_some hu
      exact ⟨au, fun x hx => ⟨(ad.1 x hx).2.2.1, (ad.1 x hx).2.2.2.1⟩⟩
    · exact (apply_keeps hu).1 ▸ ih hl e he

theorem authored [chain_prepared.Ext] : Authored := by
  intro hw H hH w h₀ E height before st r b h1 h2 h3 h4 h5 h6 h7 k hk e he x hx
  obtain ⟨c, -, run⟩ := carried hw H hH w h₀ E height before st r b h1 h2 h3 h4 h5 h6 h7
  obtain ⟨u, hu, -⟩ := block_some.1 (run.passes k hk)
  obtain ⟨au, pl⟩ := applyAll_signed hu e he
  have hr : (session H (c k)).rules = rulesOf st.val H := run_rules run hk.le
  simp only [hr] at au pl
  exact ⟨(pl x hx).1, (pl x hx).2, au x hx⟩

end Refine.ChainBoard.Proof
