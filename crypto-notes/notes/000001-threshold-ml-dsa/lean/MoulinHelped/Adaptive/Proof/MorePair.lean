import MoulinHelped.Adaptive.Proof.MorePairCore
/-! # A move of four rounds on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem turn_twin {r : t.move.Reply} {bd : Transcript G → Table G} (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P))
    (h : Lane g Sx Sp ω (insert j P) z n who l) (said : Said g (insert j P) z n l) (sub : z.fallen ⊆ P)
    (go : Goes (box G g) (moveAt ω (insert j P) t.move z n) l τ ((r, z₁), n₁) l₁)
    (scope : Scope Sx Sp (insert j P) zf) (last : Lane g Sx Sp ω (insert j P) zf nf whof lf)
    (keeps : Keeps g Sx j z₁ n₁ (who.next z (.move t.move) z₁) l₁ zf nf whof lf) (deal : Dealt' g P j ω ω' bd zf nf whof)
    (h' : Lane g Sx Sp ω' P z' n' who l') (sum : ∀ no, tot no = totals' nf no + owing g P zf nf lf no) (near : Near P j (now ω' n') tot z n z' n')
    (side : Abreast g P j bd zf nf z n z' n') (lag : Lag (onBlocks Sx) l l') :
    ∃ z₁' n₁' τ' l₁', Goes (box G g) (moveAt ω' P t.move z' n') l' τ' ((r, z₁'), n₁') l₁' ∧
      Near P j (now ω' n₁') tot z₁ n₁ z₁' n₁' ∧ Abreast g P j bd zf nf z₁ n₁ z₁' n₁' ∧
      Lag (onBlocks Sx) l₁ l₁' := by
  have sc₁ := scope.back keeps.onward
  obtain ⟨h₁, -, hw, mv, hb, same, mus, -, -, said₁⟩ := turn_lane fit bears subset_rfl h go sc₁
  obtain ⟨τ₂, -, T⟩ := goes_turn go
  have lag₁ : Lag (onBlocks Sx) l₁ l' := ⟨lag.bare.trans hb.symm, fun key b i q => (lag.same key b i q).trans (same key b i q).symm,
    fun key _ m => mus key (lag.mus key m)⟩
  obtain ⟨z₁', n₁', τ', l₁', T', falls, opened, hw', hs, side₁, lag₂⟩ := Pair.turn_core fit out bears h sub T h₁ (said₁ said)
    (move_neat fit h.tidy h.neat go).2 mv lag₁ scope last keeps deal h' sum near side
  obtain ⟨τ₁, -, go'⟩ := turn_goes (ω := ω') T'
  obtain ⟨h₁', -, -, mv', -⟩ := turn_lane fit bears (subset_insert j P) h' go' (sc₁.near (by rw [hw', near.w, crowds_redo, hw]) hs)
  have old : Near P j (now ω' n') tot z₁ n₁ z₁'
      { n₁' with coins := (List.range z₁.w.tables.length).map (now ω' n') } :=
    ⟨falls, opened, by rw [hw', near.w, hw], rfl, mv'.trans (near.moved.trans mv.symm), hs.trans (by congr 1; funext no i; simp only [gap, hw, mv]),
      turn_macs h.neat go near.mac⟩
  refine ⟨z₁', n₁', τ₁, l₁', go', old.shift (c := n₁'.coins) (fun k => (h₁'.drawn.shorn k).trans (h'.drawn.shorn k).symm) ?_, side₁, lag₂⟩
  rw [h₁'.coins, hw', near.w, hw]
  simp [redo]
end MoulinHelped.Adaptive.More
