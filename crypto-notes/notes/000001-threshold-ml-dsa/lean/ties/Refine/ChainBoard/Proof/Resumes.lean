import Refine.ChainBoard.Proof.Boards
import Refine.ChainBoard.Proof.FormStored
import Refine.ChainBoard.Proof.FormWrite
/-! # A stored board takes the same step -/
noncomputable section
namespace Refine.ChainBoard.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Spec Rust
variable [chain_prepared.Ext]

theorem reads (hw : Wide) {H} (hH : CallsAre H) (b : board.Board) (setup)
    (hb : ∀ c ∈ b.session, Formed c ∧ setup = some c.setup) (hs : ∀ st ∈ setup, SetUp st.val) :
    form.Board.to_bytes b ⦃ v => form.Board.from_bytes v.slice setup = .ok (some (stored b)) ⦄ ∧
    ∀ (w h : U64) last opens r, (∀ st ∈ opens, SetUp st.val) → h.val + w.val < 2 ^ 64 →
      (∀ c ∈ b.session, c.since.val + w.val < 2 ^ 64) →
      board.Board.step (stored b) w h last opens r = board.Board.step b w h last opens r := by
  obtain ⟨g, _ | c⟩ := b
  · refine ⟨spec_mono (board_to_bytes hw H _ (by simp)) fun v hv => ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (board_from_bytes hw H v.slice setup hs)
    rw [eo, (ho ⟨g, none⟩).2 ⟨[], hv, .inr rfl⟩]; rfl
  obtain ⟨fc, rfl⟩ := hb c rfl
  have fb : ∀ x ∈ (⟨g, some c⟩ : board.Board).session, Formed x := by rintro _ ⟨⟩; exact fc
  have fa : Formed { c with closed := none } := ⟨fc.1, fc.2.1, fc.2.2.1, nofun⟩
  obtain ⟨e1, e2⟩ := rooms.2.2.2.2 (boardOf H ⟨g, some c⟩)
  refine ⟨spec_mono (board_to_bytes hw H _ fb) fun v hv => ?_, fun w h last opens r h1 h2 h3 => ?_⟩
  · obtain ⟨o, eo, ho⟩ := spec_imp_exists (board_from_bytes hw H v.slice _ hs)
    rw [eo, (ho (stored ⟨g, some c⟩)).2 ⟨rfl, fa, rfl, hv.trans e1.symm⟩]
  obtain ⟨x, ex, x1, x2⟩ := spec_imp_exists ((boards_claim hw H hH (stored ⟨g, some c⟩) (by rintro _ ⟨⟩; exact fa)).2
    w h last opens r h1 h2 (by rintro _ ⟨⟩; exact h3 c rfl))
  obtain ⟨y, ey, y1, y2⟩ := spec_imp_exists ((boards_claim hw H hH _ fb).2 w h last opens r h1 h2 h3)
  rw [ex, ey]
  replace x1 := x1.trans ((congrFun (congrFun (congrFun (congrFun (congrFun e2 _) _) _) _) _).trans y1.symm)
  congr 1
  rcases x with _ | ⟨x0, x⟩ <;> rcases y with _ | ⟨y0, y⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at x1 ⊢
  obtain ⟨g1, g2⟩ := Board.mk.inj (Option.some.inj x1)
  have : x0 = y0 := congrArg board.Record.next (binding.2.1 (a₁ := { r with next := x0 }) (a₂ := { r with next := y0 })
    (by simp only [record, g1]))
  subst this
  rcases x with _ | x <;> rcases y with _ | y <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at g2 ⊢
  obtain ⟨p1, p2⟩ := x2 _ rfl x rfl
  obtain ⟨q1, q2⟩ := y2 _ rfl y rfl
  rw [binding.2.2.2 H x y p1 q1 (Option.some.inj (p2.trans q2.symm)) (Option.some.inj g2)]

theorem resumes : Resumes := by
  refine fun hw H hH => ⟨reads hw hH, ?_⟩
  intro w h₀ E height before st r a b hb hst hE hh first kept next room
  have same : ∀ k < E, ∀ c, (b k).session = some c → Formed c → c.setup = st → c.since.val ≤ h₀ + k →
      board.Board.step (b k) w (height (k + 1)) false none (r (k + 1)) = .ok (some (b (k + 1))) := by
    intro k hk c e fc sc hs
    rcases kept k hk with h | ⟨v, ev, er⟩
    · rw [← h]; exact next k hk
    · obtain ⟨R1, R⟩ := reads hw hH (b k) (some st) (by rw [e]; rintro _ ⟨⟩; exact ⟨fc, by rw [sc]⟩) (by rintro _ ⟨⟩; exact hst)
      rw [ev, spec_ok, er, Result.ok.injEq, Option.some.injEq] at R1
      rw [← R w (height (k + 1)) false none (r (k + 1)) (by simp) (by rw [hh _ (by omega)]; omega)
        (by rw [e]; rintro _ ⟨⟩; omega), ← R1]
      exact next k hk
  have all : ∀ k ≤ E, ∃ c, (b k).session = some c ∧ Formed c ∧ c.setup = st ∧ c.since.val ≤ h₀ + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have := (boards_claim hw H hH before (fun c k => (hb c k).1)).2 w (height 0) false (some st) (r 0) (by rintro _ ⟨⟩; exact hst)
        (by rw [hh 0 (by omega)]; omega) fun c k => by have := (hb c k).2; omega
      rw [first, spec_ok] at this
      obtain ⟨e, f⟩ := this
      simp only [Board.step, Bool.false_eq_true, if_false, Option.map_some, Option.some_or] at e
      rw [if_pos (by by_contra n; rw [if_neg n] at e; cases e)] at e
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e.symm
      obtain ⟨c, k1, k2⟩ := Option.map_eq_some_iff.1 (congrArg Board.session e).symm
      obtain ⟨g1, g2⟩ := f _ rfl c k1
      refine ⟨c, k1, g1, by simpa using g2, ?_⟩
      have := congrArg Session.since k2
      rw [hh 0 (by omega)] at this
      exact le_of_eq this
    | succ k ih =>
      intro hk
      obtain ⟨c, e, hc, sc, hs⟩ := ih (by omega)
      have := (boards_claim hw H hH (b k) (by rw [e]; rintro _ ⟨⟩; exact hc)).2 w (height (k + 1)) false none (r (k + 1)) (by simp)
        (by rw [hh _ (by omega)]; omega) (by rw [e]; rintro _ ⟨⟩; omega)
      rw [same k (by omega) c e hc sc hs, spec_ok] at this
      obtain ⟨e', f⟩ := this
      simp only [Board.step, Bool.false_eq_true, if_false, Option.map_some, Option.map_none, Option.none_or, boardOf, e,
        hh _ (show k + 1 ≤ E by omega), Option.map_map] at e'
      split_ifs at e'
      obtain ⟨s, k0, e'⟩ := Option.map_eq_some_iff.1 e'.symm
      obtain ⟨c', k1, k2⟩ := Option.map_eq_some_iff.1 (congrArg Board.session e').symm
      obtain ⟨g1, g2⟩ := f _ rfl c' k1
      have : c'.since.val = c.since.val ∨ c'.since.val = h₀ + (k + 1) := block_since (k2 ▸ k0)
      exact ⟨c', k1, g1, by simpa [e, sc] using g2, by omega⟩
  refine carried hw H hH w h₀ E height before st r b hb hst hE hh first (fun k hk => ?_) room
  obtain ⟨c, e, hc, sc, hs⟩ := all k hk.le
  exact same k hk c e hc sc hs

end Refine.ChainBoard.Proof
