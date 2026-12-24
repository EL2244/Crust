import Pingo.Game.Inner.Nonces.Waiting
import Common.Tools.Prog

/-! # Pingo: no call reads an attempt that waits -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common Ledger Order
variable {Γ : Family} {P : Idx Γ → Prop} {α : Type} {key : KeyOnly.Public} {part : Parts Γ} {C : Finset (Party Γ)} {T : Tapes Γ}
  {pick : Dig → Serial → Serial → Option Challenge} {l : Ledger Γ}

theorem Blind.pass {p : St Γ → Common.P α} (h : ∀ s f, p (s.mix P f) = p s) : Blind P fun s => (·, s) <$> p s := fun s f => by
  simp only [h, Functor.map_map]
theorem Blind.base (x : Inner Γ) : Blind P (base C key part l x) := fun s f => by
  simp only [Game.base, Functor.map_map]; rfl
theorem Blind.parts (vw j p) : Blind P (parts C 14 l vw j p) := fun s f => by
  unfold Game.parts
  rcases (l.scene vw).bind fun x => (l.place x.ct).map (x, ·) with _ | ⟨x, pid, b, L⟩
  · rfl
  · simp only [Option.elim_some]
    change (if l.Closes C L vw j p ∧ x.Clears s.tapes L C then _ else _) = _
    split_ifs <;> simp only [map_bind, map_pure, Functor.map_map] <;> rfl
theorem Blind.responds (vw j) (h : ∀ x ∈ l.scene vw, ∀ y ∈ l.place x.ct, ¬ P (y.1, y.2.1, x.k, j)) :
    Blind P (responds part 14 l vw j) := fun s f => by
  unfold Game.responds
  rcases e : (l.scene vw).bind fun x => (l.place x.ct).map (x, ·) with _ | ⟨x, pid, b, L⟩
  · rfl
  · obtain ⟨x', hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    simp only [Option.elim_some, Functor.map_map, St.nonce, St.late_mix (h _ hx _ hy), Nat.reduceLT, if_false]
    rfl
theorem Blind.scores (pid b k j c) (h : ¬ P (pid, b, k, j)) (h' : ∀ p, l.scored pid b k p ≠ none → ¬ P (pid, b, k, p)) :
    Blind P (scores C part 14 l pid b k j c) := fun s f => by
  unfold Game.scores
  rw [St.late_mix h]
  rcases (l.layout pid).bind fun L => (s.late pid b k j).map (L, ·) with _ | ⟨L, a⟩
  · rfl
  · simp only [Option.elim_some, map_bind, Nat.reduceLT, if_false, St.keep_mix h]
    refine bind_congr fun ⟨v, u⟩ => ?_
    split_ifs with all
    · simp only [map_bind, map_pure]
      refine bind_congr fun E => ?_
      rw [Finset.sum_congr rfl fun p hp => by
        rw [St.late_mix (if e : p = j then e ▸ h else h' p (all p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2 e))]]
      rfl
    · simp only [Functor.map_map]
theorem Blind.opens (ct j last) (h : ∀ y ∈ l.place ct, ∀ k, ¬ P (y.1, y.2.1, k, j)) :
    Blind P (opens key part 13 l ct j last) := fun s f => by
  unfold Game.opens
  rcases e : l.place ct with _ | ⟨pid, b, L⟩
  · rfl
  · simp only [Option.elim_some, Nat.reduceLT, if_true, if_false, pure_bind, map_bind, map_pure, St.nonce, St.late_mix (h _ e _)]
    cases last <;> rfl
end Pingo.Game
