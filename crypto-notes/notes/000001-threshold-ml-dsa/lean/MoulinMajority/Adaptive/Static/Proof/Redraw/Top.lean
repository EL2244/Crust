-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.Top`.
import MoulinMajority.Adaptive.Static.Proof.Redraw.After
import MoulinMajority.Adaptive.Static.Proof.Redraw.Law
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α : Type} {ρ : Task G → Plan} {U : Above G}

theorem Kin.same (t : Task G) (j : Party G) (o : OutputShares) : Kin t j o o := by
  unfold Kin; split_ifs <;> simp
theorem avg_bind₁ {A B : Type} (p : PMF A) (f : A → PMF B) (g : B → ℝ≥0∞) : avg (p.bind f) g = avg p fun a => avg (f a) g :=
  avg_bind₀ p f g
theorem pass_le (swaps : ∀ X : Scene G, X.Ended ∨ X.Packed → X.Swaps) (bridges : Bridges) (afters : Afters) (pay : Pay U α) (hG : G.Ok)
    (hρ : Fitting ρ) (hU : U.Ok pay) (k : ℕ) (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ)
    (h : AtPass k x w) : atPass ρ k pay (firstOf ρ U k) x g w s ≤ atPass ρ k pay (firstOf ρ U (k + 1)) x g w s := by
  obtain ⟨c, r, p, rfl⟩ : ∃ c r p, x = .reply c r p := let ⟨c, r, p, _, _, e, _⟩ := h; ⟨c, r, p, e⟩
  by_cases some : ∃ ω, w.Explains ρ k ω
  swap
  · exact le_of_eq (tsum_congr fun ω => by rw [if_neg fun e => some ⟨ω, e⟩, if_neg fun e => some ⟨ω, e⟩])
  obtain ⟨w₁, a, I, X, no, of, run, index, kept, dg, rid, new, seat, ended, same, all⟩ := bridges G ρ w k c r p hG hρ h some
  obtain ⟨-, lost, passed⟩ := afters G α ρ U pay k hG hρ hU
  obtain ⟨ω₀, h₀⟩ := some
  let e (o : OutputShares) : Entry G := ⟨a.party, X.d.afterCommit, no, of, X.κ.revealed, o⟩
  let Φ (o : Party G → OutputShares) : ℝ≥0∞ := avg (U.enter (e (o a.party)) s) fun z =>
    valOn ρ k pay (firstOf ρ U k) ω₀ (g z.1) ((w₁.put k ω₀).add I (fun j => o j - X.takes ω₀ 0 j), z.2)
  have back (o : Party G → OutputShares) (j) : X.takes ω₀ (fun j => o j - X.takes ω₀ 0 j) j = o j := by
    simp only [Scene.takes, carried, Pi.zero_apply]; abel
  have after (ω ω' v v' n n' A s') (hω : w.Explains ρ k ω) (hω' : w.Explains ρ k ω') (hn : n ∈ ({k, k + 1} : Set ℕ))
      (hn' : n' ∈ ({k, k + 1} : Set ℕ)) (kin : ∀ j ∈ X.d.task.enters, Kin X.d.task j (X.takes ω v j) (X.takes ω' v' j)) :
      valOn ρ k pay (firstOf ρ U n) ω A ((w₁.put k ω).add I v, s') =
        valOn ρ k pay (firstOf ρ U n') ω' A ((w₁.put k ω').add I v', s') :=
    passed w₁ s' A ω ω' a X.κ I v v' n n' run index kept (dg ▸ rid) new ((all ω hω).1 v) hn hn' (by
      rw [dg, (all ω hω).2.1, (all ω' hω').2.1]; exact kin)
  have kin (o o' : Party G → OutputShares) (hk : ∀ j ∈ X.d.task.enters, Kin X.d.task j (o j) (o' j)) : Φ o = Φ o' := by
    simp only [Φ]
    rw [show U.enter (e (o a.party)) s = U.enter (e (o' a.party)) s from
      hU.kin (e (o a.party)) _ s ((Later.kin_after ..).2 (hk _ seat))]
    exact congrArg _ (funext fun z => after _ _ _ _ _ _ _ _ h₀ h₀ (.inl rfl) (.inl rfl) fun j hj => by
      rw [back, back]; exact hk j hj)
  have one (n) (hn : n ∈ ({k, k + 1} : Set ℕ)) : atPass ρ k pay (firstOf ρ U n) (.reply c r p) g w s =
      ∑' ω, drawLaw ω * if w.Explains ρ k ω ∧ X.Sound ω then
        avg (if k < n then X.anew ω else pure 0) (fun v => Φ (X.takes ω v)) else 0 := by
    refine tsum_congr fun ω => congrArg _ ?_
    by_cases hω : w.Explains ρ k ω
    swap
    · rw [if_neg hω, if_neg fun t => hω t.1]
    rw [if_pos hω, (all ω hω).2.2 U s n, avg_bind₁]
    by_cases hs : X.Sound ω
    · rw [if_pos hs, if_pos (And.intro hω hs), avg_map₀]
      refine congrArg _ (funext fun v => ?_)
      rw [avg_map₀]
      exact congrArg _ (funext fun z => after _ _ _ _ _ _ _ _ hω h₀ hn (.inl rfl) fun j _ => by
        rw [back]; exact Kin.same ..)
    · rw [if_neg hs, if_neg fun t => hs t.2, avg_pure₀, avg_map₀]
      refine le_antisymm ((avg_le_avg fun z hz => ?_).trans (avg_const _ 0).le) zero_le
      exact (lost _ _ _ _ _ (hU.lost.2.2.1 _ _ (hU.lost.1 s) z hz)).le
  rw [one k (.inl rfl), one (k + 1) (.inr rfl)]
  simpa only [lt_irrefl, if_false, avg_pure₀, Nat.lt_succ_self, if_true] using swaps X ended _ Φ same kin

theorem redraws_of (early : Early') (post : Posterior) (shapes : Shapes) (run : SwapsRun) (hand : SwapsHand)
    (pack : SwapsPack) (bridges : Bridges) (afters : Afters) : Redraws := by
  intro G α ρ U pay A s hG hρ hU k
  have e := early G α ρ U pay A s hG hρ hU true (·.redraw ρ)
  have swaps (X : Scene G) (h : X.Ended ∨ X.Packed) : X.Swaps := by
    rcases h with h | h
    swap
    · exact pack G X h
    by_cases hn : X.d.task.receivers = ∅
    · obtain ⟨y, hy⟩ := shapes G X hG h hn
      exact run G X y hG h hn hy
    · exact hand G X hG h hn
  show worth .. ≤ worth ..
  rw [show worth ρ _ pay A s = _ from e k k, show worth ρ _ pay A s = _ from e (k + 1) k]
  refine post G α ρ U pay k (firstOf ρ U k) (firstOf ρ U (k + 1)) hG hρ hU (mode'_local ρ (redraw_local ρ) _ _)
    (mode'_local ρ (redraw_local ρ) _ _) (fun w a κ hi => ?_)
    (fun ω w s A h dead => ((afters G α ρ U pay k hG hρ hU).1 _ s A ω h ((put_dead ..).2 dead)).le)
    (fun x g w s h _ => pass_le swaps bridges afters pay hG hρ hU k x g w s h) A s
  have t : (∃ m ∈ w.index a.transcript, m < k) ↔ ∃ m ∈ w.index a.transcript, m < k + 1 :=
    exists_congr fun m => and_congr_right fun h => by
      have : m ≠ k := fun t => hi (t ▸ h)
      omega
  simp only [firstOf, mode', t]
end MoulinMajority.Adaptive
