import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Programs.All
import MoulinHelped.Adaptive.Static.Proof.Redraw.All
import MoulinHelped.Adaptive.Static.Proof.TopEngineAll
/-! # The draws at first commits may be taken back -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α : Type} {ρ : Task G → Plan} {U : Above G}

theorem swaps_back {X : Scene G} (h : X.Swaps) (K : Draw G → Prop) (Φ : (Party G → OutputShares) → ℝ≥0∞)
    (hK : ∀ ω ω', K ω → X.Same ω ω' → K ω') (hΦ : ∀ e e', (∀ j ∈ X.d.task.enters, Kin X.d.task j (e j) (e' j)) → Φ e = Φ e') (one : ∀ o, Φ o ≤ 1) :
    ∑' ω, drawLaw ω * (if K ω ∧ X.Sound ω then avg (X.anew ω) (fun v => Φ (X.takes ω v)) else 0) ≤
      ∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then Φ (X.takes ω 0) else 0 := by
  have rest := h K (fun o => 1 - Φ o) hK fun e e' k => by rw [hΦ e e' k]
  have whole (f f' : Draw G → ℝ≥0∞) (e : ∀ ω, f ω + f' ω = 1) : (∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then f ω else 0) +
      (∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then f' ω else 0) = ∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then 1 else 0 := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun ω => ?_
    split_ifs
    · rw [← mul_add, e]
    · simp
  have l := whole (fun ω => Φ (X.takes ω 0)) (fun ω => 1 - Φ (X.takes ω 0)) fun ω => add_tsub_cancel_of_le (one _)
  have r := whole (fun ω => avg (X.anew ω) fun v => Φ (X.takes ω v)) (fun ω => avg (X.anew ω) fun v => 1 - Φ (X.takes ω v)) fun ω => by
    rw [← Up.mean_add]
    exact (congrArg _ (funext fun v => add_tsub_cancel_of_le (one _))).trans (avg_const ..)
  have fin : (∑' ω, drawLaw ω * if K ω ∧ X.Sound ω then (1 : ℝ≥0∞) else 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun ω => by split_ifs <;> simp).trans (drawLaw (G := G)).tsum_coe.le)
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (r ▸ le_add_self)) ?_
  rw [r, ← l]
  exact add_le_add le_rfl rest
theorem pass_ge (swaps : ∀ X : Scene G, X.Ended ∨ X.Packed → X.Swaps) (bridges : Bridges) (afters : Afters) (pay : Pay U α) (hG : G.Ok)
    (hρ : Fitting ρ) (hU : U.Ok pay) (most : ∀ a s, pay a s ≤ 1) (k : ℕ) (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ)
    (h : AtPass k x w) : atPass ρ k pay (firstOf ρ U (k + 1)) x g w s ≤ atPass ρ k pay (firstOf ρ U k) x g w s := by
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
  simpa only [lt_irrefl, if_false, avg_pure₀, Nat.lt_succ_self, if_true] using swaps_back (swaps X ended) _ Φ same kin fun o =>
    (avg_le_avg fun z _ => val_le_falls (fun _ => 1) (fun a (z : World G × U.σ) => most a z.2) (fun _ _ => (avg_const ..).le) _ _).trans (avg_const ..).le


theorem redraw_back (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) (hG : G.Ok) (hρ : Fitting ρ) (hU : U.Ok pay)
    (most : ∀ a s, pay a s ≤ 1) (k : ℕ) :
    worth ρ (mode' ρ U true (·.redraw ρ) (k + 1)) pay A s ≤ worth ρ (mode' ρ U true (·.redraw ρ) k) pay A s := by
  have e := early_of keeps G α ρ U pay A s hG hρ hU true (·.redraw ρ)
  have swaps (X : Scene G) (h : X.Ended ∨ X.Packed) : X.Swaps := by
    rcases h with h | h
    swap
    · exact swapsPack G X h
    by_cases hn : X.d.task.receivers = ∅
    · obtain ⟨y, hy⟩ := shapes G X hG h hn
      exact swapsRun shifts padsMove G X y hG h hn hy
    · exact swapsHand shifts padsMove G X hG h hn
  rw [show worth ρ _ pay A s = _ from e (k + 1) k, show worth ρ _ pay A s = _ from e k k]
  refine posterior keeps G α ρ U pay k (firstOf ρ U (k + 1)) (firstOf ρ U k) hG hρ hU (mode'_local ρ (redraw_local ρ) _ _)
    (mode'_local ρ (redraw_local ρ) _ _) (fun w a κ hi => ?_)
    (fun ω w s A h dead => ((afters keeps passed G α ρ U pay k hG hρ hU).1 _ s A ω h ((put_dead ..).2 dead)).ge)
    (fun x g w s h _ => pass_ge swaps (bridges keeps passed) (afters keeps passed) pay hG hρ hU most k x g w s h) A s
  have t : (∃ m ∈ w.index a.transcript, m < k) ↔ ∃ m ∈ w.index a.transcript, m < k + 1 :=
    exists_congr fun m => and_congr_right fun h => by
      have : m ≠ k := fun t => hi (t ▸ h)
      omega
  simp only [firstOf, mode', t]
theorem worth_ideal_le (programs : ProgramLaws) (keeps : Keeps) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (U : Above G)
    (k : ℕ) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worth Task.plan (mode' Task.plan U true World.ideal k) pay A s ≤
      worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay A s := by
  obtain ⟨h0, h1, h2⟩ := keeps G Task.plan hG hρ
  set μR := mode' Task.plan U true (·.redraw Task.plan) k
  set μI := mode' Task.plan U true World.ideal k
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane Task.plan) : step Task.plan μI x z = step Task.plan μR x z := by
    have e : μI = { μR with firstCommit := μI.firstCommit } := rfl
    unfold step
    rw [e, answer_eq h1 μR μI.firstCommit (fun w a κ g => (first_eq programs hG U k g).symm) hz x]
  unfold worth
  refine val_le_rel (fun (z z' : World G × U.σ) => z = z' ∧ z.1.Sane Task.plan) (fun a z z' e => by rw [e.1]) (fun x z z' F F' e hF => ?_) A
    (World.empty, s) (World.empty, s) ⟨rfl, h0⟩
  obtain ⟨rfl, hz⟩ := e
  rw [same x z hz]
  refine avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, ?_⟩
  exact h1 x z.1 (r.1, r.2.1) hz (h2 U μR x z r hr)

theorem back : Back := fun G α U pay B s hG hU most => by
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have down (k : ℕ) : worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay B s ≤
      worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) 0) pay B s := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (redraw_back pay B s hG hρ hU most k).trans ih
  have e : mode' Task.plan U true World.ideal 0 = mode' Task.plan U true (·.redraw Task.plan) 0 := by
    unfold mode'
    congr 1
    funext w a κ
    simp only [Nat.not_lt_zero, and_false, exists_false, if_false]
  rw [e]
  exact (worth_ideal_le programs keeps hG hρ U G.maxRuns pay B s).trans (down _)
end MoulinHelped.Adaptive
