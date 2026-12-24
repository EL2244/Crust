import MoulinMajority.Model.ShortChallenge
import MoulinMajority.Proof.Combined.WatchShort
import MoulinMajority.Proof.KeyOnly.Top
open Common Shared.Gauss MoulinMajority.Clean MoulinMajority.KeyOnly
noncomputable section
namespace MoulinMajority.ShortChallenge
open Classical Finset Shared.Games Moulin.Proof Common
open Common (Gains Game)
open Common.Hop (Seen logger tools)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem watched_le {ε : ℝ} (hε : Seldom ε) (last : Win → State G → Box.X Bool) (hl : ∀ o s, Law.Calls (fun _ => true) (last o s) 1024)
    (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    (watched last).chance A ≤ (game last).chance A + max 0 (v.search 1 (1024 * (M + 2)) ε) := by
  obtain ⟨I, i0, hI⟩ := host_real_spends (G := G) (c := fun _ => true)
  have k := tools.collides _ _ _ _ (game last) Move.isOra (fun _ => true) A
  have prof : (game last).Profile Move.isOra (fun _ => false) fun _ => 1 := fun x s hx => by
    cases x with
    | online y =>
      cases y with
      | ora z => exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | _ => cases hx
    | _ => cases hx
  have own := (tools.owns _ _ _ _ _ _ _ _ (game last) Move.isOra (onSide fun _ => true) A M hM).1 I 1024
    ⟨fun _ => i0, fun x s _ hs => spends_lower (hI x s hs), fun o s _ => Share.calls_lower _ (hl o s.2)⟩
  refine le_trans ?_ (add_le_add k.1.le ((k.2 v 1 _ prof hv).2 Short ε hε.1 (fun z _ => ?_) own))
  · exact Share.on_split _ _ _ (fun a (s : GameState G × Seen Box.Ora.Ans) =>
      (Hop.raise ((game last).last a s.1)).serve (logger fun _ => true) s.2) A _ _ _ fun r e => by
        rcases @of_decide_eq_true _ (_) e with e | e
        exacts [.inl (@decide_eq_true _ (_) e), .inr (@decide_eq_true _ (_) e)]
  · cases z with
    | h y => exact hε.2 y
    | _ => exact (MeasureTheory.OuterMeasure.empty _).trans_le zero_le
theorem wins_of {ε s e e' : ℝ} (hε : Seldom ε) {A : Adversary G Win} {v : Gains} {M : ℕ} (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) (hs : max 0 (v.search 1 (1024 * (M + 2)) ε) ≤ s) (a : Clean.Wins G A e')
    (b : KeyOnly.Wins G A e e') : Wins G A s e e' :=
  have w (last) (hl) := (watched_le hε last hl A v M hv hM).trans (add_le_add le_rfl hs)
  have c (all m o) (s : State G) : Law.Calls (fun _ => true) (KeyOnly.stock all m o s) 1024 := Law.calls_map.2 (calls_verdict m o s)
  ⟨⟨(w _ (calls_verdict true)).trans (add_le_add a.1 le_rfl), (w _ (calls_verdict false)).trans (add_le_add a.2 le_rfl)⟩,
    fun all => ⟨(w _ (c all true)).trans (add_le_add (b all).1 le_rfl), (w _ (c all false)).trans (add_le_add (b all).2 le_rfl)⟩⟩
theorem claims : Claims := by
  refine ⟨fun ε hε => ⟨fun G M n A ok hs hn hA hM => ?_, fun G M n d h A ok hs hn hA hM => ?_⟩, by positivity, fun _ => OnBytes.short_rare⟩
  · refine wins_of hε ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM (max_le ?_ (le_of_eq ?_)) (Clean.againstClassical G M n A ok hs hn hA hM)
      (KeyOnly.againstClassical G M n A ok hs hn hA hM)
    · exact mul_nonneg (by positivity) hε.1
    · simp only [Gains.counted]; push_cast; ring
  · exact wins_of hε ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM (max_le (sq_nonneg _) le_rfl)
      (Clean.againstQuantum G M n d h A ok hs hn hA hM) (KeyOnly.againstQuantum G M n d h A ok hs hn hA hM)
end MoulinMajority.ShortChallenge
