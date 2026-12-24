import MoulinMajority.Sealed.OnBytes.Proof.SecretSight
import MoulinMajority.Sealed.OnBytes.Proof.Joined
import MoulinMajority.Sealed.OnBytes.Proof.CoreTop
/-! # Keys and shares: the five steps that read the output, and the claims -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (mine Room Shares)
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X Finds)
variable {G : Setup} {V : Type} {D : Form G V}

theorem sighted_ends (o : (z : Ora) → z.Ans) (a : Guess) (w : Core.Both D) (m) (J : w.Static m) (x y) :
    fixed o (sighted a w.S) true ≤ fixed o (KeyOnly.stock true true (naming D a (x, y, pubs w.z) w.B) w.z.2) true := by
  obtain ⟨keep, ek⟩ := J.keep
  have pub : w.B.log.pub.1 = w.S.recs.map (·.2.1) := by rw [J.pub, J.kept, List.map_map]; rfl
  have at' {no y} (h : w.S.recs[no]? = some y) : w.z.2.stored[placeIn w.B.log.pub.1 (pubs w.z) no]? = some y := by
    rw [pub, ek]; rw [ek] at h; exact place_at h
  cases a with
  | key no x =>
    simp only [sighted, J.log, pub, List.getElem?_map]
    cases h : w.S.recs[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some y =>
      simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, at' h, Option.elim, Option.map, KeyOnly.Counts, decide_true, Bool.and_true]
      exact pure_le (·.1)
  | modP no x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun ⟨⟨y, h, u⟩, _⟩ => ⟨y, at' h, u⟩
  | modQ no x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun ⟨⟨y, h, u⟩, _⟩ => ⟨y, at' h, u⟩
theorem secret_ends (hG : G.Ok) {n₀ M₀ S₀ M A} (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (exposure D A) sighted (naming D) (KeyOnly.stock true true) A :=
  ⟨sighted_opens A, guarded_by _ A, Core.books_by sighted_lost (fun o a w m J _ _ => sighted_ends o a w m J.static _ _) Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM,
    Naming.names_by G _, game_by _ _ A⟩
theorem secret_holds : Secret := fun G V D n₀ M₀ S₀ n M pre A ⟨ok, room, s, c⟩ a m => by
  intro _
  have k := secretCounted G V D n₀ M₀ S₀ n M A ok room a m
  refine (add_of_near (near_by (eight Core.toBooks) ok room (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m
    (secret_ends ok room m)) (chance_nonneg ..)).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (KeyOnly.againstClassical G _ _ _ ok s c k.1 k.2 true).1.trans (bound_once (e := fixedPoint (n + n₀ + own G M) (moves M₀ M)) _ pre (e0 _ _))
theorem secretQuantum : SecretQuantum := fun G V D n₀ M₀ S₀ n d k M pre A f caps m => by
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  exact near_up (near_by (eight Core.toBooks) f.1 f.2.1 (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) hv m (secret_ends f.1 f.2.1 m)) le_rfl
    (add_le_add ((wins_on_mu f hv m).trans (bound_once _ pre (sq_nonneg _))) le_rfl)
theorem secretUnder : SecretUnder := fun G V D n₀ M₀ S₀ n d k m M pre A f hv hM => by
  intro N v c
  exact near_up (near_by (eight Core.toBooks) f.1 f.2.1 (mono_relayed n d k m) (collide_relayed _ _ _ _ _ (by positivity)) hv hM (secret_ends f.1 f.2.1 hM)) le_rfl
    (add_le_add ((wins_relayed (naming D) f hv hM true).1.trans (bound_once _ pre (sq_nonneg _))) le_rfl)
end MoulinMajority.Sealed.OnBytes
