import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Transfer
import Refine.MoulinSealedBound.Keys.Proof.Says
/-! # The code gives the words and the shares of the game, and few forks lie within the budget -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem}

theorem says_of (h : StepPart) (still : StillPart) : Says := fun G α T X e A S hT y m => by
  obtain ⟨seeds, hedge, spare, St, t, r⟩ := started h hT m
  rw [Keys.outer_avg, Keys.outer_avg, lifted_eq]
  refine simulates still t _ (fun y => ?_) (fun a c u => ?_) (fun a w c u => ?_) _ _ r
  · split_ifs <;> simp
  · exact (if_pos (.inr u)).ge
  · split_ifs with v v'
    · exact le_rfl
    · refine (v' (.inl (v.elim (fun b => by rw [u.sound] at b; cases b) fun m => ?_))).elim
      rwa [u.log, funext fun i => ((t i).1 _ _ (u.desks i)).2.1] at m
    all_goals exact zero_le
theorem shown_of (h : StepPart) (still : StillPart) : Shown := fun G α T X e A hT y m => by
  obtain ⟨seeds, hedge, spare, St, t, r⟩ := started h hT m
  let I (w : World X.K G) : Prop := ∀ i, w.store i = (frame T X e seeds hedge spare i).first ∧
    ∃ u, fixed e (memory T X i (w.store i) (w.taken i)) = .pure u ∧ (Once u.1.2 → St i (w.bench i) u)
  have all (p : Prog (Call G) Call.Reply α) : ∀ w, I w → ∀ r ∈ (fixed e (p.serve (World.move T X) w)).support, I r.2 := by
    induction p with
    | ret a => intro w h r m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
    | draw q k ih => intro w h r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b w h r m
    | ask x k ih =>
      intro w h r m
      have m : r ∈ (fixed e (World.move T X x w >>= fun r => (k r.1).serve (World.move T X) r.2)).support := m
      rw [Hop.fixed_bind] at m
      obtain ⟨z, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      refine ih z.1 z.2 ?_ r m
      cases x with
      | ora | fn | spare | key => cases (PMF.mem_support_pure_iff ..).1 u; exact h
      | fall i =>
        rw [World.move] at u; split_ifs at u
        · cases (PMF.mem_support_pure_iff ..).1 u; exact h
        · rw [Hop.fixed_map] at u; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact h
      | step i run x =>
        cases (PMF.mem_support_pure_iff ..).1 u
        split_ifs with c
        swap; · exact h
        rcases q : coded T X i (w.store i) (w.bench i) x with _ | s
        · exact h
        refine fun j => ⟨(h j).1, ?_⟩
        by_cases v : j = i
        swap; · simp only [update_of_ne v]; exact (h j).2
        subst v
        obtain ⟨e₀, u, e₁, e₂⟩ := h j
        simp only [update_self]
        refine ⟨_, memory_cons still e₁ x, fun one => ?_⟩
        obtain ⟨d', a', b'⟩ := (t j).2 _ u x (e₂ (once_back (still G T X.K (spared X e) j (upBidden x) u).2.2.2.2 one)) c.1 one
        rw [← e₀, q] at a'
        cases a'; exact b'
  intro z mz i v mv one
  obtain ⟨-, u, e₁, e₂⟩ := all _ _ (fun j => ⟨r.store j, _, r.redone j, fun _ => r.desks j⟩) z mz i
  rw [e₁] at mv
  cases (PMF.mem_support_pure_iff ..).1 mv
  exact (t i).1 _ _ (e₂ one)

/-- A goal that asks less of the record on each path is reached no less often. -/
theorem game_le (o) (B : Threshold.Adversary (onBytes T K G) α) (p : Goal (layered (gear K G)) α) (P Q : α → Log (layered (gear K G)) → Prop)
    (h : ∀ y ∈ (fixed o ((modelOnBytes T K G).play ∅ B)).support, P y.1 (asRead y.2).log → Q y.1 (asRead y.2).log) :
    fixed o ((modelOnBytes T K G).game ∅ (verdict T fun a g => p a g >>= fun v => pure (v ∧ P a g.log)) B) True ≤
      fixed o ((modelOnBytes T K G).game ∅ (verdict T fun a g => p a g >>= fun v => pure (v ∧ Q a g.log)) B) True := by
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  rw [← avg_true, ← avg_true, Model.game, Model.game, Hop.fixed_bind, Hop.fixed_bind, bind', bind']
  refine Hop.avg_le_avg fun y m => ?_
  have u := h y m
  obtain ⟨a, c⟩ := y
  dsimp only
  rw [Hop.fixed_map, Hop.fixed_map, Hop.avg_map, Hop.avg_map, Hop.via_bind, Hop.via_bind, Hop.fixed_bind, Hop.fixed_bind, bind', bind']
  refine Hop.avg_le_avg fun b _ => (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  dsimp only [Function.comp]
  split_ifs with v v'
  · exact le_rfl
  · exact (v' (v.imp_left fun z => ⟨z.1, u z.2⟩)).elim
  all_goals exact zero_le
theorem borne_of (h : StepPart) (still : StillPart) (b : Making.Borne) : AdaptiveMoves.Borne := fun G T K r c hT few =>
  ⟨fun A => upper_le K r _ _ fun d e => (play_le (X := tablesOf K r d) h still hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Forked w c ∧ Capped w) A e).trans
      (game_le _ _ (fun (f : Claim) g => (layered (gear K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) (fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Forked w c ∧ Capped w)
        (fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Capped w) fun y m u => ⟨u.1, u.2.1, b G T K _ c _ _ hT.fit few y m u.2.2.1, u.2.2.2⟩),
    fun A => upper_le K r _ _ fun d e => (play_le (X := tablesOf K r d) h still hT (reads_found fun w => Forked w c ∧ Capped w) A e).trans
      (game_le _ _ found (fun _ w => Forked w c ∧ Capped w) (fun _ w => Budget w ∧ Capped w) fun y m u => ⟨b G T K _ c _ _ hT.fit few y m u.1, u.2⟩)⟩
end Refine.MoulinSealedBound.AdaptiveMoves
