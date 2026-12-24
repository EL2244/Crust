import RobustTables.Proof.Chain.Over.Basic
import RobustTables.Proof.Batches.Over.Cover.Pass

/-! # A pass on a true reply keeps the relation of the batches -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Listing
open Batch.Over.Cover
variable {ε : ℝ} {X : Rules F C C'} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p} {j : p.Party} {b : Name} {K : Finset Name} {m : Mine F}
variable (J : Joined Y E X ε) (T : Rel X g key c υ ω (s, e) (k, G, W, V)) (go : Goes s.front j b K) (all : Made s j K)
  (off : ∀ y, (∀ a ∈ Y.firm.attempts b, y ≠ some (.attempt a)) → m y = s.mine j y)
  (inn : ∀ a ∈ Y.firm.attempts b, .attempt a ∈ s.has j → m (some (.attempt a)) = { s.mine j (some (.attempt a)) with
    second := fun i _ => lifted (update ((s.fixed.getD 0).1 a) C' (g.hidden a)) (V.nonces a).reply i j })
include J T go all off inn
theorem fronts_true : Fronts X g key { s with front := Cover.passed s.front j b K, mine := update s.mine j m } e.2 (Cover.passed G j b K) V := by
  have t : Fronts X g key s e.2 G V := T.fronts
  refine ⟨congrArg (fun u : Name → Option (Finset Name) => update u b (some K)) t.chosen, t.summed, t.spoiled, fun j' b' => ?_, fun j' b' K' a st ch ha => ?_,
    fun j' b' st => ?_, ⟨fun h => ?_, t.dealer.2⟩, t.named, fun j' y hy => ?_⟩
  · dsimp only
    rw [passed_stage, passed_stage]
    split_ifs
    · simp
    · exact t.stage j' b'
  · dsimp only at st ch ⊢
    rw [passed_stage] at st
    rw [passed_chosen] at ch
    by_cases u : b' = b
    · subst u
      rw [update_self] at ch
      obtain rfl : K = K' := Option.some.inj ch
      split_ifs at st with d
      · exact d.1 ▸ all a ha
      · obtain ⟨K₀, h₀⟩ := Option.ne_none_iff_exists'.1 (t.chose j' b' st)
        exact t.audits j' b' K₀ a st h₀ (go.2.2 K₀ h₀ ▸ ha)
    · rw [if_neg fun d => u d.2] at st
      rw [update_of_ne u] at ch
      exact t.audits j' b' K' a st ch ha
  · dsimp only at st ⊢
    rw [passed_chosen]
    by_cases u : b' = b
    · subst u; simp
    · rw [passed_stage, if_neg fun d => u d.2] at st
      rw [update_of_ne u]; exact t.chose j' b' st
  · obtain ⟨n, hn, km⟩ := t.dealer.1 h
    refine ⟨n, hn, fun j' => ?_⟩
    dsimp only
    by_cases u : j' = j
    · subst u; rw [update_self, off none fun _ _ d => by cases d]; exact km _
    · rw [update_of_ne u]; exact km _
  obtain ⟨hj, hk, s₁, s₂, n, hn, M, rest⟩ := t.has j' y hy
  refine ⟨hj, hk, ?_, ?_, n, hn, ?_⟩
  · dsimp only; rw [passed_stage]; split_ifs; exacts [nofun, s₁]
  · dsimp only; rw [passed_stage]; split_ifs; exacts [nofun, s₂]
  dsimp only
  by_cases u : j' = j ∧ ∃ a ∈ Y.firm.attempts b, y = .attempt a
  · obtain ⟨rfl, a, ha, rfl⟩ := u
    rw [update_self, inn a ha hy]
    refine ⟨M, fun a' d => ?_⟩
    obtain rfl := Item.attempt.inj d
    refine ⟨fun _ i => ?_, (rest a rfl).2⟩
    obtain ⟨rid, o, i', B, d', z, -, -, -, -, nm, -⟩ := t.named _ n hn
    rw [nm, ← (nonce_facts T hy).2.1]
    exact lifted_fill J.frame (V.nonces a) _ (nonce_facts T hy).1 i j'
  · have same : update s.mine j m j' (some y) = s.mine j' (some y) := by
      by_cases d : j' = j
      · subst d; rw [update_self, off _ fun a ha d => u ⟨rfl, a, ha, Option.some.inj d⟩]
      · rw [update_of_ne d]
    rw [same]
    refine ⟨M, fun a d => ⟨fun h => (rest a d).1 (h.imp_left fun h => ?_), (rest a d).2⟩⟩
    subst d
    rwa [passed_stage, if_neg fun q : j' = j ∧ Y.batch (.attempt a) = b => u ⟨q.1, a, (mem_attempts J).2 q.2, rfl⟩] at h
/-- The relation after the pass. -/
theorem rel_true : Rel X g key c υ ω ({ s with front := s.front.note ∅ (.pass j b K), mine := update s.mine j m }, e)
    (k.note (.pass j b K), G.note ∅ (.pass j b K), W, V) := by
  rw [note_yes go, Copy.note, note_yes ((goes_copy T).2 go), note_yes ((goes_game T).2 go)]
  have a : Copied s k := T.copied
  have n : Noted X υ s e.2 := T.noted
  have t : Stocked X key υ ω s e.2 k W.desk V := T.stocked
  have d : Desks s G W V := T.desks
  exact ⟨T.linked, T.sim, T.sound, T.twin,
    ⟨a.fixed, a.salts, a.runs, a.has, a.takers, a.under, a.leaf, a.set,
      congrArg (fun u : p.Party → Name → Firm.Stage => update u j (update (u j) b .passed)) a.stage,
      congrArg (fun u : Name → Option (Finset Name) => update u b (some K)) a.chosen, a.keyed, a.key, a.leaves⟩,
    ⟨n.salts, n.fixed, n.known, n.runs, n.has, n.takers⟩, ⟨t.made, t.recorded, t.values⟩, fronts_true J T go all off inn,
    ⟨d.held, d.all, d.shifts, d.named, d.marks, d.lists⟩⟩
end Listing

end RobustTables.Chain.Onto
