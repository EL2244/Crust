import Refine.MoulinUnaided.Witness.Programs
import Refine.MoulinBlock.Proof.Program.Top
import Refine.MoulinBlock.Proof.Online
/-! # The premises of the claim on the program can be met -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.MoulinBlock.Engine (Form Var)

theorem spanned {k : Kind} (a b : ℕ) (σ : Var → Fp) : Spans k ((List.range (b - a)).map fun i => wordOf (σ (varAt k (a + i)))) a b σ :=
  ⟨by simp, fun v hv h1 h2 => by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, Nat.add_sub_cancel' h1, varAt_place hv]
    exact wordOf_val _⟩
/-- Replies that are all 1 pass the test, and each candidate is then good. -/
theorem leads {G : Moulin.Engine.Setup} : ∀ f n (V : View), V.k = .block → n + f = 12 → (10 < n → ∀ c, c.Uses V.k → V.sh (.good c) = 1) →
    ∃ o, Leads (steps (G := G) (placing V.k) none f n V) o ∧ ∀ c, c.Uses V.k → told o (.good c) = 1
  | 0, n, V, _, e, g => ⟨_, rfl, fun c hc => (congrFun told_outs _).trans (g (by omega) c hc)⟩
  | f + 1, n, V, hk, e, g => by
    set l := V.order (placing V.k) n
    have good (h : 10 < n + 1) (c) (hc : c.Uses V.k) : (V.hear l (List.replicate l.length 1)).sh (.good c) = 1 := by
      by_cases m : Lab.good c ∈ l
      · exact (if_pos m).trans (by rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem m), List.getElem_replicate])
      · refine (if_neg m).trans (g (lt_of_le_of_ne (by omega) fun e => m ?_) c hc)
        exact Block.Joined.Names.mem_order.2 ⟨hc, e⟩
    obtain ⟨o, a, b⟩ := leads f (n + 1) (V.hear l (List.replicate l.length 1)) hk (by omega) good
    refine ⟨o, ?_, b⟩
    rw [steps, Leads]
    refine ⟨⟨0, 0, List.replicate l.length 1⟩, by simp [l], ?_⟩
    dsimp only
    split_ifs with c
    exacts [a, absurd ⟨fun _ _ h => (nomatch h), fun e => ⟨fun c hc => .inr (good (by omega) c hc), fun e => nomatch hk.symm.trans e⟩,
      fun _ e => nomatch hk.symm.trans e⟩ c]
attribute [local irreducible] shownSlots in
theorem programsMet : ProgramsMet := by
  refine ⟨fun size => ?_, fun h cells => ?_, fun G r y => ?_⟩
  · obtain ⟨p, hp⟩ := exists_params size
    exact ⟨p, ⟨size.row.g₁, size.row.g₂, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, hp, size, hp, rfl, rfl⟩
  generalize Kind.block = k
  refine ⟨?_, ?_⟩
  · have := cts_le (k := k)
    rcases h with ⟨σ, _⟩ | _
    · obtain ⟨s, e⟩ := slice_of (l := (List.range (16384 * k.cts - 0)).map fun i => wordOf (σ (varAt k (0 + i))))
        (by rw [List.length_map, List.length_range]; omega)
      exact ⟨⟨s⟩, show Spans k s.val _ _ σ from e ▸ spanned 0 _ σ⟩
    · exact ⟨.new _, trivial⟩
  · have := cts_le (k := k); have := pairs_le (k := k)
    have few := shown_few (k := k)
    rw [shownOf, List.length_map] at few
    obtain ⟨o, eo⟩ := slice_of (l := ((shownSlots k).map fun x => cells x.1 x.2).map wordOf)
      (by rw [List.length_map, List.length_map]; omega)
    have w : Words o.val ((shownSlots k).map fun x => cells x.1 x.2) := by
      simp only [eo, Words, nats, List.map_map]; exact List.map_congr_left fun _ _ => wordOf_val _
    rcases h with ⟨σ, _⟩ | _
    · obtain ⟨s, e⟩ := slice_of (l := (List.range (16384 * (k.cts + k.pairs.length) - 16384 * k.cts)).map
        fun i => wordOf (σ (varAt k (16384 * k.cts + i)))) (by rw [List.length_map, List.length_range]; omega)
      exact ⟨s, o, w, e ▸ spanned _ _ σ⟩
    · exact ⟨o, o, w, trivial⟩
  · obtain ⟨o, a, b⟩ := leads (G := G) 8 4 (view₀ .block r 1 y) rfl rfl nofun
    rw [show rounds G r 1 y = _ from if_pos fun _ _ => ⟨IsSquare.one, one_ne_zero⟩]
    refine ⟨o, a, ?_⟩
    rw [live, List.filter_eq_self.2 fun x _ => by rw [takenBy, if_pos (b (.try x 0) rfl)]; rfl, List.length_finRange]
end Refine.MoulinBlock.Prog
