import MoulinHelped.Witness.OnBytes.RunScriptKey
import MoulinHelped.Witness.Runs.Algebra
import MoulinHelped.Witness.Runs.RestCoin
import MoulinHelped.Witness.Runs.RestReady
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Witness MoulinHelped.ByteMove.Run.Script

theorem batchValues : BatchValues := fun g key v home ⟨c, hc⟩ => by
  obtain ⟨T, δ, N, κ, he, told, -⟩ := batch_coins key home
  have k : Kind (tb key) := .inr ⟨key, home, rfl⟩
  let s : State Tri := { GameState.init.2 with stored := (List.finRange Tri.n).map fun j : Sit => (j, key, v j) }
  have mem (j x) : (j, key, x) ∈ s.stored ↔ x = v j :=
    ⟨fun m => by obtain ⟨i, -, e⟩ := List.mem_map.1 m; cases e; rfl, fun e => e ▸ List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  have base : BatchBase (World.empty, (s, false)) key :=
    ⟨home, ⟨c, fun j _ x m => ((mem j x).1 m).trans (hc j)⟩, fun j _ => ⟨_, (mem j _).2 rfl⟩, by simp [World.empty]⟩
  have share (j) : (s.share (tb key) j).getD 0 = v j := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, (mem j _).2 rfl, by simp⟩ :
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have := List.find?_some hy
    obtain ⟨a, b⟩ := of_decide_eq_true this
    simp only [State.share, Task.parties, mem_univ, if_true, hy, Option.map_some, Option.getD_some]
    exact (mem j _).1 (by rw [← a, ← b]; exact List.mem_of_find?_eq_some hy)
  have hl : BatchLate g key T δ batchReplies N κ [] s 2 := batch_late_of fun n u j => by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨F, K, e, -⟩ := batchQ_shape (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j
      rw [lq_zero_of_fly g _ _ _ (fun j => batchQ (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j) e]; nofun
    · obtain ⟨A, one⟩ := load_one planned g key World.empty s base T δ N κ he
      obtain ⟨_, _, -, -, e, -⟩ := one j
      exact fun u => by cases e.symm.trans u
    · exact load_two planned g key World.empty s base T δ N κ he j
  set own := keepB T δ batchReplies univ key 4 [] (N - 1) κ s
  set q₀ := fun j => batchQ (tb key) key (D (tb key) T δ batchReplies N) (κ j).revealed j
  let B := wholeB (tb key) (earlyB (tb key) T δ batchReplies) (lateB g (tb key) own q₀)
  obtain ⟨hN, early⟩ := early_of k (B := B) he.dith he.calm he.done ⟨rfl, .inr rfl⟩ whole_early
  have eo : (fun j => Function.update (outOf (tb key) (plainOf T) (dithOf (tb key) δ) B κ j) .key (MoulinMajority.cut (2944, 1280) (v j))) = own := funext fun j => by
    rw [← entry_out k (whole_early 1 (by show 1 < 17; decide)) he.long he.done j, ← share]; rfl
  have word : ((D (tb key) T δ batchReplies N).reply 4).word = 0 := by
    have e := replies_get (tb key) (own' (tb key) T δ) batchReplies (show 3 < N by rw [hN]; show 3 < 17; decide)
    simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have eq : (fun j => some <$> openMaskedKey (tb key) j key 0 (κ j).revealed) = q₀ := by funext j; simp only [q₀, batchQ, word]
  have w (j) : Wk (Tight (tb key) j (own j)) 9 (fun p _ => ∀ q ∈ p, q.key = key) (q₀ j) 0 := wk_loading home _ _
  refine ⟨plainOf T, dithOf (tb key) δ, B, κ, fun n j => (lateAt g (tb key) univ own q₀ n j).1, lq g (tb key) univ own q₀, early, ?_,
    fun j => ⟨fun n u => (walk_at hl.calm (w j) n u).2.resolve_right fun c => by omega, ?_⟩⟩
  · erw [eo, eq]; exact late_of k hl.calm le_rfl w whole_late
  · obtain ⟨p, e⟩ := hl.ends j
    have := (walk_at hl.calm (w j) 2 le_rfl).1
    rw [e] at this
    cases this with | done u => exact ⟨p, e, u p rfl, (pool_shown g base he j e).2 0 (told j)⟩
theorem keyValues : KeyValues := keyValues_of key_values'
end MoulinHelped.ByteMove.Run
