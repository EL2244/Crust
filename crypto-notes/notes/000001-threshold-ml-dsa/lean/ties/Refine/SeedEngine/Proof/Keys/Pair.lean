import Refine.SeedEngine.Proof.Keys.Deal
/-! # Streams for steps outside the engine -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (Gives read squeeze_spec)

theorem ours_spec (b : Slice U8) (h : (bytes b.val).take 12 ≠ text "seed-engine/") : keys.ours b ⦃ r => r = false ⦄ := by
  unfold keys.ours
  dsimp only
  split
  · step as ⟨s, hs, hl⟩
    simp only [lift, bind_tc_ok]
    refine spec_mono (same_spec _ _) fun r hr => ?_
    cases r
    · rfl
    · refine absurd ?_ h
      rw [← bytes_take, ← show s.val = b.val.take 12 by simpa [List.slice] using hs, hr.1 rfl]
      decide
  · simp

@[step] theorem pair_spec (k : keys.Keys) (l : Usize) (s : String) (p : Slice (Slice U8)) (out : Slice U8) (hs : Label s)
    (ho : (text s).take 12 ≠ text "seed-engine/") (hm : k.me.val < 256) (hl : l.val < 256) (hp : l.val < k.pairs.val.length) (ne : l ≠ k.me)
    (hk : Marked k) :
    keys.Keys.pair k l (toStr s) p out ⦃ r => bytes r.val = read (tape k l.val s (joined p)) 0 out.val.length ⦄ := by
  unfold keys.Keys.pair
  step with as_bytes_spec as ⟨b, hb⟩
  step with ours_spec b (by rw [hb, toStr_text hs]; exact ho) as ⟨c, hc⟩
  subst hc
  rw [show massert (¬ (false = true)) = ok () by simp [massert], bind_tc_ok]
  step with stream_spec k l s p hs hm hl hp ne as ⟨st, h⟩
  step with squeeze_spec st out h as ⟨st', r, h0, h1, h2⟩
  exact h1
theorem ours_true (b : Slice U8) (h : (bytes b.val).take 12 = text "seed-engine/") : keys.ours b ⦃ r => r = true ⦄ := by
  have l : 12 ≤ b.val.length := by
    have := congrArg List.length h
    rw [List.length_take, show (text "seed-engine/").length = 12 by decide] at this
    simp at this; omega
  unfold keys.ours
  dsimp only
  rw [if_pos (by scalar_tac)]
  step as ⟨s, hs, hl⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (same_spec _ _) fun r hr => hr.2 (bytes_inj.1 ?_)
  rw [show s.val = b.val.take 12 by simpa [List.slice] using hs, bytes_take, h]
  decide
theorem pairs_holds : Pairs := fun k l s p out hs => ⟨fun h => by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (as_bytes_spec (toStr s))
  obtain ⟨c, e', hc⟩ := spec_imp_exists (ours_true b (by rw [hb, toStr_text hs]; exact h))
  unfold keys.Keys.pair
  simp [e, e', hc, massert], fun h => pair_spec k l s p out hs h⟩
end Refine.SeedEngine.Proof
