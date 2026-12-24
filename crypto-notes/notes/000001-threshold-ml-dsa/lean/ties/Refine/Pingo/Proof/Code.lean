import Refine.Pingo.Statement.Code
import Refine.Pingo.Proof.Plays
import Refine.Pingo.Proof.Steps
/-! # The calls of the code beside the model's party -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open List (ofFn)
variable {Γ : Family}

theorem matched (W : World Γ) (ok fresh s z v k x o) (ha : W.Agree) (hs : W.Same v s z) (h : W.step ok fresh k x s = some o) :
    W.Matched ok fresh s z v k x o := by
  refine ⟨fun y hy => plays.2.1 Γ W ok fresh s z v y x ha hs hy.2.1 hy.2.2 _ (by rw [hy.1]; exact h), ?_⟩
  obtain ⟨ρ | ρ, s'⟩ := o
  · exact plays.2.2.2.1 Γ W ok fresh s z v ρ s' hs (.inl ⟨k, x, h⟩)
  · exact fun hp => plays.2.2.1 Γ W ok fresh s z v k x ρ s' ha hs hp h
theorem coins_started (W : World Γ) {v s z x r s'} (hs : W.Same v s z) (h : Signer.pooling (Signer.coins W.O) x s = some (.ok r, s')) :
    ∃ pid, z = .started pid := by
  cases s <;> first | (cases z <;> first | exact ⟨_, rfl⟩ | exact hs.elim) | cases h

theorem refused_close {f x s e s'} (h : blocking f x s = some (.error e, s')) : ∃ b, s' = close b s := by
  cases s <;> try (cases h; exact ⟨0, rfl⟩)
  rename_i u tr m
  have same : Stage.ready u tr m = close u.blocks.length (.ready u tr m) := by simp [close, List.set_eq_of_length_le]
  simp only [blocking] at h
  split_ifs at h
  · cases h; exact ⟨_, same⟩
  · cases h; exact ⟨_, same⟩
  · obtain ⟨y, -, e2⟩ := Option.map_eq_some_iff.1 h
    rcases y with _ | y <;> cases e2
    exact ⟨_, rfl⟩

theorem same_close (s : Stage) : ∃ b, s = close b s := by
  cases s <;> try exact ⟨0, rfl⟩
  rename_i u tr m
  exact ⟨u.blocks.length, by simp [close, List.set_eq_of_length_le]⟩
theorem reveal_short {K : Signer Γ} {ctx msg x s r s'} (h : blocking (fun y tr _ b => K.reveal y tr b ctx msg) x s = some (.ok r, s')) :
    ctx.length ≤ 255 := by
  cases s <;> try cases h
  simp only [blocking] at h
  split_ifs at h <;> try cases h
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 h
  by_contra c
  rw [Signer.reveal, run_bind, run_need, if_neg c] at e1
  cases e1; cases e2

theorem code_plays : CodePlays := by
  intro _ hw Γ key K S O live hS hk hm
  obtain ⟨St, h1, h2⟩ := refines hw Γ key K O live hk hm
  refine ⟨St, fun request most fresh => (h1 request most fresh).mono ?_, ?_⟩
  · rintro (r | e) (e' | ⟨⟨r', ℓ, s⟩, t⟩) ho g <;> try exact g
    obtain ⟨L, y, a1, a2, a3, a4, a5, a6, a7⟩ := plays.1 Γ K S _ _ _ r' ℓ s t hS ho
    exact ⟨L, y, a1, a3, a4, a5, g.1, a6, a2 ▸ g.2, a7⟩
  · intro W p s z v ok ℓ hK hO ha hs hz
    obtain ⟨c, d, e⟩ := h2 ℓ p s hs
    refine ⟨fun x => ?_, fun b => ⟨spec_mono (d b).1 fun _ g => ⟨g.1, g.2, (plays.2.2.2.2 Γ W s z v ha hz).2 _⟩,
      spec_mono (d b).2 fun _ g => ⟨g, plays.2.2.2.1 Γ W ok [] s z v .Refused _ hz (.inr (.inr ⟨b.val, rfl⟩))⟩⟩, e⟩
    intro m sent
    have go (fresh k c) (h : Runs c (W.step ok fresh k m s) (Gave (St ℓ))) : sent fresh k c :=
      h.mono fun _ o ho g => ⟨g, matched W ok fresh s z v k m o ha hz ho⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := c x
    rw [← hK, ← hO] at c1 c5 c7 c8
    rw [← hK] at c3 c4 c6
    refine ⟨go _ _ _ c1, go _ _ _ c3, Glaze.Runs.mono (s := W.step ok [] (.ready 0) m s) c4 fun _ o ho g =>
        ⟨g.1, g.2, matched W ok [] s z v _ m o ha hz ho⟩,
      fun f => ⟨go _ _ _ (c5 f).1, go _ _ _ (c5 f).2.1, go _ _ _ (c5 f).2.2⟩, fun a => (c6 a).mono fun _ o ho g => ⟨g, fun no => ?_, fun n set e => ⟨fun dd f => ?_, fun yes mem => ?_⟩⟩,
      go _ _ _ c7, go _ _ _ c8, c2.mono fun _ o ho g => ⟨g, ?_⟩⟩
    · obtain ⟨ρ | ρ, s'⟩ := o
      · refine plays.2.2.2.1 Γ W ok [] s z v ρ s' hz (.inr (.inr ?_))
        simp only [described, Signer.revealFor, Option.mem_def] at ho
        split_ifs at ho
        · exact refused_close ho
        all_goals cases ho; exact same_close _
      · exact absurd rfl no
    · refine matched W ok [] s z v _ m o ha hz ?_
      simp only [described, dd, eq_self, if_true, Signer.revealFor, Option.mem_def, if_pos f] at ho
      simp only [World.step, e, Option.elim]
      exact ho
    · obtain ⟨ρ | ρ, s'⟩ := o
      · cases yes
      simp only [described, Signer.revealFor, Option.mem_def] at ho
      split_ifs at ho with dd f
      rotate_left
      · cases ho
      · cases ho
      refine ⟨_, e, Finset.ext fun i => ?_, Nat.lt_succ_of_le (reveal_short ho)⟩
      rw [mem, f.2.1, List.mem_ofFn, Finset.mem_map]
      have hs : W.K.S = W.L.S.toEmbedding := ha.layout.1
      exact ⟨fun ⟨p, h⟩ => ⟨p, Finset.mem_univ _, Fin.ext (by rw [← hs]; exact h)⟩, fun ⟨p, _, h⟩ => ⟨p, by rw [← h, ← hs]; rfl⟩⟩
    · rw [← hO] at ho
      obtain ⟨ρ | ρ, s'⟩ := o
      · exact plays.2.2.2.1 Γ W ok [] s z v ρ s' hz (.inr (.inl ⟨_, ho⟩))
      · exact ⟨coins_started W hz ho, (plays.2.2.2.2 Γ W s z v ha hz).1 _ _ _ ho⟩

end Refine.Pingo
