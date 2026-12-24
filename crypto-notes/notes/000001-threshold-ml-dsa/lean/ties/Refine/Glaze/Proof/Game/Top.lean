import Refine.Glaze.Proof.Game.Pool
import Refine.Glaze.Proof.Game.Early
import Refine.Glaze.Proof.Game.Late
/-! # Each call, and each history, follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

theorem steps : Steps := by
  intro _ g K O ρ S G _ T i hT σ hσ s hm a y σ' ha e hs hf
  have t := hσ.took S ha e
  have hg := (hσ.stands S).good
  cases a with
  | takeCoins c =>
    exact ⟨s, by unfold Follows; rw [if_pos (.inl rfl)], hm.1, by
      rw [← (Prod.mk.inj (Option.some.inj t)).2]; exact hm.2⟩
  | retire b => exact retire_next S.shaped hT hg hm t
  | start m x => exact start_next S.shaped hT hg hm hf t
  | echo m => exact echo_next S.shaped hT hg hm t
  | toss m => exact toss_next S.shaped hT hg hm t
  | link m => exact link_next S.shaped hT hg hm t
  | check m x => exact check_next S.shaped hT hg hm t
  | settle m => exact settle_next S.shaped hT hg hm t
  | ready m => exact ready_next S.shaped hT hg hm t
  | commit m x => exact commit_next S.shaped hT hg hm t
  | reveal m x => exact reveal_next S.shaped hT hg hm t
  | score m x => exact score_next S.shaped hT hg hm hs t
  | prove m x => exact prove_next S.shaped hT hg hm t
  | answer m => exact answer_next S.shaped hT hg hm t

theorem Follows.frame {G : Game} [Kit G] {O Γ κ} {T : Table G} {i σ c y σ' s s'} (f : Follows O Γ κ T i σ c y σ' s s') : s'.1.1 = s.1.1 ∧
    ∀ id, s'.1.2.1.pools id ≠ none → s.1.2.1.pools id ≠ none ∨ poolIn (c, y) = some (str id) := by
  unfold Follows at f
  rcases ite_prop_iff_or.1 f with ⟨-, f⟩ | ⟨-, f⟩
  · exact f ▸ ⟨rfl, fun _ => .inl⟩
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, h1, h2, -⟩ := f
    exact ⟨h1, h2⟩

theorem whole : Whole := by
  intro _ g K O ρ S G _ T i s₀ hT hk h0 h σ t hn
  suffices Reached g K σ ∧ ∃ s, Played O g K T i s₀ h σ s ∧ Mirrors O (setting g) (keyOf K) i (signerOf σ) s ∧ s.1.1 = s₀.1.1 ∧
      ∀ id, s.1.2.1.pools id ≠ none → str id ∈ h.filterMap poolIn from let ⟨_, s, a, b, _⟩ := this; ⟨s, a, b⟩
  induction t with
  | new e =>
    refine ⟨.new e, s₀, .new e, ⟨hk, ?_⟩, rfl, fun id h => (h (h0 id)).elim⟩
    have := (refines g K O ρ S).1
    rw [e, Aeneas.Std.WP.spec_ok] at this
    rw [this]; nofun
  | @step h σ a y σ' _ ha e hs ih =>
    rw [List.filterMap_append, List.nodup_append] at hn
    obtain ⟨r, s, pl, hm, hp, hi⟩ := ih hn.1
    obtain ⟨s', f, hm'⟩ := steps g K O ρ S G T i hT σ r s hm a y σ' ha e (hp ▸ hs) fun id hid => by
      by_contra c
      exact hn.2.2 _ (hi id c) (str id) (by simp [hid]) rfl
    refine ⟨.step r ha e, s', .step pl e f, hm', f.frame.1.trans hp, fun id c => ?_⟩
    rw [List.filterMap_append, List.mem_append]
    exact (f.frame.2 id c).imp (hi id) fun hid => by simp [hid]

end Refine.Glaze.Play
