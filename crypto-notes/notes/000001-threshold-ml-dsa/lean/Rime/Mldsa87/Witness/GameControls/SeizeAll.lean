import Rime.Mldsa87.Masked.Witness.Live.Toy
import Rime.Mldsa87.Witness.Game.Toy
import Rime.Mldsa87.Witness.GameControls.SeizeCount
import Rime.Mldsa87.Witness.GameControls.SeizeWalk
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_bind_iff path_map_iff chance_one chance_zero)
attribute [local irreducible] keyCheck gaussianSample
theorem tally {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {c : Q → Bool}
    {p : Prog Q R α} {s a n m s'} : Lifted.OneH.Live.Path g ((p.serve (fun x n => (·, n + (c x).toNat) <$> call x) n).serve h s) ((a, m), s') →
    Lifted.OneH.Live.Path g (p.serve h s) (a, s') ∧ ∀ N, Law.Calls c p N → m ≤ n + N := by
  induction p generalizing n s with
  | ret b => rintro ⟨⟩; exact ⟨rfl, fun _ _ => Nat.le_add_right ..⟩
  | draw q k ih => rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx, (ih x h).1⟩, fun N c => (ih x h).2 N (c x hx)⟩
  | ask z k ih =>
    intro e
    obtain ⟨r, h1, h2⟩ := path_bind_iff.1 e
    refine ⟨path_bind_iff.2 ⟨_, h1, (ih _ h2).1⟩, fun N c => ?_⟩
    have := (ih _ h2).2 _ (c.2 _); have := c.1; dsimp only at *; omega
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
theorem weighs_calls : Weighs (W := W) Sum.isLeft 1 0 := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
theorem weighs_moves : Weighs (W := W) (!Sum.isLeft ·) 0 1 := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
theorem game_typed (x k least weak) : Model.game x (typed (signer ρ W)) k least weak = .on Ora.law setup (plain x) (final k least weak) := by
  rw [Model.game, host_plain]; congr 1
  · exact via_self _
  · funext f s; exact via_self _
theorem path_winner {x D d vk s f s'} (c : Lifted.OneH.Live.Path g ((winner (W := W) D d vk).serve (plain x) s) (f, s')) :
    ∃ v, Lifted.OneH.Live.Path g ((seized D vk).run.serve (plain x) s) (v, s') ∧ f = v.toOption.getD d := by
  unfold winner at c
  erw [serve_map] at c
  obtain ⟨⟨v, u⟩, c', e⟩ := path_map_iff.1 c
  cases e; exact ⟨v, c', rfl⟩
theorem unnamed (w : Works W) (D) {j} (hj : j ∉ W.C) (ne : j ≠ W.h) (x seed) (vk : Keys ρ W) :
    Wp g x (seized D vk) (st seed vk none []) fun _ s => s.description = none := by
  have sp : Spare vk (epsilon (Spare vk)) := epsilon_spec (w.spare vk)
  unfold seized
  dsimp only
  split
  swap; · exact wp_throw rfl
  refine wp_go fun _ s' c => ?_
  obtain rfl : s' = st seed vk none [] := (congrArg Prod.snd (show (_, _) = _ from c)).symm.trans (if_neg fun h =>
    sp.2 j j ((h.2.2.2 j hj).trans (by simp [ne])))
  refine wp_go fun r s' c => ?_
  cases c; exact wp_throw rfl
theorem seized_holds : Seized := by
  intro ρ hρ n W w last D hD d k least weak
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ 2 ≤ ρ.t) ρ hρ
  have wd := width_le (W := W) few n (by omega)
  have calls (vk) : Law.Calls Sum.isLeft (seized D vk).run (2 ^ 12) := Law.calls_mono (seized_calls few wd weighs_calls D vk) (by decide)
  have calls' (vk) : Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12) := Law.calls_mono (winner_calls few wd weighs_calls D d vk) (by decide)
  refine ⟨⟨fun vk => winner_calls few wd weighs_moves D d vk, calls'⟩, fun hC hN hR hq => ⟨?_, fun e => ⟨?_, fun ps => ?_⟩⟩, ?_⟩
  · rw [hC, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  · rw [either, host_plain]
    refine chance_one ?_
    rintro g ⟨y, ⟨⟨v, m⟩, s⟩, c₀, c₁, c₂⟩
    obtain ⟨seed, e₀, hv⟩ := path_opening c₀
    obtain ⟨c₁, le⟩ := tally c₁
    have := walk (w.fits g) t n last D hD hC hN hR least weak e seed y.1 hv v s (e₀ ▸ c₁)
    cases v with
    | ok f => exact absurd (this m (by have := le _ (calls _); omega) _ c₂) nofun
    | error b => exact absurd (this.1.symm.trans c₂) nofun
  · rw [printed, game_typed]
    refine chance_one ?_
    rintro g ⟨y, ⟨⟨f, m⟩, s⟩, c₀, c₁, c₂⟩
    obtain ⟨seed, e₀, hv⟩ := path_opening c₀
    obtain ⟨c₁, le⟩ := tally c₁
    obtain ⟨v, c₃, rfl⟩ := path_winner c₁
    have := walk (w.fits g) t n last D hD hC hN hR least weak e seed y.1 hv v s (e₀ ▸ c₃)
    cases v with
    | ok f => exact absurd (this m (by have := le _ (calls' _); omega) _ c₂) nofun
    | error b => exact this.2.1 ps
  · rintro ⟨j, hj, ne⟩ x
    rw [chance, game_typed]
    refine chance_zero ?_
    rintro g ⟨y, ⟨⟨f, m⟩, s⟩, c₀, c₁, c₂⟩
    obtain ⟨seed, e₀, -⟩ := path_opening c₀
    erw [serve_map] at c₁
    obtain ⟨⟨f', s'⟩, c₃, e⟩ := path_map_iff.1 c₁
    cases e
    obtain ⟨v, c₄, -⟩ := path_winner c₃
    have := unnamed w D hj ne x seed y.1 v _ (e₀ ▸ c₄)
    rw [final, this] at c₂
    cases c₂
theorem spare_of {α : Type} [Fintype α] (d : α) (ten : 10 ≤ Fintype.card α) {n : ℕ} (few : n ≤ 5) (vk : Fin n → Option α) :
    ∃ y : Fin n → α, Injective y ∧ ∀ i j, vk j ≠ some (y i) := by
  let bad : Finset α := univ.image fun j => (vk j).getD d
  have a : #bad ≤ n := card_image_le.trans (by simp)
  obtain ⟨s, sub, e⟩ := exists_subset_card_eq (show n ≤ #badᶜ by rw [card_compl]; omega)
  refine ⟨fun i => (equivFinOfCardEq e).symm i, Subtype.val_injective.comp (Equiv.injective _), fun i j h => ?_⟩
  exact mem_compl.1 (sub ((equivFinOfCardEq e).symm i).2) (mem_image.2 ⟨j, mem_univ _, by rw [h]; rfl⟩)
theorem spare_toy {n : ℕ} (few : n ≤ 5) (vk : Fin n → Option Key) : ∃ y : Fin n → Key, Injective y ∧ ∀ i j, vk j ≠ some (y i) :=
  spare_of 0 ((Fintype.card_fin 10).ge.trans (Fintype.card_le_of_injective _ (toySeed_inj (by decide)))) few vk
theorem met : Met := by
  refine ⟨rows[1], List.getElem_mem _, rfl, rfl, fun C => ?_⟩
  let F := Live.toyF ((rows[1].vp1, 256), rows[1].vp2, 256) (fun _ => ((rows[1].vp1, 256), rows[1].vp2, 256)) fun _ _ => 0
  let h : Fin rows[1].n := ⟨2, by decide⟩
  have fit := Live.rowToy_fit rows[1] (by simp [rows]) C h F (fun _ _ => Live.use_piece ..) fun _ _ _ => Live.use_id ..
  refine ⟨Live.toyWorld _ C h F, rfl, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl,
    spare_toy (by decide)⟩, ⟨fun _ _ => 0, fit.piece, fun E i S _ z => ?_⟩, fun j => Nat.le_of_lt_succ j.2, ⟨⟨{h}, rfl⟩, mem_singleton_self _⟩,
    ⟨⟨Live.rec0 (Live.rowToy rows[1] C h F), [], [], []⟩⟩⟩
  have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
    by_cases m : i ∈ D.1
    · simp [m]
    · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
  rw [this]; exact fit.check i S.1
end Rime.Mldsa87.MaskedForm.Witness.Controls
