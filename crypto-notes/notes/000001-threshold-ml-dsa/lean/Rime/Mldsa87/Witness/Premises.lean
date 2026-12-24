import Rime.Mldsa87.Witness.Flags
import Rime.Mldsa87.Witness.PremisesStatement
open Rime.Bound Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Flags Rime.Mldsa87.MaskedForm.Model.Identity Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Ids KPlay Keyed Requests Sound Sure Toy Width above_idx accept_zero bit_ofBits check_zero cross_zero e1 e2 e3 e4 energy_zero ev_last ev_name ev_pointOf ev_step ev_verdict fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight first_mem fold_zero forged forged_exists game_wins goes1 goes2 goes3 goes4 goes5 goes_key goes_one goes_recovers goes_stage goes_starts goes_steps got0 got0_getD group0 headD_one headD_zero held0 held0_eq hide_ones hide_zero hide_zeros honest ids0 ids_pub0 image0 image_zero img_length in1 in2 in3 in4 keyCheck_zero keyPlay keyState keyed_key last_eq last_mem lead_some length_others listed0 logMgf_zero m3 mapM_eq map_const_getD masked_given mem_above mem_below mem_honest mem_led mem_others mem_parts mem_zip_map ofBits p0 parcel0 pieces_zero play1 play2 play3 play4 play5 plays_key pub0 rec0 recovered recovered_append recovered_key recovered_name recovered_recovers recovered_req recovered_starts recovered_steps recovers rowToy rowToy_fit samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret0 secret_le secret_pos sent_le shareOf_zero sig0 st st0 stage started started_append started_key started_name started_recovers started_req started_starts started_steps starts step_zero steps toyF toyH toyTable toyTable_support toyWorld two_ne use_id use_piece val val_H val_all val_bind val_check val_discard val_expand val_failure val_four val_hostSign val_ite val_keyId val_load val_map val_mapM val_mapM' val_mapM_none val_need val_one val_payload val_piece val_pure val_recover val_start val_test val_test_some val_three val_two val_unbox val_view value_zero vec_zero vk0 vs0 wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered rowToy rowToy_fit samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (byte msgOf)
open Rime.Mldsa87.Live.Sign (chal)
theorem premisedAtRows {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : Premised (W0 C h) :=
  ⟨⟨(by norm_num : 99 ≤ 2 ^ 64), (by norm_num : 99 ≤ 2 ^ 94), (by norm_num : 99 ≤ 2 ^ 68), (by norm_num : 99 ≤ 2 ^ 64)⟩,
    ⟨le_rfl, fun _ _ _ _ => by simp [toyScheme]⟩, ⟨default⟩⟩
theorem identMet : Identity.Met := by
  refine each_of fun ρ hρ C h few hh Φ g fo x => ⟨premisedAtRows C h, fun least weak => ?_⟩
  obtain ⟨y, d⟩ := encoded_zero false
  obtain ⟨o, a, c⟩ := fo.call
  let l := keyPlay C h (Fw ρ) ++ []; let p := player Φ l (out C h false y) (vk0 C h _)
  have e (i) : (layered (.inl o) p : QuantumAdversary Φ).shadow i = .ask (.inl o) fun _ => p := layered_shadow _ p i
  have z : p.Calls Sum.isLeft 0 := sender_calls _ _
  have law {Q α : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
    induction q generalizing n with
    | ret a => trivial
    | draw q f ih => exact fun b _ => ih b (k b)
    | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
  have one (i) : ((layered (.inl o) p : QuantumAdversary Φ).shadow i).Calls Sum.isLeft 1 := e i ▸ ⟨le_rfl, fun _ => z⟩
  have sends : Law.Calls (!Sum.isLeft ·) p (sent Φ l).length := by
    have back {Q α β γ : Type} {R : Q → Type} {m : Q → Bool} (f : α → β) (f' : α → γ) (q : Prog Q R α) (n) :
        Law.Calls m (f <$> q) n → Law.Calls m (f' <$> q) n := by
      induction q generalizing n with
      | ret a => exact id
      | draw q f ih => exact fun k b m => ih b _ (k b m)
      | ask x f ih => exact fun k => ⟨k.1, fun r => ih r _ (k.2 r)⟩
    exact back _ _ _ _ (script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  have run : Lifted.OneH.Live.Path g (((layered (.inl o) p : QuantumAdversary Φ).shadow (vk0 C h _)).serve (Model.host x Φ) (st0 C h _))
      (out C h false y, now (fun _ => empty) []) :=
    e _ ▸ path_bind (a := (a, st0 C h _)) (path_map c) (sender_path _ _ (vk0 C h _) (goes_host go))
  have last (n) (q : n ≤ 1) : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h false y, n) (now (fun _ => empty) [])).via Φ.text) true := by
    rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) q)
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  refine ⟨layered (.inl o) p, (sent Φ l).length,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (law z)⟩⟩,
    fun i => e i ▸ ⟨Nat.zero_le _, fun _ => sends⟩, fun i => law (one i), ⟨pos_counted 1,
      (tools.meets _ _ _ _ _).1 _ 1 fun i => law (one i)⟩, ?_, ?_⟩
  · refine chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_, last 0 (Nat.zero_le _)⟩
    rw [serve_map]; exact path_map_iff.2 ⟨_, run, rfl⟩
  · obtain ⟨n, q⟩ := tally_in (c := Sum.isLeft) run 0
    exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, last n (by simpa using (tally_out q).2 1 (one _))⟩
end Rime.Mldsa87.MaskedForm.Witness
namespace Rime.Mldsa87.MaskedForm.Witness.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Ids KPlay Keyed Requests Sound Sure Toy Width above_idx accept_zero bit_ofBits check_zero cross_zero e1 e2 e3 e4 energy_zero ev_last ev_name ev_pointOf ev_step ev_verdict fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight first_mem fold_zero forged forged_exists game_wins goes1 goes2 goes3 goes4 goes5 goes_key goes_one goes_recovers goes_stage goes_starts goes_steps got0 got0_getD group0 headD_one headD_zero held0 held0_eq hide_ones hide_zero hide_zeros honest ids0 ids_pub0 image0 image_zero img_length in1 in2 in3 in4 keyCheck_zero keyPlay keyState keyed_key last_eq last_mem lead_some length_others listed0 logMgf_zero m3 mapM_eq map_const_getD masked_given mem_above mem_below mem_honest mem_led mem_others mem_parts mem_zip_map ofBits p0 parcel0 pieces_zero play1 play2 play3 play4 play5 plays_key pub0 rec0 recovered recovered_append recovered_key recovered_name recovered_recovers recovered_req recovered_starts recovered_steps recovers rowToy rowToy_fit samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret0 secret_le secret_pos sent_le shareOf_zero sig0 st st0 stage started started_append started_key started_name started_recovers started_req started_starts started_steps starts step_zero steps toyF toyH toyTable toyTable_support toyWorld two_ne use_id use_piece val val_H val_all val_bind val_check val_discard val_expand val_failure val_four val_hostSign val_ite val_keyId val_load val_map val_mapM val_mapM' val_mapM_none val_need val_one val_payload val_piece val_pure val_recover val_start val_test val_test_some val_three val_two val_unbox val_view value_zero vec_zero vk0 vs0 wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered rowToy rowToy_fit samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
open Rime.Mldsa87.MaskedForm.Witness hiding Moves sent player Keyed Opened Answered May Lives Wins Met Claims each_of reach_pos
theorem identMet : FlagsMet := by
  refine each_of fun ρ hρ C h few hh Φ g fo st x => ⟨premisedAtRows C h, fun least weak => ?_⟩
  obtain ⟨y, d⟩ := encoded_zero false
  obtain ⟨o, a, c⟩ := fo.call
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  have won (n) (q : n ≤ 1) : 0 < (Flags.game x Φ (counts ρ) least weak).chance fun _ => .ask (.inl o) fun _ =>
      (fun _ => (out C h false y, n)) <$> script (sent Φ ((keyPlay C h (Fw ρ) ++ []).flatMap (expand none))) := by
    refine ends_after none st fo.support (fo.first _ first_path) go _
      (fun f s => (final (counts ρ) least weak f s).via Φ.text) ?_ c
    rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) q)
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  generalize (keyPlay C h (Fw ρ) ++ []).flatMap (expand none) = l at won
  let p : Prog (Φ.O ⊕ Flags.Move ρ (W0 C h)) (Flags.Replies Φ) _ := (fun _ => out C h false y) <$> script (sent Φ l)
  have e : (layered (.inl o) p : Flags.Foe Φ).shadow = fun _ => .ask (.inl o) fun _ => p := funext (layered_shadow _ p)
  have z : Law.Calls Sum.isLeft p 0 := script_quiet l _
  have one (i) : Law.Calls Sum.isLeft ((layered (.inl o) p : Flags.Foe Φ).shadow i) 1 := e ▸ ⟨le_rfl, fun _ => z⟩
  refine ⟨layered (.inl o) p, (sent Φ l).length,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ z⟩⟩,
    fun i => e ▸ ⟨Nat.zero_le _, fun _ => script_calls _ _ _⟩, one, ⟨pos_counted 1,
      (tools.meets _ _ _ _ _).1 _ 1 one⟩, ?_, ?_⟩
  · rw [Flags.chance, e, (after_call o l _).1]; exact won 0 (Nat.zero_le _)
  · rw [Flags.printed, e, (after_call o l _).2]; exact won 1 le_rfl
end Rime.Mldsa87.MaskedForm.Witness.Flags
namespace Rime.Mldsa87.MaskedForm.Model.Identity
theorem met : Met ∧ FlagsMet := ⟨Witness.identMet, Witness.Flags.identMet⟩
end Rime.Mldsa87.MaskedForm.Model.Identity
