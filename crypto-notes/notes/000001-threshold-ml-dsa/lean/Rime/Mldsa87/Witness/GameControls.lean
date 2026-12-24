import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Witness.Game.Run
import Rime.Mldsa87.Witness.GameControls.NeverAll
import Rime.Mldsa87.Witness.GameControls.SeizeAll
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Witness
open Rime.Live hiding Fair Flat Ids KPlay Keyed Requests Sound Sure Toy Width above_idx accept_zero bit_ofBits check_zero cross_zero e1 e2 e3 e4 energy_zero ev_last ev_name ev_pointOf ev_step ev_verdict fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight first_mem fold_zero forged forged_exists game_wins goes1 goes2 goes3 goes4 goes5 goes_key goes_one goes_recovers goes_stage goes_starts goes_steps got0 got0_getD group0 headD_one headD_zero held0 held0_eq hide_ones hide_zero hide_zeros honest ids0 ids_pub0 image0 image_zero img_length in1 in2 in3 in4 keyCheck_zero keyPlay keyState keyed_key last_eq last_mem lead_some length_others listed0 logMgf_zero m3 mapM_eq map_const_getD masked_given mem_above mem_below mem_honest mem_led mem_others mem_parts mem_zip_map ofBits p0 parcel0 pieces_zero play1 play2 play3 play4 play5 plays_key pub0 rec0 recovered recovered_append recovered_key recovered_name recovered_recovers recovered_req recovered_starts recovered_steps recovers rowToy rowToy_fit samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret0 secret_le secret_pos sent_le shareOf_zero sig0 st st0 stage started started_append started_key started_name started_recovers started_req started_starts started_steps starts step_zero steps toyF toyH toyTable toyTable_support toyWorld two_ne use_id use_piece val val_H val_all val_bind val_check val_discard val_expand val_failure val_four val_hostSign val_ite val_keyId val_load val_map val_mapM val_mapM' val_mapM_none val_need val_one val_payload val_piece val_pure val_recover val_start val_test val_test_some val_three val_two val_unbox val_view value_zero vec_zero vk0 vs0 wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered rowToy rowToy_fit samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Shared.Games.Roster.Core.Wit (path_iff)
open Rime.Live.Sign (byte msgOf)
open Rime.Mldsa87.Live.Sign (chal)
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
theorem u_ne : u 1 ≠ u 0 := fun e => by simpa [u, B.take, B.slice] using congrFun e 0
theorem key_counts (m hd) : let l := (keyPlay C h (Fw ρ)).reverse
    handed l m hd = 0 ∧ commits l m hd = 0 ∧ reveals l m hd = 0 ∧ signs l m hd = 0 := by
  simp only [handed, commits, reveals, signs, List.countP_eq_zero, decide_eq_true_eq, List.mem_reverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ a (rfl | ⟨_, _, _, _, rfl⟩) <;> exact key_bare a
  · rintro _ a ⟨_, _, rfl⟩; exact key_bare a
  · rintro _ a ⟨_, _, _, _, _, _, rfl⟩; exact key_bare a
  · rintro _ a ⟨_, _, rfl⟩; exact key_bare a
theorem mem_run {l : Moves ρ (W0 C h)} {m y o} : ⟨.request m y, o⟩ ∈ (keyPlay C h (Fw ρ) ++ l).reverse ↔ ⟨.request m y, o⟩ ∈ l := by
  simp [key_bare]
theorem challenge_path (b w) : Lifted.OneH.Live.Path (τ0 C h) (challenge (mu b ++ w1Encode w)) (chal Live.fine (byte b)) := by
  show sampleInBall (Live.Sign.hash (take 64 (Live.Sign.hash (mu b ++ w1Encode w)))) = _
  rw [Live.Sign.hash_point, Live.Sign.take_const 64 (by decide)]; rfl
theorem twice_path {Φ : Face (signer ρ (W0 C h))} {g} (fo : Follows Φ (τ0 C h) g) (hρ : Rowed ρ) {K L l m}
    (a : handed l m (u 0) = 1) (b : 2 ≤ signs l m (u 0)) (c : ∀ m' v salt o, ⟨.request m' (.commit v salt), o⟩ ∈ l → salt = 0)
    (d : ∀ m' v sd o, ⟨.request m' (.sign v sd), o⟩ ∈ l → m' = m ∧ v = u 0) (e : ∀ b, (0, h, .answer 0 (pts ρ b)) ∈ L) :
    Lifted.OneH.Live.Path g ((Twice (mu false ++ w1Encode 0, mu true ++ w1Encode 0) (now K L) l).via Φ.text) True := by
  have p (b) : (0, mu b ++ w1Encode 0) ∈ pts ρ b := List.mem_map.2 ⟨⟨0, hρ.pos⟩, List.mem_finRange _, rfl⟩
  simp only [Twice, via_bind]
  exact path_bind (fo.challenge _ _ (plain_point _ _) (challenge_path false 0)) (path_bind (fo.challenge _ _ (plain_point _ _)
    (challenge_path true 0)) (eq_true ⟨Live.Sign.chal_ne, m, _, 0, a, b, c, d, _, _, _, _, _, _, 0, e false, e true, p _, p _⟩))
theorem breaks : Breaks := each_of fun ρ hρ C h few hh Φ g fo x => by
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ {h}) (n := ρ.t) (by simpa using (hρ.fit C h).one)
    (by have := (hρ.fit C h).le; simpa using this)
  let S : SignerSet (setting ρ (W0 C h)) := ⟨D, d⟩
  have m : h ∈ S.1 := s (mem_singleton_self h)
  have z : ∀ j ∈ S.1, u ((0 : Fin ρ.n → Seed) j) = (0 : Fin ρ.n → Dig) j := fun _ _ => take_zero ..
  obtain ⟨k₀, k₁, k₂, k₃⟩ := key_counts (C := C) (h := h) (at' C h) (u 0)
  have c₀ (l : Moves ρ (W0 C h)) (y b) := (counts_cons l (at' C h) (u 0) y b).1
  have c₂ (l : Moves ρ (W0 C h)) (y b) := (counts_cons l (at' C h) (u 0) y b).2.2.1
  have c₃ (l : Moves ρ (W0 C h)) (y b) := (counts_cons l (at' C h) (u 0) y b).2.2.2
  have ne := u_ne; have ne' := u_ne.symm
  refine ⟨⟨_, _, watched_pos hρ fo _ (go_act hh (step_offer _ h _ 0) (go_act hh (step_commit _ h hρ (f := 0) 1 (by simp))
      (go_act hh (step_reveal _ h (f := 0) false 0 (by simp) m fun _ => rfl) (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := false) 0 (by simp) z)
      (go_act hh (step_commit _ h hρ (f := 0) 1 (by simp [Rules.all, ne'])) (go_act hh (step_reveal _ h (f := 0) true 0 (by simp) m fun _ => rfl)
      (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := true) 0 (by simp) z) (.nil _)))))))) (twice_path fo hρ (m := at' C h) ?_ ?_ ?_ ?_ ?_)⟩,
    ⟨_, _, watched_pos hρ fo _ (go_act hh (step_offer _ h _ 0) (go_act hh (step_commit _ h hρ (f := 0) 1 (by simp))
      (go_act hh (step_reveal _ h (f := 0) false 0 (by simp) m fun _ => rfl) (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := false) 0 (by simp) z)
      (go_act hh (step_reveal _ h (f := 0) true 0 (by simp [Rules.all]) m fun _ => rfl)
      (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := true) 0 (by simp) z) (.nil _))))))) (twice_path fo hρ (m := at' C h) ?_ ?_ ?_ ?_ ?_)⟩,
    ⟨_, watched_pos hρ fo _ (go_act hh (step_offer _ h _ 0) (go_act hh (step_commit _ h hρ (f := 0) 1 (by simp))
      (go_act hh (step_reveal _ h (f := 0) false 0 (by simp) m fun _ => rfl) (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := false) 0 (by simp) z)
      (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := false) 0 (by simp) z) (.nil _)))))) (eq_true ⟨at' C h, u 0, ?_, ?_, 0, fun _ => some 0, ⟨0, hρ.pos⟩, ?_, rfl⟩)⟩,
    _, watched_pos hρ fo _ (go_act hh (step_offer _ h _ 0) (go_act hh (step_commit _ h hρ (f := 0) 1 (by simp))
      (go_act hh (step_reveal _ h (f := 0) false (fun _ => u 1) (by simp) m nofun) (go_act hh (step_sign _ h hρ (f := 0) (S := S) (b := false) 1 (by simp) fun _ _ => rfl)
      (.nil _))))) (eq_true ⟨at' C h, _, _, u 0, S, fun _ => u 1, 0, [], msgOf false, 0, proc0 hh, ?_, ?_, 1, fun _ => some 0, ⟨0, hρ.pos⟩, ?_, rfl,
        b_one (by decide)⟩)⟩
  all_goals first
    | simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Act.move, offers,
        Witness.commits, Witness.reveals, Witness.signs, c₀, c₂, c₃, k₀, k₂, k₃, adds]; simp [ne']; done
    | intro b; cases b <;> simp [Act.notes, offers, Witness.commits, Witness.reveals, Witness.signs]; done
    | rw [mem_run]; simp [Act.move, offers, Witness.commits, Witness.reveals, Witness.signs]; done
    | intro _ _ _ _ a; rw [mem_run] at a; simp only [Act.move, offers, Witness.commits, Witness.reveals, Witness.signs, List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with a | a | a | a | a | a | a <;> cases a <;> first | rfl | exact ⟨rfl, rfl⟩
    | intro _ _ _ _ a; rw [mem_run] at a; simp only [Act.move, offers, Witness.commits, Witness.reveals, Witness.signs, List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with a | a | a | a | a | a <;> cases a <;> first | rfl | exact ⟨rfl, rfl⟩
    | intro _ _ a; rw [mem_run] at a; simp only [Act.move, offers, Witness.commits, Witness.reveals, Witness.signs, List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with a | a | a | a <;> cases a; exact fun e => ne' ((take_zero 64 48).trans e)
theorem claims : Claims := ⟨copies, single, listed, breaks, seized_holds, met⟩
end Rime.Mldsa87.MaskedForm.Witness.Controls
