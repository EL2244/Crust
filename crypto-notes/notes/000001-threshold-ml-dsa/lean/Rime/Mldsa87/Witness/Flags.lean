import Rime.Mldsa87.Proof.Flags.Tie
import Rime.Mldsa87.Proof.Game.Face
import Rime.Mldsa87.Witness.FlagsStatement
import Rime.Mldsa87.Witness.Game
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Flags Rime.Mldsa87.MaskedForm.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Ids KPlay Keyed Requests Sound Sure Toy Width above_idx accept_zero bit_ofBits check_zero cross_zero e1 e2 e3 e4 energy_zero ev_last ev_name ev_pointOf ev_step ev_verdict fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight first_mem fold_zero forged forged_exists game_wins goes1 goes2 goes3 goes4 goes5 goes_key goes_one goes_recovers goes_stage goes_starts goes_steps got0 got0_getD group0 headD_one headD_zero held0 held0_eq hide_ones hide_zero hide_zeros honest ids0 ids_pub0 image0 image_zero img_length in1 in2 in3 in4 keyCheck_zero keyPlay keyState keyed_key last_eq last_mem lead_some length_others listed0 logMgf_zero m3 mapM_eq map_const_getD masked_given mem_above mem_below mem_honest mem_led mem_others mem_parts mem_zip_map ofBits p0 parcel0 pieces_zero play1 play2 play3 play4 play5 plays_key pub0 rec0 recovered recovered_append recovered_key recovered_name recovered_recovers recovered_req recovered_starts recovered_steps recovers rowToy rowToy_fit samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret0 secret_le secret_pos sent_le shareOf_zero sig0 st st0 stage started started_append started_key started_name started_recovers started_req started_starts started_steps starts step_zero steps toyF toyH toyTable toyTable_support toyWorld two_ne use_id use_piece val val_H val_all val_bind val_check val_discard val_expand val_failure val_four val_hostSign val_ite val_keyId val_load val_map val_mapM val_mapM' val_mapM_none val_need val_one val_payload val_piece val_pure val_recover val_start val_test val_test_some val_three val_two val_unbox val_view value_zero vec_zero vk0 vs0 wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered rowToy rowToy_fit samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
open Rime.Mldsa87.MaskedForm.Witness hiding Moves sent player Keyed Opened Answered May Lives Wins Met Claims each_of reach_pos
open Rime.Live.Sign (byte msgOf)
variable {ρ : Row} {x : Tests}

section
variable {W : World ρ.n} (ask : Option (Fin ρ.K))
def expand : ((y : Model.Move ρ W) × y.Reply) → Moves ρ W
  | ⟨.name p, r⟩ => [⟨.name p, r⟩] | ⟨.start j, r⟩ => [⟨.start j, r⟩] | ⟨.deliver m y, r⟩ => [⟨.deliver m y, r⟩]
  | ⟨.recover j y, r⟩ => [⟨.recover j y, r⟩] | ⟨.ack j y, r⟩ => [⟨.ack j y, r⟩]
  | ⟨.request m .offer, r⟩ => [⟨.request m .offer, r⟩]
  | ⟨.request m (.commit hd salt), r⟩ => [⟨.request m (.commit hd salt), r⟩]
  | ⟨.request m (.reveal hd S cms sum ctx msg), r⟩ => [⟨.request m (.reveal hd S cms sum ctx msg), r⟩]
  | ⟨.request m (.sign hd sd), none⟩ => [⟨.request m (.sign hd sd), none⟩]
  | ⟨.request m (.sign hd sd), some z⟩ => ⟨.request m (.sign hd sd), some fun k => (z k).isSome⟩ ::
      ask.elim [] fun k => [⟨.request m (.respond hd fun j => j = k), some fun j => if decide (j = k) then z j else none⟩]
variable {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} {α β : Type}
theorem path_lifted {t l t'} (e : Goes g (fun m s => (Controls.answer .all x m s).via Φ.text) t l t') :
    ∀ (φ : Live.Play (Flags.Replies Φ) → β) s, ∃ s', Lifted.OneH.Live.Path g (((φ <$> script (sent Φ (l.flatMap (expand ask)))).serve
      (Flags.served Φ.Rep α) s).serve (Model.host x Φ) t) ((φ (sent Φ (l.flatMap (expand ask))), s'), t') := by
  induction e with
  | nil t => exact fun φ s => ⟨s, rfl⟩
  | @cons t t₁ t' y r l m _ ih =>
    intro φ s
    rw [copies] at m
    have one (c : (y : Φ.O ⊕ Flags.Move ρ W) × Flags.Replies Φ y) (s) : ∃ s', Lifted.OneH.Live.Path g (((φ <$> (c :: ·) <$> script (sent Φ (l.flatMap (expand ask)))).serve
        (Flags.served Φ.Rep α) s).serve (Model.host x Φ) t₁) ((φ (c :: sent Φ (l.flatMap (expand ask))), s'), t') := by
      rw [Bound.map_map]; exact ih _ s
    rcases y with p | j | ⟨n, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨n, _ | _ | _ | ⟨hd, sd⟩⟩
    rotate_right
    · rcases r with _ | z
      · exact (one _ s).imp fun _ p => path_bind (a := (none, t₁)) (path_iff.2 m) p
      rcases ask with _ | k
      · exact (one _ _).imp fun _ p => path_bind (a := (some z, t₁)) (path_iff.2 m) p
      · have few : #{j | decide (j = k)} ≤ 4 := by simp [filter_eq']
        obtain ⟨s', p⟩ := ih (fun r => φ (⟨.inr (.request n (.sign hd sd)), some fun k => (z k).isSome⟩ ::
          ⟨.inr (.request n (.respond hd fun j => j = k)), some fun j => if decide (j = k) then z j else none⟩ :: r))
          (update (update s (n, hd) (some z)) (n, hd) none)
        refine ⟨s', path_bind (a := (some z, t₁)) (path_iff.2 m) ?_⟩
        show Lifted.OneH.Live.Path g (((φ <$> (_ :: ·) <$> (fun l => ⟨.inr (.request n (.respond hd fun j => j = k)),
          (update s (n, hd) (some z) (n, hd)).bind fun z => if #{j | decide (j = k)} ≤ 4 then
            some fun j => if decide (j = k) then z j else none else none⟩ :: l) <$> script _).serve _ _).serve _ _) _
        rw [Bound.map_map, Bound.map_map, update_self, Option.bind_some, if_pos few]
        exact p
    all_goals exact (one _ s).imp fun _ p => path_bind (a := (r, t₁)) (path_iff.2 m) p
theorem tally_script (l : Moves ρ W) : ∀ (φ : Live.Play (Flags.Replies Φ) → β) (n : ℕ),
    (φ <$> script (sent Φ l)).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n = (fun r => (φ r, n)) <$> script (sent Φ l) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons c l ih =>
    refine fun φ n => congrArg (Prog.ask _) (funext fun r => ?_)
    show (φ <$> (_ :: ·) <$> script (sent Φ l)).serve _ n = (fun r => (φ r, n)) <$> (_ :: ·) <$> script (sent Φ l)
    rw [Bound.map_map, Bound.map_map, ih]
theorem tallied_player (l : Moves ρ W) (f : Output ρ W) : Flags.tallied (player Φ l f) = fun _ =>
    (fun r => (if r = sent Φ l then f else { f with ctx := .replicate 256 0 }, 0)) <$> script (sent Φ l) :=
  funext fun _ => tally_script l _ 0
section
variable (st : Φ.Steady) (full : ∀ z, g z ∈ (Φ.ν z).support) {vk t l t'} (first : Lifted.OneH.Live.Path g (setup.via Φ.text) (vk, t))
  (e : Goes g (fun m s => (Controls.answer .all x m s).via Φ.text) t l t') (φ : Live.Play (Flags.Replies Φ) → α)
  (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (won : Lifted.OneH.Live.Path g (last (φ (sent Φ (l.flatMap (expand ask)))) t') true)
include st full first e won
theorem ends : 0 < (Game.on Φ.ν (opening.via Φ.text) (Flags.host x Φ) fun f s => last f s.base).chance
    fun _ => φ <$> script (sent Φ (l.flatMap (expand ask))) := by
  rw [tie ρ _ Φ x _ last _ st]
  obtain ⟨s', p⟩ := path_lifted (α := α) ask e φ fun _ => none
  refine chance_pos full ⟨_, (_, _), first, ?_, won⟩
  rw [lifted, run_lift, Model.Hosted.serve_bind]
  exact path_bind p rfl
theorem ends_after {o a} (c : Lifted.OneH.Live.Path g (Φ.shown o) a) : 0 < (Game.on Φ.ν (opening.via Φ.text) (Flags.host x Φ) fun f s => last f s.base).chance
    fun _ => .ask (.inl o) fun _ => φ <$> script (sent Φ (l.flatMap (expand ask))) := by
  rw [tie ρ _ Φ x _ last _ st]
  obtain ⟨s', p⟩ := path_lifted (α := α) ask e φ fun _ => none
  refine chance_pos full ⟨_, (_, _), first, ?_, won⟩
  rw [lifted, run_lift, Model.Hosted.serve_bind]
  exact path_bind (path_bind (a := (a, t)) (path_map c) p) rfl
end
theorem after_call (o : Φ.O) (l : Moves ρ W) (f : Output ρ W) :
    (fun _ => (·, 0) <$> (.ask (.inl o) fun _ => (fun _ => f) <$> script (sent Φ l)) : Flags.Player Φ (Output ρ W × ℕ)) =
      (fun _ => .ask (.inl o) fun _ => (fun _ => (f, 0)) <$> script (sent Φ l)) ∧
    Flags.tallied (fun _ => .ask (.inl o) fun _ => (fun _ => f) <$> script (sent Φ l) : Flags.Player Φ (Output ρ W)) =
      fun _ => .ask (.inl o) fun _ => (fun _ => (f, 1)) <$> script (sent Φ l) :=
  ⟨funext fun _ => congrArg _ (funext fun _ => Bound.map_map ..), funext fun _ => congrArg _ (funext fun _ => tally_script l _ 1)⟩
theorem script_quiet (l : Moves ρ W) (f : α) : Law.Calls Sum.isLeft ((fun _ => f) <$> script (sent Φ l)) 0 := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    refine ⟨le_rfl, fun r => ?_⟩
    show Law.Calls _ ((fun _ => f) <$> (_ :: ·) <$> script (sent Φ l)) _
    rw [Bound.map_map]; exact ih
variable {ask} {l : Witness.Moves ρ W} {s : Model.State ρ W}
theorem mem_expand {c c'} (h : c ∈ l) (e : c' ∈ expand ask c) : c' ∈ l.flatMap (expand ask) := List.mem_flatMap.2 ⟨c, h, e⟩
theorem keyed {r} (h : Witness.Keyed l s r) : Keyed (l.flatMap (expand ask)) s r := fun i hi =>
  let ⟨⟨m, rp, a, b⟩, c⟩ := h i hi
  ⟨⟨m, rp, a, mem_expand b List.mem_cons_self⟩, mem_expand c List.mem_cons_self⟩
theorem opened_of {g S ctx msg} {P P' : Fin ρ.n → ℕ → Dig → Prop} (h : Witness.Opened l s g S ctx msg P)
    (e : ∀ j m hd, P j m hd → P' j m hd) : Opened (l.flatMap (expand ask)) s g S ctx msg P' :=
  let ⟨cms, sw, h⟩ := h
  ⟨cms, sw, fun j a b => let ⟨m, p, hd, salt, hd', sd, u, v, o, c, r, q⟩ := h j a b
    ⟨m, p, hd, salt, hd', sd, u, v, mem_expand o List.mem_cons_self, mem_expand c List.mem_cons_self,
      mem_expand r List.mem_cons_self, e _ _ _ q⟩⟩
theorem raised {g S ctx msg k z} (h : Witness.Answered l s g S ctx msg k z) :
    Opened (l.flatMap (expand ask)) s g S ctx msg fun _ => Raised (l.flatMap (expand ask)) k :=
  opened_of h fun _ _ _ ⟨sds, _, a, b⟩ => ⟨sds, _, mem_expand a List.mem_cons_self, by simp [b]⟩
theorem answered {g S ctx msg k z} (h : Witness.Answered l s g S ctx msg k z) :
    Answered (l.flatMap (expand (some k))) s g S ctx msg k z :=
  opened_of h fun _ _ _ ⟨sds, _, a, b⟩ => ⟨⟨sds, _, mem_expand a List.mem_cons_self, by simp [b]⟩, _, _,
    mem_expand a (List.mem_cons_of_mem _ List.mem_cons_self), by simp, by simp [b]⟩
theorem unasked (m hd want r) : ⟨.request m (.respond hd want), r⟩ ∉ l.flatMap (expand none) := fun h => by
  obtain ⟨⟨y, o⟩, -, e⟩ := List.mem_flatMap.1 h
  rcases y with p | j | ⟨n, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨n, _ | _ | _ | _⟩ <;> (try rcases o with _ | o) <;> simp [expand] at e
theorem unsigned_of (h : ∀ m hd sds r, ⟨.request m (.sign hd sds), r⟩ ∉ l) (m hd sds r) :
    ⟨.request m (.sign hd sds), r⟩ ∉ l.flatMap (expand ask) := fun u => by
  obtain ⟨⟨y, o⟩, a, e⟩ := List.mem_flatMap.1 u
  rcases y with p | j | ⟨n, y⟩ | ⟨j, y⟩ | ⟨j, y⟩ | ⟨n, _ | _ | _ | _⟩ <;> first | exact h _ _ _ _ a | simp [expand] at e
end

variable {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
theorem reach_pos (hρ : Rowed ρ) {Φ : Face (signer ρ (W0 C h))} {g : (z : Φ.Z) → Φ.V z} (fo : Follows Φ (τ0 C h) g) (st : Φ.Steady)
    (ask) {l K L least} {E : Event ρ (W0 C h)} {b y z η} (e : Go .all x (keyState C h _) l (now K L))
    (d : Strong.sigDecode y = some ⟨List.replicate 64 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) (hE : E (now K L) (group0 C h _) (out C h b y) (mu b ++ w1Encode (hinted η)))
    (w : Within (counts ρ) least (now K L)) :
    0 < reach x Φ (counts ρ) least E (player Φ ((keyPlay C h _ ++ l).flatMap (expand ask)) (out C h b y)) := by
  obtain ⟨a, t⟩ := face_goes hρ fo e
  rw [reach, tallied_player]
  refine ends ask st fo.support (fo.first _ first_path) a _ (fun f s => (tested (counts ρ) least E f s).via Φ.text) ?_
  rw [if_pos rfl]
  exact t _ _ _ _ _ plain_zero (tested_path d s hE w (Nat.zero_le _))
theorem each_of {P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop} (e : ∀ ρ, Rowed ρ → ∀ C h, #C < ρ.t → h ∉ C →
    ∀ (Φ : Face (signer ρ (W0 C h))) g, Follows Φ (τ0 C h) g → Φ.Steady → ∀ x, P ρ _ Φ x) : Each P := fun ρ m C h few hh => by
  obtain ⟨W, a, b, c, d, f, u, ⟨w, hw⟩, p⟩ := Witness.each_of (P := fun ρ W Φ x => Φ.Steady → P ρ W Φ x)
    (fun ρ hρ C h few hh Φ g fo x st => e ρ hρ C h few hh Φ g fo st x) ρ m C h few hh
  have s := steadies ρ W
  exact ⟨W, a, b, c, d, f, u, ⟨⟨w.suite, "rime/flags-87/", w.vk, w.ek, w.ct, w.attempts⟩, ⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩,
    hw.2.1, rfl, rfl⟩, fun x => p.1 x s.1, fun w hw whole x => p.2 w (Whole.Wired.flags hw) whole x (s.2 w (Whole.Wired.flags hw) whole)⟩

theorem same : Same := fun _ _ _ _ _ _ _ _ => by simp only [Flags.printed, Flags.game, reach, final_eq]
theorem lives : Lives := each_of fun ρ hρ C h few hh Φ g fo st x S least => by
  obtain ⟨-, K, -, go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded_shift false
  exact ⟨_, _, reach_pos hρ fo st (some ⟨0, hρ.pos⟩) go d shift_small ⟨keyed (keyed_key rfl),
    ⟨_, 0, 0, _, answered (is_answered S _), d, by simp⟩, is_bound S few,
    by rw [released S few hρ, hinted_none]; simp⟩ (within_bound S hh least false).2⟩
theorem flagged : Flagged := each_of fun ρ hρ C h few hh Φ g fo st x S least => by
  obtain ⟨-, K, -, go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded_shift false
  exact ⟨_, _, reach_pos hρ fo st none go d shift_small ⟨keyed (keyed_key rfl),
    ⟨⟨0, hρ.pos⟩, raised (is_answered S _)⟩, unasked, is_bound S few,
    by rw [released S few hρ, hinted_none]; simp⟩ (within_bound S hh least false).2⟩
theorem wins : Wins := each_of fun ρ hρ C h few hh Φ g fo st x S => by
  obtain ⟨K', K, go', go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded_zero true
  obtain ⟨y', d'⟩ := encoded_zero false
  obtain ⟨y'', d''⟩ := encoded_hint false
  refine ⟨fun least => ⟨_, _, reach_pos hρ fo st (some ⟨0, hρ.pos⟩) go d zero_small ⟨keyed (keyed_key rfl),
      ⟨_, _, _, _, answered (is_answered S _)⟩, ?_, ?_⟩ (within_bound S hh least false).2⟩,
    fun least => ⟨_, _, reach_pos hρ fo st none go' d' zero_small ⟨keyed (keyed_key rfl), opened_of ?_ fun _ _ _ => id,
      unsigned_of ?_, is_bound S few (L := []), unsigned S few⟩ (within_bound S hh least false).1⟩,
    fun least => ⟨_, _, reach_pos hρ fo st (some ⟨0, hρ.pos⟩) go d'' zero_small ⟨keyed (keyed_key rfl),
      ⟨_, _, answered (is_answered S _)⟩, is_bound S few, ?_,
      mu false ++ w1Encode 0, by simp [-List.reduceReplicate], by rw [released S few hρ]; simp⟩ (within_bound S hh least false).2⟩⟩
  · intro j S' con a
    rcases in_signed S a with e | e | e | e <;> cases e
  · rw [released S few hρ]; exact fun e => absurd (congrArg (·.headD 0) e) (by decide)
  · simpa [out] using is_opened S (l := []) fun _ _ => trivial
  · intro m hd sds r a
    simp [key_bare, opened, moves, Act.move, offers, commits, reveals] at a
  · rw [released S few hρ]; exact fun e => hinted_one (w1Encode_inj (List.append_cancel_left e))
theorem met : Met := by
  refine ⟨Witness.met.1, Witness.met.2.1, Witness.met.2.2.1, each_of fun ρ hρ C h few hh Φ g fo st x least weak => ?_⟩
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
  have e : (Bound.layered (.inl o) p : Foe Φ).shadow = fun _ => .ask (.inl o) fun _ => p := funext (Bound.layered_shadow _ p)
  have z : Law.Calls Sum.isLeft p 0 := script_quiet l _
  have one (i) : Law.Calls Sum.isLeft ((Bound.layered (.inl o) p : Foe Φ).shadow i) 1 := e ▸ ⟨le_rfl, fun _ => z⟩
  refine ⟨Bound.layered (.inl o) p, (sent Φ l).length,
    ⟨Bound.mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, Bound.after_caps _ _ z⟩⟩,
    fun i => e ▸ ⟨Nat.zero_le _, fun _ => Bound.script_calls _ _ _⟩, one, ⟨Bound.pos_counted 1,
      (tools.meets _ _ _ _ _).1 _ 1 one⟩, ?_, ?_⟩
  · rw [Flags.chance, e, (after_call o l _).1]; exact won 0 (Nat.zero_le _)
  · rw [Flags.printed, e, (after_call o l _).2]; exact won 1 le_rfl
theorem claims : Claims := ⟨same, lives, flagged, wins, met⟩
end Rime.Mldsa87.MaskedForm.Witness.Flags
