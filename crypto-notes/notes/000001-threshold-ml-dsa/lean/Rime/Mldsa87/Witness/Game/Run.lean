import Rime.Mldsa87.Witness.Game.CarryAll
import Rime.Mldsa87.Witness.Game.KeyRun
import Rime.Mldsa87.Witness.Game.Sess
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Ids KPlay Keyed Requests Sound Sure Toy Width above_idx accept_zero bit_ofBits check_zero cross_zero e1 e2 e3 e4 energy_zero ev_last ev_name ev_pointOf ev_step ev_verdict fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight first_mem fold_zero forged forged_exists game_wins goes1 goes2 goes3 goes4 goes5 goes_key goes_one goes_recovers goes_stage goes_starts goes_steps got0 got0_getD group0 headD_one headD_zero held0 held0_eq hide_ones hide_zero hide_zeros honest ids0 ids_pub0 image0 image_zero img_length in1 in2 in3 in4 keyCheck_zero keyPlay keyState keyed_key last_eq last_mem lead_some length_others listed0 logMgf_zero m3 mapM_eq map_const_getD masked_given mem_above mem_below mem_honest mem_led mem_others mem_parts mem_zip_map ofBits p0 parcel0 pieces_zero play1 play2 play3 play4 play5 plays_key pub0 rec0 recovered recovered_append recovered_key recovered_name recovered_recovers recovered_req recovered_starts recovered_steps recovers rowToy rowToy_fit samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret0 secret_le secret_pos sent_le shareOf_zero sig0 st st0 stage started started_append started_key started_name started_recovers started_req started_starts started_steps starts step_zero steps toyF toyH toyTable toyTable_support toyWorld two_ne use_id use_piece val val_H val_all val_bind val_check val_discard val_expand val_failure val_four val_hostSign val_ite val_keyId val_load val_map val_mapM val_mapM' val_mapM_none val_need val_one val_payload val_piece val_pure val_recover val_start val_test val_test_some val_three val_two val_unbox val_view value_zero vec_zero vk0 vs0 wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted (fixed_map)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (byte msgOf)
open Rime.Mldsa87.Live.Sign (chal)
open Rime.Mldsa87.MaskedForm.Live.Sign.M (hand)
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {r : Rules} {x : Tests}
abbrev Go (r : Rules) (x : Tests) := Goes (τ0 C h) (Controls.answer (W := W0 C h) r x)
def Act.move {W : World ρ.n} (c : Act ρ W) (m : ℕ) : (y : Move ρ W) × y.Reply := ⟨.request m c.y, c.o⟩
def Act.notes {W : World ρ.n} (c : Act ρ W) (i : Fin ρ.n) : Log ρ W := c.n.map (0, i, ·)
abbrev at' (C : Finset (Fin ρ.n)) (i : Fin ρ.n) : ℕ := (honest C).idxOf i
def now (K : ℕ → Store ρ (W0 C h)) (L : Log ρ (W0 C h)) : Model.State ρ (W0 C h) := { keyState C h (Fw ρ) with kept := K, log := L }
theorem go_act {i K L} {c : Act ρ (W0 C h)} {k l s} (hi : i ∉ C) (e : Step r i (K (at' C i)) c k)
    (t : Go r x (now (update K (at' C i) k) (c.notes i ++ L)) l s) : Go r x (now (h := h) K L) (c.move (at' C i) :: l) s := by
  refine .cons ?_ t
  have p : (now (h := h) K L).processes[at' C i]? = _ := proc0 hi
  have v (z) : fixed (τ0 C h) ((held0 C h (Fw ρ) i).answer (T := signer ρ _) z) = PMF.pure (hand z) := by
    rcases z with z | z | z | z <;> rfl
  change _ ∈ (fixed (τ0 C h) (Controls.answer r x (.request (at' C i) c.y) (now K L))).support
  simp only [Controls.answer, p, fixed_map, Live.Sign.fixed_via _ v]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, e, rfl⟩
theorem go_phase {c : Act ρ (W0 C h)} {k k'} (ms : List (Fin ρ.n)) (n : ms.Nodup) (e : ∀ i ∈ ms, i ∉ C ∧ Step r i k c k') (K L)
    (hK : ∀ i ∈ ms, K (at' C i) = k) : ∃ K', Go r x (now K L) (ms.map fun i => c.move (at' C i)) (now K' (ms.reverse.flatMap c.notes ++ L)) ∧
      (∀ i ∈ ms, K' (at' C i) = k') ∧ ∀ m, (∀ i ∈ ms, m ≠ at' C i) → K' m = K m := by
  induction ms generalizing K L with
  | nil => exact ⟨K, .nil _, by simp, fun _ _ => rfl⟩
  | cons i ms ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.1 n
    have a := e i List.mem_cons_self
    have ne (j) (hj : j ∈ ms) : at' C i ≠ at' C j := fun q =>
      hi ((List.idxOf_inj (mem_honest.2 a.1)).1 q ▸ hj)
    obtain ⟨K', g, b, d⟩ := ih n (fun j hj => e j (List.mem_cons_of_mem _ hj)) (update K (at' C i) k') (c.notes i ++ L) fun j hj => by
      rw [update_of_ne (ne j hj).symm]; exact hK j (List.mem_cons_of_mem _ hj)
    refine ⟨K', go_act a.1 (hK i List.mem_cons_self ▸ a.2) (by simpa using g), fun j hj => ?_, fun m q => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [d _ ne, update_self]
      · exact b j hj
    · rw [d m fun j hj => q j (List.mem_cons_of_mem _ hj), update_of_ne (q i List.mem_cons_self)]

section
variable {W : World ρ.n} {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} {α : Type}
theorem sender_calls (l : Moves ρ W) (f : Live.Play (Replies Φ) → α) : (f <$> script (sent Φ l)).Calls Sum.isLeft 0 := by
  induction l generalizing f with
  | nil => trivial
  | cons c l ih => exact ⟨le_rfl, fun o => by
      show Prog.Calls _ (f <$> (⟨.inr c.1, o⟩ :: ·) <$> script (sent Φ l)) _
      rw [Bound.map_map]; exact ih _⟩
theorem sender_path {σ : Type} {H : (y : Φ.O ⊕ Move ρ W) → σ → Prog Φ.Z Φ.V (Replies Φ y × σ)} {l s s'} (a b : α) (i)
    (e : Goes g H s (sent Φ l) s') : Lifted.OneH.Live.Path g ((sender Φ l a b i).serve H s) (a, s') := by
  rw [sender, serve_map]
  exact path_map_iff.2 ⟨_, path_iff.2 e.mem, by simp⟩
theorem goes_host {s l s'} (e : Goes g (fun m s => (Controls.answer .all x m s).via Φ.text) s l s') : Goes g (host x Φ) s (sent Φ l) s' := by
  induction e with
  | nil s => exact .nil s
  | cons m _ ih => exact .cons (by rw [copies] at m; exact m) ih
theorem goes_logging {s l s'} (e : Goes g (fun m s => (Controls.answer r x m s).via Φ.text) s l s') (n) :
    Goes g (logging r x Φ) (s, n) (sent Φ l) (s', l.reverse ++ n) := by
  induction e generalizing n with
  | nil s => exact .nil _
  | cons m _ ih => exact .cons (Live.mem_map _ m) (by simpa [sent] using ih _)
end
variable (hρ : Rowed ρ) {Φ : Face (signer ρ (W0 C h))} {g : (z : Φ.Z) → Φ.V z} (fo : Follows Φ (τ0 C h) g)
include hρ fo
theorem face_goes {l K L} (e : Go r x (keyState C h _) l (now K L)) :
    Goes g (fun m s => (Controls.answer r x m s).via Φ.text) (st0 C h _) (keyPlay C h _ ++ l) (now K L) ∧ ∀ k least E f b,
      ¬ Whole.Half f.1.recoveryData.publicValues.rho → Lifted.OneH.Live.Path (τ0 C h) (tested k least E f (now K L)) b → Lifted.OneH.Live.Path g ((tested k least E f (now K L)).via Φ.text) b :=
  fo.moves _ r x _ _ first_path ((goes_key r x (hρ.fit C h)).append e) fun a m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact plain_zero
def out (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (b : Bool) (y : Bytes) : Output ρ (W0 C h) := ⟨rec0 C h _, [], msgOf b, y⟩
omit hρ fo in
theorem tested_path {K L k least} {E : Event ρ (W0 C h)} {b y z η n} (d : Strong.sigDecode y = some ⟨List.replicate 64 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) (hE : E (now K L) (group0 C h _) (out C h b y) (mu b ++ w1Encode (hinted η)))
    (w : Within k least (now K L)) (q : n ≤ k.qH) : Lifted.OneH.Live.Path (τ0 C h) (tested k least E (out C h b y, n) (now K L)) true := by
  have c := check' (C := C) (h := h) (F := Fw ρ) (sess := Live.Sign.M.sess) (fips := Live.Sign.hash)
  have k0 : (group0 C h (Fw ρ)).pk = ⟨0, 0, 0⟩ := by
    simp only [Group.pk, Group.key, group0, sum_const_zero, PK.mk.injEq, true_and]; funext i; simp [high_form, modpm]
  refine path_bind (a := some (group0 C h _)) (path_iff.2 (c ▸ ev_mem _ _)) (path_bind (path_iff.2 (Live.Sign.mem_ev ?_))
    (decide_eq_true ⟨Nat.zero_lt_succ _, ⟨_, rfl, hE⟩, w, q⟩))
  rw [k0]; exact ev_point _ _ (fun _ => rfl) _ b d s
theorem reach_pos {l K L least} {E : Event ρ (W0 C h)} {b y z η} (e : Go .all x (keyState C h _) l (now K L))
    (d : Strong.sigDecode y = some ⟨List.replicate 64 (byte b), z, η⟩)
    (s : size (centred z) ≤ 1) (hE : E (now K L) (group0 C h _) (out C h b y) (mu b ++ w1Encode (hinted η)))
    (w : Within (counts ρ) least (now K L)) : 0 < eventChance x Φ (counts ρ) least E (player Φ (keyPlay C h _ ++ l) (out C h b y)) := by
  obtain ⟨a, t⟩ := face_goes hρ fo e
  obtain ⟨n, p⟩ := tally_in (c := Sum.isLeft) (sender_path (out C h b y) _ (vk0 C h _) (goes_host a)) 0
  have := (tally_out p).2 0 (sender_calls _ _)
  exact chance_pos fo.support ⟨_, _, fo.first _ first_path, p, t _ _ _ _ _ plain_zero (tested_path d s hE w (by show n ≤ 1; omega))⟩
theorem watched_pos {α : Type} {l K L} {E : α → Model.State ρ (W0 C h) → Moves ρ (W0 C h) → X _ Prop} (a : α)
    (e : Go r x (keyState C h _) l (now K L)) (hE : Lifted.OneH.Live.Path g ((E a (now K L) (keyPlay C h _ ++ l).reverse).via Φ.text) True) :
    0 < watched r x Φ E (sender Φ (keyPlay C h _ ++ l) a a) := by
  have := goes_logging (face_goes hρ fo e).1 []
  rw [List.append_nil] at this
  refine chance_pos fo.support ⟨(_, _, []), _, path_map (fo.first _ first_path), sender_path a a _ this, ?_⟩
  dsimp only; rw [via_map]; exact path_map_iff.2 ⟨_, hE, @decide_eq_true _ (_) trivial⟩
omit hρ fo
theorem wired : ∃ w : Wire (setting ρ (W0 C h)), Wired w :=
  have i (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) := fun _ _ e => bytes_inj.1 (List.append_cancel_right e)
  have l (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by simp
  ⟨⟨1, "rime/masked-87/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩,
    ⟨i _, fun _ _ _ => rfl, i _, l 2560, fun _ => List.length_replicate⟩, l 1536, .inl rfl⟩
theorem each_of {P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop} (e : ∀ ρ, Rowed ρ → ∀ C h, #C < ρ.t → h ∉ C →
    ∀ (Φ : Face (signer ρ (W0 C h))) g, Follows Φ (τ0 C h) g → ∀ x, P ρ _ Φ x) : InToyWorlds P := by
  intro ρ m C h few hh
  have hρ := rowed ρ m
  have n : ρ.n ≤ 99 := (hρ.fit C h).few
  obtain ⟨a, b⟩ := carries ρ hρ.listed (W0 C h) (τ0 C h) (toyTable_support _ _ _ Live.Sign.M.sess_support) (fun _ => rfl)
    fun | .f y => plain_hash y | .h _ | .a _ | .s _ => id
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by have := (hρ.fit C h).le; simp at this ⊢; omega)
  obtain ⟨ld, q⟩ := lead_some (G := setting ρ (W0 C h)) (hρ.fit C h).one (hρ.fit C h).le ⟨D, d⟩
  refine ⟨W0 C h, rfl, rfl, toyScheme_binds, fun _ _ => rfl,
    ⟨⟨D, d⟩, ld, hh, s, q, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩,
    ⟨n, ?_, ?_, ?_, ?_⟩, wired, a.elim (e ρ hρ C h few hh _), fun w q whole =>
      (b w q whole).elim (e ρ hρ C h few hh _)⟩ <;> have := hρ.five <;> simp [counts] <;> omega
end Rime.Mldsa87.MaskedForm.Witness
