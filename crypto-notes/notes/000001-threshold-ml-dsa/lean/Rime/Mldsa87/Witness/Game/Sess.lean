import Rime.Mldsa87.Masked.Witness.Live.Mask
import Rime.Mldsa87.Witness.Game.Key
import Rime.Mldsa87.Witness.Game.Steer
import Rime.Mldsa87.Witness.Game.Stock
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Common Rime.Mldsa87.MaskedForm.Masked
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight fold_zero hide_ones hide_zero hide_zeros image_zero keyCheck_zero lead_some length_others logMgf_zero mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started step_zero toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live.Sign (byte msgOf mem_ev)
open Rime.Mldsa87.Live.Sign (chal)
open Rime.Mldsa87.MaskedForm.Live.Sign.M (hand)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
abbrev W0 (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : World ρ.n := Wt C h (Fw ρ)
abbrev τ0 (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : Table ρ (W0 C h) := tab Live.Sign.M.sess Live.Sign.hash
def u (f : Seed) : Dig := B.take 64 f
def v0 (ρ : Row) : Values ρ := ⟨0, fun _ => some 0, 0, 0, 0⟩
def cont (S : SignerSet (Model.setting ρ (W0 C h))) (b : Bool) (cms : Fin ρ.n → Dig) : Masked.Session ρ (W0 C h) := ⟨S, mu b, 0, cms, 0⟩
def pts (ρ : Row) (b : Bool) : List (ℕ × Bytes) := (List.finRange ρ.K).map fun k => (k.val, mu b ++ w1Encode 0)
structure Act (ρ : Row) (W : World ρ.n) where (y : Req ρ W) (o : Option y.Rep) (n : List (Note (Model.setting ρ W)))
variable (r : Rules) (i : Fin ρ.n)
abbrev Step (s : Store ρ (W0 C h)) (c : Act ρ (W0 C h)) (s' : Store ρ (W0 C h)) : Prop :=
  (c.o, s', c.n) ∈ (fixed (hand (W := W0 C h)) (Controls.session r (group0 C h _) (held0 C h _ i).toShare c.y s)).support
def offers (f : Seed) : Act ρ (W0 C h) := ⟨.offer, some (u f), [.offer]⟩
def commits (f f' : Seed) : Act ρ (W0 C h) := ⟨.commit (u f) 0, some (0, 0, u f'), [.offer, .commit]⟩
def reveals (f : Seed) (S : SignerSet (Model.setting ρ (W0 C h))) (b : Bool) (cms : Fin ρ.n → Dig) : Act ρ (W0 C h) :=
  ⟨.reveal (u f) S cms 0 [] (msgOf b), some 0, [.bind S 0 (format [] (msgOf b))]⟩
def signs (f : Seed) (b : Bool) (sd : Fin ρ.n → Seed) : Act ρ (W0 C h) := ⟨.sign (u f) sd, some fun _ => some 0, [.answer 0 (pts ρ b)]⟩
theorem step_offer (s : Store ρ (W0 C h)) (f) : Step r i s (offers f) { s with offered := update s.offered (u f) true } :=
  mem_bind (Live.Sign.M.offer_mem hand f) (mem_ev rfl)
variable (hρ : Rowed ρ)
include hρ
theorem ev_values (g a hd salt) : Live.Sign.ev (hand (W := W0 C h)) (values g a hd salt) = v0 ρ := by
  simp only [values, Live.Sign.ev_bind, Live.Sign.ev_pure, Live.Sign.ev_each, Live.Sign.ev_map, own, Masked.H, Live.Sign.ev_call, hand, use_nonce_w, use_abort_w, Live.Sign.M.sess,
    hρ.nonce, take_zero, v0]
theorem step_commit {s : Store ρ (W0 C h)} {f} (f') (e : s.offered (u f)) : Step r i s (commits f f')
    ⟨update (if r.offer then update s.offered (u f) false else s.offered) (u f') true, update s.committed (u f) (v0 ρ), s.revealed⟩ := by
  have z : (fun k : Fin ρ.K => (cellOf (image (group0 C h (Fw ρ)).A (((v0 ρ).nonce k).getD 0))).wrap + (v0 ρ).pad k) = (0 : Wraps ρ) := by
    funext k p; simp [v0, group0, cellOf, High.wrap]
  simp only [Step, commits, Controls.session, e, if_true]
  refine mem_bind (mem_ev (ev_values hρ ..)) ?_
  rw [if_pos (show ∀ k, ((v0 ρ).nonce k).isSome from fun _ => rfl), z]
  refine mem_bind (Live.Sign.M.offer_mem hand f') (mem_ev ?_)
  cases r.offer <;> rfl
omit hρ in
theorem step_reveal {s : Store ρ (W0 C h)} {f S} (b cms) (e : s.committed (u f) = some (v0 ρ)) (m : i ∈ S.1) (l : r.listed → cms i = 0) :
    Step r i s (reveals f S b cms) ⟨s.offered, if r.once then update s.committed (u f) none else s.committed,
      update s.revealed (u f) (some (v0 ρ, cont S b cms))⟩ := by
  refine mem_ev ?_
  simp only [reveals, Controls.session, e]
  rw [if_pos ⟨m, by decide⟩, if_pos (show r.listed → cms (held0 C h (Fw ρ) i).i = (v0 ρ).commit from l), Live.Sign.ev_bind, Live.Sign.ev_mu _ _ (fun _ => rfl), Live.Sign.ev_bind, Live.Sign.ev_pure]
  cases r.once <;> rfl
theorem ev_share (S X k c) : Live.Sign.ev (hand (W := W0 C h)) (share (held0 C h _ i).toShare S (v0 ρ) X k c) = some 0 := by
  have e (lab) : (fun j : Fin 64 => hand (W := W0 C h) (.own (.coins lab)) (.ofNat _ j)) = 0 := by
    funext j; simp only [hand, use_coins_w]; rfl
  have m (j n lab) : maskOf (hand (W := W0 C h) (.pair j (.mask n lab))) = 0 := by
    funext p; simp [maskOf, hand, use_mask_w, le, B.slice]
  have k (a lab) : Live.Sign.ev (hand (W := W0 C h)) (masks a S lab) = 0 := by
    have (j : Fin ρ.n) : Live.Sign.ev (hand (W := W0 C h)) (if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab))
        else pure 0) = 0 := by
      split
      · exact m ..
      · rfl
    simp only [masks, Live.Sign.ev_bind, Live.Sign.ev_each, this, Live.Sign.ev_pure, neg_zero, ite_self, sum_const_zero]
  simp only [share, Live.Sign.ev_bind, own, Live.Sign.ev_call, e, held0, shareOf_zero, v0, Option.getD_some, hρ.accept, if_true, Live.Sign.ev_pure,
    k, Prod.fst_zero, Live.Sign.modq_zero, smul_zero,
    Live.Sign.scale_zero, add_zero]
theorem step_sign {s : Store ρ (W0 C h)} {f S b cms} (sd) (e : s.revealed (u f) = some (v0 ρ, cont S b cms))
    (l : ∀ j ∈ S.1, u (sd j) = cms j) :
    Step r i s (signs f b sd) (if r.spent then { s with revealed := update s.revealed (u f) none } else s) := by
  have o : Live.Sign.ev (hand (W := W0 C h)) (each ρ.n fun j => if j ∈ S.1 then Masked.H (.commit 0 j (sd j)) else pure (cms j, 0)) =
      fun j => (cms j, 0) := by
    rw [Live.Sign.ev_each]; funext j; split
    · next m => exact Prod.ext (l j m) rfl
    · rfl
  have p : Live.Sign.ev (hand (W := W0 C h)) (picks (group0 C h _) fips (cont S b cms) (∑ j : Fin ρ.n, 0)) = fun _ => some (pick0 b) := by
    have k : (group0 C h (Fw ρ)).key = 0 := by simp [Group.key, group0]
    have d (k) : openSum ρ.t ((cont S b cms).sum k - (∑ j : Fin ρ.n, (0 : Wraps ρ)) k) = openSum ρ.t 0 := by
      funext p; simp [openSum, cont]
    simp only [picks, Live.Sign.ev_each, k, d]; funext _; exact ev_steer _ _ (fun _ => rfl) hρ.hidden hρ.five b
  refine mem_ev ?_
  simp only [signs, Controls.session, Model.session, e, Live.Sign.ev_map, Live.Sign.ev_bind]
  erw [o]
  rw [if_pos (by exact fun _ => rfl), Live.Sign.ev_bind]
  erw [p]
  rw [if_pos (by exact ⟨⟨0, hρ.pos⟩, rfl⟩)]
  simp only [Live.Sign.ev_bind, Live.Sign.ev_each, Option.elim_some, ev_share i hρ, Live.Sign.ev_pure, Option.bind_some, Option.map_some, List.filterMap_eq_map']
  rfl
end Rime.Mldsa87.MaskedForm.Witness
