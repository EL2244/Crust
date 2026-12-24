import Rime.Mldsa87.Witness.Combine.Shape
import Rime.Mldsa87.Witness.Combine.Small
import Rime.Mldsa87.Witness.Game
/-! # Rime at ML-DSA-87: the claims from honest responses to a signature hold -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Combine
open Classical Finset Function Common Rime.Mldsa87.MaskedForm.Masked Rime.Mldsa87.MaskedForm.Witness.Honest Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Live.Sign (ev ev_bind ev_call ev_each ev_ite ev_map ev_mem ev_pure ev_sample fixed_noDraw fixed_via mem_bind mem_each mem_ev mem_unif nd_bind nd_call nd_each nd_ite nd_map nd_pure all_bind all_pure byte msgOf)
open Rime.Mldsa87.Live.Sign (Handler)
open Rime.Mldsa87.MaskedForm.Live.Sign (nd_digest)
open Rime.Lemmas.OneRound.Lat (app_scale)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept

def F1 : Prf := fun _ p c _ => if p = 2 then strings1 (.ofNat _ c) else 0
abbrev row1 : Row := rows[28]
abbrev W1 : World row1.n := Wt ∅ (0 : Fin 2) F1
def piece1 : Pair := (fun p => if p = finProdFinEquiv ((6 : Fin 7), 0) then 1 else 0, 0)
def g1 : Group (Model.setting row1 W1) := ⟨0, 0, A1, fun _ => image A1 piece1, fun _ => none⟩
def a1 (i : Fin row1.n) : Held (Model.setting row1 W1) := ⟨⟨i, 0, fun _ => piece1⟩, 0, fun _ => 0⟩
def τ1 : (z : Ora (Model.signer row1 W1)) → z.Ans
  | .a _ => A1 | .h x => tab Live.Sign.M.sess Live.Sign.hash (.h x) | .s x => Live.Sign.M.sess x | .f y => Live.Sign.hash y
theorem parts_card : 1 ≤ Fintype.card (PieceSet (Model.setting row1 W1)) ∧ Fintype.card (PieceSet (Model.setting row1 W1)) ≤ 4 :=
  ⟨Fintype.card_pos_iff.2 ⟨⟨({0} : Finset (Fin 2)), rfl⟩⟩, (Fintype.card_subtype_le _).trans (by
    rw [Fintype.card_finset]; exact (by decide : 2 ^ Fintype.card (Fin 2) ≤ 4))⟩
theorem key_val (p) : (g1.key p).val ≤ 4 := by
  have := parts_card
  have e : g1.key p = (Fintype.card (PieceSet (Model.setting row1 W1)) : Fq) * image A1 piece1 p := by
    simp only [Group.key, g1, Finset.sum_apply, sum_const, card_univ, nsmul_eq_mul]
  have u : image A1 piece1 p = 0 ∨ image A1 piece1 p = 1 := by
    simp only [image, Pi.add_apply, app_A1, modq, piece1, Pi.zero_apply, Int.cast_zero, add_zero]; split_ifs <;> simp
  rcases u with u | u <;> rw [e, u]
  · simp
  · rw [mul_one, ZMod.val_natCast]; exact (Nat.mod_le _ _).trans this.2
theorem nonce_vals (i hd salt k) : (vals τ1 g1 (a1 i) hd salt).nonce k = some nonce1 := by
  have u (K lab) : W1.prf.use K (.nonce lab) = strings1 := by
    funext j; show F1 K 2 j lab = _; simp [F1]
  simp only [vals, values, ev_bind, ev_pure, ev_each, ev_map, own, Masked.H, ev_call, hand, u]
  exact samp_strings1
theorem opened_zero (S : SignerSet (Model.setting row1 W1)) : ∑ _ ∈ S.1, (cellOf (image A1 nonce1)).wrap = (0 : Wrap 1) := by
  refine sum_eq_zero fun _ _ => funext fun p => ?_
  have u : image A1 nonce1 p = 0 ∨ image A1 nonce1 p = 1 := by
    simp only [image, Pi.add_apply, app_A1, modq, nonce1, Pi.zero_apply, Int.cast_zero, add_zero]; split_ifs <;> simp
  have o : (1 : Fq).val = 1 := by decide +kernel
  rcases u with u | u <;> simp [High.wrap, cellOf, u, o]
theorem picks_one (S) {w : Fin row1.n → Values row1} (h : ∀ i k, (w i).nonce k = some nonce1) (k) :
    picksAt τ1 g1 S [] [] w k = some (pick0 false) := by
  have m : muAt (fun y => τ1 (.f y)) g1.pk (format [] []) = mu false :=
    (ev_mu' (g := Live.Sign.hash) (H := fun y => call y) (fun _ => rfl) _ _).symm.trans
      (Live.Sign.ev_mu Live.Sign.hash (fun y => call y) (fun _ => rfl) g1.pk false)
  have s : ∀ (H : Bytes → Prog Bytes (fun _ => Out) Out) n mu w, steer H A1 g1.key n mu w = steer H 0 0 n mu w := fun H n mu w => by
    simp only [steer, cells_A1, choose_small key_val]
  simp only [picksAt, h, Option.getD_some, m, pickAt]
  erw [opened_zero S, s]
  exact ev_steer Live.Sign.hash _ (fun _ => rfl) (by decide) (by decide) false
set_option maxRecDepth 100000 in
theorem chal_small (k) : |(pick0 false).c k| ≤ 1 := admissible_small (Live.Sign.chal_admissible (byte false)) k
theorem share_small (i) (S : SignerSet (Model.setting row1 W1)) : (∀ p, |(shareOf (a1 i).E (a1 i).i S).1 p| ≤ 4) ∧ (shareOf (a1 i).E (a1 i).i S).2 = 0 := by
  constructor
  · intro p
    simp only [shareOf, Prod.fst_sum, Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ 1 fun C _ => ?_).trans ?_)
    · have w : (Model.setting row1 W1).weight i S.1 C.1 ≤ 1 := by
        show (if i ∉ C.1 then row1.L / _ else 0) ≤ 1
        split_ifs
        exacts [Nat.zero_le _, (Nat.div_le_self _ _).trans (by decide)]
      show |((Model.setting row1 W1).weight i S.1 C.1 • piece1.1) p| ≤ 1
      generalize (Model.setting row1 W1).weight i S.1 C.1 = x at w
      simp only [piece1, Pi.smul_apply, nsmul_eq_mul]
      split_ifs <;> simp [w]
    · simpa using parts_card.2
  · simp only [shareOf, Prod.snd_sum]
    exact sum_eq_zero fun C _ => by funext p; simp [a1, scaled, piece1]
theorem share_some (i S) {w : Values row1} {X k} (h : w.nonce k = some nonce1) :
    (ev (hand τ1 (a1 i)) (share (a1 i).toShare S w X k (pick0 false).c)).isSome := by
  have u (K lab) : (fun j : Fin 64 => W1.prf.use K (.coins lab) (.ofNat _ j)) = 0 := by
    funext j b; simp [Prf.use, F1, Block.cut]
  have a : accept row1.Z row1.L row1.lnMZ (pick0 false).c (shareOf (a1 i).E (a1 i).i S) nonce1 0 = true :=
    accept_small chal_small (share_small i S).1 (share_small i S).2 (fun p => by simp only [nonce1]; split_ifs <;> simp)
      (by decide) (by decide +kernel)
  simp only [share, ev_bind, own, ev_call, hand, u, h, Option.getD_some]
  erw [if_pos a]
  simp only [ev_bind, ev_pure, Option.isSome_some]
attribute [local irreducible] vals in
theorem varied : Varied := by
  have ag : Agreed g1 (fun _ => piece1) a1 := ⟨fun _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  have hρ : row1 ∈ allowed := allowed_of_listed (List.getElem_mem _)
  have n := parts_card
  have sp : ∀ p, |(∑ _ : PieceSet (Model.setting row1 W1), piece1.1) p| ≤ 4 := fun p => by
    simp only [Finset.sum_apply, sum_const, card_univ, nsmul_eq_mul, piece1]; split_ifs <;> simp; exact_mod_cast n.2
  refine ⟨row1, List.mem_iff_getElem.2 ⟨0, by decide, rfl⟩, W1, τ1, ⟨fun _ _ _ _ => rfl, fun x c m rnd s e => by cases e; exact decide_eq_true rfl, fun _ => rfl,
    fun _ _ => rfl⟩, ?_, g1, fun _ => piece1, a1, ag, rfl, fun e => ?_, fun S => ?_⟩
  · rintro (x | r | x | y)
    exacts [Live.toyTable_support _ _ Live.Sign.hash Live.Sign.M.sess_support (.h x), mem_unif _, Live.Sign.M.sess_support x, mem_unif _]
  · have := congrFun e 0
    have z : Fin.modNat (m := 8) (n := 256) 0 = 0 := rfl
    simp only [g1, app_A1, modq, Finset.sum_apply, piece1, z, if_true] at this
    rw [if_pos (by decide), sum_const, card_univ, nsmul_eq_mul, mul_one, Int.cast_natCast, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd n.1 this) (by unfold q; omega)
  have run := ev_mem τ1 (meeting g1 a1 S [] [] 0).run
  rcases meeting_shape (fun i => (ag.2 i).1) (by decide) _ (path_iff.2 run) with ⟨-, hd, u | u⟩ | ⟨m, e, hd, hv, pk, z⟩
  · exact absurd (fun i _ k => by rw [nonce_vals]; rfl) u
  · exact absurd ⟨⟨0, by decide⟩, by rw [picks_one S fun _ _ => nonce_vals ..]; rfl⟩ u
  rw [e] at run
  let k : Fin row1.K := ⟨0, by decide⟩
  have nv (i) (k) : (m.v i).nonce k = some nonce1 := by rw [hv]; exact nonce_vals i _ _ k
  have p0 : m.pick k = some (pick0 false) := by rw [pk]; exact picks_one S nv k
  have fl : Flagged S m k := fun i hi => by
    obtain ⟨X, e⟩ := z i hi
    rw [e k, p0]; exact share_some i S (nv i k)
  have no (i) : nonce m k i = nonce1 := by rw [nonce, nv]; rfl
  have st : steered g1 S m k = cells 0 row1.hidden (openSum row1.t 0) := by
    simp only [steered, no]; erw [opened_zero S]; exact cells_A1 ..
  have w0 : (steered g1 S m k).w1 0 = 0 := by rw [st]; exact (cells_zero (t := row1.t) (by decide) _).1
  refine ⟨m, k, run, fl, fun i _ e => ?_, _, p0, 0, by rw [w0]; exact List.drop_left' List.length_replicate, ?_⟩
  · have := congrFun e 0
    rw [no] at this
    simp only [g1, app_A1, modq, nonce1] at this
    rw [if_pos (by decide), if_pos (by decide)] at this
    exact absurd this (by decide +kernel)
  · rcases meeting_holds _ hρ W1 τ1 g1 _ a1 S [] [] 0 ag (by decide) _ run with e | ⟨_, e, s⟩ <;> cases e
    obtain ⟨y, hy, -, sum⟩ := s k fl
    cases p0.symm.trans hy
    have sy : ∀ p, |(∑ i ∈ S.1, (((m.v i).nonce k).getD 0).1) p| ≤ (2 : ℕ) := fun p => by
      have c : #S.1 = 2 := S.2
      simp only [nv, Option.getD_some, Finset.sum_apply, sum_const, c, nonce1]; split_ifs <;> simp
    have sm : Small (total g1 S m k) (1 + (2 + 1024)) := by
      rw [total, sum, ← modq_scale]
      exact (small_shift _).add ((small_modq sy).add (small_modq fun p => (abs_scale chal_small sp p).trans (by norm_num)))
    rw [combined, w0]
    erw [combine_small (high_small key_val) (fun p => sm.app.high (by norm_num) p) ((sm.size (by norm_num)).trans (by norm_num))]
    rfl

theorem combined_lives : Combined := each_of fun ρ hρ C h few hh Φ g fo x S least => by
  obtain ⟨-, K, -, go⟩ := go_session (x := x) S hρ false
  obtain ⟨y, d⟩ := encoded_shift false
  have key : (group0 C h _ : Group (Model.setting ρ (W0 C h))).key = 0 := by simp [Group.key, group0]
  have w0 := (cells_zero hρ.five ρ.hidden).1
  refine ⟨_, _, reach_pos hρ fo go d shift_small ⟨keyed_key rfl, ⟨0, hρ.pos⟩, 0, 0, 0, 0, _, ?_, ?_, fun i a n => ?_, d, ?_,
    is_bound S few, by rw [released S few hρ, hinted_none]; simp⟩ (within_bound S hh least false).2⟩
  · refine ⟨0, 0, 0, fun j a n => ?_⟩
    have m := (mem_members S).2 ⟨a, n⟩
    have k {c} (q : c ∈ opened S false) : c ∈ keyPlay C h _ ++ (opened S false ++ moves S (Witness.signs 0 false 0)) :=
      List.mem_append_right _ (List.mem_append_left _ q)
    refine ⟨at' C j, _, u 0, 0, u 1, _, proc0 n, rfl, k (List.mem_append_left _ (mem_moves S m)),
      k (List.mem_append_right _ (List.mem_append_left _ (mem_moves S m))), ?_,
      List.mem_append_right _ (List.mem_append_right _ (mem_moves S m)), rfl⟩
    rw [show ∑ i ∈ S.1, (0 : Fin ρ.n → Masked.Wraps ρ) i = 0 from sum_const_zero]
    exact k (List.mem_append_right _ (List.mem_append_right _ (mem_moves S m)))
  · erw [w0, hinted_none]; exact List.drop_left' List.length_replicate
  · exact ⟨0, _, mem_under.2 (List.mem_append_left _ ((mem_notes S).2 ⟨rfl, (mem_members S).2 ⟨a, n⟩, List.mem_singleton.2 rfl⟩)),
      List.mem_map.2 ⟨⟨0, hρ.pos⟩, List.mem_finRange _, by rw [hinted_none]⟩⟩
  · erw [w0, shift_zero, key, (sum_const_zero : ∑ _ ∈ S.1, (0 : Vec 7 Fq) = 0), add_zero]
    refine combine_small (high_small fun _ => by simp) (fun p => ?_) (shift_small.trans (by norm_num))
    exact (show Small (Mat.app 0 (shiftOf 0)) 0 from fun i => ⟨0, by simp, by simp [Mat.app, ringMul]⟩).high (by norm_num) p
/-- The claims of Rime.Mldsa87.Witness.CombineStatement. -/
theorem claims : Claims := ⟨signs, varied, combined_lives⟩
end Rime.Mldsa87.MaskedForm.Witness.Combine
