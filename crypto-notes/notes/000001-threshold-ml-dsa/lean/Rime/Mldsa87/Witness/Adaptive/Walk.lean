import Rime.Mldsa87.Witness.Adaptive.Spec
import Rime.Mldsa87.Witness.GameControls.SeizeWalk
open Rime.Mldsa87.Live Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff path_each_iff)
open Rime.Mldsa87.Live.Control (sure_keyId sure_piece sure_view)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
attribute [local irreducible] Sure in
theorem walk_rest (w : WorksIn g) (t : 2 ≤ ρ.t) (n : ρ.n = ρ.t + 1) (last : ∀ j, j ≤ W.h) (D : PieceSet (setting ρ W)) (hD : W.h ∈ D.1)
    (hC : W.C = univ.erase W.h) {k : Counts} (hN : 1 ≤ k.qRun) (hR : 1 ≤ k.qG) (least weak em) (seed) (vk : Keys ρ W)
    (p : Description (setting ρ W)) (y : Fin ρ.n → Key) (p₁ : p.keys W.h = (W.identity.gen (g (.h (.identity (seed W.h))))).1)
    (p₂ : ∀ j, j ≠ W.h → p.keys j = (W.identity.gen (y j)).1) :
    Wp g ⟨false, em⟩ (rest D p y) (st seed vk (some p) []) (Ends g k least weak) := by
  have hh : W.h ∉ W.C := by simp [hC]
  have ha : above (G := setting ρ W) W.h = [] := above_last last
  have hl : dealtBy (G := setting ρ W) W.h = [] := led_last last n (by show 1 ≤ ρ.t; omega)
  unfold rest
  dsimp only
  refine wp_go fun r s' c => ?_
  simp only [Model.answer, if_pos hh] at c
  obtain ⟨o, c₁, c₂⟩ := path_bind_iff.1 c
  obtain ⟨run, rs, nonce, rfl⟩ := path_round1 g p _ ha c₁
  cases c₂; clear c c₁
  refine wp_run _ (Live.Sure.H _) rfl ?_
  let a₁ (j : Fin ρ.n) : FirstEntry := ⟨0, g (.h (.coin (g (.h (.description p))) j 0)),
    (above (G := setting ρ W) j).map fun k => g (.h (.dealDigest (g (.h (.description p))) j k (zeros (W := W) j k)))⟩
  refine wp_run a₁ (by repeat' first | exact Live.Sure.H _ | exact Live.Sure.pure _ | exact Sure.need _ | apply sure_each | apply Live.Sure.bind | apply Live.Sure.mapM | intro _)
    (val_each g _ _ _ fun j => by
      simp only [val_bind, val_H, Option.bind_some]; rw [val_mapM g _ _ _ fun _ _ => rfl]; rfl) ?_
  generalize he₁ : update a₁ W.h (firstAt g p W.h nonce rs) = e₁
  have e₁₁ : e₁ W.h = firstAt g p W.h nonce rs := by rw [← he₁]; exact update_self ..
  have e₁₂ (j) (h : j ≠ W.h) : e₁ j = a₁ j := by rw [← he₁]; exact update_of_ne h ..
  have deal (j k : Party (setting ρ W)) (h : j < k) : (e₁ j).deal j k = some (g (.h (.dealDigest (g (.h (.description p))) j k (zeros (W := W) j k)))) := by
    rw [e₁₂ j (h.trans_le (last k)).ne]; exact map_idx (mem_above.2 h) _
  obtain ⟨s₂, v₂, e⟩ := val_one g ⟨false, em⟩ p (seed W.h) w run rs _ e₁ e₁₁ (fun j => by
      by_cases h : j = W.h
      · rw [h, e₁₁, ha]; rfl
      · rw [e₁₂ j h]; exact List.length_map _)
    fun j k hk z => by rw [deal j k (mem_above.1 hk), zeros, z]; rfl
  refine wp_deliver e ?_
  clear e
  refine wp_run _ (sure_view ..) (val_viewAt ..) ?_
  generalize viewAt g (g (.h (.description p))) 1 (fun j => .one (e₁ j)) = vw₁ at v₂ ⊢
  generalize hd : g (.h (.draw run vw₁ .kem)) = dk at v₂ ⊢
  let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen dk).1, 0⟩
  let a₂ (j : Fin ρ.n) : SecondEntry (setting ρ W) × W.identity.Sig :=
    (m, sigAt w y j "round" (g (.h (.round vw₁ 2 (number (G := setting ρ W) j) (g (.h (.entry (.two m))))))))
  refine wp_run a₂ (by repeat' first | exact Live.Sure.H _ | exact Live.Sure.pure _ | exact Live.Sure.need _ | apply sure_each | apply Live.Sure.bind | apply Live.Sure.mapM | intro _) (val_each g _ _ _ fun j => by
    simp only [val_bind, val_H, Option.bind_some, val_pure]; rw [val_signed w (said_round ..)]; rfl) ?_
  generalize he₂ : update a₂ W.h ((⟨(W.kem.gen dk).1, g (.h (.dealDraw rs .coin))⟩ : SecondEntry (setting ρ W)), s₂) = e₂
  have e₂₁ : e₂ W.h = (⟨(W.kem.gen dk).1, g (.h (.dealDraw rs .coin))⟩, s₂) := by rw [← he₂]; exact update_self ..
  have e₂₂ (j) (h : j ≠ W.h) : e₂ j = a₂ j := by rw [← he₂]; exact update_of_ne h ..
  refine wp_deliver (val_two g ⟨false, em⟩ p (seed W.h) ha hl run rs vw₁ e₁ _ e₂ e₂₁ (fun j => ?_) (fun j => ?_) fun j => ?_) ?_
  · by_cases h : j = W.h
    · rw [h, e₂₁, p₁]; exact v₂
    · rw [e₂₂ j h, p₂ j h]; exact verify_sig w (said_round ..)
  · by_cases h : j = W.h
    · rw [h, e₂₁]; exact w.valid _
    · rw [e₂₂ j h]; exact w.valid _
  · by_cases h : j = W.h
    · rw [h, e₂₁, e₁₁]; rfl
    · rw [e₂₂ j h, e₁₂ j h]
  refine wp_run _ (sure_view ..) (val_viewAt ..) (wp_run _ (Live.Sure.H _) rfl (wp_run _ (Live.Sure.expand _) rfl ?_))
  generalize viewAt g vw₁ 2 (fun j => .two (e₂ j).1) = vw₂
  generalize (g (.h (.rho vw₁ fun j => (e₂ j).1.coin)) : Key × Dig) = r
  obtain ⟨rho, sid⟩ := r
  refine wp_own fun o c => ?_
  obtain rfl : o = Live.val g (pieces sid) := path_sure (by have := sure_pieces (W := W) sid; unfold Sure at this; exact this) c
  cases hE : Live.val g (pieces sid) with
  | none => exact ⟨rfl, fun ps => pieces_some ps (by omega) sid hE, sid, hE⟩
  | some E =>
  refine wp_run _ (sure_each _ _ fun j => sure_third ..) (val_each g _ _ _ fun j => val_third ..) ?_
  dsimp only
  generalize him : (fun C : PieceSet (setting ρ W) => if W.h ∉ C.1 then image (g (.a rho)) (E C) else
    if C = D then -∑ C' : PieceSet (setting ρ W) with W.h ∉ C'.1, image (g (.a rho)) (E C') else 0) = im
  let m₃ : ThirdEntry (setting ρ W) := ⟨[], idAt g (Prod.fst (g (.h (.rootKey (g (.h (.dealDraw rs .root))))))) sid W.h W.h, [], none, none⟩
  let a₃ := thirdAt g (W.kem.gen dk).1 vw₂ sid im
  generalize he₃ : update (fun j => (thirdAt g (W.kem.gen dk).1 vw₂ sid im j).1) W.h _ = e₃
  have e₃₁ : e₃ W.h = m₃ := by rw [← he₃]; exact update_self ..
  have e₃₂ (j) (h : j ≠ W.h) : e₃ j = (a₃ j).1 := by rw [← he₃]; exact update_of_ne h ..
  have listed (j : Party (setting ρ W)) : (e₃ j).tags.length = (above j).length ∧ Mldsa87.Listed j (e₃ j).pairIds (e₃ j).sessionKey ∧
      (e₃ j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
    by_cases h : j = W.h
    · rw [h, e₃₁]; simp [m₃, Mldsa87.Listed, ha, hl]
    · rw [e₃₂ j h]; refine ⟨List.length_replicate, ⟨List.length_replicate, by simp [a₃, thirdAt]⟩, ?_⟩
      simp only [a₃, thirdAt]; split <;> simp
  let ps (j : Fin ρ.n) : Dig := g (.h (.pair (W.kem.enc (W.kem.gen dk).1 0).2 vw₂ (number (G := setting ρ W) j) (number (G := setting ρ W) W.h)
    (W.kem.enc (W.kem.gen dk).1 0).1))
  have zl (j) : (zeros (W := W) j W.h).length ≤ (setting ρ W).width := by rw [zeros, List.length_replicate]; exact sent_le ..
  obtain ⟨vw₃, give, got, hg, e⟩ := val_three g ⟨false, em⟩ p (seed W.h) hl run rs vw₁ vw₂ e₁ rho sid (fun _ => 0) m₃ e₃
    (fun j => (a₃ j).2) ps (fun j => zeros (W := W) j W.h) e₃₁ listed fun j hj => ⟨(hide_length (zl j) _).trans List.length_replicate,
      by rw [hd]; exact congrArg (fun key => g (.h (.pair key vw₂ _ _ _))) (w.zero hd),
      by rw [e₃₂ j hj.ne]; exact get_idx (mem_above.2 hj) _, hide_hide (zl j) _, deal j W.h hj⟩
  refine wp_deliver e ?_
  clear e
  obtain ⟨vw₄, b, s₄, len, v₄, e⟩ := val_four g p (seed W.h) w ⟨by omega, by omega⟩ last hl em run rs vw₂ vw₃ rho sid e₃ give got im E
    (update (fun j => if dealtBy (G := setting ρ W) j = [] then none else some 0) W.h none) (fun j => by
      by_cases h : j = W.h
      · rw [h, update_self, if_pos hl]
      · rw [update_of_ne h])
    (fun j => by
      by_cases h : j = W.h
      · rw [h, e₃₁, if_pos hl]
      · rw [e₃₂ j h]; rfl)
    (by rw [e₃₁]) (fun j hj => ⟨by rw [e₃₂ j hj.ne, (hg j hj).1]; exact get_idx (mem_above.2 hj) _,
      fun k => by rw [(hg j hj).2, List.getD_eq_getElem?_getD]; exact getD_zero ..⟩) hE fun C hC => by rw [← him]; exact (if_pos hC).symm
  refine wp_deliver e ?_
  clear e
  refine wp_run _ (by repeat' first | exact Live.Sure.H _ | exact Live.Sure.pure _ | exact Sure.need _ | apply sure_each | apply Live.Sure.bind | apply Live.Sure.mapM | intro _) rfl ?_
  generalize hpub : (⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), im⟩ : Public (setting ρ W)) = pub at v₄ ⊢
  let gid : Dig := g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))
  let box (j : Fin ρ.n) : Box := (.replicate (32 * secretLength (G := setting ρ W) j) 0, 0)
  let a₅ (j : Fin ρ.n) : Box × W.identity.Sig := (box j, sigAt w y j "certify" (g (.h (.certify gid (number (G := setting ρ W) j) (box j)))))
  refine wp_run a₅ (by repeat' first | exact Live.Sure.H _ | exact Live.Sure.pure _ | exact Live.Sure.need _ | apply sure_each | apply Live.Sure.bind | apply Live.Sure.mapM | intro _) (val_each g _ _ _ fun j => by
    simp only [val_bind, val_H, Option.bind_some, val_pure]; rw [val_signed w (said_certify ..)]; rfl) ?_
  refine wp_run (take 64 (g (.f (muAt g ⟨rho, g (.a rho), 0⟩ (format [] []) ++ w1Encode 0))))
    (by unfold Sure; exact fun _ _ _ => trivial) rfl (wp_pure fun q hq z c => ?_)
  subst hpub
  refine final_passes (r := ⟨vw₄, _, update a₅ W.h (b, s₄)⟩) hh hN hR hq (him ▸ sum_cancel D hD _) (fun j => ⟨(listed j).2.1, ?_⟩) (fun j => ?_) c
  · by_cases h : j = W.h
    · rw [h]; simp only [update_self]; exact len
    · simp only [update_of_ne h]; exact List.length_replicate
  · by_cases h : j = W.h
    · rw [h, p₁]; dsimp only; rw [update_self]; exact v₄
    · rw [p₂ j h]; dsimp only; rw [update_of_ne h]; exact verify_sig w (said_certify ..)
end Rime.Mldsa87.MaskedForm.Witness.Controls
