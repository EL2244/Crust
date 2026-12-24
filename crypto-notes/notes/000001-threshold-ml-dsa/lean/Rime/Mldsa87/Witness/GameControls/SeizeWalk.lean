import Rime.Mldsa87.Witness.GameControls.SeizeCertify
import Rime.Mldsa87.Witness.GameControls.SeizeWp
open Rime.Mldsa87.Live Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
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
def sigAt (w : WorksIn g) (y : Fin ρ.n → Key) (j : Fin ρ.n) (c : String) (m : Dig) : W.identity.Sig :=
  (W.identity.sign (W.identity.gen (y j)).2 (context c) m.bytes 0).getD (Option.get _ (w.signs 0 "round" 0 0 (.inl rfl) (.inl rfl) (.inl rfl)))
theorem sig_eq (w : WorksIn g) {y j c m} (h : Said g c m) : W.identity.sign (W.identity.gen (y j)).2 (context c) m.bytes 0 = some (sigAt w y j c m) := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 (w.signs (y j) c m 0 h.1 h.2 (.inl rfl))
  rw [sigAt, e]; rfl
theorem val_signed (w : WorksIn g) {y j c m} (h : Said g c m) : Live.val g (signed y j c m) = some (sigAt w y j c m) := sig_eq w h
theorem verify_sig (w : WorksIn g) {y j c m} (h : Said g c m) : W.identity.verify (W.identity.gen (y j)).1 (context c) (B.bytes m) (sigAt w y j c m) :=
  w.sound _ _ _ _ _ (sig_eq w h)
def thirdAt (g : (z : Ora (signer ρ W)) → z.Ans) (ek : W.kem.EK) (vw₂ sid : Dig) (im : PieceSet (setting ρ W) → Vec 8 Fq) (j : Fin ρ.n) :
    ThirdEntry (setting ρ W) × Parcel (setting ρ W) :=
  let e := W.kem.enc ek 0; let ps : Dig := g (.h (.pair e.2 vw₂ (number (G := setting ρ W) j) (number (G := setting ρ W) W.h) e.1))
  let y := hide (zeros (W := W) j W.h) (g (.h (.pad ps))); let n := (above (G := setting ρ W) j).length
  (⟨.replicate n (g (.h (.tag ps y))), 0, .replicate n (idAt g (g (.h (.pairKey (g (.h (.give ps)))))) sid W.h j), none,
    if dealtBy (G := setting ρ W) j = [] then none else some (Prod.fst (g (.h (.image vw₂ j 0))),
      List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn (Prod.snd (g (.h (.image vw₂ j 0))))))⟩, e.1, y)
theorem val_third (ek vw₂ sid im j) : Live.val g (third ek vw₂ sid im j) = some (thirdAt g ek vw₂ sid im j) := rfl
theorem sure_third (ek vw₂ sid im j) : Sure (third (W := W) ek vw₂ sid im j) := fun _ _ _ _ _ _ _ => trivial
attribute [local irreducible] Sure in
theorem sure_pieces (sid) : Sure (pieces (W := W) sid) := by
  unfold pieces
  exact Live.Sure.bind (Live.Sure.mapM _ fun _ => sure_piece ..) fun _ => Live.Sure.bind (Live.Sure.test _) fun _ => Live.Sure.pure _
theorem pieces_some (ps : Passes W) (lt : ρ.t < ρ.n) (sid) : Live.val g (pieces sid) ≠ none := by
  obtain ⟨draw, h₁, h₂⟩ := ps
  let φ (C : PieceSet (setting ρ W)) : Fin 64 × Pair := (0, draw (g (.h (.pieceKey 0 sid C))) (g (.h (.piece sid C 0))))
  have e (C) : Live.val g (piece 0 sid C) = some (φ C) := by
    rw [piece, List.finRange_succ]
    simp only [pieceTries, val_bind, val_H, Option.bind_some, val_need]
    have := h₁ (g (.h (.pieceKey 0 sid C))) (g (.h (.piece sid C 0)))
    refine (congrArg (Option.bind · _) this).trans ?_
    rw [Option.bind_some, if_pos (.inl lt)]; rfl
  simp only [pieces, val_bind, val_test, val_pure]
  rw [val_mapM g _ _ φ fun C _ => e C, Option.bind_some, if_pos fun S hS => h₂ _ _ S hS fun C hC =>
    ⟨_, _, by rw [map_idx (mem_held.2 hC)]; rfl⟩]
  nofun
theorem sum_cancel (D : PieceSet (setting ρ W)) (hD : W.h ∈ D.1) (v : PieceSet (setting ρ W) → Vec 8 Fq) :
    ∑ C : PieceSet (setting ρ W), (if W.h ∉ C.1 then v C else if C = D then -∑ C' : PieceSet (setting ρ W) with W.h ∉ C'.1, v C' else 0) = 0 := by
  rw [sum_ite, sum_ite_eq', if_pos (by simpa using hD), add_neg_cancel]
theorem final_passes {k : Counts} {least weak n seed vk a} {p : Description (setting ρ W)} {r : RecoveryData (setting ρ W)} (hh : W.h ∉ W.C) (hN : 1 ≤ k.qRun)
    (hR : 1 ≤ k.qG) (hn : n ≤ k.qH) (h₀ : ∑ C, r.publicValues.img C = 0)
    (h₁ : ∀ j, Mldsa87.Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
    (h₂ : ∀ j, W.identity.verify (p.keys j) (context "certify") (B.bytes (g (.h (.certify
      (g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues)))))) (number j) (r.certifications j).1)))) (r.certifications j).2) {b}
    (c : Lifted.OneH.Live.Path g (final k least weak (⟨r, [], [], epsilon fun z => Strong.sigDecode z = some ⟨take 64 (g (.f
      (muAt g ⟨r.publicValues.rho, g (.a r.publicValues.rho), 0⟩ (format [] []) ++ w1Encode 0))), 0, fun _ => false⟩⟩, n)
      (st seed vk (some p) [(W.h, a)])) b) : b = true := by
  obtain ⟨o, c₁, c₂⟩ := path_bind_iff.1 c
  have e : Live.val g (check p r) = some ⟨g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))), r.publicValues.rho,
      g (.a r.publicValues.rho), r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩ := by
    simp only [check, val_bind, val_test, val_H, val_all, val_expand, val_pure, Option.bind_some]
    exact step h₁ (step (fun j _ => if_pos (h₂ j)) rfl)
  rw [path_sure (Control.sure_check ..) c₁, show ev g _ = some _ from e] at c₂
  obtain ⟨y, c₃, c₄⟩ := path_bind_iff.1 c₂
  have pk : Group.pk (G := setting ρ W) ⟨g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))), r.publicValues.rho,
      g (.a r.publicValues.rho), r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩ = ⟨r.publicValues.rho, g (.a r.publicValues.rho), 0⟩ := by
    simp only [Group.pk, Group.key, h₀, high_zero]
  rw [pk] at c₃
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ev_point (g := g) r.publicValues.rho (g (.a r.publicValues.rho)) (format [] []))
  rw [path_sure (nd_point ..) c₃, hz] at c₄
  refine (Eq.symm c₄).trans (decide_eq_true ⟨Nat.zero_lt_succ _, ⟨z, rfl, ?_⟩, ⟨hN, ⟨W.h, hh, .inr rfl, by simpa using hR⟩, by simp, by simp [under, sessionIds]⟩, hn⟩)
  split <;> simp [under, Released]
def Ends (g : (z : Ora (signer ρ W)) → z.Ans) (k : Counts) (least : Prop) (weak : Bool) : Except Bool (Output ρ W) → Model.State ρ W → Prop
  | .ok f, s => ∀ n ≤ k.qH, ∀ b, Lifted.OneH.Live.Path g (final k least weak (f, n) s) b → b = true
  | .error b, _ => b = true ∧ ¬ Passes W ∧ ∃ sid, Live.val g (pieces sid) = none
attribute [local irreducible] Sure in
theorem walk (w : WorksIn g) (t : 2 ≤ ρ.t) (n : ρ.n = ρ.t + 1) (last : ∀ j, j ≤ W.h) (D : PieceSet (setting ρ W)) (hD : W.h ∈ D.1)
    (hC : W.C = univ.erase W.h) {k : Counts} (hN : 1 ≤ k.qRun) (hR : 1 ≤ k.qG) (least weak em) (seed) (vk : Keys ρ W)
    (hv : ∀ j, vk j = if j ∉ W.C then some (W.identity.gen (g (.h (.identity (seed j))))).1 else none) :
    Wp g ⟨false, em⟩ (seized D vk) (st seed vk none []) (Ends g k least weak) := by
  have hh : W.h ∉ W.C := by simp [hC]
  have ha : above (G := setting ρ W) W.h = [] := above_last last
  have hl : dealtBy (G := setting ρ W) W.h = [] := led_last last n (by show 1 ≤ ρ.t; omega)
  have sp : Spare vk (epsilon (Spare vk)) := epsilon_spec (w.spare vk)
  have hκ : vk W.h = some (W.identity.gen (g (.h (.identity (seed W.h))))).1 := by rw [hv, if_pos hh]
  unfold seized
  generalize epsilon (Spare vk) = y at sp
  simp only [hκ]
  generalize hp : (⟨[], update (fun j => (W.identity.gen (y j)).1) W.h (W.identity.gen (g (.h (.identity (seed W.h))))).1⟩ : Description (setting ρ W)) = p
  have p₁ : p.keys W.h = (W.identity.gen (g (.h (.identity (seed W.h))))).1 := by rw [← hp]; simp
  have p₂ (j) (h : j ≠ W.h) : p.keys j = (W.identity.gen (y j)).1 := by rw [← hp]; simp [h]
  have named : (none : Option (Description (setting ρ W))) = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, vk j = some (p.keys j) := by
    refine ⟨rfl, by rw [← hp]; exact Nat.zero_lt_succ _, fun i j e => ?_, fun j hj => ?_⟩
    · by_cases a : i = W.h <;> by_cases b : j = W.h
      · rw [a, b]
      · rw [a, p₁, p₂ j b] at e; exact (sp.2 j W.h (by rw [hκ, e])).elim
      · rw [b, p₁, p₂ i a] at e; exact (sp.2 i W.h (by rw [hκ, e])).elim
      · rw [p₂ i a, p₂ j b] at e; exact sp.1 e
    · obtain rfl : j = W.h := by simpa [hC] using hj
      rw [p₁, hκ]
  refine wp_go fun _ s' c => ?_
  obtain rfl : s' = st seed vk (some p) [] := (congrArg Prod.snd (show (_, _) = _ from c)).symm.trans (if_pos named)
  clear c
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
