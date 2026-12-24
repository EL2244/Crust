import Rime.Mldsa87.Witness.Honest.KeyCertify
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Witness.Controls Rime.Mldsa87.Live.Control
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {α β : Type} {g : (z : Ora (signer ρ W)) → z.Ans}
def Ends (g : (z : Ora (signer ρ W)) → z.Ans) (p : Run ρ W α) (Q : Except Bool α → Prop) : Prop := ∀ v, Lifted.OneH.Live.Path g p.run v → Q v
theorem ends_bind {p : Run ρ W α} {f : α → Run ρ W β} {Q} (h : Ends g p fun | .ok a => Ends g (f a) Q | .error b => Q (.error b)) :
    Ends g (p >>= f) Q := fun v c => by
  obtain ⟨a, c₁, c₂⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g (p.run >>= ExceptT.bindCont f) v from c)
  have := h a c₁
  cases a with
  | ok a => exact this _ c₂
  | error b => cases c₂; exact this
theorem ends_then {p : Run ρ W α} {f : α → Run ρ W β} {Q} (a : α) (h : Ends g p (· = .ok a)) (k : Ends g (f a) Q) : Ends g (p >>= f) Q :=
  ends_bind fun v c => by rw [h v c]; exact k
theorem ends_must {b} {p : Y (signer ρ W) α} {Q} (h : ∀ o, Lifted.OneH.Live.Path g p.run o → Q (o.elim (.error b) .ok)) : Ends g (must b p) Q :=
  ends_bind fun v c => by
    obtain ⟨o, c', rfl⟩ := path_map_iff.1 (show Lifted.OneH.Live.Path g (Except.ok <$> p.run) v from c)
    have := h o c'
    cases o <;> exact fun _ e => by cases e; exact this
theorem ends_sure {b} {p : Y (signer ρ W) α} {a} (s : Sure p) (e : Live.val g p = some a) : Ends g (must b p) (· = .ok a) :=
  ends_must fun o c => by rw [path_sure s c, show ev g p.run = some a from e]; rfl
theorem ends_known {a : α} : Ends g (known (some a)) (· = .ok a) := fun _ c => Eq.symm c
theorem ends_some : ∀ (n : ℕ) (f : Fin n → Run ρ W α) (P : Fin n → α → Prop), (∀ i, Ends g (f i) fun v => ∃ a, v = .ok a ∧ P i a) →
    Ends g (each n f) fun v => ∃ a, v = .ok a ∧ ∀ i, P i (a i)
  | 0, _, _, _ => fun _ c => ⟨_, Eq.symm c, fun i => i.elim0⟩
  | n + 1, f, P, h => ends_bind fun v c => by
    obtain ⟨a, rfl, x⟩ := h 0 v c
    refine ends_bind fun u c' => ?_
    obtain ⟨b, rfl, y⟩ := ends_some n _ (fun i => P i.succ) (fun i => h i.succ) u c'
    exact fun _ e => ⟨_, Eq.symm e, Fin.cases x y⟩
theorem ends_each {n : ℕ} {f : Fin n → Run ρ W α} (φ : Fin n → α) (h : ∀ i, Ends g (f i) (· = .ok (φ i))) : Ends g (each n f) (· = .ok φ) :=
  fun v c => let ⟨a, e, k⟩ := ends_some n f (fun i a => a = φ i) (fun i v c => ⟨_, h i v c, rfl⟩) v c; e.trans (congrArg _ (funext k))
theorem ends_turn {x p seed} {a : Fin ρ.n → Mldsa87.Run (setting ρ W)} {r φ} (h : ∀ i, Live.val g (Model.round x p (seed i) i (a i) (r i)) = some (φ i)) :
    Ends g (turn x p seed (fun i => some (a i)) r) (· = .ok φ) :=
  ends_each φ fun i => ends_then _ ends_known (ends_sure (Key.sure_round _ _ _ _ _ _) (h i))
theorem first_path (d : Rite ρ W) (i) {o} (c : Lifted.OneH.Live.Path d.g (round1 d.p (d.seed i) i).run o) :
    ∃ r, ∀ r' : Fin ρ.n → Key, r' i = r → o = some (.one (Rite.e₁ { d with r := r' } i), Rite.a₁ { d with r := r' } i) := by
  obtain ⟨r, -, c⟩ := c
  refine ⟨r, fun r' e => ?_⟩
  subst e
  let d' : Rite ρ W := { d with r := r' }
  have k : Live.val d.g ((above i).mapM fun j => do H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) = some (d'.e₁ i).deals :=
    val_mapM _ _ _ _ fun j _ => by rw [val_bind]; erw [d'.val_pay]; rfl
  have s : Sure (T := signer ρ W) ((above i).mapM fun j => do H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) :=
    Live.Sure.mapM _ fun _ => Live.Sure.bind (sure_payload _ _ _) fun _ => Live.Sure.H _
  obtain ⟨u, c₁, c₂⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path d.g (OptionT.run ((above i).mapM fun j => do
    H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) >>= _) o from c)
  obtain rfl : u = _ := (path_sure s c₁).trans k
  exact Eq.symm c₂
theorem redraw_passes (hρ : ρ.L = 1) (e : ρ.n = ρ.t) (t : 1 ≤ ρ.t) {y : Pair} (h : ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 →
    (setting ρ W).check i S.1 (shareOf (fun _ => y) i S)) : (setting ρ W).redraw (scaled y) := by
  refine Bool.or_eq_true_iff.2 (.inr ?_)
  let i : Fin ρ.n := ⟨0, by omega⟩
  have k := h i ⟨univ, by simp [e]⟩ (mem_univ _)
  let C : PieceSet (setting ρ W) := ⟨univ.erase i, by simp [e]⟩
  rwa [shareOf, sum_eq_single C (fun D _ n => ?_) (by simp), show (setting ρ W).weight i univ C.1 = 1 by simp [C, hρ, sdiff_erase], one_smul] at k
  have m : i ∈ D.1 := by
    by_contra m
    exact n (Subtype.ext (eq_of_subset_of_card_le (fun j hj => mem_erase.2 ⟨fun q => m (q ▸ hj), mem_univ _⟩) (C.2.trans D.2.symm).le))
  simp [m]
theorem piece_passes (hρ : ρ ∈ allowed) {draw : Key → Dig → Pair}
    (h₁ : ∀ key lab, ρ.dist.draw (W.prf.use key (.piece lab)) = some (draw key lab))
    (h₂ : ∀ (E : PieceSet (setting ρ W) → Pair) i (S : SignerSet (setting ρ W)), i ∈ S.1 → (∀ C, i ∉ C.1 → ∃ key lab, E C = draw key lab) →
      (setting ρ W).check i S.1 (shareOf E i S)) (seed sid C) : ∃ r key lab, Live.val g (piece seed sid C) = some (r, draw key lab) := by
  obtain ⟨t, n⟩ := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ (ρ.t < ρ.n ∨ ρ.n = ρ.t ∧ ρ.L = 1)) ρ hρ
  rw [piece, List.finRange_succ]
  simp only [pieceTries, val_bind, val_H, Option.bind_some, h₁, val_need]
  exact ⟨_, _, _, by
    rw [if_pos (n.imp_right fun n => redraw_passes n.2 n.1 t fun i S m => h₂ _ i S m fun _ _ => ⟨_, _, rfl⟩)]; rfl⟩
theorem ceremony_at (hρ : ρ ∈ allowed) (w : Serves g) (e p seed) (l : ∀ i, p.keys i = (W.identity.gen (g (.h (.identity (seed i))))).1) :
    ∀ o ∈ (fixed g (ceremony ⟨false, e⟩ p seed).run).support, (o = .error true ∧ ¬ Controls.Passes W ∧ ∃ rs sid, Live.val g (drawn rs sid) = none) ∨
      ∃ m k, o = .ok m ∧ (∀ i, (m.got i).1 = k) ∧ k.A = g (.a k.rho) ∧ Agreed k m.E fun i => (m.got i).2 := by
  intro o ho
  have t := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ hρ
  let d₀ : Rite ρ W := ⟨g, p, seed, 0, 0, w⟩
  revert o
  simp only [← path_iff]
  refine ends_bind fun v c => ?_
  obtain ⟨o₁, rfl, k⟩ := ends_some _ _ (fun i a => ∃ r, ∀ r' : Fin ρ.n → Key, r' i = r →
      a = (.one (Rite.e₁ { d₀ with r := r' } i), Rite.a₁ { d₀ with r := r' } i)) (fun i => ends_must fun o c => by
    obtain ⟨r, k⟩ := first_path d₀ i c
    exact ⟨_, by rw [k (fun _ => r) rfl]; rfl, r, fun r' q => Option.some.inj ((k _ rfl).symm.trans (k r' q))⟩) v c
  choose r k using k
  let d₁ : Rite ρ W := { d₀ with r := r }
  let d : Rite ρ W := { d₁ with N := fun C => (Live.val g (piece (d₁.seedOf C) d₁.toss.2 C)).getD 0 }
  obtain rfl : o₁ = fun i => (.one (d.e₁ i), d.a₁ i) := funext fun i => k i r rfl
  refine ends_then d.e₁ (ends_each _ fun _ => ends_known) (ends_then _ (ends_turn fun i => d.val_one i _)
    (ends_then d.e₂ (ends_each _ fun _ => ends_known) (ends_then d.vw₁
      (ends_sure ((Live.Sure.H _).bind fun _ => sure_view _ _ _) (by rw [val_bind]; exact val_viewAt ..)) (ends_bind (ends_must fun o c => ?_)))))
  have one (C) : Live.val g (do piece (← H (.dealDraw (d.rs (← need (dealer C))) (.seed C))) d.toss.2 C) =
      Live.val g (piece (d.seedOf C) d.toss.2 C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    simp only [val_bind, val_need, hj, Rite.seedOf, Option.bind_some, val_H, Option.elim_some]; rfl
  have v : o = Live.val g (drawn d.rs d.toss.2) := path_sure (q := (drawn d.rs d.toss.2).run)
    (Live.Sure.bind (Live.Sure.mapM _ fun _ => (Live.Sure.need _).bind fun _ => (Live.Sure.H _).bind fun _ => sure_piece _ _ _) fun _ =>
      (Live.Sure.test _).bind fun _ => Live.Sure.pure _) c
  have v' := v
  by_cases all : ∀ C, (Live.val g (piece (d.seedOf C) d.toss.2 C)).isSome
  swap
  · obtain ⟨C, hC⟩ := not_forall.1 all
    rw [drawn, val_bind, val_mapM_none _ _ _ C (mem_parts C) ((one C).trans (Option.not_isSome_iff_eq_none.1 hC))] at v
    subst v
    refine .inl ⟨rfl, fun ⟨draw, h₁, h₂⟩ => hC ?_, _, _, v'.symm⟩
    obtain ⟨_, _, _, q⟩ := piece_passes (g := g) hρ h₁ h₂ (d.seedOf C) d.toss.2 C
    rw [q]; rfl
  have got (C) : Live.val g (piece (d.seedOf C) d.toss.2 C) = some (d.N C) := by
    obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 (all C)
    exact q.trans (congrArg some (congrArg (Option.getD · 0) q).symm)
  have n : d.Drawn := fun C j hj => by have := got C; rwa [Rite.seedOf, hj] at this
  have E : (fun C => (((pieceSets (setting ρ W)).map d.N)[(pieceSets _).idxOf C]?.map (·.2)).getD 0) = fun C => (d.N C).2 :=
    funext fun C => by rw [map_idx (mem_parts C)]; rfl
  rw [drawn, val_bind, val_mapM _ _ _ d.N fun C _ => (one C).trans (got C), Option.bind_some] at v
  simp only [E, val_bind, val_test, val_pure, ite_bind] at v
  split at v <;> subst v
  swap
  · next q =>
    refine .inl ⟨rfl, fun ⟨draw, h₁, h₂⟩ => q fun i S m => h₂ _ i S m fun C _ => ?_, _, _, v'.symm⟩
    obtain ⟨_, a, b, q⟩ := piece_passes (g := g) hρ h₁ h₂ (d.seedOf C) d.toss.2 C
    exact ⟨a, b, congrArg Prod.snd (Option.some.inj ((got C).symm.trans q))⟩
  rename_i c'
  refine ends_then _ (ends_turn fun i => d.val_two i l n e) (ends_then _ (ends_each _ fun _ => ends_known)
    (ends_then _ (ends_turn fun i => d.val_three i _) (ends_then _ (ends_each _ fun _ => ends_known)
    (ends_then _ (ends_turn fun i => d.val_four i t n c' e) (ends_then _ (ends_each _ fun _ => ends_known)
    (ends_then () (ends_sure (Live.Sure.test _) ((val_test_some ..).2 fun _ => rfl)) (ends_then _
      (ends_each _ fun i => ends_sure (sure_recover _ _ _ _) (d.val_recover i t n c' l)) fun _ q => .inr ⟨_, d.group, Eq.symm q,
        fun _ => rfl, rfl, fun _ => rfl, fun i => ⟨rfl, fun C h => d.share_piece h, fun j h => ?_⟩⟩)))))))
  exact (d.share_key h).trans ((d.key_symm h).trans (d.share_key h.symm).symm)
theorem ceremony_holds : Ceremony := fun _ hρ _ w g e p seed l o ho =>
  (ceremony_at hρ (serves w g) e p seed l o ho).imp (fun h => ⟨h.1, h.2.1⟩) id
end Rime.Mldsa87.MaskedForm.Witness.Honest
