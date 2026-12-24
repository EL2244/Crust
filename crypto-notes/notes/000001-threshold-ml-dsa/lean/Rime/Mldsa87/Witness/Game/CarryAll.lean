import Rime.Mldsa87.Proof.HashBytes.WideCarry
import Rime.Mldsa87.Witness.Game.CarryStep
import Rime.Mldsa87.Witness.Game.Plan
import Rime.Mldsa87.Witness.GameControls.NeverBase
import Rime.Proof.Core.Wit.Base
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} {W : World ρ.n} {τ : Table ρ W}
theorem free_before {r x s l s'} (go : Goes τ (Controls.answer r x) s l s') (h : ¬ Marked s') : ¬ Marked s := by
  induction go with
  | nil => exact h
  | @cons s _ _ y _ _ m _ ih => exact fun ⟨a, ha, e⟩ => ih h ⟨a, (leaves_at τ (answer_keeps r x y s) _ m).1.subset ha, e⟩
theorem follows {w : Wire (setting ρ W)} (S : (Joined.code w).Sound) (z : Sizes w) (ht : ρ.t ≤ 8) (hk : ρ.K ≤ 900)
    (hR : ∀ z, ¬ Whole.Rare z (τ z)) {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} (hg : ∀ z, g z ∈ (Φ.ν z).support)
    (hc : ∃ o a, Lifted.OneH.Live.Path g (Φ.shown o) a) (h : ∀ y, Good (Joined.code w) y → fixed g (Φ.text y) = .pure (τ y)) : Follows Φ τ g := by
  have c {α : Type} {p : X (signer ρ W) α} {P a} (u : Proper (Good (Joined.code w)) Whole.Rare p P) (m : Lifted.OneH.Live.Path τ p a) :
      Lifted.OneH.Live.Path g (p.via Φ.text) a ∧ P a :=
    (Wide.Carry.proper_carry h hR u a (path_iff.1 m)).imp_left path_iff.2
  have moves {r x s l s'} (go : Goes τ (Controls.answer r x) s l s') (n : ¬ Marked s') (i : Kept s) :
      Goes g (fun m s => (Controls.answer r x m s).via Φ.text) s l s' ∧ Kept s' := by
    induction go with
    | nil s => exact ⟨.nil s, i⟩
    | @cons s s₁ _ y _ l m go ih =>
      have k := c (proper_move S z ht hk r x y s i) (path_iff.2 m)
      have t := ih n (k.2.resolve_right (free_before go n))
      exact ⟨.cons (path_iff.1 k.1) t.1, t.2⟩
  refine ⟨hg, hc, fun y m => (c (proper_opening S z) m).1, fun y r x l s m go n => ?_, fun y b n m => (c (proper_challenge S n) m).1⟩
  have k := moves go (fun ⟨a, ha, e⟩ => n a ha e) (c (proper_opening S z) m).2
  exact ⟨k.1, fun _ _ _ _ _ u m => (c (proper_tested S z _ _ _ _ k.2 u) m).1⟩
theorem via_self {Z α : Type} {V : Z → Type} (p : Prog Z V α) : p.via (fun z => call z) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem follows_typed (hτ : ∀ z, τ z ∈ z.law.support) : Follows (Model.typed _) τ τ := by
  have e {α : Type} (p : X (signer ρ W) α) : p.via (Model.typed _).text = p := via_self p
  exact ⟨hτ, ⟨.f [], _, rfl⟩, fun _ m => by rwa [e], fun _ _ _ _ _ _ go _ => ⟨by simp only [e]; exact go, fun _ _ _ _ _ _ m => by rwa [e]⟩,
    fun _ _ _ m => by rwa [e]⟩
theorem carries : Carries := fun ρ hρ W τ hτ hA hR => by
  refine ⟨⟨τ, follows_typed hτ⟩, fun w wired whole => ?_⟩
  have n := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ ρ.t ≤ 8 ∧ ρ.K ≤ 900) ρ hρ
  have S := Joined.sound hρ wired
  have z : Sizes w := Joined.sizes hρ wired
  refine ⟨Wide.Carry.table _ τ, follows S z n.2.1 n.2.2 hR ?_ ⟨.inr [], _, rfl⟩ (Wide.Carry.good_read S hA)⟩
  exact fun z : Wide.Spot ⊕ Hash => match z with
    | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
    | .inr (.o _) => PMF.mem_support_uniformOfFintype (α := B _) _ | .inr (.a _) => PMF.mem_support_uniformOfFintype (α := Mat) _
end Rime.Mldsa87.MaskedForm.Witness
