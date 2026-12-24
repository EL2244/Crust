import Rime.Mldsa87.Witness.GameControls.SeizeStep
import Rime.Mldsa87.Witness.Live.KeyWin
open Rime.Mldsa87.MaskedForm.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight hide_ones hide_zero hide_zeros image_zero lead_some length_others mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins recovered started
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff path_each_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : (z : Ora (signer ρ W)) → z.Ans) (x : Tests)
def plain : (y : Ora (signer ρ W) ⊕ Move ρ W) → Model.State ρ W → X (signer ρ W) (Two Ora.Ans Move.Reply y × Model.State ρ W)
  | .inl z, s => (·, s) <$> call z
  | .inr y, s => Model.answer x y s
theorem via_self {Z α : Type} {V : Z → Type} (p : Prog Z V α) : p.via (fun z => call z) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem host_plain : host x (typed (signer ρ W)) = plain x := by
  funext y s; cases y; exacts [rfl, via_self _]
def Wp (p : Play ρ W α) (s : Model.State ρ W) (Q : Except Bool α → Model.State ρ W → Prop) : Prop :=
  ∀ v s', Lifted.OneH.Live.Path g (p.run.serve (plain x) s) (v, s') → Q v s'
variable {g x} {s : Model.State ρ W} {Q : Except Bool β → Model.State ρ W → Prop}
theorem wp_bind {p : Play ρ W α} {f : α → Play ρ W β}
    (h : Wp g x p s fun v s' => match v with | .ok a => Wp g x (f a) s' Q | .error b => Q (.error b) s') : Wp g x (p >>= f) s Q := by
  intro v s' c
  rw [show (p >>= f).run = p.run >>= ExceptT.bindCont f from rfl, serve_seq] at c
  obtain ⟨⟨a, u⟩, c₁, c₂⟩ := path_bind_iff.1 c
  have := h a u c₁
  cases a with
  | ok a => exact this _ _ c₂
  | error b => cases c₂; exact this
theorem wp_pure {a : β} (h : Q (.ok a) s) : Wp g x (pure a) s Q := fun _ _ c => by cases c; exact h
theorem wp_throw {b} (h : Q (.error b) s) : Wp g x (throw b) s Q := fun _ _ c => by cases c; exact h
theorem wp_go {y : Move ρ W} {f : y.Reply → Play ρ W β} (h : ∀ r s', Lifted.OneH.Live.Path g (Model.answer x y s) (r, s') → Wp g x (f r) s' Q) :
    Wp g x (go y >>= f) s Q := wp_bind fun v s' c => by
  obtain ⟨⟨r, u⟩, c₁, c₂⟩ := path_bind_iff.1 c
  cases c₂; exact h _ _ c₁
theorem path_own {p : X (signer ρ W) α} {a s'} (c : Lifted.OneH.Live.Path g ((p.via fun z => call (Sum.inl z)).serve (plain x) s) (a, s')) :
    Lifted.OneH.Live.Path g p a ∧ s' = s := by
  induction p with
  | ret b => cases c; exact ⟨rfl, rfl⟩
  | draw q k ih => obtain ⟨b, hb, c⟩ := c; exact ⟨⟨b, hb, (ih b c).1⟩, (ih b c).2⟩
  | ask z k ih => exact ih _ c
theorem wp_own {b} {p : Y (signer ρ W) α} {f : α → Play ρ W β}
    (h : ∀ o, Lifted.OneH.Live.Path g p.run o → o.elim (Q (.error b) s) fun a => Wp g x (f a) s Q) : Wp g x (run b p >>= f) s Q :=
  wp_bind (wp_bind fun v s' c => by
    change Lifted.OneH.Live.Path g (Prog.serve (plain x) (Except.ok <$> p.run.via fun z => call (Sum.inl z)) s) _ at c
    rw [serve_map] at c
    obtain ⟨⟨o, u⟩, c₁, c₂⟩ := path_map_iff.1 c
    cases c₂
    obtain ⟨c₃, rfl⟩ := path_own c₁
    have := h o c₃
    cases o; exacts [wp_throw this, wp_pure this])
theorem wp_run {b} {p : Y (signer ρ W) α} {f : α → Play ρ W β} (a : α) (sure : Sure p) (e : Live.val g p = some a) (h : Wp g x (f a) s Q) :
    Wp g x (run b p >>= f) s Q := wp_own fun o c => by rw [path_sure sure c]; exact (show ev g p.run = some a from e) ▸ h

abbrev st (seed : Fin ρ.n → Key) (vk : Keys ρ W) (p : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Option (Run (setting ρ W)))) : Model.State ρ W :=
  ⟨seed, vk, p, runs, [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
theorem path_opening {y} (c : Lifted.OneH.Live.Path g setup y) : ∃ seed, y.2 = st seed y.1 none [] ∧
    ∀ j, y.1 j = if j ∉ W.C then some (W.identity.gen (g (.h (.identity (seed j))))).1 else none := by
  obtain ⟨seed, -, c⟩ := path_bind_iff.1 c
  obtain ⟨xi, c', e⟩ := path_bind_iff.1 c
  cases e
  refine ⟨seed, rfl, fun j => ?_⟩
  have := path_each_iff.1 c' j
  by_cases h : j ∉ W.C
  · rw [if_pos h] at this ⊢; have e : some _ = xi j := this; simp only [← e]; rfl
  · rw [if_neg h] at this ⊢; have e : none = xi j := this; simp only [← e]; rfl
theorem wp_deliver {seed vk p i a r o} {f : Option (Model.Message ρ W) → Play ρ W β} (e : Live.val g (Model.round x p (seed i) i a r) = some o)
    (h : Wp g x (f (some o.1)) (st seed vk (some p) [(i, o.2)]) Q) :
    Wp g x (go (.deliver 0 r) >>= f) (st seed vk (some p) [(i, some a)]) Q := wp_go fun _ _ c => by
  obtain ⟨u, c₁, c₂⟩ := path_bind_iff.1 c
  rw [path_sure (Key.sure_round p _ i x a r) c₁, show ev g _ = some o from e] at c₂
  cases c₂; exact h
theorem zero_sig (o : Out) : Strong.sigDecode (epsilon fun z => Strong.sigDecode z =
    some ⟨take 64 o, 0, fun _ => false⟩) = some ⟨take 64 o, 0, fun _ => false⟩ := epsilon_spec (forged_exists o)
theorem use_zero (A : Mat) (c : Fin 256 → ℤ) : (fun i => useHint false ((A.app (0 : Vec 7 Fq) -
    scale c fun i => (((0 : Vec 8 (Fin 1024)) i).val * 2 ^ 13 : Fq)) i)) = 0 := by
  funext i; simp [Mat.app, scale, ringMul, useHint_form, decompose_form, modpm, q]
theorem high_zero : high 0 = 0 := by funext i; simp [high_form, modpm]
def muAt (g : (z : Ora (signer ρ W)) → z.Ans) (k : PK) (m : Bytes) : Bytes := take 64 (g (.f (take 64 (g (.f k.encode)) ++ m)))
theorem ev_point (rho A m) : (ev g (pointOf (fun y => call (Ora.f y)) ⟨rho, A, 0⟩ m (epsilon fun z => Strong.sigDecode z =
    some ⟨take 64 (g (.f (muAt g ⟨rho, A, 0⟩ m ++ w1Encode 0))), 0, fun _ => false⟩))).isSome := by
  rw [pointOf, zero_sig]
  simp only [Option.elim_some, verify, recompute, digest, ev_bind, ev_pure, ev_call, use_zero]
  rw [if_pos ⟨by simp [size, centred], rfl⟩]; rfl
theorem nd_point (k m y) : NoDraw (pointOf (fun y => (call (Ora.f y) : X (signer ρ W) _)) k m y) := by
  unfold pointOf; cases Strong.sigDecode y
  · trivial
  · exact fun _ _ _ _ _ _ _ => trivial
end Rime.Mldsa87.MaskedForm.Witness.Controls
