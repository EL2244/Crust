import Rime.Mldsa87.Masked.Witness.Controls.Same
import Rime.Mldsa87.Masked.Witness.Live.Mask
import Rime.Mldsa87.Witness.Live.All
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds Case sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each goes_lower free take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable Toy forged ev_pointOf game_wins group0 held0 keyState plays_key keyed_key)
open Rime.Mldsa87.Live.Sign (Move Handler Runs logOf ballOf chal w1_length key_length world take_zero Single shareOf_zero image_zero Zero group zero_mem_pieceLaw plays_dealt tableOf)
open Rime.Mldsa87.Live.Sign (mem_whole)
open Rime.Mldsa87.MaskedForm.Ctl
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept pointOf verdict
namespace M
open Rime.Mldsa87.MaskedForm.Masked
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {Qs : ℕ}
theorem session {g : Group (setting ρ (Wd C h Qs))} {a : Fin ρ.n → Share (setting ρ (Wd C h Qs))} (ms : List (Fin ρ.n))
    (n : ms.Nodup) (S : SignerSet (setting ρ (Wd C h Qs))) (c : ∀ i ∈ ms, (a i).i ∈ S.1 ∧ (a i).E = fun _ => 0) (hρ : ρ ∈ rows.take 2)
    (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (m : Fin ρ.K) :
    ∃ l l' L, Runs (T := signer ρ (Wd C h Qs)) Masked.step free hand g a (fun _ => ⟨none, none⟩) (l ++ l') L ∧
      (∀ y ∈ l ++ l', y.i ∈ ms) ∧ l.length = 3 * ms.length ∧ l'.length = ms.length ∧
      (∀ y ∈ l', ∃ i u sd r n, y = ⟨i, .sign u sd, some r, n⟩ ∧ (r m).isSome) ∧ ∃ u, ∀ i ∈ ms,
        (∃ r n, r.isSome ∧ ⟨i, .commit u 0, r, n⟩ ∈ l) ∧ (∃ r n, r.isSome ∧ ⟨i, .reveal u S 0 0 [] (msgOf false), r, n⟩ ∈ l) ∧
        ∃ r n, (r m).isSome ∧ ⟨i, .sign u 0, some r, n⟩ ∈ l' := by
  have e : (Masked.step : Ctl.Step (signer ρ (Wd C h Qs))) = fun g a => Ctl.M.stepWith g a .all :=
    funext fun g => funext fun a => (same ρ _ g a).symm
  rw [e]
  let v : Handler (signer ρ (Wd C h Qs)) := hand
  let u : Dig := v (.h (.handle 0))
  let x := content v g S 0 0 (msgOf false)
  obtain ⟨L₁, r₁, e₁, -⟩ := Runs.phase (st := fun g a => Ctl.M.stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    (fun _ => ⟨none, none⟩) _ (fun _ => .offer) _ _ fun i _ => ⟨offers v g (a i) .all free rfl none none 0, by simp⟩
  obtain ⟨L₂, r₂, e₂, -⟩ := Runs.phase (st := fun g a => Ctl.M.stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    L₁ _ (fun _ => .commit u 0) _ _ fun i hi => ⟨e₁ i hi ▸ commits v g (a i) .all free ⟨rfl, rfl⟩ u 0 none 0
      (fun j => by rw [val_nonce g _ _ _ hw]; rfl), by simp⟩
  obtain ⟨L₃, r₃, e₃, -⟩ := Runs.phase (st := fun g a => Ctl.M.stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    L₂ _ (fun _ => .reveal u S 0 0 [] (msgOf false)) _ _ fun i hi => ⟨e₂ i hi ▸ reveals v g (a i) .all free u 0 _ none S
      0 0 _ (fun _ => rfl) (c i hi).1 (fun _ => (val_cm ..).symm) (fun _ _ => rfl), by simp⟩
  have s (i) (hi : i ∈ ms) := sign_ok .all g (a i) u 0 hρ hw (c i hi).2 x false (ev_mu v _ (fun _ => rfl) _ _) free (some u) 0
    (fun _ j => by simp only [pads]; split <;> simp [hand, sess, x, content]) m
  choose! r pts s using s
  obtain ⟨L₄, r₄, -, -⟩ := Runs.phase (st := fun g a => Ctl.M.stepWith g a .all) (ρ := free) (v := v) (g := g) (a := a) ms n
    L₃ _ (fun _ => .sign u 0) (fun i => some (r i)) _ fun i hi => ⟨e₃ i hi ▸ (s i hi).1, by simp⟩
  refine ⟨_, _, L₄, (r₁.append (r₂.append r₃)).append r₄, fun m hm => ?_, by simp; omega, by simp, fun y hy => ?_,
    u, fun i hi => ⟨⟨_, _, rfl, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩,
      ⟨_, _, rfl, List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩,
      ⟨r i, _, (s i hi).2.1, List.mem_map.2 ⟨i, hi, rfl⟩⟩⟩⟩
  · simp only [List.mem_append, List.mem_map] at hm
    rcases hm with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> exact hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact ⟨_, _, _, _, _, rfl, (s i hi).2.1⟩
end M
theorem sessionMasked_of {ρ : Row} {W : World ρ.n} {pre : Play (Call.Reply (T := Masked.signer ρ W))} {x x' : List (Move (Masked.signer ρ W))}
    {S : SignerSet (Masked.setting ρ W)} {M : Bytes} {m : Fin ρ.K} {ms : List (Fin ρ.n)} {u : Dig} (hm : ∀ j ∈ S.1, j ∉ W.C → j ∈ ms)
    (hr : ∀ j ∈ ms, (recovered (pre ++ (x ++ x').map Move.whole))[j.val]? = some j)
    (h : ∀ i ∈ ms, (∃ r n, Option.isSome r ∧ (⟨i, .commit u 0, r, n⟩ : Move (Masked.signer ρ W)) ∈ x) ∧
      (∃ r n, Option.isSome r ∧ (⟨i, .reveal u S 0 0 [] M, r, n⟩ : Move (Masked.signer ρ W)) ∈ x) ∧
      ∃ r n, (r m).isSome ∧ (⟨i, .sign u 0, some r, n⟩ : Move (Masked.signer ρ W)) ∈ x') :
    SessionMasked (pre ++ (x ++ x').map Move.whole) := by
  refine ⟨S, 0, 0, [], M, m, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, s₁, e₁⟩, ⟨r₂, n₂, s₂, e₂⟩, o, n, a, e⟩ := h j (hm j hj hh)
  obtain ⟨r₁, rfl⟩ := Option.isSome_iff_exists.1 s₁; obtain ⟨r₂, rfl⟩ := Option.isSome_iff_exists.1 s₂
  exact ⟨j.val, 0, u, 0, 0, o, hr j (hm j hj hh), ⟨r₁, List.mem_append_right _ (mem_whole (List.mem_append_left _ e₁))⟩,
    ⟨r₂, List.mem_append_right _ (mem_whole (List.mem_append_left _ e₂))⟩,
    List.mem_append_right _ (mem_whole (List.mem_append_right _ e)), a⟩
end Rime.Mldsa87.MaskedForm.Live.Sign
