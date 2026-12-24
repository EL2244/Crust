import Flurry.Proof.GuardNext
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Prog
/-! # Guards: each step of the code without guards meets Next -/
noncomputable section
open Common
namespace Flurry.Guard
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} (rho : Rho) (A : Mat) (m : Mem G) (K : Mid G)

theorem next_step (x : Call G) : Leaves (fun r => Next (m, K) r.2) ((step (code A) rho A x).run (m, K)) := by
  have s0 := Same.refl K
  have n0 : Next (m, K) (m, K) := .same s0
  have ns (K') (h : Same K K') : Next (m, K) (m, K') := .same h
  have fr {m' K'} (h : Same K K') (o t e r f i) : Next (m, K) (m', K') := .frame h o t e r f i
  cases x with
  | g x => exact leaves_map' _ fun _ => n0
  | h y => exact leaves_map' _ fun _ => n0
  | peek => exact n0
  | name i p => exact fr s0 rfl rfl rfl rfl (fun _ h => h) (.refl _)
  | offer grp i =>
    rw [step, run_mem]
    exact lv_test n0 fun _ => lv_sec (offer_grew A grp i) (fun _ ⟨⟨_, h⟩, _⟩ => .same h) fun o _ h =>
      next_offer ⟨grp, i, o.1⟩ (h.2 o rfl)
  | «open» o e sum =>
    rw [step, run_mem]
    refine lv_need n0 fun a ha => lv_test n0 fun c => lv_sec (key_logged A e) (fun _ h => ns _ h.1) ?_
    rintro kid K' ⟨h, _, ⟨⟩, hl⟩
    exact lv_sec (quiet_open A _ _ _ K') (fun _ t => ns _ (h.same t)) fun _ _ t =>
      next_open _ _ (h.same t) ha c.2.2.2.1 (t.1 hl)
  | finish κ sp sum =>
    rw [step, run_mem]
    refine lv_need n0 fun k _ => ?_
    cases k.done with
    | some d => exact n0
    | none =>
      refine lv_quiet (quiet_pads A _ _ _ _) s0 ns fun _ _ h => lv_quiet (quiet_turns A _) h ns fun _ _ h => ?_
      refine lv_sec (keep_grew A _ _ _ _ _) (fun _ t => ns _ (h.same (t.1 rfl))) fun _ _ t => ?_
      obtain ⟨b, t⟩ := t.2 (by simp)
      exact next_finish _ (h.grew t)
  | agree κ j =>
    rw [step, run_mem]
    exact lv_need n0 fun _ _ => lv_test n0 fun _ => lv_quiet (quiet_give A _ _ _ _) s0 ns fun _ _ h =>
      fr h rfl rfl rfl rfl (fun _ h => h) (.refl _)
  | vouch κ =>
    rw [step, run_mem]
    exact lv_need n0 fun _ _ => lv_need n0 fun _ _ => lv_test n0 fun _ => fr s0 rfl rfl rfl rfl (fun _ h => h) (.refl _)
  | check κ tag =>
    rw [step, run_mem]
    exact lv_need n0 fun _ _ => lv_need n0 fun _ _ => lv_test n0 fun _ =>
      lv_quiet (.each fun _ => .ite _ (quiet_take A _ _ _ _ _) (.pure _)) s0 ns fun _ _ h =>
      lv_test (ns _ h) fun _ => fr h rfl rfl rfl rfl (fun _ h => h) (.refl _)
  | commit κ =>
    rw [step, run_mem]
    refine lv_need n0 fun k _ => lv_sec (commit_grew A k) (fun _ ⟨_, h, _⟩ => by cases h) ?_
    rintro o K' ⟨_, ⟨⟩, h⟩
    exact next_commit ⟨κ, o.1, o.2, none⟩ h
  | reveal κ τ salt S L sum msg =>
    rw [step, run_mem]
    refine lv_need n0 fun k _ => lv_need n0 fun d _ => lv_need n0 fun a ha => lv_test n0 fun c =>
      lv_quiet (still_muOf A _ _).lift s0 ns fun _ _ h => lv_quiet (quiet_reveal A _ _ _ _ _) h ns fun _ _ h => ?_
    refine next_token h rfl rfl rfl rfl rfl (by rintro _ ⟨⟩; simp) fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨a, ha, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1⟩
    · exact .inl hx
  | answer τ sd =>
    rw [step, run_mem]
    have gone {m' : Mem G} (o e f i t) (r : m'.revealed = m.revealed) (K') (h : Same K K') : Next (m, K) (m', K') :=
      next_token (τ := τ) (a' := none) h o e f i t (by simp) fun x hx => .inl (r ▸ hx)
    refine lv_need n0 fun a _ => lv_need n0 fun ct _ => lv_need n0 fun k _ => ?_
    rw [run_put]
    have g := gone (m' := { m with tokens := update m.tokens τ none }) rfl rfl rfl rfl rfl rfl
    exact lv_quiet (quiet_pads A _ _ _ _) s0 g fun _ _ h => lv_quiet (quiet_spins A _) h g fun _ _ h =>
      lv_quiet (still_fips A _).lift h g fun _ _ h => lv_quiet (still_fips A _).lift h g fun _ _ h =>
      lv_quiet (quiet_H A _) h g fun _ _ h => lv_quiet (quiet_answer A _ _ _ _ _ _ _ _) h g fun _ _ h =>
      by apply gone <;> first | rfl | exact h
  | enter grp i r ds sum v =>
    rw [step, run_mem]
    exact lv_test n0 fun _ => lv_quiet (quiet_turns A _) s0 ns fun _ _ h =>
      lv_quiet (quiet_enter A _ _ _ _ _ _ _) h ns fun _ _ h =>
      fr h rfl rfl rfl rfl (fun _ h => h) (List.sublist_cons_self _ _)
  | give κ j nu γ =>
    rw [step, run_mem]
    exact lv_need n0 fun _ _ => lv_test n0 fun _ => lv_quiet (quiet_give A _ _ _ _) s0 ns fun _ _ h =>
      fr h rfl rfl rfl rfl (fun _ h => h) (.refl _)
  | take κ J γ tag =>
    rw [step, run_mem]
    exact lv_need n0 fun _ _ => lv_need n0 fun _ _ =>
      lv_quiet (.each fun _ => .ite _ (quiet_take A _ _ _ _ _) (.pure _)) s0 ns fun _ _ h =>
      fr h rfl rfl rfl rfl (fun _ h => h) (.refl _)
end Flurry.Guard
