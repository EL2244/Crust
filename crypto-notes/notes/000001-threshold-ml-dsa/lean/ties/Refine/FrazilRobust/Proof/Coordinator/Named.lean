import Refine.FrazilRobust.Proof.Coordinator.Base
/-! # A certificate names holders -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open Refine.SeedEngineFirm (signerSet Rising)
variable {α β : Type} {g : Group} {t : Terms} {B : Board} {n : ℕ}

theorem except_ok {x : Except Abort α} {f : α → Except Abort β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem orElse_ok {e} {x : Option α} {a} (h : orElse e x = .ok a) : x = some a := by cases x <;> simp_all [orElse]
theorem try_ok {x : Try α} {f : α → Try β} {y} (h : x >>= f = some (.ok y)) : ∃ a, x = some (.ok a) ∧ f a = some (.ok y) := by
  rcases x with _ | e | a
  · cases h
  · cases h
  · exact ⟨a, rfl, h⟩
theorem foldlM_keeps {f : β → α → Except Abort β} (P : β → Prop) (hf : ∀ b a c, P b → f b a = .ok c → P c) {l : List α} {b c} (h0 : P b)
    (h : l.foldlM f b = .ok c) : P c := by
  induction l generalizing b with
  | nil => cases h; exact h0
  | cons a l ih => rw [List.foldlM_cons] at h; obtain ⟨d, e, k⟩ := except_ok h; exact ih (hf _ _ _ h0 e) k
theorem signerSet_lt {l : List SeedEngineFirm.Entry} (h : ∀ e ∈ l, e.by' < n) : signerSet l < 2 ^ n := by
  rw [show signerSet l = setOf (l.map (·.by')) by simp [signerSet, setOf, List.foldl_map]]
  exact setOf_lt (by simpa using h)
theorem judged_lt {setup b U} (hB : B.keys.length = t.n.val) (h : SeedEngineFirm.judged t setup B b = .ok U) : U < 2 ^ t.n.val := by
  rcases b with _ | ⟨c, x⟩
  · cases h
  simp only [SeedEngineFirm.judged] at h
  split at h
  · obtain ⟨V, e, k⟩ := except_ok h
    obtain rfl : V = U := by split at k <;> cases k; rfl
    obtain ⟨l, e, k⟩ := except_ok e
    have r : Rising t l := by have := Option.filter_eq_some_iff.1 (orElse_ok e); simp only [decide_eq_true_eq] at this; tauto
    split at k
    swap; · cases k
    have lt := Nat.or_lt_two_pow (signerSet_lt r.2) (Nat.pow_lt_pow_right one_lt_two (hB ▸ (‹_ ∧ _› : SeedEngineFirm.Signs .. ∧ _).1.1))
    refine foldlM_keeps (· < 2 ^ t.n.val) (fun u i v hu ev => ?_) (Nat.two_pow_pos _) k
    obtain ⟨w, ew, ⟨⟩⟩ := except_ok (show _ >>= (fun w => pure (u ||| w)) = _ from ev)
    obtain ⟨_, -, ew⟩ := except_ok ew
    obtain ⟨_, -, ⟨⟩⟩ := except_ok ew
    exact Nat.or_lt_two_pow hu ((Nat.sub_le ..).trans_lt lt)
  split at h
  swap; · cases h
  obtain ⟨V, e, k⟩ := except_ok h
  obtain rfl : V = U := by split at k <;> cases k; rfl
  obtain ⟨s, -, e⟩ := except_ok e
  obtain ⟨l, e, k⟩ := except_ok e
  have r : Rising t l := by have := Option.filter_eq_some_iff.1 (orElse_ok e); simp only [decide_eq_true_eq] at this; tauto
  split at k
  swap; · cases k
  obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 (orElse_ok k)
  refine Nat.or_lt_two_pow ((Nat.sub_le ..).trans_lt (signerSet_lt r.2)) (signerSet_lt fun y m => ?_)
  rw [List.mem_singleton.1 (List.mem_filter.1 m).1, ← hB]
  exact (‹_ ∧ _› : SeedEngineFirm.Claimed .. ∧ _).1.2.2.1
theorem sketchJudged_lt {ring b y} (h : SeedEngineFirm.sketchJudged t B ring b = .ok y) : y.2.2.1.by' < t.n.val ∧ y.2.2.2.1 < 2 ^ t.n.val := by
  obtain ⟨l, e, k⟩ := except_ok h
  have r : Rising t l := by have := Option.filter_eq_some_iff.1 (orElse_ok e); simp only [decide_eq_true_eq] at this; tauto
  obtain ⟨o, e, k⟩ := except_ok k
  split at k <;> cases k
  refine ⟨by tauto, ?_⟩
  have e := orElse_ok e
  simp only [SeedEngineFirm.openedBy, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨-, _, -, _, -, rfl⟩ := e
  exact (Nat.sub_le ..).trans_lt (signerSet_lt r.2)
theorem namedIn_lt {b U} (ht : Serves t g.profile) (hB : B.keys.length = g.profile.n.val) (h : namedIn g t B b = some (.ok U)) :
    U < 2 ^ g.profile.n.val := by
  rw [← ht.1] at hB ⊢
  unfold namedIn at h
  split at h
  swap; · exact judged_lt hB (Option.some.inj h)
  obtain ⟨_, -, h⟩ := try_ok h
  obtain ⟨⟨y, ring, k, dl⟩, -, h⟩ := try_ok h
  obtain ⟨⟨pair, on, e, off, key, mask⟩, s, h⟩ := try_ok h
  obtain ⟨_, -, h⟩ := try_ok h
  obtain ⟨v, -, h⟩ := try_ok h
  obtain ⟨_, -, h⟩ := try_ok h
  cases h
  have := sketchJudged_lt (Option.some.inj s)
  refine Nat.or_lt_two_pow this.2 ?_
  split
  exacts [Nat.two_pow_pos _, Nat.pow_lt_pow_right one_lt_two this.1]

end Refine.FrazilRobust.Proof.Bureau
