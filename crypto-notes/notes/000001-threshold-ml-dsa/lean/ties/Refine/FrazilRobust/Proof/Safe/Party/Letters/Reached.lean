import Refine.FrazilRobust.Proof.Safe.Party.Letters.Parts
import Refine.FrazilRobust.Proof.Party
import Refine.FrazilRobust.Proof.Holder
import Refine.FrazilRobust.Proof.Party.Base
import Refine.FrazilRobust.Proof.Coordinator.Sets
/-! # A party runs on -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Letters
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open frazil_robust.party (Party Approval)
variable [X : Ext] {aes : Cipher} {M : Memory} {P : Party} {u : ℕ}

omit X in
theorem worded {A} (h : IsParty P A M) (B) : IsParty P B { M with word := B } :=
  ⟨by have := h.same; simp only [Prod.mk.injEq] at this ⊢; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, trivial⟩, h.lists, h.used, h.last⟩
omit X in
theorem fit_worded (h : FitMemory M) (B) : FitMemory { M with word := B } := ⟨h.holder, h.work, h.lists, h.apart⟩
theorem Well.worded (h : Well aes M u) (B) : Well aes { M with word := B } u := ⟨fit_worded h.fit B, h.live, h.busy, h.marks⟩
theorem Well.withdraw (h : Well aes M u) (n) : Well aes (M.withdraw n) u :=
  (Fits.withdraw_ind n (Well aes · u) (fun _ i q => (q.close i none).1) (fun _ _ q => ⟨⟨q.fit.holder, q.fit.work, q.fit.lists, q.fit.apart⟩, q.live, q.busy, q.marks⟩) h).1
omit X in
theorem withdraw_up (M : Memory) (n) : Up 0 M (M.withdraw n) :=
  (Fits.withdraw_ind n (Up 0 M) (fun N i q => by
    have a := (close_same N i none).1; have b := (Fits.close_counts N i none).1
    simp only [counts, Prod.mk.injEq] at a; unfold Up at *; omega) (fun _ _ q => q) ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩).1
/-- Each call adds little to the counts. -/
theorem move_up {x : Ask} {a} (e : x.move aes M = .ok a) : Up 256 M a.2 := by
  have z {N} (h : Up 0 M N) : Up 256 M N := by unfold Up at *; omega
  cases x with
  | answer n A b => exact answers_up _ _ { M with word := A } _ _ e
  | abandon n => cases ok_inj e; split <;> exact z ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | withdraw n => cases ok_inj e; exact z (withdraw_up M _)
  | forget n => cases ok_inj e; exact z (withdraw_up M _)
  | discard => cases ok_inj e; exact z ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
/-- The code follows each call that the steps end. -/
theorem call_spec (S : Sound aes) (h : IsParty P M.word M) (f : FitMemory M) (room : ∀ c ∈ [M.batches, M.attempts, M.begun, M.served], c + 2 ^ 15 < 2 ^ 64)
    {x : Ask} {a} (e : x.move aes M = .ok a) : x.call P ⦃ y => Matches (bytes ·.val = ·) y.1 a.1 ∧ IsParty y.2.1 y.2.2 a.2 ∧ FitMemory a.2 ⦄ := by
  have timed {c : Result Party} {N} (k : c ⦃ P' => IsParty P' M.word N ∧ FitMemory N ⦄) : thenMap c (.Ok (.new _), ·, none) ⦃ y =>
      Matches (bytes ·.val = ·) (y.1 : Res (alloc.vec.Vec U8)) (.ok []) ∧ IsParty y.2.1 y.2.2 { N with word := none } ∧ FitMemory { N with word := none } ⦄ := by
    obtain ⟨P', rfl, q⟩ := spec_imp_exists k
    rw [show thenMap (.ok P') _ = .ok _ from bind_tc_ok ..]
    exact .ret ⟨rfl, worded q.1 none, fit_worded q.2 none⟩
  cases x with
  | answer n A b => exact answering_holds aes S P A _ n b (worded h A) (fit_worded f A) room _ e
  | abandon n => cases ok_inj e; exact timed (timers_holds S.words P _ M n h f).1
  | withdraw n => cases ok_inj e; exact timed (timers_holds S.words P _ M n h f).2.1
  | forget n => cases ok_inj e; exact timed (timers_holds S.words P _ M n h f).2.2.1
  | discard => cases ok_inj e; exact timed (timers_holds S.words P _ M 0#u64 h f).2.2.2.1
/-- The steps of a fair call return unless names clash, and keep what the next ones need. -/
theorem move_well (O : Outside aes) (hu : u < 2 ^ 61) (W : Well aes M u) {x : Ask} (fair : x.Fair) :
    (M.Unclashed → ∃ a, x.move aes M = .ok a) ∧ ∀ a, x.move aes M = .ok a → Well aes a.2 (u + 2 ^ 17) := by
  have timed {N} (h : Well aes N u) : (M.Unclashed → ∃ a, (.ok (.ok [], { N with word := none }) : Move Bytes Memory) = .ok a) ∧
      ∀ a, (.ok (.ok [], { N with word := none }) : Move Bytes Memory) = .ok a → Well aes a.2 (u + 2 ^ 17) :=
    ⟨fun _ => ⟨_, rfl⟩, fun a e => by cases ok_inj e; exact (h.worded none).mono (Nat.le_add_right ..)⟩
  cases x with
  | answer n A b =>
    have t := answers_tends O (W.worded A) hu n.val (b := bytes b.val) (by rw [bytes_length]; exact fair n A b rfl)
    exact ⟨fun c => (t.goes c).imp fun _ q => q.1, fun a e => t.ends _ _ e⟩
  | abandon n => exact timed (by split; exacts [W, W.idle.1])
  | withdraw n => exact timed (W.withdraw _)
  | forget n =>
    have w := W.withdraw n.val
    exact timed ⟨Fits.forget_fit W.fit _, w.live, w.busy, fun o m => w.marks o ((List.dropWhile_sublist _).subset m)⟩
  | discard => exact timed ⟨Fits.discard_fit W.fit, W.live, fun _ c => (by cases c), fun _ c => by cases c⟩
/-- A new holder. -/
theorem new_holder (S : Sound aes) {sh k claims fresh} (hs : ShareOn Robust sh) (hk : Fit k) (few : Few (claims.2).claims.val) :
    holder.Holder.new sh k claims fresh ⦃ r => ∀ h, r = .Ok h → FitHolder h ∧ (Flows h.signer → Live h 0) ⦄ := by
  obtain ⟨seed, H⟩ := claims
  obtain ⟨a, b⟩ := (newHolders_holds aes S).2 sh k seed H fresh few
  by_cases c : Seated sh.group k.terms H
  swap
  · exact spec_mono (a c) fun r e h q => by cases e.symm.trans q
  refine spec_mono (b hs hk c) fun r e h q => ?_
  subst q
  split at e
  swap
  · cases e
  split at e
  swap
  · cases e
  obtain ⟨_, ⟨⟩, rfl, rfl, -, f, ro, si, cr⟩ := e
  refine ⟨f, fun fl => ⟨f, ⟨_, si, fl _ si, le_rfl, rfl⟩, ⟨H, few, c, ro⟩, ?_⟩⟩
  obtain ⟨f1, f8, n, -, s⟩ := c.2.1.numbers
  obtain ⟨e1, e2, e3⟩ := c.2.2.1
  have me := hk.me
  rw [cr.names.1]
  refine ⟨⟨hk.valid, by rw [e1, e2, n], by rw [e3, e2, s], e1 ▸ Bureau.everyone_lt _, ?_⟩, by rw [Bureau.testBit_everyone, ← e1]; simpa using me, cr⟩
  have : members (everyone h.share.group.profile) = Finset.range h.share.group.profile.n.val := Finset.ext fun j => by
    simp only [members, Finset.mem_filter, Finset.mem_range, Bureau.testBit_everyone, decide_eq_true_eq]; omega
  rw [this, Finset.card_range, e2]; omega
theorem reached (O : Outside aes) {s n} (h : Reached aes s n P M) (hn : n ≤ 2 ^ 32) : IsParty P M.word M ∧ FitMemory M ∧
    (∀ c ∈ [M.batches, M.attempts, M.begun, M.served], c ≤ 2 ^ 15 * n) ∧ (Flows s → Well aes M (2 ^ 17 * n)) := by
  induction h with
  | @new sh k claims fresh P hs hk few e es =>
    rw [starting_holds.1] at e
    obtain ⟨r, q, e⟩ := thenMap_ok e
    obtain ⟨_, q', p⟩ := spec_imp_exists (new_holder O.1 (fresh := fresh) hs hk few)
    cases ok_inj (q.symm.trans q')
    rcases r with h | _ <;> cases e
    obtain ⟨f, l⟩ := p h rfl
    have g := starting_holds.2.1 h f
    exact ⟨⟨by simp [toVec_le], by simp [toVec_le], rfl, rfl, bytes_digestOf (by simp [zeros]), rfl, rfl⟩, g, by simp,
      fun fl => ⟨g, l (es ▸ fl), fun _ c => (by cases c), fun _ c => by cases c⟩⟩
  | @call n P M x y a _ fair ec em ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    obtain ⟨_, q, -, p1, p2⟩ := spec_imp_exists (call_spec O.1 i1 i2 (fun c m => by have := i3 c m; omega) em)
    cases ok_inj (ec.symm.trans q)
    have up := move_up em
    refine ⟨by rw [(Parties.fields p1).2.2.2.2]; exact p1, p2, ?_, fun fl => (move_well O (by omega) (i4 fl) fair).2 a em⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Up] at i3 up ⊢
    omega
theorem partyRuns : PartyRuns := fun aes O => ⟨fun sh k claims fresh hs hk few => by
    obtain ⟨r, q, -⟩ := spec_imp_exists (new_holder O.1 (fresh := fresh) hs hk few)
    exact ⟨_, by rw [starting_holds.1, q]; exact bind_tc_ok ..⟩, fun s n P M h hn => by
  obtain ⟨a, b, c, d⟩ := reached O h hn.le
  refine ⟨a, b, fun fl un x fair => ?_⟩
  obtain ⟨y, e⟩ := (move_well O (by omega) (d fl) fair).1 un
  exact ⟨y, e, spec_mono (call_spec O.1 a b (fun k m => by have := c k m; omega) e) fun _ q => ⟨q.1, q.2.1⟩⟩⟩

end Refine.FrazilRobust.Proof.Letters
