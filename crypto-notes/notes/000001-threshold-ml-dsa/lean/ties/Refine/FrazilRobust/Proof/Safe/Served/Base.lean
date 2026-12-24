import Refine.FrazilRobust.Proof.Basics
import Refine.FrazilRobust.Statement.Safe
/-! # Rules for scripts and steps that return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
variable {α β γ σ : Type}

/-- The script returns, and a value meets Q. -/
def Ends (x : Calling α) (Q : α → Prop) : Prop := ∃ r, x.run = .ok r ∧ ∀ a, r = .ok a → Q a
namespace Ends
variable {Q : β → Prop} {f : α → Calling β}
theorem pure {b} (h : Q b) : Ends (pure b) Q := ⟨_, rfl, fun _ e => by cases e; exact h⟩
theorem refuse (e : Abort) : Ends (plainly (.error e)) Q := ⟨_, rfl, nofun⟩
theorem mono {x : Calling β} {P : β → Prop} (h : Ends x P) (k : ∀ b, P b → Q b) : Ends x Q := let ⟨r, e, q⟩ := h; ⟨r, e, fun a c => k a (q a c)⟩
theorem bind {x : Calling α} {P : α → Prop} (h : Ends x P) (k : ∀ a, P a → Ends (f a) Q) : Ends (x >>= f) Q := by
  obtain ⟨e | a, u, q⟩ := h
  · exact ⟨_, run_of_error u f, nofun⟩
  · obtain ⟨r, v, w⟩ := k a (q a rfl)
    exact ⟨r, (run_of_ok u f).trans v, w⟩
theorem map {x : Calling α} {g : α → β} (h : Ends x fun a => Q (g a)) : Ends (g <$> x) Q := h.bind fun _ => pure
theorem ask {x : Result β} (h : x ⦃ Q ⦄) : Ends (ask x) Q :=
  let ⟨_, e, q⟩ := spec_imp_exists h; ⟨_, ask_run e, fun _ c => by cases c; exact q⟩
theorem asked {x : Result β} {b} (e : x = .ok b) (h : Q b) : Ends (FrazilRobust.ask x) Q := ask (e ▸ (spec_ok _).2 h)
theorem call {x : Result (Res β)} (h : x ⦃ r => ∀ b, r = .Ok b → Q b ⦄) : Ends (call x) Q := by
  obtain ⟨r, e, q⟩ := spec_imp_exists h
  refine ⟨toExcept r, by rw [e]; exact bind_tc_ok .., fun a c => ?_⟩
  cases r <;> cases c; exact q _ rfl
theorem changed {x : Result (Res Unit × β)} (h : x ⦃ r => r.1 = .Ok () → Q r.2 ⦄) : Ends (changed x) Q := by
  obtain ⟨⟨r, s⟩, e, q⟩ := spec_imp_exists h
  refine ⟨(toExcept r).map fun _ => s, by rw [e]; exact bind_tc_ok .., fun a c => ?_⟩
  cases r <;> cases c; exact q rfl
theorem plainly {x : Except Abort β} (h : ∀ b, x = .ok b → Q b) : Ends (plainly x) Q := ⟨_, rfl, h⟩
theorem test (c : Prop) (e) : Ends (test c e) fun _ => c := ⟨_, rfl, fun _ u => by by_contra k; simp [need, k] at u⟩
theorem rich {x : Option β} (h : ∃ b ∈ x, Q b) : Ends (rich x) Q := by obtain ⟨b, e, q⟩ := h; cases e; exact pure q
theorem some {x : Option β} (h : x.isSome) : Ends (FrazilRobust.rich x) (x = Option.some ·) :=
  let ⟨b, e⟩ := Option.isSome_iff_exists.1 h; rich ⟨b, e, e⟩
theorem demand {c : Prop} (h : c) : Ends (demand c) fun _ => True := by rw [demand_pos h]; exact pure trivial
theorem tried {x : Try β} (h : x.run.isSome) : Ends (tried x) fun _ => True := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨r, by rw [FrazilRobust.tried, e]; rfl, fun _ _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {x y : Calling β} (h : c → Ends x Q) (k : ¬ c → Ends y Q) : Ends (if c then x else y) Q := by
  split; exacts [h ‹_›, k ‹_›]
theorem unless' {x : Calling β} (h : Ends x Q) : Ends (unless' x) fun o => ∀ b ∈ o, Q b := by
  obtain ⟨r, e, q⟩ := h
  refine ⟨.ok r.toOption, by rw [FrazilRobust.unless', e]; exact bind_tc_ok .., fun a c b m => ?_⟩
  cases c; cases r <;> cases m; exact q _ rfl
/-- A fold under an invariant on the items that are done. -/
theorem fold {g : β → α → Calling β} (I : List α → β → Prop) (l : List α) {b} (h0 : I [] b)
    (hs : ∀ d a r c, l = d ++ a :: r → I d c → Ends (g c a) (I (d ++ [a]))) : Ends (l.foldlM g b) (I l) := by
  suffices ∀ r d c, l = d ++ r → I d c → Ends (r.foldlM g c) (I l) from this l [] b rfl h0
  intro r
  induction r with
  | nil => exact fun d c e k => pure (by simpa [e] using k)
  | cons a r ih => exact fun d c e k => (hs d a r c e k).bind fun c' k' => ih (d ++ [a]) c' (by simp [e]) k'
theorem each {g : α → Calling β} {R : α → β → Prop} (l : List α) (h : ∀ a ∈ l, Ends (g a) (R a)) : Ends (l.mapM g) (List.Forall₂ R l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun b hb => (ih fun x m => h x (by simp [m])).bind fun _ k => pure (.cons hb k)
end Ends

/-- The script gives a value that meets Q. -/
def Sure (x : Calling α) (Q : α → Prop) : Prop := ∃ a, x.run = .ok (.ok a) ∧ Q a
namespace Sure
variable {Q : β → Prop} {f : α → Calling β}
theorem pure {b} (h : Q b) : Sure (pure b) Q := ⟨_, rfl, h⟩
theorem mono {x : Calling β} {P : β → Prop} (h : Sure x P) (k : ∀ b, P b → Q b) : Sure x Q := let ⟨a, e, q⟩ := h; ⟨a, e, k a q⟩
theorem bind {x : Calling α} {P : α → Prop} (h : Sure x P) (k : ∀ a, P a → Sure (f a) Q) : Sure (x >>= f) Q :=
  let ⟨a, u, q⟩ := h; let ⟨b, v, w⟩ := k a q; ⟨b, (run_of_ok u f).trans v, w⟩
theorem map {x : Calling α} {g : α → β} (h : Sure x fun a => Q (g a)) : Sure (g <$> x) Q := h.bind fun _ => pure
theorem ask {x : Result β} (h : x ⦃ Q ⦄) : Sure (ask x) Q := let ⟨_, e, q⟩ := spec_imp_exists h; ⟨_, ask_run e, q⟩
theorem some {x : Option β} (h : x.isSome) : Sure (rich x) (x = Option.some ·) := by
  obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.1 h; exact pure rfl
theorem demand {c : Prop} (h : c) : Sure (demand c) fun _ => True := by rw [demand_pos h]; exact pure trivial
theorem each {g : α → Calling β} {R : α → β → Prop} (l : List α) (h : ∀ a ∈ l, Sure (g a) (R a)) : Sure (l.mapM g) (List.Forall₂ R l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun b hb => (ih fun x m => h x (by simp [m])).bind fun _ k => pure (.cons hb k)
theorem ends {x : Calling β} (h : Sure x Q) : Ends x Q := let ⟨_, e, q⟩ := h; ⟨_, e, fun _ c => by cases c; exact q⟩
end Sure
/-- The steps give a value that meets Q with the state after it. -/
def Passes (x : Acts σ α) (s : σ) (Q : α → σ → Prop) : Prop := ∃ a t, x.run s = .ok (.ok a, t) ∧ Q a t
namespace Passes
variable {Q : β → σ → Prop} {f : α → Acts σ β} {s : σ}
theorem pure {b} (h : Q b s) : Passes (pure b) s Q := ⟨_, _, rfl, h⟩
theorem mono {x : Acts σ β} {P : β → σ → Prop} (h : Passes x s P) (k : ∀ b t, P b t → Q b t) : Passes x s Q :=
  let ⟨a, t, e, q⟩ := h; ⟨a, t, e, k a t q⟩
theorem bind {x : Acts σ α} {P : α → σ → Prop} (h : Passes x s P) (k : ∀ a t, P a t → Passes (f a) t Q) : Passes (x >>= f) s Q :=
  let ⟨a, t, u, q⟩ := h; let ⟨b, t', v, w⟩ := k a t q; ⟨b, t', by rw [acts_bind, u, bind_tc_ok]; exact v, w⟩
theorem map {x : Acts σ α} {g : α → β} (h : Passes x s fun a => Q (g a)) : Passes (g <$> x) s Q := acts_map g x ▸ h.bind fun _ _ => pure
theorem last {x : Calling β} (h : Sure x (Q · s)) : Passes (inside x) s Q :=
  let ⟨a, e, q⟩ := h; ⟨a, s, by rw [inside_run, e]; exact bind_tc_ok .., q⟩
theorem inside {x : Calling α} {P : α → Prop} (h : Sure x P) (k : ∀ a, P a → Passes (f a) s Q) : Passes (inside x >>= f) s Q :=
  (last (Q := fun a t => P a ∧ t = s) (h.mono fun _ c => ⟨c, rfl⟩)).bind fun a _ c => c.2 ▸ k a c.1
theorem get {f : σ → Acts σ β} (h : Passes (f s) s Q) : Passes (get >>= f) s Q :=
  bind (P := fun a t => a = s ∧ t = s) ⟨_, _, acts_get s, rfl, rfl⟩ fun _ _ c => by rw [c.1, c.2]; exact h
theorem becomes {t} {f : Unit → Acts σ β} (h : Passes (f ()) t Q) : Passes (becomes t >>= f) s Q :=
  bind (P := fun _ u => u = t) ⟨_, _, becomes_run .., rfl⟩ fun _ _ c => c ▸ h
theorem ending {x : Calling α} {P : α → Prop} {f : Except Abort α → Acts σ β} (h : Ends x P) (he : ∀ e, Passes (f (.error e)) s Q)
    (ho : ∀ a, P a → Passes (f (.ok a)) s Q) : Passes (ending x >>= f) s Q := by
  obtain ⟨r, e, q⟩ := h
  refine inside (P := (· = r)) ⟨r, by rw [e]; exact bind_tc_ok .., rfl⟩ fun a c => ?_
  subst c
  rcases a with x | a
  exacts [he x, ho a (q a rfl)]
theorem ite {c : Prop} [Decidable c] {x y : Acts σ β} (h : c → Passes x s Q) (k : ¬ c → Passes y s Q) : Passes (if c then x else y) s Q := by
  split; exacts [h ‹_›, k ‹_›]
end Passes
/-- Calls for accounts, where each prover has its case and rows unless one is refused. -/
theorem inquiry_ends {U ask beside} {l : List α} {f : α → Calling (Bytes × seed_engine.firm.account.sheet.Sheet)} {R : α → _ → Prop}
    (h : ∀ a ∈ l, Ends (f a) (R a)) : Sure (inquiryOf U ask beside (l.map f)) fun o => ∀ I ∈ o, ∃ y, List.Forall₂ R l y ∧
      I = ⟨Script.set U, bytesOf ask, bytesOf (y.getLast?.elim [] (·.1)), bytesOf beside, vec (y.map (·.2)), none⟩ := by
  obtain ⟨r, e, q⟩ := Ends.each l h
  refine ⟨_, by rw [inquiryOf, List.mapM_map, Function.id_comp, e]; exact bind_tc_ok .., fun I m => ?_⟩
  rcases r with _ | y <;> cases m
  exact ⟨y, q y rfl, rfl⟩

/-! ## Sets of holders -/
theorem setOf_lt {n : ℕ} {l : List ℕ} (h : ∀ j ∈ l, j < n) : setOf l < 2 ^ n := by
  suffices ∀ U < 2 ^ n, l.foldl (fun U j => U ||| 2 ^ j) U < 2 ^ n from this 0 (Nat.two_pow_pos n)
  induction l with
  | nil => exact fun _ k => k
  | cons a l ih => exact fun U k => ih (fun j m => h j (by simp [m])) _ (Nat.or_lt_two_pow k (Nat.pow_lt_pow_right (by omega) (h a (by simp))))
theorem rising_lt {U n j : ℕ} (h : U < 2 ^ n) (m : j ∈ rising U) : j < n := by
  by_contra c
  have := (List.mem_filter.1 m).2
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at this
  cases this
theorem rising_32 {U j : ℕ} (m : j ∈ rising U) : j < 32 := List.mem_range.1 (List.mem_filter.1 m).1
theorem rising_le (U : ℕ) : (rising U).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
theorem those_lt {n : ℕ} {l : List ℕ} (h : ∀ j ∈ l, j < n) (f) : those l f < 2 ^ n := setOf_lt fun j m => h j (List.mem_filter.1 m).1
theorem ldiff_lt {U n : ℕ} (h : U < 2 ^ n) (V : ℕ) : U.ldiff V < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [Nat.testBit_ldiff, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) hi))]; rfl
theorem set_val {U : ℕ} (h : U < 2 ^ 32) : (Script.set U).val = U := Nat.mod_eq_of_lt h
theorem set_lt {U n : ℕ} (h : U < 2 ^ n) : (Script.set U).val < 2 ^ n := (Nat.mod_le ..).trans_lt h
theorem set_self (U : U32) : Script.set U.val = U := UScalar.eq_of_val_eq (set_val U.hBounds)

end Refine.FrazilRobust.Proof.Served
