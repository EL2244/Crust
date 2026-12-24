import Refine.FrazilRobust.Proof.Safe.Plans
import Refine.FrazilRobust.Proof.Basics
/-! # Scripts and steps that return, and what the engine needs of a holder -/
noncomputable section
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open Refine.SeedEngineFirm (Pen IsSigner IsRoster IsCrew Staffed)
variable {α β σ : Type}

/-! ## Scripts -/
/-- The script returns, and its value meets P. -/
def Ends (x : Calling α) (P : α → Prop) : Prop := ∃ r, x.run = .ok r ∧ ∀ a, r = .ok a → P a
namespace Ends
variable {P : α → Prop} {Q : β → Prop}
theorem pure {a} (h : P a) : Ends (pure a) P := ⟨_, rfl, fun _ e => by cases e; exact h⟩
theorem mono {x} {P' : α → Prop} (h : Ends x P) (h' : ∀ a, P a → P' a) : Ends x P' := let ⟨r, e, p⟩ := h; ⟨r, e, fun a q => h' a (p a q)⟩
theorem bind {x} {f : α → Calling β} (h : Ends x P) (h' : ∀ a, P a → Ends (f a) Q) : Ends (x >>= f) Q := by
  obtain ⟨e | a, u, p⟩ := h
  · exact ⟨_, run_of_error u f, nofun⟩
  · obtain ⟨r, v, q⟩ := h' a (p a rfl); exact ⟨r, (run_of_ok u f).trans v, q⟩
theorem map {x} {g : α → β} (h : Ends x fun a => Q (g a)) : Ends (g <$> x) Q := h.bind fun _ p => .pure p
theorem plainly {x : Except Abort α} (h : ∀ a, x = .ok a → P a) : Ends (plainly x) P := ⟨x, rfl, h⟩
theorem test {c : Prop} {e} : Ends (test c e) fun _ => c := plainly fun _ h => by by_contra n; simp [need, n] at h
theorem ask {x : Result α} (h : x ⦃ P ⦄) : Ends (ask x) P :=
  let ⟨a, e, p⟩ := spec_imp_exists h; ⟨_, ask_run e, fun _ q => by cases q; exact p⟩
theorem call {x : Result (Res α)} (h : x ⦃ r => ∀ a, r = .Ok a → P a ⦄) : Ends (call x) P := by
  obtain ⟨r, rfl, p⟩ := spec_imp_exists h
  exact ⟨toExcept r, bind_tc_ok .., fun a e => by cases r <;> cases e; exact p _ rfl⟩
theorem changed {x : Result (Res Unit × α)} (h : x ⦃ r s => r = .Ok () → P s ⦄) : Ends (changed x) P := by
  obtain ⟨⟨r, s⟩, rfl, p⟩ := spec_imp_exists h
  exact ⟨_, bind_tc_ok .., fun a e => by cases r <;> cases e; exact p rfl⟩
theorem rich {x : Option α} (h : x.isSome) (h' : ∀ a, x = some a → P a) : Ends (rich x) P := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; exact .pure (h' a rfl)
theorem demand {c : Prop} (h : c) : Ends (demand c) fun _ => True := by rw [demand_pos h]; exact .pure trivial
theorem tried {x : Try α} (h : x.run.isSome) (h' : ∀ a, x.run = some (.ok a) → P a) : Ends (tried x) P := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨r, by rw [FrazilRobust.tried, e]; rfl, fun a q => h' a (q ▸ e)⟩
/-- A fold, where I k holds after k items. -/
theorem foldlM {l : List α} {f : β → α → Calling β} (I : ℕ → β → Prop) {b} (h0 : I 0 b)
    (h : ∀ k (hk : k < l.length) b, I k b → Ends (f b l[k]) (I (k + 1))) : Ends (l.foldlM f b) (I l.length) := by
  induction l generalizing b I with
  | nil => exact .pure h0
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact (h 0 (by simp) b h0).bind fun c p => ih (fun k => I (k + 1)) p fun k hk b q => h (k + 1) (by simpa using hk) b q
theorem mapM {l : List α} {f : α → Calling β} {R : α → β → Prop} (h : ∀ a ∈ l, Ends (f a) (R a)) : Ends (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ p => (ih fun b m => h b (by simp [m])).bind fun _ q => .pure (.cons p q)
end Ends

/-! ## Steps -/
/-- The steps return, and their end meets Q. -/
def Goes (x : Acts σ α) (s : σ) (Q : Except Abort α → σ → Prop) : Prop := ∃ r, x.run s = .ok r ∧ Q r.1 r.2
namespace Goes
variable {s : σ} {Q : Except Abort β → σ → Prop}
theorem pure {b} (h : Q (.ok b) s) : Goes (pure b) s Q := ⟨_, rfl, h⟩
theorem throw {e} (h : Q (.error e) s) : Goes (throw e) s Q := ⟨_, rfl, h⟩
theorem mono {x} {Q' : Except Abort β → σ → Prop} (h : Goes x s Q) (h' : ∀ r t, Q r t → Q' r t) : Goes x s Q' :=
  let ⟨r, e, p⟩ := h; ⟨r, e, h' _ _ p⟩
theorem bind {x : Acts σ α} {f : α → Acts σ β} {P : Except Abort α → σ → Prop} (h : Goes x s P)
    (ho : ∀ a t, P (.ok a) t → Goes (f a) t Q) (he : ∀ e t, P (.error e) t → Q (.error e) t) : Goes (x >>= f) s Q := by
  obtain ⟨⟨e | a, t⟩, u, p⟩ := h
  · exact ⟨(.error e, t), by rw [acts_bind, u, bind_tc_ok], he e t p⟩
  · obtain ⟨r, v, q⟩ := ho a t p; exact ⟨r, by rw [acts_bind, u, bind_tc_ok]; exact v, q⟩
theorem get {f : σ → Acts σ β} (h : Goes (f s) s Q) : Goes (get >>= f) s Q :=
  bind (P := fun r t => r = .ok s ∧ t = s) ⟨_, acts_get s, rfl, rfl⟩ (by rintro _ _ ⟨⟨⟩, rfl⟩; exact h) (by rintro _ _ ⟨⟨⟩, -⟩)
theorem becomes {t} {f : Unit → Acts σ β} (h : Goes (f ()) t Q) : Goes (becomes t >>= f) s Q :=
  bind (P := fun r u => r = .ok () ∧ u = t) ⟨_, rfl, rfl, rfl⟩ (by rintro _ _ ⟨-, rfl⟩; exact h) (by rintro _ _ ⟨⟨⟩, -⟩)
theorem modify {g} {f : Unit → Acts σ β} (h : Goes (f ()) (g s) Q) : Goes (modify g >>= f) s Q :=
  bind (P := fun r u => r = .ok () ∧ u = g s) ⟨_, acts_modify g s, rfl, rfl⟩ (by rintro _ _ ⟨-, rfl⟩; exact h) (by rintro _ _ ⟨⟨⟩, -⟩)
/-- A script at the end of the steps, and before more of them. -/
theorem ends {x : Calling β} {P : β → Prop} (h : Ends x P) (ho : ∀ a, P a → Q (.ok a) s) (he : ∀ e, Q (.error e) s) : Goes (inside x) s Q := by
  obtain ⟨r, e, p⟩ := h
  refine ⟨(r, s), by rw [inside_run, e]; exact bind_tc_ok .., ?_⟩
  cases r
  exacts [he _, ho _ (p _ rfl)]
theorem inside {x : Calling α} {f : α → Acts σ β} {P : α → Prop} (h : Ends x P) (ho : ∀ a, P a → Goes (f a) s Q) (he : ∀ e, Q (.error e) s) :
    Goes (inside x >>= f) s Q :=
  bind (P := fun r t => t = s ∧ ∀ a, r = .ok a → P a) (ends h (fun _ p => ⟨rfl, fun _ e => by cases e; exact p⟩) fun _ => ⟨rfl, nofun⟩)
    (by rintro a _ ⟨rfl, p⟩; exact ho a (p a rfl)) (by rintro e _ ⟨rfl, -⟩; exact he e)
theorem map {x : Acts σ α} {g : α → β} (h : Goes x s fun r t => Q (r.map g) t) : Goes (g <$> x) s Q := by
  rw [acts_map]; exact h.bind (fun _ _ p => .pure p) fun _ _ p => p
theorem catch' {x : Acts σ β} {f : Abort → Acts σ β} {P : Except Abort β → σ → Prop} (h : Goes x s P)
    (ho : ∀ a t, P (.ok a) t → Q (.ok a) t) (he : ∀ e t, P (.error e) t → Goes (f e) t Q) : Goes (tryCatch x f) s Q := by
  obtain ⟨⟨e | a, t⟩, u, p⟩ := h
  · obtain ⟨r, v, q⟩ := he e t p; exact ⟨r, by rw [acts_catch, u, bind_tc_ok]; exact v, q⟩
  · exact ⟨(.ok a, t), by rw [acts_catch, u, bind_tc_ok], ho a t p⟩
/-- A fold, where I k holds after k items and E after a refusal. -/
theorem foldlM {l : List α} {f : β → α → Acts σ β} (I : ℕ → β → σ → Prop) (E : Abort → σ → Prop) {b} (h0 : I 0 b s)
    (h : ∀ k (hk : k < l.length) b t, I k b t → Goes (f b l[k]) t fun r u => match r with | .ok c => I (k + 1) c u | .error e => E e u) :
    Goes (l.foldlM f b) s fun r u => match r with | .ok c => I l.length c u | .error e => E e u := by
  induction l generalizing b s I with
  | nil => exact .pure h0
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact (h 0 (by simp) b s h0).bind (fun c t p => ih (fun k => I (k + 1)) p fun k hk b u q => h (k + 1) (by simpa using hk) b u q) fun _ _ p => p
end Goes

/-! ## Holders -/
/-- Among each 256 uses of the pen, one gives a signature. -/
def Pours (p : Pen) : Prop := ∀ text n, n < 2 ^ 63 → ∃ m sig, m ≤ n + 256 ∧ Pen.Gives { p with uses := n } text m sig
/-- What calls of the engine need of a holder, after u uses at most of its key for claims. -/
structure Live (h : holder.Holder) (u : ℕ) : Prop where
  fit : FitHolder h
  signer : ∃ p, IsSigner h.signer p ∧ Pours p ∧ p.uses ≤ u ∧ p.me = h.keys.me.val
  roster : ∃ H, Few H.claims.val ∧ Seated h.share.group h.keys.terms H ∧ IsRoster h.roster (boardOf h.share.group H)
  crew : Staffed h.keys.terms h.crew.preparers.val ∧ h.crew.preparers.val.testBit h.keys.me.val ∧
    IsCrew h.keys (bytes h.share.group.kid.val) h.crew.preparers.val h.crew
theorem Live.mono {h u u'} (L : Live h u) (e : u ≤ u') : Live h u' :=
  ⟨L.fit, let ⟨p, a, b, c, d⟩ := L.signer; ⟨p, a, b, c.trans e, d⟩, L.roster, L.crew⟩
/-- Only the signer has changed, by 512 uses at most. -/
def Signed (h : holder.Holder) (u : ℕ) (h' : holder.Holder) : Prop := h' = { h with signer := h'.signer } ∧ Live h' (u + 512)
/-- An answer has under 2^50 bytes. -/
def Brief (r : Except Abort Bytes) : Prop := ∀ a, r = .ok a → a.length < 2 ^ 50

end Refine.FrazilRobust.Proof
