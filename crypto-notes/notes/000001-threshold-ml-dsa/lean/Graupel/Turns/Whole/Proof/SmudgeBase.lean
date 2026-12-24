import Graupel.Proof.UpHeldMoreAsk
import Graupel.Proof.UpHeldMoreBase
import Graupel.Turns.Whole.Proof.SmudgePlan
import Graupel.Turns.Whole.Proof.SumBase
/-! What each attempt with tokens still owes the box of smudging, and the states that the proof keeps. -/
open Common.Hop
namespace Graupel.Proof.Two.Up.Tokens
export Graupel.Proof.Up.Tokens (Ready serve_refused serve_unclosed serve_untold serve_other serve_untested serve_silent val_close
  val_moment val_more val_ora val_tell val_verdict val_respond)
end Graupel.Proof.Two.Up.Tokens
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Up.Held (val_zero val_le_lost more_h4)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure)
open Graupel.Proof.Sign (Top Caps Name)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (more sum_update)
open scoped ENNReal
variable {Q σ Y : Type} {V : Q → Type} {E : Engine} {C : Caps} {S : Setup E} {T : Table E}

def owes : SmudgeStep → Stage Y → ℕ
  | .value, .picked _ | .lock, .picked _ | .response, .picked _ | .lock, .told _ | .response, .told _ | .response, .locked _ => 1
  | _, _ => 0
/-- The stage keeps the record h. -/
def Holds (v : Stage Y) (h : Kept Y) : Prop := v = .picked h ∨ v = .told h ∨ v = .locked h
structure Sound (C : Caps) (Ok : Kept Y → Prop) (t : Tries Y) (c : SmudgeStep → ℕ) : Prop where
  kept : ∀ τ h, Holds (t.stage τ) h → h.x.τ = τ ∧ Ok h
  cap : t.used.length ≤ C.tries
  count : ∀ k ≠ .reshare, c k + ∑ τ, owes k (t.stage τ) ≤ t.used.length
section
variable {Ok Ok' : Kept Y → Prop} {t : Tries Y} {c : SmudgeStep → ℕ} {g : (z : Sign.Top) → z.Ans E} {τ : Name} {h : Kept Y}
theorem Sound.start : Sound C Ok (.start : Tries Y) 0 :=
  ⟨fun _ _ e => by simp [Up.Tokens.Tries.start, Holds] at e, Nat.zero_le _, fun k _ => by cases k <;> simp [Up.Tokens.Tries.start, owes]⟩
theorem Sound.fresh (s : Sound C Ok .start c) : Sound C Ok' .start c :=
  ⟨fun _ _ e => by simp [Up.Tokens.Tries.start, Holds] at e, s.cap, s.count⟩
theorem Sound.listed (s : Sound C Ok t c) : Sound C Ok t (more c .reshare) :=
  ⟨s.kept, s.cap, fun k hk => by rw [more, update_of_ne hk]; exact s.count k hk⟩
theorem Sound.grown (s : Sound C Ok t c) (x u) : Sound C Ok (t.grown g x u) c := ⟨s.kept, s.cap, s.count⟩
theorem Sound.mark (s : Sound C Ok t c) (j) : Sound C Ok (t.mark τ j) c := ⟨s.kept, s.cap, s.count⟩
theorem Sound.clear (s : Sound C Ok t c) (j z) : Sound C Ok (t.clear τ j z) c := ⟨s.kept, s.cap, s.count⟩
theorem Sound.after (s : Sound C Ok t c) {x b} (r : Ready C S T x t b) (y : Vec 6 Fq × Y) (tk)
    (ok : ∀ o : Seed × Challenge, GoodChallenge o.2 → Ok ⟨x, b, o.1, o.2, tk, y.2⟩) :
    c .nonce < C.tries ∧ Sound C Ok (t.after g S T x b y tk) (more c .nonce) := by
  obtain ⟨-, new, -, room, -⟩ := r
  refine ⟨by have := s.count .nonce nofun; omega, fun τ h e => ?_, room, fun k hk => ?_⟩
  · by_cases a : τ = x.τ
    · subst a
      simp only [Up.Tokens.Tries.after, update_self, Holds] at e
      cases p : x.pick g T y.1 with
      | none => simp [p] at e
      | some o =>
        obtain rfl : ⟨x, b, o.1, o.2, tk, y.2⟩ = h := by simpa [p] using e
        obtain ⟨m, -, p⟩ := Option.bind_eq_some_iff.1 p
        exact ⟨rfl, ok o (Proof.Up.steer_ok g p)⟩
    · simp only [Up.Tokens.Tries.after, update_of_ne a] at e; exact s.kept τ h e
  · have a := s.count k hk
    have u := sum_update (owes k) t.stage x.τ ((x.pick g T y.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, tk, y.2⟩)
    have one (v : Stage Y) : more c .nonce k + owes k v ≤ c k + owes k (.new : Stage Y) + 1 := by
      cases k <;> cases v <;> simp [owes, more]
    have := one ((x.pick g T y.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, tk, y.2⟩)
    simp only [Up.Tokens.Tries.after, List.length_cons]
    rw [new] at u
    omega
theorem Sound.set (s : Sound C Ok t c) {v : Stage Y} {c' : SmudgeStep → ℕ} (kept : ∀ h, Holds v h → Holds (t.stage τ) h)
    (e : ∀ k, c' k + owes k v ≤ c k + owes k (t.stage τ)) : (∀ k ≠ .reshare, c' k ≤ C.tries) ∧ Sound C Ok (t.set τ v) c' := by
  have all (k) (hk : k ≠ .reshare) : c' k + ∑ i, owes k (update t.stage τ v i) ≤ t.used.length := by
    have := s.count k hk; have := sum_update (owes k) t.stage τ v; have := e k; omega
  refine ⟨fun k hk => by have := all k hk; have := s.cap; omega, fun a h u => ?_, s.cap, all⟩
  by_cases n : a = τ
  · subst n; simp only [Up.Tokens.Tries.set, update_self] at u; exact s.kept _ h (kept h u)
  · simp only [Up.Tokens.Tries.set, update_of_ne n] at u; exact s.kept a h u
theorem Sound.told (s : Sound C Ok t c) (e : t.stage τ = .picked h) : c .value < C.tries ∧ Sound C Ok (t.set τ (.told h)) (more c .value) := by
  obtain ⟨a, b⟩ := s.set (τ := τ) (v := .told h) (c' := more c .value) (by simp [e, Holds]) fun k => by cases k <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .value nofun, b⟩
theorem Sound.closed (s : Sound C Ok t c) (e : t.stage τ = .told h) : c .lock < C.tries ∧ Sound C Ok (t.set τ (.locked h)) (more c .lock) := by
  obtain ⟨a, b⟩ := s.set (τ := τ) (v := .locked h) (c' := more c .lock) (by simp [e, Holds]) fun k => by cases k <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .lock nofun, b⟩
theorem Sound.over (s : Sound C Ok t c) : Sound C Ok (t.set τ .over) c :=
  (s.set (by simp [Holds]) fun k => by cases k <;> simp [owes]).2
theorem Sound.responded (s : Sound C Ok t c) (e : Holds (t.stage τ) h) :
    c .response < C.tries ∧ Sound C Ok (t.set τ .over) (more c .response) := by
  obtain ⟨a, b⟩ := s.set (τ := τ) (v := .over) (c' := more c .response) (by simp [Holds]) fun k => by
    rcases e with e | e | e <;> cases k <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .response nofun, b⟩
end

section
variable (R : Rosters S) (H : ℕ) (c : Table E → ℕ → (Party → S.Share) → Code V E Y) (listed : Table E → Rho → Prog Q V Values)
theorem serve_fixed (x) {s : State S Y} (h : s.fixed) : Leaves (fun y => y.2.e = s.e ∧ y.2.fixed) (serve R C H T c listed x s) := by
  rcases x with e | ⟨x, r, off⟩ | ρ
  · show (s.add R e).2.e = _ ∧ _
    rw [State.add, if_neg fun u => u.1 h]; exact ⟨rfl, h⟩
  · exact leaves_map _ fun _ => ⟨rfl, by simp [h]⟩
  · rw [serve]; split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, h⟩]
theorem val_sum (G : (x : Q) → σ → PMF (V x × σ)) (x r off) (s : State S Y) (fin u) :
    Hop.val G fin (serve R C H T c listed (.sum x r off) s) u = Hop.val G (fun y => fin (y.1, { s with t := y.2, fixed := s.fixed || !x.isOra }))
      ((keeping (c (added T s.e)) r off).serve C (R.at r) (added T s.e) x s.t) u := val_map ..
end

variable (R : Rosters S)
def Passed (T : Table E) (h : Kept (With S Y)) : Prop := (R.at h.y.2.1).Takes h.x.set ∧ S.passes (S.eval T h.α) ∧ GoodChallenge h.c
def Long (κ : Keys E) (s : State S Y) : Prop := s.fixed ∧ ¬ R.Short κ (added κ.table s.e)
variable (C) in
structure Good (κ : Keys E) (s : State S Y) (c : SmudgeStep → ℕ) : Prop where
  spare : s.e = 0 ∨ R.spare s.e
  early : ¬ s.fixed → s.t = .start
  lists : c .reshare = s.lists
  sound : Sound C (Passed R (added κ.table s.e)) s.t c
variable {R} {κ : Keys E} {s : State S Y} {c c' : SmudgeStep → ℕ}
theorem Good.start : Good C R κ (State.start : State S Y) 0 := ⟨.inl rfl, fun _ => rfl, rfl, .start⟩
theorem Good.add (h : Good C R κ s c) (e) : Good C R κ (s.add R e).2 c := by
  unfold State.add; split_ifs with u
  exacts [⟨.inr u.2, nofun, h.lists, h.early u.1 ▸ (h.early u.1 ▸ h.sound).fresh⟩, h]
theorem Good.same (h : Good C R κ s c) : Good C R κ { s with fixed := s.fixed || false } c :=
  ⟨h.spare, fun u => h.early (by simpa using u), h.lists, h.sound⟩
theorem Good.next (h : Good C R κ s c) {t : Tries (With S Y)} (u : Sound C (Passed R (added κ.table s.e)) t c') (e : c' .reshare = c .reshare) :
    Good C R κ { s with t := t, fixed := s.fixed || true } c' := ⟨h.spare, by simp, e.trans h.lists, u⟩
theorem Good.listed (h : Good C R κ s c) : Good C R κ { s with lists := s.lists + 1, fixed := true } (more c .reshare) :=
  ⟨h.spare, nofun, by simp [more, h.lists], h.sound.listed⟩
end Graupel.Proof.Two.Up.Tokens.Held
