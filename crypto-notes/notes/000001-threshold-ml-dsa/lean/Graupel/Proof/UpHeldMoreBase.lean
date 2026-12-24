import Graupel.Proof.UpMoreBase
open Common.Hop Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure)
open Graupel.Proof.Sign (Engine Top Caps Name)
open Graupel.Proof.Up.Sums (owes more sum_update)
open scoped ENNReal
variable {Q σ τ' α Y Y' : Type} {V : Q → Type} {E : Engine} {C : Caps} {S : Setup E} {T : Table E}

theorem val_zero {H : (x : Q) → σ → PMF (V x × σ)} {P : α → Prop} {p : Prog Q V α} (l : Leaves P p) {fin : α → σ → ℝ≥0∞}
    (h : ∀ a s, P a → fin a s = 0) (s : σ) : Hop.val H fin p s = 0 := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (h a s l)
  | draw q k ih => rw [val_draw]; simp [fun b => ih b (l b) s, avg]
  | ask x k ih => rw [val_ask]; simp [fun r : V x × σ => ih r.1 (l r.1) r.2, avg]
theorem val_le_lost {h : (x : Q) → σ → PMF (V x × σ)} {h' : (x : Q) → τ' → PMF (V x × τ')} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ' → ℝ≥0∞} (Rel : σ → τ' → Prop) (dead : σ → Prop) (lost : ∀ a s, dead s → fin a s = 0)
    (stay : ∀ x s F, dead s → (∀ r s', dead s' → F (r, s') = 0) → avg (h x s) F = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → (∀ r s', dead s' → F (r, s') = 0) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q V α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  have zero (p : Prog Q V α) : ∀ s, dead s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s d => (val_ret ..).trans (lost a s d)
    | draw q k ih => intro s d; rw [val_draw]; simp [fun b => ih b s d, avg]
    | ask x k ih => intro s d; rw [val_ask]; exact stay x s _ d fun r s' => ih r s'
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih => intro s t e; rw [val_ask, val_ask]; exact step x s t _ _ e (fun r => ih r) fun r => zero (k r)

structure Sound (C : Caps) (Ok : Kept Y → Prop) (t : Tries Y) (c : SmudgeStep → ℕ) : Prop where
  kept : ∀ τ h, t.stage τ = .picked h ∨ t.stage τ = .told h → h.x.τ = τ ∧ Ok h
  cap : t.used.length ≤ C.tries
  count : ∀ k ≠ .reshare, c k + ∑ τ, owes k (t.stage τ) ≤ t.used.length
section
variable {Ok Ok' : Kept Y → Prop} {t : Tries Y} {c : SmudgeStep → ℕ} {g : (z : Sign.Top) → z.Ans E} {τ : Name} {h : Kept Y}
theorem Sound.start : Sound C Ok (Tries.start : Tries Y) 0 :=
  ⟨fun _ _ e => by simp [Tries.start] at e, Nat.zero_le _, fun k _ => by cases k <;> simp [Tries.start, owes]⟩
theorem Sound.fresh (s : Sound C Ok Tries.start c) : Sound C Ok' Tries.start c := ⟨fun _ _ e => by simp [Tries.start] at e, s.cap, s.count⟩
theorem Sound.listed (s : Sound C Ok t c) : Sound C Ok t (more c .reshare) :=
  ⟨s.kept, s.cap, fun k hk => by rw [more, update_of_ne hk]; exact s.count k hk⟩
theorem Sound.grown (s : Sound C Ok t c) (x u) : Sound C Ok (t.grown g x u) c := ⟨s.kept, s.cap, s.count⟩
theorem Sound.after (s : Sound C Ok t c) {x b} (r : Ready C S T x t b) (y : Vec 6 Fq × Y)
    (ok : ∀ o : Seed × Challenge, GoodChallenge o.2 → Ok ⟨x, b, o.1, o.2, y.2⟩) : c .nonce < C.tries ∧ Sound C Ok (t.after g T x b y) (more c .nonce) := by
  obtain ⟨-, new, -, room, -⟩ := r
  refine ⟨by have := s.count .nonce nofun; omega, fun τ h e => ?_, room, fun k hk => ?_⟩
  · by_cases a : τ = x.τ
    · subst a
      simp only [Tries.after, update_self] at e
      cases p : x.pick g T y.1 with
      | none => simp [p] at e
      | some o =>
        obtain rfl : ⟨x, b, o.1, o.2, y.2⟩ = h := by simpa [p] using e
        obtain ⟨m, -, p⟩ := Option.bind_eq_some_iff.1 p
        exact ⟨rfl, ok o (steer_ok g p)⟩
    · simp only [Tries.after, update_of_ne a] at e; exact s.kept τ h e
  · have a := s.count k hk
    have u := sum_update (owes k) t.stage x.τ ((x.pick g T y.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, y.2⟩)
    have one (v : Stage Y) : more c .nonce k + owes k v ≤ c k + owes k (.new : Stage Y) + 1 := by
      cases k <;> cases v <;> simp [owes, more]
    have := one ((x.pick g T y.1).elim .over fun o => .picked ⟨x, b, o.1, o.2, y.2⟩)
    simp only [Tries.after, List.length_cons]
    rw [new] at u
    omega
theorem Sound.set (s : Sound C Ok t c) {v : Stage Y} {c' : SmudgeStep → ℕ} (kept : ∀ h, v = .picked h ∨ v = .told h →
    t.stage τ = .picked h ∨ t.stage τ = .told h) (e : ∀ k, c' k + owes k v ≤ c k + owes k (t.stage τ)) :
    (∀ k ≠ .reshare, c' k ≤ C.tries) ∧ Sound C Ok (t.set τ v) c' := by
  have all (k) (hk : k ≠ .reshare) : c' k + ∑ i, owes k (update t.stage τ v i) ≤ t.used.length := by
    have := s.count k hk; have := sum_update (owes k) t.stage τ v; have := e k; omega
  refine ⟨fun k hk => by have := all k hk; have := s.cap; omega, fun a h u => ?_, s.cap, all⟩
  by_cases n : a = τ
  · subst n; simp only [Tries.set, update_self] at u; exact s.kept _ h (kept h u)
  · simp only [Tries.set, update_of_ne n] at u; exact s.kept a h u
theorem Sound.told (s : Sound C Ok t c) (e : t.stage τ = .picked h) : c .value < C.tries ∧ Sound C Ok (t.set τ (.told h)) (more c .value) := by
  obtain ⟨a, b⟩ := s.set (τ := τ) (v := .told h) (c' := more c .value) (by simp [e]) fun k => by cases k <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .value nofun, b⟩
theorem Sound.closed (s : Sound C Ok t c) (e : t.stage τ = .picked h ∨ t.stage τ = .told h) :
    c .lock < C.tries ∧ more c .lock .response < C.tries ∧ Sound C Ok (t.set τ .over) (more (more c .lock) .response) := by
  obtain ⟨a, b⟩ := s.set (τ := τ) (v := .over) (c' := more (more c .lock) .response) (by simp) fun k => by
    rcases e with e | e <;> cases k <;> simp [e, owes, more]
  exact ⟨by simpa [more] using a .lock nofun, by simpa [more] using a .response nofun, b⟩
end

section
variable (f : Kept Y → Y')
def swap (h : Kept Y) : Kept Y' := ⟨h.x, h.α, h.name, h.c, f h⟩
def swapStage : Stage Y → Stage Y' | .new => .new | .picked h => .picked (swap f h) | .told h => .told (swap f h) | .over => .over
def swapped (t : Tries Y) : Tries Y' := ⟨t.blocks, t.used, fun τ => swapStage f (t.stage τ), t.mus⟩
variable {f} {t : Tries Y} {τ : Name} {g : (z : Sign.Top) → z.Ans E}
theorem swapped_set (v) : (swapped f t).set τ (swapStage f v) = swapped f (t.set τ v) :=
  congrArg (Tries.mk _ _ · _) (comp_update (swapStage f) t.stage τ v).symm
theorem swapped_ready {x b} : Ready C S T x (swapped f t) b ↔ Ready C S T x t b := by
  have : (swapped f t).stage x.τ = .new ↔ t.stage x.τ = .new := by
    show swapStage f _ = _ ↔ _; cases t.stage x.τ <;> simp [swapStage]
  unfold Ready; rw [this]; rfl
theorem swapped_picked {h} (e : (swapped f t).stage τ = .picked h) : ∃ h, t.stage τ = .picked h := by
  change swapStage f _ = _ at e; cases n : t.stage τ <;> simp [swapStage, n] at e ⊢
theorem swapped_told {h} (e : (swapped f t).stage τ = .told h) : ∃ h, t.stage τ = .told h := by
  change swapStage f _ = _ at e; cases n : t.stage τ <;> simp [swapStage, n] at e ⊢
theorem swapped_live {h} (e : (swapped f t).stage τ = .picked h ∨ (swapped f t).stage τ = .told h) :
    ∃ h, t.stage τ = .picked h ∨ t.stage τ = .told h :=
  e.elim (fun e => (swapped_picked e).imp fun _ => .inl) fun e => (swapped_told e).imp fun _ => .inr
theorem swapped_after {x b w y y'} (h : ∀ o, x.pick g T w = some o → y' = f ⟨x, b, o.1, o.2, y⟩) :
    (swapped f t).after g T x b (w, y') = swapped f (t.after g T x b (w, y)) := by
  refine congrArg (Tries.mk _ _ · _) (Eq.trans (congrArg _ ?_) (comp_update (swapStage f) t.stage x.τ _).symm)
  cases e : x.pick g T w with
  | none => rfl
  | some o => rw [h o e]; rfl
end

end Graupel.Proof.Up.Held
