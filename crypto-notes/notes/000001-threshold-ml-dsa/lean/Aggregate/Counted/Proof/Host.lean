import Aggregate.Counted.Proof.Code
/-! # The answers to moves, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val Form Function
open Cost.Data (code)
variable {X : Ctx} {v : Val} {c : Code} {a b m U : ℕ}

theorem ex_request {x : Bytes} (h : Ev X.E v x (sized b) c m) : Ex X.E 0 X.J v (call (R := Signs X.Γ) (.inr x))
    (sized (α := Option X.Γ.Sig) (2 ^ 16)) (.comp .ask (.pair (.num 1) c)) (m + b + X.p.request + 7) :=
  ex_le (Ex.call (r := sized (b + 3)) (s := b + 3) (f := X.p.request)
    (h := h.tag 1 fun _ u => ⟨by rw [u.1]; rfl, size_tag le_rfl u.2⟩) (a := ⟨fun _ u => ⟨by rw [u.1]; rfl, u.2, le_rfl⟩⟩))
    (by simp only [Nat.size_one]; omega)
theorem ex_sign {sk : X.Γ.SK} {x : Bytes} (h : Ev X.E v (sk, x) (sized b) c m) : Ex X.E 0 X.J v (inside (X.Γ.sign sk x))
    (sized (2 ^ 16)) (.comp (.box 2) c) (m + (X.p.sign + X.p.bit * b) + 2) :=
  ex_closed h (boxed_code (fun x : X.Γ.SK × Bytes => X.Γ.sign x.1 x.2) (sk, x))
    (fun e => Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) (X.fits.signed sk x)
theorem ev_state {s : State X.F U} {w t : Val} (h : held X U a s t) : Ev X.E (pair w t) s
    (both (keysAt X U) (both (table (sized 2)) (both (sized 2) (logAt X a)))) .snd 1 := ev_snd h
theorem ev_one {α : Type} [Data α] {β : Type} [Data β] {x : α × β} {E : Library} (h : Ev E v x (sized b) c m) :
    Ev E v x.1 (sized b) (.comp .fst c) (m + 1 + 1) := inferInstance
theorem ev_other {α : Type} [Data α] {β : Type} [Data β] {x : α × β} {E : Library} (h : Ev E v x (sized b) c m) :
    Ev E v x.2 (sized b) (.comp .snd c) (m + 1 + 1) := inferInstance

theorem sign_made (u : Fin U) : Made (120 + U.size) fun c => ∀ (X : Ctx) a b (x : Fin U × Bytes) s w t, sized b x w → held X U a s t →
    Ex X.E 0 X.J (pair w t) (host u (.inl x) s) (both (sized (α := Option X.Γ.Sig) (2 ^ 16)) (held X U a)) c
      (X.p.sign + (asks (F := X.F) u (.inl x)).toNat * X.p.request + X.p.bit * (2 ^ 16 + b + 1) + 4 * b + 2 * U.size + 70) :=
  ⟨_, fun X a b x s w t hx hs =>
    have e₁ : Ev X.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    ex_le (ex_branch (ev_eq (ev_one e₁) (ev_place u))
      (ex_map (ex_request (ev_other e₁)) fun z => ev_both (ev_snd z.ok) (ev_both (ev_left e₂).inRound
        (ev_both (ev_put (ev_left (ev_right e₂)).inRound (ev_other e₁).inRound (ev_true trivial)) (ev_right (ev_right e₂)).inRound)))
      (ex_map (ex_sign (ev_coded (ev_right (ev_get (ev_left e₂) (ev_one e₁))) (ev_other e₁))) fun z => ev_both (ev_snd z.ok) e₂.inRound))
      (by by_cases e : x.1 = u <;> simp only [wd_eq, asks, e, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, if_true, if_false] <;> omega),
    have := sized_place u; Sized.out.trans (by simp only [Nat.size_one, show Nat.size 2 = 2 from rfl]; omega)⟩
theorem corrupt_made (u : Fin U) : Made (80 + U.size) fun c => ∀ (X : Ctx) a b (i : Fin U) s w t, sized b i w → held X U a s t →
    Ex X.E 0 X.J (pair w t) (host u (.inr (.inl i)) s) (both (sized (α := X.Γ.SK) (2 ^ 16)) (held X U a)) c (3 * b + 2 * U.size + 70) :=
  ⟨_, fun X a b x s w t hx hs =>
    have e₁ : Ev X.E (pair w t) x (sized b) .fst 1 := ⟨w, 1, rfl, hx, le_rfl⟩
    have e₂ := ev_state (w := w) hs
    ex_le (Ex.pure (h := ev_both (ev_right (ev_get (ev_left e₂) e₁)) (ev_both (ev_left e₂) (ev_both (ev_left (ev_right e₂))
      (ev_both (ev_or (ev_left (ev_right (ev_right e₂))) (ev_eq e₁ (ev_place u))) (ev_right (ev_right (ev_right e₂))))))))
      (by simp only [wd_eq]; omega),
    have := sized_place u; Sized.out.trans (by simp only [Nat.size_one]; omega)⟩
/-- The first part of the input, beside the log of the state. -/
abbrev withLog : Code := .pair .fst (.comp .snd (.comp .snd (.comp .snd .snd)))
theorem hash_made : Made 170 fun c => ∀ U (u : Fin U) (X : Ctx) a b x s w t, sized b x w → held X U a s t →
    Ex X.E 0 X.J (pair w t) (host u (.inr (.inr x)) s)
      (both (sized (α := X.F.proof.Out) (2 ^ 16)) (held X U (a + 4 * b + X.v + 3))) c (X.p.draw + 4 * b + 120) :=
  ⟨_, fun U u X a b x s w t hx hs =>
    have e₂ := ev_state (w := w) hs
    ex_le (ex_map ((cell_made.spec X _ _ X.J a b x s.2.2.2 w t.snd.snd.snd hx hs.2.2.2).after (c' := withLog) (k := 9) rfl) fun z =>
      ev_both (ev_wide (ev_left (ev_snd z.ok)) X.fits.values.1) (ev_both (ev_left e₂).inRound (ev_both (ev_left (ev_right e₂)).inRound
        (ev_both (ev_left (ev_right (ev_right e₂))).inRound (ev_right (ev_snd z.ok))))))
      (by omega), Sized.out.trans (by decide +kernel)⟩
/-- The code reads the tags of a move, and runs on the rest. -/
def hostCode (u : Fin U) : Code := .ite (.comp .fst .fst)
  (.ite (.comp .fst (.comp .snd .fst)) (.comp hash_made.code (.pair (.comp .snd (.comp .snd .fst)) .snd))
    (.comp (corrupt_made u).code (.pair (.comp .snd (.comp .snd .fst)) .snd)))
  (.comp (sign_made u).code (.pair (.comp .snd .fst) .snd))
theorem hostCode_size (u : Fin U) : (hostCode u).size ≤ 420 + 2 * U.size := by
  unfold hostCode; exact Sized.out.trans (by omega)
/-- The charge for a move, beside its bits. -/
def Ctx.base (X : Ctx) {U : ℕ} (u : Fin U) (x : Move X.F U) : ℕ := (if hashes x then X.p.draw + X.p.index * (X.v + 3) + 2 ^ 8
  else X.p.sign + (X.p.bit + 1) * 2 ^ 17 + 2 ^ 3 * U.size) + (asks u x).toNat * X.p.request
/-- The state is held, with a credit for each bit of the log. -/
def credited (X : Ctx) (U k : ℕ) : Rep (State X.F U) := fun s t => ∃ a, held X U a s t ∧ X.p.index * a ≤ k
theorem host_sim (u : Fin U) (x : Move X.F U) (s t k) (h : credited X U k s t) :
    Sim 0 X.J (fun y (z : Val × ℕ) g => sized (2 ^ 16) y.1 z.1.fst ∧ ∃ k', credited X U k' y.2 z.1.snd ∧
      z.2 + (code x).size + g + k' ≤ X.base u x + (code x).size * (4 * X.p.index + 8) + x.isLeft.toNat * (code x).size * X.p.bit + k)
      (host u x s) (run X.E (hostCode u) (pair (code x) t)) := by
  obtain ⟨a, hs, hk⟩ := h
  rcases x with x | i | x
  · refine (ex_zero (k := 3) rfl (((sign_made u).spec X a _ x s _ t ⟨rfl, le_rfl⟩ hs).after (k := 5) rfl)).out.mono
      fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, k, ⟨a, h2, hk⟩, ?_⟩
    change _ + ((num 0).size + (code x).size + 1) + _ + _ ≤ _ + ((num 0).size + (code x).size + 1) * _ + 1 * ((num 0).size + (code x).size + 1) * _ + _
    simp only [Ctx.base, hashes, Val.size, Nat.size_zero, Bool.false_eq_true, if_false]
    ring_nf at *; omega
  · refine (ex_one (k := 3) rfl (ex_zero (k := 5) rfl (((corrupt_made u).spec X a _ i s _ t ⟨rfl, le_rfl⟩ hs).after (k := 7) rfl))).out.mono
      fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, k, ⟨a, h2, hk⟩, ?_⟩
    change _ + ((num 1).size + ((num 0).size + (code i).size + 1) + 1) + _ + _ ≤ _ + ((num 1).size + ((num 0).size + (code i).size + 1) + 1) * _ + 0 * _ * _ + _
    simp only [Ctx.base, hashes, Val.size, Nat.size_zero, Nat.size_one, Bool.false_eq_true, if_false]
    ring_nf at *; omega
  · refine (ex_one (k := 3) rfl (ex_one (k := 5) rfl ((hash_made.spec U u X a _ x s _ t ⟨rfl, le_rfl⟩ hs).after (k := 7) rfl))).out.mono
      fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, _, ⟨_, h2, le_rfl⟩, ?_⟩
    change _ + ((num 1).size + ((num 1).size + (code x).size + 1) + 1) + _ + _ ≤ _ + ((num 1).size + ((num 1).size + (code x).size + 1) + 1) * _ + 0 * _ * _ + _
    simp only [Ctx.base, hashes, Val.size, Nat.size_one, if_true]
    ring_nf at *; omega
end Aggregate.Forgers
