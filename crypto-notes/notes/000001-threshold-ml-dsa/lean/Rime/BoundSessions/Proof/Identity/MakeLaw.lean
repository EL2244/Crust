import Rime.BoundSessions.Proof.Identity.Form
import Rime.Proof.Identity.MakeLaw
open Common.Hop
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Identity.Make
export Rime.Identity.Make (Sp avg_add2 avg_mem pot pot_step shuffle)
end Rime.BoundSessions.Identity.Make
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Asks calls)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Identity.Make
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

abbrev Z₂ (T : Signer G) := (Ora T ⊕ Cell G) ⊕ Sp G
abbrev V₂ (T : Signer G) : Z₂ T → Type := Two (Below T) fun _ => Dig
def Free : Ora T ⊕ Cell G → Prop | .inr (.seed _ (.run ..)) | .inr (.sigma _) => False | _ => True
def w0 : (c : Z₂ T) → Low T (V₂ T c)
  | .inl z => call z
  | .inr c => sample (unif Key) >>= fun r => cell (.seed c.2.1 (.run c.2.2 r))
def w1 : (c : Z₂ T) → Low T (V₂ T c)
  | .inl z => call z
  | .inr c => cell (.sigma c.1)
def Up (P : α → ℕ → Prop) : Prog (Z₂ T) (V₂ T) α → ℕ → Prop
  | .ret a, k => P a k
  | .draw _ f, k => ∀ b, Up P (f b) k
  | .ask (.inl z) f, k => Free z ∧ ∀ v, Up P (f v) k
  | .ask (.inr c) f, k => k ≤ c.1 ∧ c.1 < G.W.qRun ∧ ∀ v, Up P (f v) (c.1 + 1)
theorem up_mono {P Q : α → ℕ → Prop} (e : ∀ a k, P a k → Q a k) {p : Prog (Z₂ T) (V₂ T) α} {k : ℕ} (h : Up P p k) : Up Q p k := by
  induction p generalizing k with
  | ret a => exact e a k h
  | draw q f ih => exact fun b => ih b (h b)
  | ask c f ih => rcases c with z | c; exacts [⟨h.1, fun v => ih v (h.2 v)⟩, ⟨h.1, h.2.1, fun v => ih v (h.2.2 v)⟩]
theorem up_bind {P : α → ℕ → Prop} {Q : β → ℕ → Prop} {p : Prog (Z₂ T) (V₂ T) α} {f : α → Prog (Z₂ T) (V₂ T) β} {k : ℕ}
    (h : Up P p k) (h' : ∀ a k', P a k' → Up Q (f a) k') : Up Q (p >>= f) k := by
  show Up Q (p.bind f) k
  induction p generalizing k with
  | ret a => exact h' a k h
  | draw q g ih => exact fun b => ih b (h b)
  | ask c g ih => rcases c with z | c; exacts [⟨h.1, fun v => ih v (h.2 v)⟩, ⟨h.1, h.2.1, fun v => ih v (h.2.2 v)⟩]
theorem up_plain {L : α → Prop} {p : Low T α} (a : Keygen.Asks Free p) (l : Leaves L p) (k : ℕ) :
    Up (fun x k' => k' = k ∧ L x) (p.via fun z => call (Sum.inl z)) k := by
  induction p with
  | ret x => exact ⟨rfl, l⟩
  | draw q f ih => exact fun b => ih b (a b) (l b)
  | ask z f ih => exact ⟨a.1, fun v => ih v (a.2 v) (l v)⟩
theorem lazy_up (p : Prog (Z₂ T) (V₂ T) Bool) : ∀ (k : ℕ) (U U' : Tab (Below T)) (R : Finset Key),
    Up (fun _ _ => True) p k → (∀ z, Free z → U z = U' z) → (∀ i V r, r ∉ R → U (.inr (.seed i (.run V r))) = none) →
    R.card ≤ k → (∀ m, k ≤ m → U' (.inr (.sigma m)) = none) →
    lazy (Shell.law T) (p.via w0) U true ≤ lazy (Shell.law T) (p.via w1) U' true + pot G k := by
  induction p with
  | ret a => intro k U U' R _ _ _ _ _; exact le_self_add
  | draw q f ih =>
    intro k U U' R h agree runs card sig
    show (q.bind fun b => lazy (Shell.law T) ((f b).via w0) U) true ≤ (q.bind fun b => lazy (Shell.law T) ((f b).via w1) U') true + _
    rw [bind_true, bind_true, ← avg_const q (pot G k), ← avg_add2]
    exact avg_le_avg fun b _ => ih b k U U' R (h b) agree runs card sig
  | ask c f ih =>
    intro k U U' R h agree runs card sig
    rcases c with z | ⟨m, i, V⟩
    · obtain ⟨fz, h⟩ := h
      change lazy (Shell.law T) (.ask z fun v => (f v).via w0) U true ≤ lazy (Shell.law T) (.ask z fun v => (f v).via w1) U' true + _
      cases e : U z with
      | some v =>
        rw [lazy_ask_some _ e, lazy_ask_some _ ((agree z fz).symm.trans e)]
        exact ih v k U U' R (h v) agree runs card sig
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((agree z fz).symm.trans e), bind_true, bind_true, ← avg_const (Shell.law T z) (pot G k),
          ← avg_add2]
        refine avg_le_avg fun v _ => ih v k _ _ R (h v) (fun y fy => ?_) (fun i V r hr => ?_) card (fun m hm => ?_)
        · by_cases x : y = z
          · subst x; simp
          · rw [Moment.upd_ne x, Moment.upd_ne x, agree y fy]
        · have : (.inr (.seed i (.run V r)) : Ora T ⊕ Cell G) ≠ z := by rintro rfl; exact fz
          rw [Moment.upd_ne this]; exact runs i V r hr
        · have : (.inr (.sigma m) : Ora T ⊕ Cell G) ≠ z := by rintro rfl; exact fz
          rw [Moment.upd_ne this]; exact sig m hm
    · obtain ⟨km, mN, h⟩ := h
      change lazy (Shell.law T) (.draw (unif Key) fun r => .ask (.inr (.seed i (.run V r))) fun v => (f v).via w0) U true ≤
        lazy (Shell.law T) (.ask (.inr (.sigma m)) fun v => (f v).via w1) U' true + _
      rw [lazy_draw, bind_true]
      have one (r : Key) : lazy (Shell.law T) (.ask (.inr (.seed i (.run V r))) fun v => (f v).via w0) U true ≤
          (if r ∈ R then 1 else 0) + (lazy (Shell.law T) (.ask (.inr (.sigma m)) fun v => (f v).via w1) U' true + pot G (m + 1)) := by
        by_cases hr : r ∈ R
        · simp only [hr, if_true]; exact (PMF.coe_le_one _ _).trans le_self_add
        simp only [hr, if_false, zero_add]
        have lawEq : Shell.law T (.inr (.seed i (.run V r))) = Shell.law T (.inr (.sigma m)) := rfl
        rw [lazy_ask_none _ (runs i V r hr), lazy_ask_none _ (sig m km), bind_true, bind_true, lawEq, ← avg_const (Shell.law T (.inr (.sigma m))) (pot G (m + 1)), ← avg_add2]
        refine avg_le_avg fun v _ => ih v (m + 1) _ _ (insert r R) (h v) (fun y fy => ?_) (fun i' V' r' hr' => ?_)
          ((card_insert_le r R).trans (by omega)) fun m' hm' => ?_
        · have a : y ≠ .inr (.seed i (.run V r)) := by rintro rfl; exact fy
          have b : y ≠ .inr (.sigma m) := by rintro rfl; exact fy
          rw [Moment.upd_ne a, Moment.upd_ne b, agree y fy]
        · have : (.inr (.seed i' (.run V' r')) : Ora T ⊕ Cell G) ≠ .inr (.seed i (.run V r)) := by
            intro e; simp only [Sum.inr.injEq, Cell.seed.injEq, SeedUse.run.injEq] at e; exact hr' (e.2.2 ▸ mem_insert_self r R)
          rw [Moment.upd_ne this]; exact runs i' V' r' fun x => hr' (mem_insert_of_mem x)
        · have : (.inr (.sigma m') : Ora T ⊕ Cell G) ≠ .inr (.sigma m) := by
            intro e; simp only [Sum.inr.injEq, Cell.sigma.injEq] at e; omega
          rw [Moment.upd_ne this]; exact sig m' (by omega)
      refine (avg_le_avg fun r _ => one r).trans ?_
      rw [avg_add2, avg_const]
      refine (add_le_add (avg_mem R) le_rfl).trans ?_
      exact shuffle (pot_step card km mN)
end Rime.BoundSessions.Identity.Make
