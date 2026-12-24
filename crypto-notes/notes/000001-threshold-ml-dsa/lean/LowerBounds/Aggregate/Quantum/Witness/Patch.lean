import LowerBounds.Aggregate.Quantum.Statement
/-! # The framing party is a quantum program

The games give the aggregator an edited table. Here the edit is a program: it makes each call on the true oracle and
replaces the answer at one point. It has the same distribution and the same counts. On an oracle of the usual kind, which
adds its answer to a register, a patched call costs two calls. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function _root_.Quantum Common
variable {X C α β : Type} {S : Regs} (x0 : X) (c : C)

/-- Makes each call, and replaces the answer at the point `x0` by `c`. -/
def patchP : Prog X (fun _ => C) α → Prog X (fun _ => C) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => patchP (k b)
  | .ask x k => .ask x fun r => patchP (k (if x = x0 then c else r))
/-- The same for a quantum program. -/
def patch : Tree S X (fun _ => C) α → Tree S X (fun _ => C) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => patch (k b)
  | .ask x k => .ask x fun r => patch (k (if x = x0 then c else r))
  | .act m op k => .act m op fun o => patch (k o)
  | .layer l f k => .layer l (fun x => patchP x0 c (f x)) (patch k)

theorem fixed_patchP (H : X → C) (p : Prog X (fun _ => C) α) : fixed H (patchP x0 c p) = fixed (update H x0 c) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [patchP, fixed, ih]
  | ask x k ih => simp only [patchP, fixed, ih, update_apply]
theorem patchP_bind (p : Prog X (fun _ => C) α) (k : α → Prog X (fun _ => C) β) :
    patchP x0 c (p.bind k) = (patchP x0 c p).bind fun a => patchP x0 c (k a) := by
  induction p with
  | ret a => rfl
  | draw p f ih => simp only [patchP, Prog.bind, ih]
  | ask x f ih => simp only [patchP, Prog.bind, ih]
theorem patchP_each : ∀ (n : ℕ) (f : Fin n → Prog X (fun _ => C) α),
    patchP x0 c (each n f) = each n fun i => patchP x0 c (f i)
  | 0, _ => rfl
  | n + 1, f => by
    show patchP x0 c (Prog.bind _ _) = Prog.bind _ _
    rw [patchP_bind]
    congr 1; funext a
    show patchP x0 c (Prog.bind _ _) = Prog.bind _ _
    rw [patchP_bind, patchP_each n]; rfl
theorem shadow_patch (t : Tree S X (fun _ => C) α) : ∀ ψ, (patch x0 c t).shadow ψ = patchP x0 c (t.shadow ψ) := by
  induction t with
  | ret a => intro; rfl
  | draw p k ih => intro ψ; simp only [patch, Tree.shadow, patchP, ih]
  | ask x k ih => intro ψ; simp only [patch, Tree.shadow, patchP, ih]
  | act m op k ih => intro ψ; simp only [patch, Tree.shadow, patchP, ih]
  | layer l f k ih =>
    intro ψ
    show Prog.bind (Prog.bind (each _ _) _) _ = patchP x0 c (Prog.bind (Prog.bind (each _ _) _) _)
    rw [patchP_bind, patchP_bind, patchP_each]
    simp only [ih]; rfl
/-- **The patched program on the true oracle** has the distribution of the program on the edited table. -/
theorem law_patch (H : X → C) (t : Tree S X (fun _ => C) α) (ψ) :
    LowerBounds.Aggregate.Quantum.law H (patch x0 c t) ψ = LowerBounds.Aggregate.Quantum.law (update H x0 c) t ψ := by
  unfold LowerBounds.Aggregate.Quantum.law; rw [shadow_patch, fixed_patchP]
theorem plain_patchP (p : Prog X (fun _ => C) α) :
    ∀ n, Law.Plain (fun _ => true) p n → Law.Plain (fun _ => true) (patchP x0 c p) n := by
  induction p with
  | ret a => intros; trivial
  | draw p k ih => intro n h; exact h.elim
  | ask x k ih => intro n h; exact ⟨h.1, h.2.1, fun r => ih _ _ (h.2.2 _)⟩
/-- **It keeps the counts.** -/
theorem fits_patch (t : Tree S X (fun _ => C) α) : ∀ q d h, Fits t q d h → Fits (patch x0 c t) q d h := by
  induction t with
  | ret a => intros; trivial
  | draw p k ih => intro q d h H b hb; exact ih b _ _ _ (H b hb)
  | ask x k ih => intro q d h H; exact ⟨H.1, fun r => ih _ _ _ _ (H.2 _)⟩
  | act m op k ih => intro q d h H; exact ⟨H.1, fun i => ih i _ _ _ (H.2 i)⟩
  | layer l f k ih => intro q d h H; exact ⟨fun x => plain_patchP x0 c _ _ (H.1 x), H.2.1, H.2.2.1, ih _ _ _ H.2.2.2⟩
end LowerBounds.Aggregate.Quantum
