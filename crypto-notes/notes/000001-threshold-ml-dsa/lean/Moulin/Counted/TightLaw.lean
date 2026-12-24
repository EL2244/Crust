import Cost.Proof.Sound
import Cost.Proof.Table
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Cost.Tight
open Classical Common Cost.Val Function
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' Z : Type} {R' : Q' → Type} {V : Z → Type}

section
variable (ν : (z : Z) → PMF (V z)) (h : (x : Q') → σ → PMF (R' x × σ)) (φ : γ × σ → ℝ≥0∞)
def mean' (p : Prog (Q' ⊕ Z) (Two R' V) γ) (T : Tab V) (s : σ) : ℝ≥0∞ :=
  avg (lawWith (kept ν h) p (T, s)) fun r => φ (r.1, r.2.2)
variable {ν h φ} {T : Tab V} {s : σ}
theorem mean_ret' (a : γ) : mean' ν h φ (.ret a) T s = φ (a, s) := avg_pure _ _
theorem mean_draw' (l : PMF β) (k) : mean' ν h φ (.draw l k) T s = avg l fun b => mean' ν h φ (k b) T s := avg_bind' _ _ _
theorem mean_below' (x : Q') (k) : mean' ν h φ (.ask (.inl x) k) T s = avg (h x s) fun r => mean' ν h φ (k r.1) T r.2 :=
  (avg_bind' _ _ _).trans (avg_below ν h x T s _)
theorem mean_own' (z : Z) (k) : mean' ν h φ (.ask (.inr z) k) T s =
    (T z).elim (avg (ν z) fun a => mean' ν h φ (k a) (update T z (some a)) s) fun a => mean' ν h φ (k a) T s :=
  (avg_bind' _ _ _).trans (avg_own ν h z T s _)
theorem mean_new' {z : Z} (e : T z = none) (k) : mean' ν h φ (.ask (.inr z) k) T s =
    avg (ν z) fun a => mean' ν h φ (k a) (update T z (some a)) s := by rw [mean_own', e]; rfl
theorem mean_old' {z : Z} {a : V z} (e : T z = some a) (k) : mean' ν h φ (.ask (.inr z) k) T s = mean' ν h φ (k a) T s := by
  rw [mean_own', e]; rfl
theorem avg_const' (l : PMF β) (c : ℝ≥0∞) : avg l (fun _ => c) = c := by simp only [avg, ENNReal.tsum_mul_right, l.tsum_coe, one_mul]
theorem avg_swap' (l : PMF α) (l' : PMF β) (f : α → β → ℝ≥0∞) :
    avg l (fun a => avg l' (f a)) = avg l' fun b => avg l (f · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]; exact ENNReal.tsum_comm
theorem avg_same' (l : PMF β) {f g : β → ℝ≥0∞} (e : ∀ a ∈ l.support, f a = g a) : avg l f = avg l g :=
  le_antisymm (avg_mono l fun a ha => (e a ha).le) (avg_mono l fun a ha => (e a ha).ge)
theorem mean_ahead' {z : Z} (p : Prog (Q' ⊕ Z) (Two R' V) γ) : ∀ T s, T z = none →
    avg (ν z) (fun a => mean' ν h φ p (update T z (some a)) s) = mean' ν h φ p T s := by
  induction p with
  | ret a => intro T s _; simp only [mean_ret', avg_const']
  | draw l k ih => intro T s e; simp only [mean_draw']; rw [avg_swap']; exact congrArg _ (funext fun b => ih b T s e)
  | ask x k ih =>
    intro T s e
    rcases x with x | u
    · simp only [mean_below']; rw [avg_swap']; exact congrArg _ (funext fun r => ih r.1 T r.2 e)
    by_cases c : u = z
    · subst c
      rw [mean_new' e]; exact congrArg _ (funext fun a => mean_old' (update_self ..) k)
    cases e' : T u with
    | some b =>
      rw [mean_old' e', ← ih b T s e]; exact congrArg _ (funext fun a => mean_old' ((update_of_ne c ..).trans e') k)
    | none =>
      rw [mean_new' e', show (fun a => mean' ν h φ (.ask (.inr u) k) (update T z (some a)) s) = _ from
        funext fun a => mean_new' ((update_of_ne c ..).trans e') k, avg_swap']
      refine congrArg _ (funext fun b => Eq.trans (congrArg _ (funext fun a => ?_)) (ih b _ s ((update_of_ne (Ne.symm c) ..).trans e)))
      rw [update_comm c]
variable (ν) in
def Sound' (T : Tab V) : Prop := ∀ u, ∀ w ∈ T u, w ∈ (ν u).support
theorem Sound'.put (H : Sound' ν T) {z : Z} {a : V z} (ha : a ∈ (ν z).support) : Sound' ν (update T z (some a)) := fun u w hw => by
  by_cases c : u = z
  · subst c; rw [update_self] at hw; cases hw; exact ha
  · rw [update_of_ne c] at hw; exact H u w hw
theorem mean_bind' {k k' : β → Prog (Q' ⊕ Z) (Two R' V) γ} (e : ∀ a T s, Sound' ν T → mean' ν h φ (k a) T s = mean' ν h φ (k' a) T s)
    (p : Prog (Q' ⊕ Z) (Two R' V) β) : ∀ T s, Sound' ν T → mean' ν h φ (p.bind k) T s = mean' ν h φ (p.bind k') T s := by
  induction p with
  | ret a => exact e a
  | draw l f ih => exact fun T s H => (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b T s H)).trans (mean_draw' ..).symm)
  | ask x f ih =>
    intro T s H
    rcases x with x | u
    · rw [Prog.bind, Prog.bind, mean_below', mean_below']; exact congrArg _ (funext fun r => ih r.1 T r.2 H)
    rw [Prog.bind, Prog.bind]
    cases e' : T u with
    | some b => rw [mean_old' e', mean_old' e']; exact ih b T s H
    | none => rw [mean_new' e', mean_new' e']; exact avg_same' _ fun b hb => ih b _ s (H.put hb)
def valueBy' (F : (z : Z) → V z) : Prog (Q' ⊕ Z) (Two R' V) β → Option β
  | .ret a => some a | .ask (.inr z) k => valueBy' F (k (F z)) | .ask (.inl _) _ => none | .draw .. => none
def Over' (F : (z : Z) → V z) (T : Tab V) : Prop := ∀ u, ∀ w ∈ T u, F u = w
theorem Sound'.«over» (H : Sound' ν T) : ∃ F : (z : Z) → V z, (∀ u, F u ∈ (ν u).support) ∧ Over' F T := by
  refine ⟨fun u => (T u).getD (ν u).support_nonempty.some, fun u => ?_, fun u w hw => by simp only [Option.mem_def.1 hw]; rfl⟩
  dsimp only
  cases e : T u
  exacts [(ν u).support_nonempty.some_mem, H u _ e]
theorem mean_run' {k : β → Prog (Q' ⊕ Z) (Two R' V) γ} {G : Tab V → ℝ≥0∞}
    (hG : ∀ T z, T z = none → avg (ν z) (fun a => G (update T z (some a))) = G T) (p : Prog (Q' ⊕ Z) (Two R' V) β) :
    ∀ T, Sound' ν T → (∀ F, (∀ u, F u ∈ (ν u).support) → Over' F T → valueBy' F p ≠ none) →
    (∀ a T', Sound' ν T' → (∀ F, Over' F T' → Over' F T ∧ valueBy' F p = some a) → mean' ν h φ (k a) T' s = G T') →
    mean' ν h φ (p.bind k) T s = G T := by
  induction p with
  | ret a => exact fun T H _ e => e a T H fun F o => ⟨o, rfl⟩
  | draw l f ih => exact fun T H t _ => let ⟨F, a, b⟩ := H.over; absurd rfl (t F a b)
  | ask x f ih =>
    intro T H t e
    rcases x with x | u
    · exact let ⟨F, a, b⟩ := H.over; absurd rfl (t F a b)
    cases e' : T u with
    | some b =>
      refine (mean_old' e' _).trans (ih b T H (fun F a o => o u b e' ▸ t F a o) fun a T' H' g => e a T' H' fun F o => ⟨(g F o).1, ?_⟩)
      rw [valueBy', (g F o).1 u b e']; exact (g F o).2
    | none =>
      have up {b} {F} (o : Over' F (update T u (some b))) : Over' F T ∧ F u = b := ⟨fun v w hw => o v w (by
        rwa [update_of_ne fun c => by subst c; rw [e'] at hw; cases hw]), o u b (update_self ..)⟩
      refine (mean_new' e' _).trans ((avg_same' _ fun b hb => ?_).trans (hG T u e'))
      refine ih b _ (H.put hb) (fun F a o => (up o).2 ▸ t F a (up o).1) fun a T' H' g => e a T' H' fun F o => ⟨(up (g F o).1).1, ?_⟩
      rw [valueBy', (up (g F o).1).2]; exact (g F o).2
theorem mean_value' {p p' : Prog (Q' ⊕ Z) (Two R' V) β} (e : ∀ F : (z : Z) → V z, (∀ u, F u ∈ (ν u).support) →
    ∃ a, valueBy' F p = some a ∧ valueBy' F p' = some a) (k : β → Prog (Q' ⊕ Z) (Two R' V) γ) (H : Sound' ν T) :
    mean' ν h φ (p.bind k) T s = mean' ν h φ (p'.bind k) T s := by
  refine mean_run' (G := fun T => mean' ν h φ (p'.bind k) T s) (fun T z => mean_ahead' _ T s) p T H (fun F a _ c => by obtain ⟨_, b, -⟩ := e F a; rw [c] at b; cases b)
    fun a T' H' g => Eq.symm ?_
  refine mean_run' (G := fun T => mean' ν h φ (k a) T s) (fun T z => mean_ahead' _ T s) p' T' H' (fun F a _ c => by obtain ⟨_, -, b⟩ := e F a; rw [c] at b; cases b)
    fun a' T'' H'' g' => ?_
  obtain ⟨F, m, o⟩ := H''.over
  obtain ⟨b, e1, e2⟩ := e F m
  rw [Option.some.inj ((g' F o).2.symm.trans e2), Option.some.inj ((g F (g' F o).1).2.symm.trans e1)]
end

end Cost.Tight
