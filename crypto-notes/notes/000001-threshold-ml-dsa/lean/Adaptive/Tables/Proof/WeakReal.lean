import Adaptive.Tables.Statement.Weak
import Adaptive.Tables.Proof.Top
import Quantum.Weak.Proof.PairsTop
/-! # The step by weak tests: the real game, the symbol game, and runs with no stop -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr ind_le avg_le_one pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K}

/-! ## Runs with no stop set -/
section
variable {Q G' ε σ β : Type} {R : Q → Type} {RG' : G' → Type} {S : Regs} (E : (y : G') → ε → PMF (RG' y × ε))
  (val : ε → Prog G' RG' S.V → S.V) (h : (x : Q) → σ → Prog G' RG' (R x × σ)) (fin : α → σ → Prog G' RG' β)
  (hit : σ → Q → Prop) (w : ℝ)
theorem fm_nostop : ∀ (t : Tree S Q R α) (s : σ) (ψ : S.Basis → ℂ) (e : ε),
    fm E val (Weak.weak h fin hit (fun _ _ => False) w t s) (ind (· = Verdict.stopped)) ψ e = 0
  | .ret a, s, ψ, e => by simp [Weak.weak, fm_after, fm_ret, ind]
  | .draw p k, s, ψ, e => by simp only [Weak.weak, fm_draw, fm_nostop (k _), mul_zero, tsum_zero]
  | .ask x k, s, ψ, e => by
    by_cases hx : hit s x
    · simp [Weak.weak, hx, fm_ret, ind]
    · simp only [Weak.weak, hx, if_false, fm_after, fm_nostop (k _), mul_zero, tsum_zero]
  | .act m op k, s, ψ, e => by simp only [Weak.weak, fm_act, fm_nostop (k _), Finset.sum_const_zero]
  | .layer l f k, s, ψ, e => by
    simp only [Weak.weak, fm_act]
    rw [Fin.sum_univ_two]
    show fm E val (Tree.layer _ _ _) _ _ e + fm E val (Tree.ret _) _ _ e = 0
    rw [fm_layer, fm_nostop k, fm_ret]
    simp [ind]
end

variable {I Q α' I' Q' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
/-- With no stop set, a stop is a classical find. -/
theorem stops_le_calls (F : Fits L E A o c a k q d n) (hit : L.σ → Q → Prop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    Weak.stops L E i A hit (fun _ _ => False) w ≤ Weak.calls L E i A hit (fun _ _ => False) w := by
  have li := F.lift3 (Weak.pterm L A i hit (fun _ _ => False) w (ind fun v => v = .found false ∨ v = .stopped))
    (Weak.pterm L A i hit (fun _ _ => False) w (ind (· = .found false))) (Weak.pterm L A i hit (fun _ _ => False) w (ind (· = .found false)))
    (Weak.pterm L A i hit (fun _ _ => False) w (ind (· = .found false))) 1 0 0 0 0 fun E' hs g e => by
      simp only [add_zero, zero_mul, one_mul]
      rw [Weak.at_pterm hs _ _ h0 h1, Weak.at_pterm hs _ _ h0 h1]
      refine le_of_eq (tsum_congr fun r => congrArg _ ?_)
      have sp : (ind fun v : Verdict α' => v = .found false ∨ v = .stopped) = fun v => ind (· = .found false) v + ind (· = Verdict.stopped) v :=
        funext fun v => by cases v <;> simp [ind]
      rw [sp, fm_add, fm_nostop, add_zero]
  simp only [add_zero, zero_mul, one_mul] at li
  rw [Weak.val_pterm, Weak.val_pterm] at li
  exact (ENNReal.ofReal_le_ofReal_iff (pr_nonneg _ _)).1 li

/-! ## The real game and the symbol game -/
section
variable {Z : Type}
theorem symbols_good {s : M.State} (g : ¬ Bad s) : symbols s = mixed s := by
  have : ¬ s.Tangled := fun u => g (u.imp_right .inr)
  funext p x
  simp only [symbols, mixed, if_neg this, if_neg g]; rfl
theorem mixed_symbols {s₀ s : M.State} (g : ¬ Bad s₀) (h : s.pub = s₀.pub ∧ s.key = s₀.key ∧ s.coins = s₀.coins) (c : M.Call G) :
    plain mixed RG c s = plain symbols RG c s := by
  have g' : ¬ Bad s := by simpa only [Bad, Clash, Fails, Distinct, State.value, h.1, h.2.1, h.2.2] using g
  cases c with
  | hash p x => simp only [host]; rw [symbols_good g']
  | _ => rfl
theorem serve_symbols {s₀ : M.State} (g : ¬ Bad s₀) (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State)
    (h : s.pub = s₀.pub ∧ s.key = s₀.key ∧ s.coins = s₀.coins) :
    p.serve (plain mixed RG) s = p.serve (plain symbols RG) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s h)
  | ask c k ih =>
    rw [Prog.serve, Prog.serve, mixed_symbols g h c]
    exact bind_leaves (host_keeps _ _ _ c s) fun r u => ih r.1 r.2 ⟨u.1.trans h.1, u.2.1.trans h.2.1, u.2.2.1.trans h.2.2⟩
variable (E : Env G RG) (A : M.Player RG α) (P : α → Prop)
theorem piece_symbols {z : M.Coins} (g : ¬ Bad (start z)) : piece E A P State.point z = piece E A P symbols z := by
  rw [piece_good E A P g, piece, piece, serve_symbols g _ _ ⟨rfl, rfl, rfl⟩]
theorem le_badness {Z Z' : Type} (pt : _ → _ → _ → Z) (pt' : _ → _ → _ → Z')
    (h : ∀ z, ¬ Bad (start z) → piece E A P pt z = piece E A P pt' z) :
    Box.chance pt E A P ≤ Box.chance pt' E A P + badness M := by
  have p₁ : 0 ≤ Box.chance pt' E A P := Textbook.pr_nonneg _ _
  have p₂ : 0 ≤ badness M := Textbook.pr_nonneg _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg p₁ p₂), ENNReal.ofReal_add p₁ p₂, chance_eq, chance_eq, badness, ofReal_pr, ← wsum_add]
  refine wsum_le fun z _ => ?_
  by_cases g : Bad (start z)
  · exact (avg_le_one _ (ind_le P)).trans (by simp [ind, g])
  · rw [h z g]; exact le_self_add
theorem point_symbols : Box.chance State.point E A P ≤ Box.chance symbols E A P + badness M ∧
    Box.chance symbols E A P ≤ Box.chance State.point E A P + badness M :=
  ⟨le_badness E A P _ _ fun _ g => piece_symbols E A P g, le_badness E A P _ _ fun _ g => (piece_symbols E A P g).symm⟩
end

/-! ## The symbol game and the table game agree off the hidden secrets -/
theorem symbols_agrees (s : M.State) (c : M.Call G) (hc : ¬ hiddenCall s c) {G' : Type} {R' : G' → Type}
    (dc : M.B → M.CT → M.State → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) K)
    (up : (y : G) → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) (RG y)) :
    host symbols dc up c s = host State.entry dc up c s := by
  cases c with
  | hash p x =>
    simp only [host]
    split_ifs with al
    · have : symbols s p x = s.entry p x := by
        unfold symbols; split_ifs with sp; · rfl
        refine Prod.ext (funext fun j => ?_) rfl
        cases hj : p j <;> simp only [State.entry, State.symbol, hj]
        rw [pick_congr fun e => ?_]
        refine ⟨fun u => ⟨by_contra fun w => hc ⟨sp, e, w, j, ?_, u.2.1⟩, u.2⟩, fun u => ⟨trivial, u.2⟩⟩
        rw [hj]; exact congrArg _ u.2.2.symm
      rw [this]
    · rfl
  | _ => rfl
end Adaptive.Tables
