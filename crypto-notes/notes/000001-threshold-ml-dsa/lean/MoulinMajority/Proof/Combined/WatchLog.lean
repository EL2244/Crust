import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Moulin.Proof.Circuit.Base1
open Common.Hop Common.Hop.Rule
noncomputable section
namespace MoulinMajority.OnBytes
open Classical Common
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem note_narrow (watch : Z → Bool) {P : (z : Z) × V z → Prop} (hP : ∀ a, P a → watch a.1) (E : β → Prop → Bool)
    (M : Prog (Z × Bool) (fun c => V c.1) β) (l l' : Seen V) (e : (∃ a ∈ l, P a) ↔ ∃ a ∈ l', P a) :
    ((M.serve (note fun _ => true) l).bind fun r => .ret (E r.1 (∃ a ∈ r.2, P a))) =
      (M.serve (note watch) l').bind fun r => .ret (E r.1 (∃ a ∈ r.2, P a)) := by
  induction M generalizing l l' with
  | ret a => exact congrArg (fun p => Prog.ret (E a p)) (propext e)
  | draw q k ih => exact congrArg _ (funext fun b => ih b l l' e)
  | ask c k ih =>
    refine congrArg (Prog.ask c.1) (funext fun y => ih y _ _ ?_)
    have := hP ⟨c.1, y⟩
    dsimp only
    by_cases b : c.2 <;> by_cases w : watch c.1 <;> simp_all
theorem logged_le (Γ : Game I R α) (o : Q → Bool) (watch : Γ.Z → Bool) (A : I → Prog Q R α) {P : (z : Γ.Z) × Γ.V z → Prop}
    (hP : ∀ a, P a → watch a.1) : (Γ.logged o (fun _ => true) fun b _ l => b ∨ ∃ a ∈ l, P a).chance A ≤
      Γ.chance A + (Γ.logged o watch fun _ _ l => ∃ a ∈ l, P a).chance A := by
  rw [← logged_same Γ o watch A tools.plays tools.fixes, chance_logged Γ o _ A tools.fixes fun b l => b ∨ ∃ a ∈ l, P a,
    chance_logged Γ o _ A tools.fixes fun b _ => b, chance_logged Γ o _ A tools.fixes fun _ l => ∃ a ∈ l, P a]
  have n := note_narrow watch hP (fun (b : Bool) p => decide (b ∨ p)) (marked o (raise (Γ.first ())) (fun x s => raise (Γ.host x s))
    (fun a s => raise (Γ.last a s)) A) [] [] .rfl
  rw [← logRun_eq, ← logRun_eq] at n
  have e (E : Bool × Seen Γ.V → Bool) : lazy Γ.ν ((theLog Γ o watch A).bind fun r => .ret (E r)) (fun _ => none) true =
      avg (lazy Γ.ν (theLog Γ o watch A) fun _ => none) fun r => indB (E r) := by rw [← map_true, ← lazy_map]; rfl
  have fin (E : Bool × Seen Γ.V → Bool) := e E ▸ PMF.apply_ne_top (lazy Γ.ν ((theLog Γ o watch A).bind fun r => .ret (E r)) fun _ => none) true
  refine le_of_eq_of_le (congrArg (fun p => (lazy Γ.ν p (fun _ => none) true).toReal)
    (Eq.trans (congrArg _ (funext fun r => congrArg _ (decide_eq_decide.2 .rfl))) n)) ?_
  change (lazy Γ.ν ((theLog Γ o watch A).bind _) _ true).toReal ≤ _
  rw [e, e, e, ← ENNReal.toReal_add (fin _) (fin _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) ?_
  unfold avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases b : r.1 <;> by_cases p : ∃ a ∈ r.2, P a <;> simp [indB, b, p]

def Marks (Hit : (x : Q) → R x → Prop) (odd : β → Prop) : Prog Q R β → Prop → Prop
  | .ret a, s => odd a → s
  | .draw _ g, s => ∀ b, Marks Hit odd (g b) s
  | .ask x g, s => ∀ y, Marks Hit odd (g y) (s ∨ Hit x y)
variable {Hit : (x : Q) → R x → Prop}
theorem Marks.map {γ : Type} {odd : γ → Prop} (f : β → γ) {p : Prog Q R β} {s : Prop} (h : Marks Hit (fun b => odd (f b)) p s) :
    Marks Hit odd (f <$> p) s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun y => ih y (h y)
theorem flag_le (Γ : Game I R α) (o : Q → Bool) (A : I → Prog Q R α) {P : (z : Γ.Z) × Γ.V z → Prop} (odd Inv : Γ.σ → Prop)
    (first : Leaves (fun y => Inv y.2 ∧ ¬ odd y.2) (raise (Γ.first ())))
    (ora : ∀ x s, o x → Leaves (fun r => r.2 = s) (raise (Γ.host x s)))
    (step : ∀ x s l, ¬ o x → Inv s → (odd s → ∃ a ∈ l, P a) → Leaves (fun r => Inv r.1.2 ∧ (odd r.1.2 → ∃ a ∈ r.2, P a))
      ((raise (Γ.host x s)).serve (logger fun _ => true) l))
    (last : ∀ a s l, Leaves (fun r => (r.1 → odd s) ∧ r.2 = l) ((raise (Γ.last a s)).serve (logger fun _ => true) l)) :
    Γ.chance A ≤ (Γ.logged o (fun _ => true) fun _ _ l => ∃ a ∈ l, P a).chance A := by
  rw [← logged_same Γ o (fun _ => true) A tools.plays tools.fixes,
    chance_logged _ o _ A tools.fixes fun b _ => b, chance_logged _ o _ A tools.fixes fun _ l => ∃ a ∈ l, P a]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
  have all (p : Prog Q R α) (s : Γ.σ × Seen Γ.V) (i : Inv s.1) (u : odd s.1 → ∃ a ∈ s.2, P a) :
      Leaves (fun r => odd r.2.1 → ∃ a ∈ r.2.2, P a) (p.serve (logHost (fun _ => true) o fun x s => raise (Γ.host x s)) s) := by
    induction p generalizing s with
    | ret a => exact u
    | draw q g ih => exact fun b => ih b s i u
    | ask x g ih =>
      refine Rule.leaves_bind (P := fun r => Inv r.2.1 ∧ (odd r.2.1 → ∃ a ∈ r.2.2, P a)) ?_ fun r e => ih r.1 r.2 e.1 e.2
      unfold logHost
      split_ifs with c
      · exact Rule.leaves_bind (ora x s.1 c) fun r e => show Inv r.2 ∧ (odd r.2 → ∃ a ∈ s.2, P a) by rw [e]; exact ⟨i, u⟩
      · exact Rule.leaves_bind (step x s.1 s.2 c i u) fun r e => e
  have start (p : Prog Γ.Z Γ.V (I × Γ.σ)) (h : Leaves (fun y => Inv y.2 ∧ ¬ odd y.2) p) (l) :
      Leaves (fun r => Inv r.1.2 ∧ ¬ odd r.1.2) (p.serve (logger fun _ => true) l) := by
    induction p generalizing l with
    | ret a => exact h
    | draw q g ih => exact fun b => ih b (h b) l
    | ask x g ih => exact fun y => ih y (h y) _
  refine Rule.leaves_bind (P := fun y : I × Γ.σ × Seen Γ.V => Inv y.2.1 ∧ ¬ odd y.2.1)
    (Rule.leaves_bind (start _ first []) fun r e => e) fun y e => Rule.leaves_bind (all _ _ e.1 fun c => (e.2 c).elim) fun r u => ?_
  have := Rule.leaves_bind (P' := fun b : Bool × Seen Γ.V => @decide (b.1 = true) (propDecidable _) = true → @decide (∃ a ∈ b.2, P a) (propDecidable _) = true)
    (f := .ret) (last r.1 r.2.1 r.2.2) fun b w c => @decide_eq_true _ (propDecidable _) (w.2 ▸ u (w.1 (@of_decide_eq_true _ (propDecidable _) c)))
  rw [Rule.bind_ret] at this
  exact this
theorem Marks.served {P : (z : Z) × V z → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} {odd : β → Prop}
    (hit : ∀ x t l, Leaves (fun r => (∃ a ∈ l, P a) ∨ Hit x r.1.1 → ∃ a ∈ r.2, P a) ((h x t).serve (logger fun _ => true) l))
    {p : Prog Q R β} {s : Prop} (m : Marks Hit odd p s) (t : σ) (l : Seen V) (u : s → ∃ a ∈ l, P a) :
    Leaves (fun r => odd r.1.1 → ∃ a ∈ r.2, P a) ((p.serve h t).serve (logger fun _ => true) l) := by
  induction p generalizing s t l with
  | ret a => exact fun c => u (m c)
  | draw q g ih => exact fun b => ih b (m b) t l u
  | ask x g ih =>
    rw [Prog.serve, Law.serve_bind]
    exact Rule.leaves_bind (hit x t l) fun r e => ih _ (m r.1.1) _ _ fun c => e (c.imp_left u)
end MoulinMajority.OnBytes
