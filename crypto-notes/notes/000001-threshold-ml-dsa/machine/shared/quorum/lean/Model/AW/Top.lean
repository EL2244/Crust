import Model.AW.Stmt
import Model.PW.Base
import Model.PB.AlgKey
import Model.PF2.Top
/-! Step L3, and the hop from its steps. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT fun3e finish
set_option exponentiation.threshold 600
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {O : Bytes → Y} {α : Type}

/-- T' is T with other moves, whatever has leaked. -/
inductive Like : SP N α → SP N α → Prop
  | ret (a) : Like (.ret a) (.ret a)
  | two (q) {f g} : (∀ a, Like (f (.inl (.inl a))) (g (.inl (.inl a)))) → Like (.ask (.inl (.inl q)) f) (.ask (.inl (.inl q)) g)
  | leak {f g} : (∀ h h', Like (f (.inl (.inr h))) (g (.inl (.inr h')))) → Like (.ask (.inl (.inr ())) f) (.ask (.inl (.inr ())) g)
  | see (m m' o) {f g} : (∀ a, Like (f (.inr a)) (g (.inr a))) → Like (.ask (.inr (m, o)) f) (.ask (.inr (m', o)) g)
  | coin {β} (d : Dist β) {f g} : (∀ b, Like (f b) (g b)) → Like (.coin d f) (.coin d g)
theorem Like.bind {β : Type} {T T' : SP N α} (h : Like T T') {f g : α → SP N β} (e : ∀ a, Like (f a) (g a)) : Like (T.bind f) (T'.bind g) := by
  induction h with
  | ret a => exact e a
  | two q _ ih => exact .two q ih
  | leak _ ih => exact .leak ih
  | see m m' o _ ih => exact .see m m' o ih
  | coin d _ ih => exact .coin d ih
theorem like_fail : Like (Prog.fail : SP N α) Prog.fail := .coin _ fun b => b.elim
theorem like_step (s : SL) (q) : Like (shareS (N := N) E s q) (shareS E s q) := by
  have o : ∀ s x m i w v, Like (one (N := N) E s x m i w v) (one E s x m i w v) := fun _ _ _ _ _ _ => .see _ _ _ fun _ => .ret _
  unfold shareS; split
  case h_9 => exact .leak fun _ _ => .see _ _ _ fun _ => .ret _
  all_goals try unfold jobS
  all_goals repeat' first | exact o .. | exact like_fail | exact .ret _ | exact .see _ _ _ fun _ => .ret _ | refine .two _ fun _ => ?_ | split | dsimp only
theorem like_via (A : Prog (QS JL) AS α) (s : SL) : Like (A.via (shareS (N := N) E) s) (A.via (shareS E) s) := by
  induction A generalizing s with
  | ret a => exact .ret _
  | ask q f ih => exact (like_step s q).bind fun r => ih r.1 r.2
  | coin d f ih => exact .coin d fun b => ih b s
theorem Like.le {T T' : SP N α} (h : Like T T') (u : Us N) (G : α → S3 → Rat) (h0 : ∀ a z, 0 ≤ G a z) : ∀ z L,
    ((T.via (rest E k n O) z).run (peep (unifT (Us N)) false) (u, L)).E (fun r => G r.1.1 r.1.2) ≤
      (under O ((T'.via (plain u) ()).via (fun3e E k n) z)).E fun r => G r.1.1 r.2 := by
  induction h with
  | ret a => intro z L; simp only [via, run, E_pure, under_ret]; exact Rat.le_refl
  | two q _ ih => intro z L; simp only [via, rest, plain, Prog.bind, run, E_bind, under_bind]; exact E_mono _ fun r => ih _ _ _
  | leak _ ih => intro z L; simp only [via, rest, plain, Prog.bind]; exact ih _ _ _ _
  | see m m' o _ ih =>
    intro z L; simp only [via, rest, plain, Prog.bind, run, E_bind, peep]
    split
    · simp only [E_pure, Bool.false_eq_true, if_false]; exact ih _ _ _
    · rw [E_zero_dist]; exact E_nonneg _ fun _ => h0 _ _
  | coin d _ ih => intro z L; simp only [via, run, E_bind, under_coin]; exact E_mono _ fun b => ih b _ _
theorem via_map {Q A Q' A' τ β : Type} (T : Prog Q A α) (f : α → β) (impl : τ → Q → Prog Bytes Y (A × τ)) (t : τ) (G : β × τ → Rat) :
    (under O ((T.map f).via impl t)).E G = (under O (T.via impl t)).E fun r => G (f r.1, r.2) := by
  rw [under_via, under_via, E_run_map]
theorem stL2 : StL2 := fun N α E k n fin O A => by
  have := moves_hidden (unifT (Us N)) ind (((A.via (shareS E) {}).via (rest E k n O) ({}, {}, [])).bind fun r =>
    .coin (under O (fin r.2.2.1 r.1.1 r.2.2.2)) .ret) [] (fun _ => 1) fun _ _ _ => rfl
  simp only [Rat.one_mul] at this
  exact this
theorem stL3 : StL3 := fun N α E k n fin O A => by
  simp only [game3e, dealt, via, under_bind, under_coin, via_map (Q' := Unit) (A' := Unit)]
  refine E_mono _ fun u => ?_
  simp only [valP, E_run_bind, run, E_bind, E_pure]
  exact (like_via A {}).le u (fun a z => (under O (fin z.2.1 a.1 z.2.2)).E ind) (fun _ _ => E_nonneg _ ind_nonneg) _ _
theorem row_loss (n qH qM : Nat) : ((2 * qH * (3072 * n) + 128 * qM : Nat) : Rat) * (1 / 2 ^ 339) ≤ poolLoss n qH qM := by
  have p0 : (0 : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
  have e1 : ((2 : Rat) ^ 325)⁻¹ = 16384 * (1 / 2 ^ 339) := by decide +kernel
  have z : (0 : Rat) ≤ ((n : Rat) + 1) ^ 2 / 2 ^ 308 :=
    div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg Rat.natCast_nonneg zero_le_one')) (Rat.pow_nonneg (by decide))
  have h : 2 * qH * (3072 * n) ≤ (qH + 101 * qM + 3) * (n + 1) * 16384 := by
    have := Nat.mul_le_mul (show qH ≤ qH + 101 * qM + 3 by omega) (show n ≤ n + 1 by omega)
    rw [Nat.mul_mul_mul_comm]; omega
  have c := cast_le h p0
  unfold poolLoss
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at c ⊢
  rw [Rat.div_def ((n : Rat) + 1), e1]
  generalize (1 : Rat) / 2 ^ 339 = p at *
  generalize ((n : Rat) + 1) ^ 2 / 2 ^ 308 = w at *
  grind
theorem hopW_of (ea : StEager) (en : StEn) (hit : StHit) (l1 : StL1) (l4 : StL4) : StmtW := fun N α E n fin A qH qM off b1 b2 => by
  have e0 := poolLoss_nonneg n qH qM
  refine Rat.le_trans (E_mono_supp (g := fun k => (if k.pass then win ((pool n).realGame (prog3F E k n (fin k) (twoS N E A))) [] else 0) +
    poolLoss n qH qM) fun k hk => ?_) ?_
  · split
    · next p =>
      refine Rat.le_trans (ea ..) (Rat.le_trans (E_mono _ fun u => E_mono _ fun lt => en N α E k n _ u lt A (off k)) ?_)
      simp only [E_add]
      refine ar_le Rat.le_refl ?_ (E_le_const _ e0 fun u _ => Rat.le_trans (hit N α E k n u A qH qM b1 b2) (row_loss ..))
      have := lazy_le_of_under univY_ne (.coin (unifT (Us N)) fun u => gameL E k n (fin k) u (.coin (unifT (Lt N)) (etaOf · A)))
        ((pool n).realGame (prog3F E k n (fin k) (twoS N E A))) [] ind ind fun O _ => by
          rw [under_coin]
          exact Rat.le_trans (E_mono _ fun u => l1 N α E k n _ O _ u (PB.Alg.fkey_short' hk) p)
            (Rat.le_trans (le_of_eq' (stL2 ..)) (Rat.le_trans (stL3 ..) (l4 ..)))
      simpa only [win, gameL, via, Prog.bind, run, E_bind] using this
    · grind
  · rw [E_add]; exact ar_le Rat.le_refl Rat.le_refl (E_le_const _ e0 fun _ _ => Rat.le_refl)
end E2E.AW
