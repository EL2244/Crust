import Refine.Nilas.Proof.Seeded.IdealMoves
import Refine.Nilas.Proof.Game.Top
/-! # The core on the ideal box is the game on fresh bytes at the reduction -/
noncomputable section
namespace Refine.Nilas.Seeded.Ideal
open Aeneas Aeneas.Std Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code

section Ends
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- Each end of the program meets `P`. -/
def Ends (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Ends P (k b)
  | .ask _ k => ∀ r, Ends P (k r)
theorem Ends.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Ends P p) (k : ∀ a, P a → Ends P' (f a)) :
    Ends P' (p.bind f) := by
  induction p with
  | ret a => exact k a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h r)
theorem Ends.any {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (k : ∀ a, Ends P' (f a)) : Ends P' (p.bind f) := by
  induction p with
  | ret a => exact k a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem Ends.state {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Ends (fun r => I r.2) (h x s))
    (p : Prog Q R α) {s : σ} (hs : I s) : Ends (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b hs
  | ask x _ ih => exact (hh x s hs).bind fun r hr => ih r.1 hr
theorem Ends.serve {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog Q R α} (hp : Ends P p) (s : σ) :
    Ends (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b) s
  | ask x _ ih => exact Ends.any _ fun r => ih r.1 (hp r.1) r.2
theorem Ends.lazy {ν : (z : Z) → PMF (V z)} {p : Prog Z V Bool} (h : Ends (· = false) p) (T : Tab V) : lazy ν p T true = 0 := by
  induction p generalizing T with
  | ret a => obtain rfl : a = false := h; simp [lazy_ret]
  | draw P k ih => simp [lazy_draw, PMF.bind_apply, fun b => ih b (h b) T]
  | ask z k ih =>
    cases e : T z with
    | some v => rw [lazy_ask_some k e]; exact ih v (h v) T
    | none => simp [lazy_ask_none k e, PMF.bind_apply, fun v => ih v (h v)]
theorem bind_le {γ δ : Type} (p : PMF α) {f : α → PMF γ} {f' : α → PMF δ} {b : γ} {b' : δ} (h : ∀ a, f a b ≤ f' a b') :
    p.bind f b ≤ p.bind f' b' := by
  simp only [PMF.bind_apply]; gcongr with a; exact h a
theorem lazy_coins {ν : (z : Z) → PMF (V z)} (h : (x : Q) → σ → Prog Z V (R x × σ)) (n : ℕ) (f : (Fin n → Coins × Dig) → Prog Q R α)
    (k : α × σ → Prog Z V β) (s : σ) (T : Tab V) :
    lazy ν (((Prog.bind (each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting))
      f).serve h s).bind k) T = (each n fun _ => coinLaw).bind fun cs => lazy ν (((f cs).serve h s).bind k) T := by
  induction n with
  | zero => exact (PMF.pure_bind _ fun cs => lazy ν (((f cs).serve h s).bind k) T).symm
  | succ n ih =>
    rw [each_cons, coinLaw, PMF.bind_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun seed => ?_)
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun lasting => ?_)
    rw [comp, PMF.bind_map]
    refine Eq.trans ?_ (ih fun v => f (Fin.cons (seed, lasting) v))
    exact congrArg (fun p => lazy ν ((Prog.serve h p s).bind k) T) 
      (Law.bind_assoc (each n _) (fun v : Fin n → Coins × Dig => .ret (Fin.cons (seed, lasting) v : Fin (n + 1) → Coins × Dig)) f)
theorem box_run (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (μ : (e : Empty) → PMF (Nothing e))
    (p : Unit → Prog (Q ⊕ Empty) (Two R Nothing) Bool) : ENNReal.ofReal ((Hop.box ν s h fun _ => True).chance fun u => aside μ (p u)) =
      lazy ν (((p ()).serve (alone h) s).bind fun r => .ret r.1) (fun _ => none) true := by
  rw [ofReal_chance, Hop.box, play_on, ← serve_keeps_empty μ h (p ()) (fun _ => none) s]
  simp only [decide_true, Bool.and_true]
  rfl
theorem length_mapM {f : α → Option β} {l : List α} {l' : List β} (h : l.mapM f = some l') : l'.length = l.length := by
  induction l generalizing l' with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact congrArg (· + 1) (ih e)
end Ends

variable {Y : Setting} (weak : Bool) (C : Calls Y) (g : Y.Table)
theorem core_ok (x : Move Y) (c : Core) (h : ¬ c.ok) : Ends (fun r => ¬ r.2.ok) (coreHost weak C g x c) := by
  unfold coreHost
  split
  · exact Ends.any _ fun _ => h
  · exact h
  · exact h
  · dsimp only
    split
    · exact h
    split
    · split
      · refine Ends.any _ fun _ => Ends.any _ fun _ => ?_
        show ¬ _
        split <;> exact h
      · exact Ends.any _ fun _ => h
    · exact h
  · refine Ends.any _ fun _ => ?_
    dsimp only
    split <;> exact Ends.any _ fun _ => h
  · exact Ends.any _ fun _ => h
  · refine Ends.any _ fun _ => ?_
    split
    · exact h
    · dsimp only
      split <;> exact Ends.any _ fun _ => Ends.any _ fun _ => h
  · exact Ends.any _ fun _ => h

theorem idealSide (H : Claim) : IdealSide := fun Y C weak n U A g ok hU => by
  refine (box_run _ _ (idealHost weak (n + U)) (core weak C g n).ν fun u => (core weak C g n).first u >>= fun y =>
    (A y.1).serve (coreHost weak C g) y.2 >>= fun r => (core weak C g n).last r.1 r.2).trans_le ?_
  refine bind_le (unif (Rho × Mat)) fun a => ?_
  refine ((congrArg (fun p => lazy _ (Prog.bind (Prog.serve _ p _) _) _ true) (Law.bind_assoc (each n _) _ _)).trans
    (congrArg (· true) (lazy_coins ..))).trans_le ?_
  refine le_of_le_of_eq (bind_le _ fun cs => ?_) (congrArg (fun p : PMF Prop => p True) ((Code.fixed_bind ..).trans
    (congrArg (PMF.bind · _) ((fixed_each g _).trans (rfl : _ = each n fun _ => coinLaw))))).symm
  rcases e : (List.ofFn cs).mapM (@enrol (C.X (C.O g a)) Y.ids) with _ | ps
  · exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self True).symm
  simp only [e, Option.getD_some]
  by_cases good : Good C g a ps
  swap
  · refine (Ends.lazy (Ends.bind (Ends.serve (P := (· = false)) _ (Ends.bind (Ends.state (I := fun c : Core => ¬ c.ok) (core_ok weak C g) _
      fun c : _ ∧ _ => good c.2) fun r hr => ?_) _)
      fun r hr => ?_) _).trans_le zero_le
    · exact decide_eq_false fun c => hr c.1
    · exact hr
  have len : ps.length = n := by simpa using length_mapM e
  subst len
  have run := Twin.run (Inv := Tie weak C g a ps U) (steps H ok good) (Prog.Spent.of_calls (hU (a, ps.map Party.key)))
    (s := ⟨a, (some ps).isSome = true ∧ Good C g a ps, ⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩) (t := (⟨[], [], []⟩, fun _ => []))
    (s' := ⟨[], fun _ => [], []⟩) (t' := ⟨ps, [], fun _ => none, 0, [], false, []⟩)
    ⟨rfl, rfl, rfl, rfl, ⟨⟨[], fun _ => none, 0, []⟩, ⟨keysOf ps, [], fun _ => none, 0, []⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩, ⟨rfl, fun _ => by simp, nofun⟩, (Nat.zero_add U).le,
      ⟨rfl, nofun, by simp, .nil, .nil, nofun⟩, ⟨nofun, fun _ => nofun, fun _ => nofun⟩⟩
  have right : Common.fixed g ((toCode weak A (a, ps.map Party.key)).serve (Code.host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩) =
      (lazyT (fun _ : Own => unif Fresh) (((A (a, ps.map Party.key)).serve (relay weak) ⟨[], fun _ => [], []⟩).serve
        (outer (onCode C g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩) fun _ => none).map fun r => (r.1.1.1, r.1.2) :=
    (fixed_serve ..).trans ((aside_law (onCode C g a) _ _ _).trans
      ((congrArg (lazy _ · _) (serve_bind' _ ((A (a, ps.map Party.key)).serve (relay weak) ⟨[], fun _ => [], []⟩)
        (fun r => .ret r.1) _)).trans (lazy_bind ..)))
  refine le_of_le_of_eq ?_ (congrArg (fun p : PMF Prop => p True) ((Code.fixed_bind ..).trans (congrArg (PMF.bind · _) right))).symm
  refine ((congrArg (fun p => lazy _ (Prog.bind p _) _ true) (serve_bind' _ ((A (a, ps.map Party.key)).serve (coreHost weak C g)
    ⟨a, (some ps).isSome = true ∧ Good C g a ps, ⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩)
    (fun r => (core weak C g ps.length).last r.1 r.2) _)).trans
    ((congrArg (lazy _ · _ true) (Law.bind_assoc ..)).trans (congrArg (· true) (lazy_bind ..)))).trans_le ?_
  rw [PMF.bind_map, PMF.bind_apply]
  refine (run _ _ _ (fun _ => PMF.coe_le_one _ _) fun x y r => ?_).trans_eq ((add_zero _).trans ((one_mul _).trans (PMF.bind_apply ..).symm))
  obtain ⟨⟨e1, _, t⟩, -⟩ := r
  show PMF.pure (decide (x.1.1.2.ok ∧ @wins Y (C.X (C.O g x.1.1.2.a)) x.1.1.1 x.1.1.2.code)) true ≤
    PMF.pure (@wins Y (C.X (C.O g a)) y.1.1.1 y.1.2) True
  rw [t.matrix, t.code, e1]
  by_cases w : @wins Y (C.X (C.O g a)) y.1.1.1 y.1.2
  · rw [eq_true w, PMF.pure_apply_self]; exact PMF.coe_le_one _ _
  · simp [w]
end Refine.Nilas.Seeded.Ideal
