import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.EndPaths
import Common.OracleGames.Proof.Mean
import Common.Tools.Law
import Common.Tools.Verify
/-! # A win at a point that was not set solves SelfTargetMSIS -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {α β : Type}
namespace End
variable (g : Bytes → Out)

/-! ## The last step under a fixed function in place of `H` -/
/-- The test of SelfTargetMSIS. -/
def Solves (A : Mat) (t : Vec 6 Fq) (x : World.Target) : Prop := x.1.length = 64 ∧ size (centred x.2.2) ≤ 724481 ∧
  size (centred ((fun k => (523776 * (x.2.1 k).val : Fq)) -
    (A.app x.2.2 - scale (sampleInBall (g (take 48 (g (x.1 ++ w1Encode x.2.1))))) t))) ≤ 724481
/-- The verdict and the solution of one run. -/
def both (f : Output w) (ok : Prop) (x : Fin f.n → Read) (K : Kept G) : Prop × World.Target := (won f ok x K, solution f ok x K)
/-- The function `g` with the set points laid over it. -/
def laid (K : Kept G) (y : Bytes) : Out := (K.set y).getD (g y)
theorem won_solves {K : Kept G} (l : Long K) (a : Rho × Mat) (t : Vec 6 Fq) (f : Output w) :
    let r := eval (V := fun _ => Out) (laid g K) (verified call (.of a t) f)
    won f r.1 r.2 K → Solves g a.2 t (solution f r.1 r.2 K) := by
  simp only [eval_verified, eval_call]
  rintro ⟨ok, -, i, un⟩
  rw [solution]
  cases e : List.find? _ _ with
  | none => exact absurd (decide_eq_true un) (List.find?_eq_none.1 e _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  | some x =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some e)
    have un := List.find?_some e
    rw [decide_eq_true_eq] at un
    obtain ⟨z, c⟩ := ok j
    rw [laid, un, Option.getD_none] at c
    have free : laid g K (f.sig j).ct = g (f.sig j).ct := by
      have : K.set (f.sig j).ct = none := by_contra fun n => by have := l _ n; rw [c, length_take48] at this; omega
      rw [laid, this, Option.getD_none]
    rw [Option.getD_some]
    refine ⟨by simp only [readAt, length_take64], z.le.trans (by norm_num), ?_⟩
    dsimp only
    rw [← c, ← free]
    exact solves ..

/-! ## One run under the simulator -/
/-- Calls of `H` get the values of `g`, and all other calls get any answer. -/
def fits {Z : Type} {V : Z → Type} : (x : Bytes ⊕ Z) → Two (fun _ => Out) V x → Prop | .inl y, v => v = g y | .inr _, _ => True
def fitsBelow : (x : (Bytes ⊕ Nonces.Call Place) ⊕ Own G) → Below G x → Prop | .inl y, v => fits g y v | .inr _, _ => True
theorem via_verified {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) (pk : PK) (f : Output w) :
    (verified (call : Bytes → P Out) pk f).via h = verified h pk f := by
  simp only [verified, Common.via_bind, Common.via_each, via_verify', via_recompute', Common.via_call, Common.via_pure]
theorem last_holds (K : Kept G) (pk : PK) (f : Output w) : Holds (fitsBelow g)
    (· = eval (V := fun _ => Out) (laid g K) (verified call pk f)) (verified (readH · K) pk f) := by
  rw [← via_verified (readH · K)]
  refine (Holds.eval (laid g K) (noDraw_verified noDraw_call ..)).via fun y => ?_
  unfold readH laid
  rcases K.set y with _ | o
  exacts [fun _ e => e, rfl]
theorem player_holds (B : Caller G w) (A : Mat) (t : Vec 6 Fq) :
    Holds (fits g) (fun r => r.1 → Solves g A t r.2) (player both B A t) := by
  refine Holds.serve (ok := fitsBelow g) (fun x T => ?_) (fun rho v => ?_) _
  · rcases x with y | z
    · exact fun _ e => e
    · exact .leaves (leaves_true _)
  let i : Given G := ⟨(rho, A), t, fun j => if j ∈ G.C then v j else 0⟩
  refine (Holds.leaves (leaves_serve (I := fun s : Given G × Log G × Kept G => s.1 = i ∧ Long s.2.2)
    (fun x s h => leaves_over ?_) (B i) (i, .empty, .empty) ⟨rfl, fun _ n => (n rfl).elim⟩)).bind ?_
  · exact leaves_mono (step_long s.1 x s.2 h.2) fun r l => ⟨h.1, l⟩
  rintro ⟨f, _, L, K⟩ ⟨rfl, l⟩
  refine (last_holds g K _ f).map ?_
  rintro _ rfl
  exact won_solves g l (rho, A) t f
theorem apart_holds (ρ : Flurry.Row) {P : α → Prop} {D : Nonces.Player Place α} {A t} (h : Holds (fits g) P (D A t)) (s : Pair) :
    Holds (fun y v => v = g y) P (Nonces.apart ρ D s A t) := by
  refine Holds.via (ok := fits g) (fun x => ?_) (Holds.serve (fun x k => ?_) h _) <;> rcases x with y | x
  exacts [fun _ e => e, .leaves (leaves_true _), fun _ e => e, .leaves (leaves_true _)]
theorem aside_last {I Q Q' Z σ γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (p : Prog (Q' ⊕ Z) (Two R' V) (I × σ)) (h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (A : I → Prog Q R γ) (φ : α → β)
    {l : γ → σ → Prog (Q' ⊕ Z) (Two R' V) α} {l' : γ → σ → Prog (Q' ⊕ Z) (Two R' V) β} (e : ∀ a s, l' a s = φ <$> l a s) :
    aside ν (p >>= fun y => (A y.1).serve h y.2 >>= fun r => l' r.1 r.2) =
      φ <$> aside ν (p >>= fun y => (A y.1).serve h y.2 >>= fun r => l r.1 r.2) := by
  simp only [e, ← _root_.map_bind, aside, serve_map, Functor.map_map]
theorem player_map (φ : α → β) (E : (f : Output w) → Prop → (Fin f.n → Read) → Kept G → α) (B : Caller G w) :
    player (fun f ok x K => φ (E f ok x K)) B = fun A t => φ <$> player E B A t := by
  funext A t
  refine aside_last _ _ _ _ _ fun f s => ?_
  exact (Functor.map_map ..).symm
theorem apart_map (ρ : Flurry.Row) (φ : α → β) (D : Nonces.Player Place α) (s A t) :
    Nonces.apart ρ (fun A t => φ <$> D A t) s A t = φ <$> Nonces.apart ρ D s A t := by
  simp only [Nonces.apart, Nonces.deferred, serve_map, Common.via_map, Functor.map_map]
/-- A bound under each fixed function holds under a random oracle. -/
theorem pr_le {p p' : P Prop} (h : ∀ g, mean (fixed (V := fun _ => Out) g p) ind ≤ mean (fixed (V := fun _ => Out) g p') ind) :
    Pr p ≤ Pr p' := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_eq_lazy, law_eq_lazy, ← mean_ind_true, ← mean_ind_true]
  exact averaged _ _ _ (fun _ => Out) (fun _ => unif Out) p p' ind ind h
/-- The game of SelfTargetMSIS around the reduction, as a program on `H`. -/
def target (B : Caller G w) : P Prop := do
  let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq))
  let x ← (do Nonces.apart G.row (player solution B) (← sample (gauss₂ G.π1 G.π2)) a.2 t)
  let c ← challengeOf call x.1 x.2.1
  pure (x.1.length = 64 ∧ size (centred x.2.2) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (x.2.1 k).val : Fq)) - (a.2.app x.2.2 - scale c.2 t))) ≤ 724481)
theorem target_eq (B : Caller G w) : World.rom.stmsis65 (toSis B) = Pr (target B) := World.rom_pr _
end End
open End
theorem Plan.ends : Plan.Ends := fun G w B => by
  refine le_of_le_of_eq (pr_le fun g => ?_) (target_eq B).symm
  have e₁ : player won B = _ := player_map Prod.fst both B
  have e₂ : player solution B = _ := player_map Prod.snd both B
  have sm {γ : Type} (l : PMF γ) : fixed (V := fun _ => Out) g (sample l) = l := PMF.bind_pure l
  have fc (y) : fixed (V := fun _ => Out) g (call y) = .pure (g y) := rfl
  let run (A t s) := fixed (V := fun _ => Out) g (Nonces.apart G.row (player both B) s A t)
  calc _ = mean (unif Mat) fun A => mean (unif _) fun t => mean (gauss₂ G.π1 G.π2) fun s => mean (run A t s) fun r => ind r.1 := by
        simp only [e₁, apart_map, fixed_bind, fixed_map, sm, mean_bind, mean_map, run]
    _ ≤ mean (unif Mat) fun A => mean (unif _) fun t => mean (gauss₂ G.π1 G.π2) fun s => mean (run A t s) fun r =>
        ind (Solves g A t r.2) := mean_mono _ fun A _ => mean_mono _ fun t _ => mean_mono _ fun s _ => mean_mono _ fun r m =>
          ind_mono ((apart_holds g _ (player_holds g B A t) s).fixed r m)
    _ = mean (unif (Rho × Mat)) fun a => mean (unif _) fun t => mean (gauss₂ G.π1 G.π2) fun s => mean (run a.2 t s) fun r =>
        ind (Solves g a.2 t r.2) := by rw [mean_unif_prod]; exact (mean_const ..).symm
    _ = _ := by
        simp only [target, e₂, apart_map, challengeOf, fixed_bind, fixed_map, fixed_pure, sm, fc, mean_bind, mean_map, mean_pure, run,
          End.Solves]
end HelpedWhiteout.Sessions
