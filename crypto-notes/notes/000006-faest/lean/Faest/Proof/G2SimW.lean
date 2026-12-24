import Faest.Proof.ProbWP
import Faest.Proof.AvgReg
/-! Observational equivalence of programs under every handler. -/
namespace Faest
open Prog
variable {S S' : Sig} {α β γ σ : Type}

/-- Expected value after running `p` under the handler `h`. -/
def HW (h : Handler S Sig.empty σ) (p : Prog S α) (s : σ) (f : α → σ → Rat) : Rat :=
  (p.simulate h s).expect fun r => f r.1 r.2

section
variable {h : Handler S Sig.empty σ}
theorem HW_pure (a : α) (s : σ) (f) : HW h (.pure a) s f = f a s := rfl
theorem HW_bind (p : Prog S α) (g : α → Prog S β) (s : σ) (f) :
    HW h (p.bind g) s f = HW h p s fun a s' => HW h (g a) s' f := by
  simp only [HW, simulate_bind, expect_bind]
theorem HW_bits (n : Nat) (s : σ) (f) : HW h (bits n) s f = avg fun a => f a s := by
  simp only [HW, simulate_bits, expect_bind, expect_pure, expect_bits]
theorem HW_avg [Enum β] (p : Prog S α) (s : σ) (f : α → σ → β → Rat) :
    HW h p s (fun a s' => avg (f a s')) = avg fun b => HW h p s fun a s' => f a s' b :=
  expect_avg_comm (p.simulate h s) fun r => f r.1 r.2
theorem HW_congr_on {P : α → Prop} {p : Prog S α} (hp : All P p) (s : σ) {f g : α → σ → Rat}
    (e : ∀ a s', P a → f a s' = g a s') : HW h p s f = HW h p s g :=
  expect_congr_on (hp.simulate h s) fun r hr => e r.1 r.2 hr
theorem HW_congr (p : Prog S α) (s : σ) {f g : α → σ → Rat} (e : ∀ a s', f a s' = g a s') :
    HW h p s f = HW h p s g := by
  rw [show f = g from funext fun a => funext (e a)]

/-- `p` only flips coins, uniformly on `α`. -/
def HUnif [Enum α] (p : Prog S α) : Prop :=
  ∀ (σ : Type) (h : Handler S Sig.empty σ) s f, HW h p s f = avg fun a => f a s
theorem hUnif_bits (n : Nat) : HUnif (S := S) (bits n) := fun _ _ s f => HW_bits n s f
theorem HUnif.vec [Enum α] {p : Prog S α} (hp : HUnif p) (m : Nat) : HUnif (vec p m) := by
  induction m with
  | zero => intro σ h s f; simp [Prog.vec, HW_pure, avg_vec_zero]
  | succ m ih =>
    intro σ h s f
    simp only [Prog.vec, HW_bind, HW_pure, hp σ h]
    rw [ih σ h, avg_vec_succ]
theorem hUnif_gf (n : Nat) : HUnif (S := S) ((bits n).bind fun x => .pure (⟨x⟩ : GF n)) := by
  intro σ h s f
  simp only [HW_bind, HW_pure, HW_bits]
  exact Reg.gf_mk fun a => f a s
end

/-- Averages over lists of a given length. -/
theorem avg_vec_cons [Enum α] {n : Nat} (F : List α → Rat) :
    avg (fun v : Vector α (n + 1) => F v.toList)
      = avg fun a : α => avg fun v : Vector α n => F (a :: v.toList) := by
  have := avg_bij (fun p : α × Vector α n => (⟨(p.1 :: p.2.toList).toArray, by simp⟩ : Vector α (n + 1)))
    (fun p q e => by
      have e' : p.1 :: p.2.toList = q.1 :: q.2.toList := by
        simpa using congrArg (fun v : Vector α (n + 1) => v.toArray.toList) e
      simp only [List.cons.injEq] at e'
      exact Prod.ext e'.1 (Vector.toList_inj.1 e'.2))
    (fun v => by
      obtain ⟨⟨l⟩, hl⟩ := v
      cases l with
      | nil => simp at hl
      | cons a l => exact ⟨(a, ⟨l.toArray, by simpa using hl⟩), rfl⟩)
    (fun v => F v.toList)
  rw [← this, avg_prod]; rfl

/-- Coins flipped after each step of a loop can be flipped at the end. -/
theorem HW_mapList_bits {h : Handler S Sig.empty σ} {m : Nat} (g : α → Prog S β)
    (φ : α → β → BitVec m → γ) (l : List α) (s : σ) (F : List γ → σ → Rat) :
    HW h (mapList (fun x => (g x).bind fun b => (bits m).bind fun z => .pure (φ x b z)) l) s F =
      HW h (mapList g l) s fun bs s' => avg fun zs : Vector (BitVec m) l.length =>
        F (List.zipWith (fun xb z => φ xb.1 xb.2 z) (l.zip bs) zs.toList) s' := by
  induction l generalizing s F with
  | nil => simp [mapList, HW_pure]
  | cons x l ih =>
    simp only [mapList, HW_bind, HW_pure, HW_bits, List.length_cons]
    refine HW_congr _ _ fun b s1 => ?_
    simp only [ih]
    rw [← HW_avg]
    refine HW_congr _ _ fun bs s2 => ?_
    rw [avg_vec_cons fun zl => F (List.zipWith (fun xb z => φ xb.1 xb.2 z) ((x :: l).zip (b :: bs)) zl) s2]
    rfl

/-- Same distribution of output and handler state, for every handler. -/
def HEquiv (p q : Prog S α) : Prop :=
  ∀ (σ : Type) (h : Handler S Sig.empty σ) s f, HW h p s f = HW h q s f

theorem HEquiv.refl (p : Prog S α) : HEquiv p p := fun _ _ _ _ => rfl
theorem HEquiv.bind {p q : Prog S α} {g g' : α → Prog S β} (e : HEquiv p q) (e' : ∀ a, HEquiv (g a) (g' a)) :
    HEquiv (p.bind g) (q.bind g') := fun σ h s f => by
  rw [HW_bind, HW_bind, e σ h]; exact HW_congr _ _ fun a s' => e' a σ h s' f
theorem HEquiv.simulate {p q : Prog S α} (e : HEquiv p q) (g : Handler S S' σ) (s : σ) :
    HEquiv (p.simulate g s) (q.simulate g s) := fun τ h t f => by
  have := e (σ × τ) (comp g h) (s, t) fun a st => f (a, st.1) st.2
  simpa only [HW, simulate_simulate, expect_bind, expect_pure] using this
theorem HEquiv.handlers {g g' : Handler S S' σ} (e : ∀ q s, HEquiv (g q s) (g' q s)) (p : Prog S α) (s : σ) :
    HEquiv (p.simulate g s) (p.simulate g' s) := by
  induction p generalizing s with
  | pure a => exact HEquiv.refl _
  | unif n k ih =>
    intro τ h t f
    simp only [HW, simulate_unif, expect_unif]
    exact avg_congr fun i => ih i s τ h t f
  | query q k ih => exact (e q s).bind fun r => ih r.1 r.2
theorem HEquiv.wp {m : Nat} {p q : Prog (RO m) α} (e : HEquiv p q) (c f) : wp p c f = wp q c f :=
  e _ lazyRO c fun a s => f (a, s)

end Faest
