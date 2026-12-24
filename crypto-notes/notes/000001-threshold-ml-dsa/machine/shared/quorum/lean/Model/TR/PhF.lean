import Model.TR.PhP
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {x y : SB K} {h t : Nat} {cs : List Common} {k : Key} {γ δ : Type} {T : BP K γ}

def Always {α : Type} (p : α → Prop) : Prog Bytes Y α → Prop
  | .ret a => p a
  | .ask _ k => ∀ y, Always p (k y)
  | .coin _ k => ∀ b, Always p (k b)
theorem Always.bind {α β : Type} {p : α → Prop} {q : β → Prop} {T : Prog Bytes Y α} {k : α → Prog Bytes Y β} (h : Always p T)
    (H : ∀ a, p a → Always q (k a)) : Always q (T.bind k) := by
  induction T with
  | ret a => exact H a h
  | ask _ f ih => exact fun y => ih y (h y)
  | coin _ f ih => exact fun y => ih y (h y)
theorem Always.triv {α : Type} (T : Prog Bytes Y α) : Always (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask _ f ih => exact ih
  | coin _ f ih => exact ih
theorem Always.again {α : Type} {p : α → Prop} {T : Prog Bytes Y α} (h : Always p T) {a τ} (ag : Again T a τ) : p a := by
  have e : ∀ τ, (T.run (lazy (univ Y)) τ).E (fun r => if p r.1 then 0 else 1) = 0 := by
    clear ag
    induction T with
    | ret b => intro τ; simp only [Prog.run, E_pure]; exact if_pos h
    | ask _ f ih => intro τ; simp only [Prog.run, E_bind, fun y => ih y (h y), E_const, Rat.mul_zero]
    | coin _ f ih => intro τ; simp only [Prog.run, E_bind, fun y => ih y (h y), E_const, Rat.mul_zero]
  have := (ag τ (fun _ _ e => e) _).symm.trans (e τ)
  rw [E_pure] at this
  exact Classical.byContradiction fun q => by rw [if_neg q] at this; exact absurd this (by decide)
theorem always_seed (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) :
    Always (fun o => o.length = l.length) (pickSeed E A μ ψ l) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (Always.triv _).bind fun _ _ => (Always.triv _).bind fun _ _ => ih.bind fun _ e => congrArg (· + 1) e
theorem ph_mapM {α : Type} : ∀ {o : List (Option α)} {l : List α}, o.mapM id = some l → l.length = o.length
  | [], _, h => by cases h; rfl
  | none :: _, _, h => by simp at h
  | some a :: o, l, h => by
    rw [List.mapM_cons] at h
    cases q : o.mapM id with
    | none => rw [q] at h; cases h
    | some r => rw [q] at h; cases h; exact congrArg (· + 1) (ph_mapM q)
theorem picks_len {E A R cs wh μ ψ I L τ} (h : Again (picksOf E A R cs wh μ ψ I) (some L) τ) : L.length = 2 * (nonces I).length := by
  have fl : ∀ l : List (Sig.NP Int × Sig.NP Int), (flatP l).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => unfold flatP at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega
  have : Always (fun o => ∀ L, o = some L → L.length = 2 * (nonces I).length) (picksOf E A R cs wh μ ψ I) :=
    (always_seed ..).bind fun o e L q => by
      obtain ⟨l, q1, rfl⟩ := Option.map_eq_some_iff.1 q
      rw [fl, ph_mapM q1, e]; simp
  exact this.again h L rfl

end E2E.TR
