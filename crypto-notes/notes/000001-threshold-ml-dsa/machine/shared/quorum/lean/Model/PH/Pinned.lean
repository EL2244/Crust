import Model.PH.TiedR
import Model.PH.ReadyR
import Model.PH.KeysR
set_option exponentiation.threshold 400
/-! The tie to the key, tested only where the shares fix the secret. -/
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E
variable {K : Kem1}

/-- More than f places of the run are ready. -/
def Many (U : Setup) (s : RWorld K) (hd : Head) (rid : Y) : Prop :=
  ∃ L : List Id, L.Nodup ∧ (U.par hd).f < L.length ∧ ∀ i ∈ L, ∃ P ∈ s.procs, Up U hd rid P ∧ P.i = i
/-- As RReady; with many ready places, the shares modulo q and t belong to the same secret. -/
def RPinned (U : Setup) (E : Env) (s : RWorld K) : Prop := ∀ hd rid, (∃ P ∈ s.procs, Up U hd rid P) →
  ∃ x d live a ka fam kf, (∀ k, hd.kh = some k → Many U s hd rid → ka = keySec x ∧ k.t = tOf (E.xa k.ρ) x) ∧
    Truth (U.par hd) x d live a ka fam kf ∧ ∀ P ∈ s.procs, Up U hd rid P → Sits U s hd rid x d live fam kf P
theorem RTied.pinned {U E} {s : RWorld K} (h : RTied U E s) : RPinned U E s := fun hd rid u =>
  let ⟨_, x, d, live, a, fam, kf, e, kt, tr, al⟩ := h hd rid u
  ⟨x, d, live, a, _, fam, kf, fun _ z _ => Option.some.inj (e.symm.trans z) ▸ ⟨rfl, kt⟩, tr, fun P m v => (al P m v).1⟩
noncomputable def runpinned (U : Setup) {α : Type} (E : Env) (_ : α) (s : RWorld K) : BP K Bool := .ret (decide ¬ RPinned U E s)
theorem rplay_less {α : Type} {U cap np named pr} {A : RAdv K α} {p q : Env → RWorld K → Bool} (h : ∀ E s, p E s = true → q E s = true) (S) :
    rplay U cap np named pr A (fun E _ s => .ret (p E s)) S ≤ rplay U cap np named pr A (fun E _ s => .ret (q E s)) S := by
  refine E_mono _ fun E => ?_
  unfold rprog Dist.Pr out
  simp only [E_map, E_bind, E_run_bind]
  refine E_mono _ fun _ => E_mono _ fun r => ?_
  split
  · simp only [run, E_pure, id]
    cases c : p E r.1.2
    · exact ind_nonneg _
    · rw [h E _ c]; exact Rat.le_refl
  · exact Rat.le_refl
attribute [local irreducible] rplay
theorem pinned_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) {qR qM : Nat}
    (h1 : ∀ E, Budget RCmd.isRo (A E) qR) (h2 : ∀ E, Budget RCmd.isMsg (A E) qM) :
    rplay U cap np false (Borne U) A (runpinned U) (boxESys K cd nk cm) ≤
      cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + (qR + 86 * qM : Nat) / 2 ^ 407) :=
  Rat.le_trans (rplay_less (p := fun E s => decide ¬ RPinned U E s) (q := fun E s => decide ¬ RTied U E s)
    (fun _ _ n => decide_eq_true fun t => of_decide_eq_true n t.pinned) _)
    (tied_ref cd U cap np nk cm sm A h1 h2)
theorem filed_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) {α : Type} (A : RAdv K α) (l : α → List Nat) :
    rplay U cap np false (Borne U) A (orUnkeyed U (fun _ _ s => ¬ RReady U s) l) (boxESys K cd nk cm) ≤ cap.run * (1 / 2 ^ 384) :=
  Rat.le_trans (SR.keys_ref cd U cap np nk cm sm A _ l) (Rat.le_trans (le_of_eq' (congrArg (rplay U cap np false _ A · _)
    (funext fun _ => funext fun _ => funext fun _ => congrArg Prog.ret (decide_eq_decide.2 .rfl)))) (ready_ref cd U cap np nk cm sm A))
end E2E.RO
