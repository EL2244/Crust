import Refine.MoulinMajorityFull.Proof.ClaimFedOn
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {Q T α β σ : Type} {R : Q → Type} [Fintype T] [Nonempty T]

def unifList (T : Type) [Fintype T] [Nonempty T] (n : ℕ) : PMF (List T) := (PMF.uniformOfFintype (Fin n → T)).map List.ofFn
theorem unifList_zero : unifList T 0 = PMF.pure [] := by
  have e : (List.ofFn : (Fin 0 → T) → List T) = Function.const _ [] := funext fun v => by simp
  rw [unifList, e, PMF.map_const]
theorem unifList_succ (n : ℕ) :
    unifList T (n + 1) = (PMF.uniformOfFintype T).bind fun x => (unifList T n).map (x :: ·) := by
  unfold unifList
  rw [PMF.map, unif_succ]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.map_comp, PMF.map]
  refine congrArg _ (funext fun v => ?_)
  simp [List.ofFn_succ, Function.comp_def]
theorem map_bind_eq {γ δ : Type} (p : PMF β) (f : β → γ) (h : γ → PMF δ) : (p.map f).bind h = p.bind (h ∘ f) := by
  rw [← PMF.bind_pure_comp, PMF.bind_bind]
  simp [PMF.pure_bind, Function.comp_def]

abbrev FedHost (Q : Type) (R : Q → Type) (σ T : Type) := (x : Q) → σ → List T → PMF (R x × σ × List T)
abbrev CountHost (Q : Type) (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ × ℕ)
def Fair (T : Type) [Fintype T] [Nonempty T] (hF : FedHost Q R σ T) (hC : CountHost Q R σ) : Prop :=
  ∀ x s n, (unifList T n).bind (hF x s) = (hC x s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w)
def distF (hF : FedHost Q R σ T) : Prog Q R α → σ → List T → PMF (α × σ × List T)
  | .ret a, s, l => .pure (a, s, l)
  | .draw p k, s, l => p.bind fun b => distF hF (k b) s l
  | .ask x k, s, l => (hF x s l).bind fun r => distF hF (k r.1) r.2.1 r.2.2
def distC (hC : CountHost Q R σ) : Prog Q R α → σ → PMF (α × σ × ℕ)
  | .ret a, s => .pure (a, s, 0)
  | .draw p k, s => p.bind fun b => distC hC (k b) s
  | .ask x k, s => (hC x s).bind fun r => (distC hC (k r.1) r.2.1).map fun y => (y.1, y.2.1, r.2.2 + y.2.2)
theorem fair_lift {hF : FedHost Q R σ T} {hC : CountHost Q R σ} (h : Fair T hF hC) (p : Prog Q R α) :
    ∀ s n, (unifList T n).bind (distF hF p s) =
      (distC hC p s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w) := by
  induction p with
  | ret a => intro s n; rw [distC, PMF.pure_bind, Nat.sub_zero]; rfl
  | draw p k ih =>
    intro s n
    simp only [distF, distC]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg p.bind (funext fun b => ih b s n)
  | ask x k ih =>
    intro s n
    simp only [distF, distC]
    rw [← PMF.bind_bind (unifList T n) (hF x s), h x s n, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [map_bind_eq, map_bind_eq]
    refine (ih r.1 r.2.1 (n - r.2.2)).trans (congrArg _ (funext fun y => ?_))
    simp only [Function.comp_def, Nat.sub_sub]

def distCount (T : Type) [Fintype T] [Nonempty T] (h0 : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → PMF (α × σ × ℕ)
  | .ret a, s => .pure (a, s, 0)
  | .ask x k, s => (h0 x s).bind fun r => distCount T h0 (k r.1) r.2
  | .draw (β := γ) p k, s => p.bind fun b => (distCount T h0 (k b) s).map fun y =>
      (y.1, y.2.1, (if ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then 1 else 0) + y.2.2)
theorem popFeed_pop {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)) (x : T)
    (l : List T) : popFeed T (.draw p k) (x :: l) = popFeed T (k (cast h.choose.symm x)) l := by rw [popFeed, dif_pos h]
theorem popFeed_empty {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)) :
    popFeed T (.draw p k) [] = .draw p fun b => popFeed T (k b) [] := by rw [popFeed, dif_pos h]
theorem popFeed_plain {γ : Type} {p : PMF γ} {k : γ → Prog Q R α} (h : ¬ ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T))
    (l : List T) : popFeed T (.draw p k) l = .draw p fun b => popFeed T (k b) l := by rw [popFeed, dif_neg h]
theorem distCount_draw {γ : Type} (h0 : (x : Q) → σ → PMF (R x × σ)) {p : PMF γ} {k : γ → Prog Q R α} (s : σ) (c : ℕ)
    (h : (if ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then 1 else 0) = c) :
    distCount T h0 (.draw p k) s = p.bind fun b => (distCount T h0 (k b) s).map fun y => (y.1, y.2.1, c + y.2.2) := by
  simp only [distCount, h]
theorem fair_popFeed (h0 : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) : ∀ s n,
    (unifList T n).bind (fun l => (lawWith h0 (popFeed T p l) s).map fun r => (r.1.1, r.2, r.1.2)) =
      (distCount T h0 p s).bind fun r => (unifList T (n - r.2.2)).map fun w => (r.1, r.2.1, w) := by
  induction p with
  | ret a => intro s n; simp only [popFeed, lawWith, distCount, PMF.pure_bind, PMF.pure_map, Nat.sub_zero]; rfl
  | ask x k ih =>
    intro s n
    simp only [popFeed, lawWith, distCount, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2 n)
  | @draw γ p k ih =>
    intro s n
    by_cases hγ : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T)
    · rw [distCount_draw h0 s 1 (if_pos hγ)]
      obtain ⟨e, he⟩ := id hγ
      subst e
      cases eq_of_heq he
      cases n with
      | zero =>
        rw [unifList_zero, PMF.pure_bind, popFeed_empty hγ]
        show (PMF.map _ (PMF.bind _ fun b => lawWith h0 (popFeed γ (k b) []) s)) = _
        rw [PMF.map_bind, PMF.bind_bind]
        refine congrArg _ (funext fun b => ?_)
        have := ih b s 0
        rw [unifList_zero, PMF.pure_bind] at this
        rw [this, map_bind_eq]
        simp [Function.comp_def]
      | succ m =>
        rw [unifList_succ, PMF.bind_bind, PMF.bind_bind]
        refine congrArg _ (funext fun b => ?_)
        rw [map_bind_eq, map_bind_eq]
        simp only [Function.comp_def, popFeed_pop hγ, cast_eq]
        rw [ih b s m]
        congr 1
        funext r
        congr 2
        omega
    · rw [distCount_draw h0 s 0 (if_neg hγ)]
      simp only [popFeed_plain hγ, lawWith, PMF.map_bind, zero_add]
      rw [PMF.bind_comm, PMF.bind_bind]
      refine congrArg _ (funext fun b => ?_)
      rw [ih b s n, map_bind_eq]
      rfl
end Refine.MoulinMajorityFull
