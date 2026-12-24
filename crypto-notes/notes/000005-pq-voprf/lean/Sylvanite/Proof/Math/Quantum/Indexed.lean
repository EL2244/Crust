import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Quantum.Local
/-!
Quantum programs that depend on a finite table `η` as on an oracle.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Y G V α β σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

/-- The family depends on `η` only through classical reads and superposition queries. `n` bounds these reads and
all superposition queries together. -/
inductive LocalIn : ((G → V) → Prog R M Y RY α) → ℕ → Prop
  | pure (a n) : LocalIn (fun _ => .pure a) n
  | sample {γ : Type} (p : PMF γ) (k : γ → (G → V) → Prog R M Y RY α) (n) :
      (∀ b, LocalIn (k b) n) → LocalIn (fun η => .sample p fun b => k b η) n
  | call (x : Op R M ⊕ Y) (k : SumR OpR RY x → (G → V) → Prog R M Y RY α) (n) :
      (∀ r, LocalIn (k r) n) →
      LocalIn (fun η => .query x fun r => k r η) (n + weight 1 (fun _ => 0) x)
  | read (g : G) (k : V → (G → V) → Prog R M Y RY α) (n) :
      (∀ v, LocalIn (k v) n) → LocalIn (fun η => k (η g) η) (n + 1)
  | query (q : (G → V) → Query R M) (src : M.W → Option G) (k : (G → V) → Prog R M Y RY α) (n) :
      (∀ η η' H w, (∀ g, src w = some g → η g = η' g) → (q η).σ H w = (q η').σ H w) →
      (∀ η H w, src ((q η).σ H w) = src w) →
      LocalIn k n → LocalIn (fun η => .query (.inl (.query (q η))) fun _ => k η) (n + 1)

namespace LocalIn
theorem mono {c : (G → V) → Prog R M Y RY α} {n m} (h : LocalIn c n) (hm : n ≤ m) :
    LocalIn c m := by
  induction h generalizing m with
  | pure a => exact .pure a m
  | sample p k n _ ih => exact .sample p k m fun b => ih b hm
  | call x k n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + weight 1 (fun _ => 0) x := ⟨m - weight 1 (fun _ => 0) x, by omega⟩
    exact .call x k m fun v => ih v (by omega)
  | read g k n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .read g k m fun v => ih v (by omega)
  | query q src k n h1 h2 _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .query q src k m h1 h2 (ih (by omega))

theorem const {c : Prog R M Y RY α} {n} (hc : c.Cost (weight 1 fun _ => 0) n) :
    LocalIn (fun _ : G → V => c) n := by
  induction hc with
  | pure a n => exact .pure a n
  | query x k n _ ih => exact Nat.add_comm _ n ▸ .call x (fun r _ => k r) n ih
  | sample p k n _ ih => exact .sample p (fun b _ => k b) n ih

theorem bind {c : (G → V) → Prog R M Y RY α} {k : α → (G → V) → Prog R M Y RY β} {n m}
    (h : LocalIn c n) (hk : ∀ a, LocalIn (k a) m) : LocalIn (fun η => c η >>= fun a => k a η) (n + m) := by
  induction h with
  | pure a n => exact (hk a).mono (by omega)
  | sample p k' n _ ih => exact .sample p (fun b η => k' b η >>= fun a => k a η) _ ih
  | call x k' n _ ih =>
    exact (LocalIn.call x (fun b η => k' b η >>= fun a => k a η) _ ih).mono (by omega)
  | read g k' n _ ih =>
    exact (LocalIn.read g (fun v η => k' v η >>= fun a => k a η) _ ih).mono (by omega)
  | query q src k' n h1 h2 _ ih =>
    exact (LocalIn.query q src (fun η => k' η >>= fun a => k a η) _ h1 h2 ih).mono (by omega)

theorem map {c : (G → V) → Prog R M Y RY α} {n} (h : LocalIn c n) (f : α → β) :
    LocalIn (fun η => f <$> c η) n := h.bind (m := 0) fun a => .pure (f a) 0

theorem get (g : G) : LocalIn (fun η : G → V => (Pure.pure (η g) : Prog R M Y RY V)) 1 :=
  .read g (fun v _ => .pure v) 0 fun v => .pure v 0

theorem sim {X : Type} {RX : X → Type} {w : X → ℕ}
    {h : (G → V) → ∀ x, σ → Prog R M Y RY (RX x × σ)} (hh : ∀ x s, LocalIn (h · x s) (w x))
    {c : Comp X RX α} {n} (hc : c.Cost w n) (s : σ) : LocalIn (fun η => c.sim (h η) s) n := by
  induction hc generalizing s with
  | pure a n => exact .pure _ n
  | query x k n _ ih => exact (hh x s).bind fun o => ih o.1 o.2
  | sample p k n _ ih => exact .sample p (fun b η => (k b).sim (h η) s) n fun b => ih b s

variable [Fintype G] [DecidableEq G]

/-- The same register, with `η` as the oracle. -/
def reg (G : Type) [Fintype G] (M : Reg Q) : Reg G := ⟨M.W, Finset.univ, M.init⟩

omit [DecidableEq G] in
/-- The family is one program over the oracle `η`. -/
theorem twin {c : (G → V) → Prog R M Y RY α} {n} (hc : LocalIn c n) (H : σ → ∀ q, R q)
    (h : ∀ y, σ → PMF (RY y × σ)) (s : σ) :
    ∃ c' : Prog (fun _ : G => V) (reg G M) G (fun _ => V) α, c'.Cost (weight 1 fun _ => 1) n ∧
      ∀ η ψ, (c'.run (stepAt (fun _ : Unit => η) fun q u => PMF.pure (η q, u)) (ψ, ())).map Prod.fst
        = ((c η).run (stepAt H h) (ψ, s)).map Prod.fst := by
  induction hc generalizing s with
  | pure a n => exact ⟨.pure a, .pure _ _, fun η ψ => by simp [PMF.pure_map]⟩
  | sample p k n _ ih =>
    choose c' h1 h2 using fun b => ih b s
    exact ⟨.sample p c', .sample _ _ _ h1, fun η ψ => by simp [PMF.map_bind, h2]⟩
  | read g k n _ ih =>
    choose c' h1 h2 using fun v => ih v s
    refine ⟨.query (.inr g) c', Nat.add_comm 1 n ▸ .query _ _ _ h1, fun η ψ => ?_⟩
    simp [stepAt, PMF.pure_map, h2]
  | call x k n _ ih =>
    rcases x with (I | q) | y
    · choose c' h1 h2 using fun r => ih r s
      refine ⟨.query (.inl (.act I)) c', Cost.query' h1 (by simp [weight]), fun η ψ => ?_⟩
      simp [stepAt, opAt, PMF.map_bind, PMF.bind_map, Function.comp_def, h2]
      rfl
    · obtain ⟨c', h1, h2⟩ := ih () s
      let q' : Query (fun _ : G => V) (reg G M) :=
        { at' := fun _ => none, σ := fun _ => q.σ (H s), dom := fun _ _ _ => Finset.mem_univ _
          reads := fun _ _ _ _ => rfl, keeps := fun _ _ => rfl }
      refine ⟨.query (.inl (.query q')) fun _ => c', Nat.add_comm 1 n ▸ .query _ _ _ fun _ => h1,
        fun η ψ => ?_⟩
      simp [stepAt, opAt, PMF.pure_map, h2, q']
      rfl
    · choose c' h1 h2 using fun (o : RY y × σ) => ih o.1 o.2
      refine ⟨.sample (h y s) c', .sample _ _ _ h1, fun η ψ => ?_⟩
      simp [stepAt, PMF.map_bind, PMF.bind_map, Function.comp_def, h2]
  | query q src k n h1 h2 _ ih =>
    obtain ⟨c', h3, h4⟩ := ih s
    let q' : Query (fun _ : G => V) (reg G M) :=
      { at' := src, σ := fun η => (q η).σ (H s), dom := fun _ _ _ => Finset.mem_univ _
        reads := fun η η' w e => h1 η η' _ w e, keeps := fun η w => h2 η _ w }
    refine ⟨.query (.inl (.query q')) fun _ => c', Nat.add_comm 1 n ▸ .query _ _ _ fun _ => h3,
      fun η ψ => ?_⟩
    simp [stepAt, opAt, PMF.pure_map, h4, q']
    rfl

/-- The program names a list of indices. With probability at most `8 (n + m)³ κ`, two distinct indices among the
first `m` have entries with the same defined value under `f`. -/
theorem coll [Fintype V] [Nonempty V] {U : Type} {f : G → V → Option U} {κ : ℝ≥0∞}
    (hκ : ∀ g u, Pr (PMF.uniformOfFintype V) (f g · = some u) ≤ κ)
    {c : (G → V) → Prog R M Y RY α} {n} (hc : LocalIn c n) (H : σ → ∀ q, R q)
    (h : ∀ y, σ → PMF (RY y × σ)) (s : σ) (l : α → List G) (m : ℕ) :
    Ex (PMF.uniformOfFintype (G → V)) (fun η => Pr ((c η).run (stepAt H h) (M.init, s)) fun o =>
      ∃ g ∈ (l o.1).take m, ∃ g' ∈ (l o.1).take m, g ≠ g' ∧ f g (η g) ≠ none ∧
        f g (η g) = f g' (η g')) ≤ 8 * ((n + m : ℕ) : ℝ≥0∞) ^ 3 * κ := by
  obtain ⟨c', h1, h2⟩ := (hc.map l).twin H h s
  have := coll_list (R := fun _ : G => V) (rel := fun _ => True) (f := f) hκ (fun _ _ _ => trivial)
    (c := c') (T := n) (by simpa using h1) m (L := []) (by simp)
  rw [Sylvanite.out, lazy_eq_eager_unif, pr_bind_ex] at this
  refine le_trans (ex_mono _ fun η _ => ?_) this
  have e := h2 η M.init
  rw [run_map, PMF.map_comp] at e
  rw [eval_den, evalAt, run_bind, PMF.map_bind, pr_bind_ex]
  let C : List G → Prop := fun l => ∃ g ∈ l.take m, ∃ g' ∈ l.take m, g ≠ g' ∧ f g (η g) ≠ none ∧
    f g (η g) = f g' (η g')
  have e2 := congrArg (Pr · C) e
  simp only [Privacy.Pr_map, Function.comp_def] at e2
  refine (le_of_eq e2.symm).trans ?_
  rw [pr_eq_ex]
  refine ex_mono _ fun o _ => ?_
  split_ifs with hC
  swap; · exact zero_le
  obtain ⟨H', e', hH⟩ := run_readAll (R := fun _ : G => V) (hash := ask) (s := ()) (H := η)
    (h := fun q u => PMF.pure (η q, u)) (by simp) (o.1.take m)
  obtain ⟨l, ψ, u⟩ := o
  obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := hC
  rw [run_stepAt_liftR, run_map, e']
  simp only [PMF.pure_map, Privacy.Pr_pure]
  rw [if_pos ⟨g, hg, g', hg', h1, by rwa [hH g hg], by rwa [hH g hg, hH g' hg']⟩]

end LocalIn

end Sylvanite.Quantum
