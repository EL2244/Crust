import Sylvanite.Spec.Math.Quantum.ChainImpl
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainQ
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.Split
/-! A quantum program that has proofs verified, moved to the linked oracle. -/
open ENNReal Matrix Kronecker
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum

/-- The instrument on the first factor of a product. -/
noncomputable def Instr.first {W : Type} [Fintype W] [DecidableEq W] (I : Instr W) (Z : Type)
    [Fintype Z] [DecidableEq Z] : Instr (W × Z) where
  n := I.n
  K i := I.K i ⊗ₖ (1 : Matrix Z Z ℂ)
  sum := by
    simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, mul_one]
    rw [← one_kronecker_one, ← I.sum]
    ext a b
    simp [Matrix.sum_apply, Finset.sum_mul]

theorem Instr.first_mulVec {W Z : Type} [Fintype W] [DecidableEq W] (I : Instr W) [Fintype Z]
    [DecidableEq Z] (i) (ψ : Vec (W × Z)) (b) :
    ((I.first Z).K i *ᵥ ψ) b = ∑ w, I.K i b.1 w * ψ (w, b.2) := by
  simp [Instr.first, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

variable {B B' X σ α : Type} {RX : X → Type}

theorem wp_sim_embed {h : ∀ x, σ → KProg B (RX x × σ)} {h' : ∀ x, σ → KProg B' (RX x × σ)}
    (J : Vec B → Vec B')
    (step : ∀ x s F ψ, wp (h x s) (fun o φ => F o (J φ)) ψ = wp (h' x s) F (J ψ))
    (c : Comp X RX α) (s f ψ) :
    wp (c.sim h s) (fun o φ => f o (J φ)) ψ = wp (c.sim h' s) f (J ψ) := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => simp only [wp_sim_sample, ih]
  | query x k ih => simp only [wp_sim_query, ih, step]

variable {Q Y : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]
  {M : Reg Q}

theorem wp_kstep_query {hash : ∀ q, Comp Y RY (R q)} {g : ∀ y, σ → PMF (RY y × σ)} {s : σ}
    {H : ∀ q, R q} (hh : ∀ q, (hash q).run g s = PMF.pure (H q, s)) (q : Query R M) (F ψ) :
    wp (kstep hash g (.inl (.query q)) s) F ψ = F ((), s) (permLin (q.σ H) ψ) := by
  obtain ⟨H', e, hH⟩ := run_readAll hh M.D.toList
  simp only [kstep, e, wp_sample, ex_pure, wp_map, wp_apply,
    q.σ_congr fun x hx => hH x (Finset.mem_toList.2 hx)]

theorem wp_kstep_liftR (hash : ∀ q, Comp Y RY (R q)) (g : ∀ y, σ → PMF (RY y × σ))
    (c : Comp Y RY α) (s F ψ) :
    wp ((liftR c : Prog R M Y RY α).sim (kstep hash g) s) F ψ = Ex (c.run g s) fun o => F o ψ := by
  induction c generalizing s with
  | pure a => exact (ex_pure _ fun o => F o ψ).symm
  | sample p k ih => simp only [liftR] at ih; simp [liftR, wp_sample, ih, ex_bind]
  | query y k ih => simp only [liftR] at ih; simp [liftR, wp_bind, kstep, wp_coin, ih, ex_bind]

theorem eval_subst_eq_run {Q' : Type} {R' : Q' → Type} (c : Comp Y RY α) (k : ∀ y, Comp Q' R' (RY y))
    (H : ∀ q, R' q) : (c.subst k).eval H =
      (c.run (fun y (u : Unit) => ((k y).eval H).map (·, u)) ()).map Prod.fst := by
  induction c with
  | pure a => simp [PMF.pure_map]
  | sample p f ih => simp [ih, PMF.map_bind]
  | query y f ih => simp [ih, PMF.map_bind, PMF.bind_map, Function.comp_def]

end Quantum

namespace Nizk
open Quantum
variable {St Msg Leaf X D Lk α β V : Type} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype Lk] [DecidableEq Lk] [Inhabited Lk] [DecidableEq (Q St Msg Leaf D)]
  [DecidableEq (QL St Msg Leaf D Lk)] {M : Reg (Q St Msg Leaf D)}
/-- Programs on the linked oracle with further calls `V`. -/
abbrev LProg (M : Reg (QL St Msg Leaf D Lk)) (X V β : Type) :=
  Prog (AL St Msg Leaf D X Lk) M (QL St Msg Leaf D Lk ⊕ V) (SumR (AL St Msg Leaf D X Lk) fun _ => β)

def opL {M : Reg (QL St Msg Leaf D Lk)} (o : Op (AL St Msg Leaf D X Lk) M) :
    LProg M X V β (OpR o) := ask (Q := _ ⊕ _) (R := SumR OpR _) (.inl o)

variable (Lk) in
/-- Each call, on the linked oracle. -/
noncomputable def viaLinks : ∀ x : Op (Ans St Msg Leaf D X) M ⊕ (Q St Msg Leaf D ⊕ V),
    LProg (linkReg Lk M) X V β (SumR OpR (SumR (Ans St Msg Leaf D X) fun _ => β) x)
  | .inl (.act I) => opL (M := linkReg Lk M) (.act (I.first (Option Lk)))
  | .inl (.query q) => do
    opL (.query (step₁ q)); opL (.query (step₂ q)); opL (.query (step₃ q))
  | .inr (.inl q) => liftR (liftL (linkQ q))
  | .inr (.inr v) => ask (Q := _ ⊕ _) (R := SumR OpR (SumR _ fun _ => β)) (.inr (.inr v))

/-- Hash calls pass; the others are answered by `k`. -/
def serveBy {Q V β : Type} {R : Q → Type} (k : V → Comp Q R β) :
    ∀ x : Q ⊕ V, Comp Q R (SumR R (fun _ => β) x)
  | .inl q => ask q
  | .inr v => k v

def hashL {Q V β : Type} {R : Q → Type} (q : Q) : Comp (Q ⊕ V) (SumR R fun _ => β) (R q) :=
  ask (Q := Q ⊕ V) (R := SumR R fun _ => β) (.inl q)

/-- The vector with an empty link. -/
noncomputable def noLink (ψ : Vec M.W) : Vec (M.W × Option Lk) :=
  fun b => if b.2 = none then ψ b.1 else 0

theorem nsq_noLink (ψ : Vec M.W) : nsq (noLink (Lk := Lk) ψ) = nsq ψ := by
  rw [nsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single none] <;> simp +contextual [noLink]

theorem perm_noLink {e : Equiv.Perm (M.W × Option Lk)} {e' : Equiv.Perm M.W}
    (h : ∀ w, e (w, none) = (e' w, none)) (ψ : Vec M.W) :
    permLin e (noLink ψ) = noLink (permLin e' ψ) := by
  funext b
  obtain ⟨⟨w, l⟩, rfl⟩ := e.surjective b
  show noLink ψ (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  by_cases hl : l = none
  · subst hl; simp [h, noLink, permLin]
  · have : (e (w, l)).2 ≠ none := fun e2 => hl (by
      have := (h (e'.symm (e (w, l)).1)).trans (Prod.ext (e'.apply_symm_apply _) e2.symm)
      exact (congrArg Prod.snd (e.injective this)).symm)
    simp [noLink, hl, this]

theorem perm_steps (q : Query (Ans St Msg Leaf D X) M) (H : ∀ q, AL St Msg Leaf D X Lk q) (ψ) :
    permLin ((step₃ q).σ H) (permLin ((step₂ q).σ H) (permLin ((step₁ q).σ H) (noLink ψ))) =
      noLink (permLin (q.σ (shown H)) ψ) := by
  have h : ∀ (e e' : Equiv.Perm (M.W × Option Lk)) φ,
      permLin e' (permLin e φ) = permLin (e.trans e') φ := fun _ _ _ => rfl
  rw [h, h]
  exact perm_noLink (fun w => steps q H w) ψ

theorem out_viaLinks (k : V → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) β)
    (c : Prog (Ans St Msg Leaf D X) M (Q St Msg Leaf D ⊕ V) (SumR _ fun _ => β) α) :
    Sylvanite.out (unif _) ((den hashL c).subst (serveBy k)) [] =
      Sylvanite.out (unif _) ((den hashL (c.subst (viaLinks Lk))).subst
        (serveBy fun v => (k v).subst linkQ)) [] := by
  rw [← out_linkQ (Lk := Lk) _ shows_nil]
  refine out_congr_eval fun H => pmf_ext_ex fun f _ => ?_
  rw [Log.overlay_nil, subst_subst, eval_subst_eq_run, eval_subst_eq_run, ex_map, ex_map, ex_den,
    ex_den, sim_subst]
  rw [show (Quantum.out fun a : α × Unit => f a.1) =
    fun o (φ : Vec M.W) => Quantum.out (fun a => f a.1) o (noLink (Lk := Lk) φ) by
      funext o φ; simp only [Quantum.out, nsq_noLink]]
  refine wp_sim_embed noLink (fun x s F ψ => ?_) c () _ M.init.1
  rcases x with (I | q) | q | v
  · simp only [viaLinks, opL, sim_ask, kstep, wp_map, Instr.kraus, wp_query]
    refine Finset.sum_congr rfl fun i _ => congrArg (F _) (funext fun b => ?_)
    refine Eq.trans ?_ (I.first_mulVec i _ b).symm
    by_cases h : b.2 = none <;> simp [noLink, h, mulVec, dotProduct]
  · have h' := fun q F ψ => wp_kstep_query (M := linkReg Lk M) (hash := hashL) (H := H) (s := s)
      (g := fun y (u : Unit) => ((serveBy (fun v => (k v).subst linkQ) y).eval H).map (·, u))
      (fun q => by simp [hashL, serveBy, PMF.pure_map]) q F ψ
    rw [wp_kstep_query (H := shown H) fun q => by simp [hashL, serveBy, val_linkQ, PMF.pure_map]]
    simp only [viaLinks, opL, sim_bind, sim_ask, wp_bind, h']
    rw [perm_steps]
  · have : (liftL (linkQ q) : Comp (_ ⊕ V) (SumR _ fun _ => β) _).run (fun y (u : Unit) =>
        ((serveBy (fun v => (k v).subst linkQ) y).eval H).map (·, u)) s =
        PMF.pure (shown H q, s) := by
      rw [liftL, run_subst, ← PMF.pure_map (·, s), ← val_linkQ, ← eval_eq_run]
      simp [serveBy, PMF.pure_map]
    rw [viaLinks, wp_kstep_liftR, this]
    simp [kstep, wp_coin, serveBy, val_linkQ, PMF.pure_map, ex_pure]
  · simp [viaLinks, kstep, wp_coin, serveBy]

end Nizk
end Sylvanite
