import Sylvanite.Proof.Math.Quantum.PrfFineStep
/-!
Lemmas on the middle layer `mid` of the simulator: binds, maps, simulations and calls. Also one call of the adversary
before the extractor (`pre`), and costs.
-/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {X : QExtractor C N u} {V : Par C N u} {M : Reg (TQ C N)} {ks : List (Made C N)} {α β : Type}

abbrev OW (C : Consts P) (N : Proofs P C.hashes) := Option (C.suite N).P.ClWit

variable (T X V M ks) in
noncomputable abbrev Y4 := sim4 (RR := RR C N) (keysOf (sks u V.d ks)) (V.sy ks) (X.reg (regV T M)) V.Pt

theorem mid_bind (c : PV T M (OW C N) α) (k : α → PV T M (OW C N) β) (s) :
    mid T X V ks (c >>= k) s = mid T X V ks c s >>= fun o => mid T X V ks (k o.1) o.2 := by
  unfold mid
  rw [sim_bind]
  erw [sim_bind]
  simp only [map_def, bind_assoc', pure_bind']

theorem mid_map (c : PV T M (OW C N) α) (g : α → β) (s) :
    mid T X V ks (g <$> c) s = (fun o => (g o.1, o.2)) <$> mid T X V ks c s := mid_bind ..

theorem mid_sim {G σ : Type} {RG : G → Type} (h : ∀ x, σ → PV T M (OW C N) (RG x × σ))
    (c : Comp G RG α) (t : σ) (s) : mid T X V ks (c.sim h t) s =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> c.sim (fun x (s : σ × Back X) =>
        (fun o => (o.1.1, o.1.2, o.2)) <$> mid T X V ks (h x s.1) s.2) (t, s) := by
  induction c generalizing t s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b t s)
  | query x k ih =>
    rw [sim_query]
    erw [mid_bind]
    simp only [ih, sim_query, map_def, bind_assoc', pure_bind']

variable (T V ks) in
/-- One call of the adversary, before the extractor. -/
noncomputable def pre (sec : Fin u → Bytes) : ∀ x : (Op (TR C N) M ⊕ TQ C N) ⊕ Srv, Tabs T →
    PV T (u := u) M (OW C N) (SumR (SumR OpR (TR C N)) (Srv.Ans ℕ) x × Tabs T)
  | .inl x, s => front T x s
  | .inr g, s => (·, s) <$> liftR (transC T (pos u ks) (pubs V.d ks) sec id g)

theorem trans_advV (sec) (A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) :
    Comp.subst (trans T (pos u ks) (pubs V.d ks) sec id) (advV T A) =
      Prod.fst <$> Comp.sim (pre T V ks sec) A ([], []) := by
  unfold advV Local.adv
  erw [sim_map, sim_sim]
  simp only [subst_map, Functor.map_map]
  erw [subst_sim]
  congr 2
  funext x s
  rcases x with x | g
  · simp only [Local.advStep, pre, front, liftL, sim_subst, subst_map, subst_sim, sim_ask, subst_subst,
      subst_ask]
    congr 2
    funext y L
    congr 1
    funext z
    rcases z with z | z <;> rfl
  · simp only [Local.advStep, pre, sim_map, sim_ask, subst_map, subst_ask, Functor.map_map, trans]

/-- Calls of the servers. -/
def wP : VQ C N u → ℕ
  | .inr (.inr _) => 1
  | _ => 0

theorem silent {Q Y : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {c : Quantum.Prog R M Y RY α}
    {n} (h : c.Cost (weight 1 fun _ => 2) n) (hn : n ≤ 1) (w) : c.Cost (weight 0 w) 0 := by
  induction h with
  | pure a n => exact .pure ..
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b hn
  | query x k n _ ih =>
    rcases x with (I | q) | y
    · exact .query _ _ 0 fun r => ih r (by omega)
    · exact .query _ _ 0 fun r => ih r (by omega)
    · simp only [weight] at hn; omega

variable {dl cm : ℕ → ℕ → ℝ≥0∞} {Rel} (hS : X.Sound Rel dl cm)
include hS

theorem cost_noP {c : PV T M (OW C N) α} (h : c.Cost (weight 0 wP) 0) (ctx t) :
    (c.sim (X.step ctx) t).Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) 0 := by
  refine Cost.sim (fun x t => ?_) h t
  rcases x with o | (q | q) | v | y
  · exact (silent (hS.op ctx _ o t _) (by cases o <;> simp [weight]) _).mono (Nat.zero_le _)
  · exact silent (hS.own ctx _ q t _) (Nat.zero_le _) _
  · rw [hS.hash]; exact (Cost.ask _).map _
  · exact silent (hS.ver ctx _ v t _) (Nat.zero_le _) _
  · rw [hS.pass]; exact (Cost.ask _).map _

theorem mid_callT (kid t s) : mid T X V ks (liftR (callT kid t) : PV T M _ _) s =
    (·, s) <$> ycall (.inl (.inl (.inl (.ht kid t)))) := by
  simp only [mid, liftR, callT, subst_ask, sim_ask]
  erw [hS.hash, sim_map, sim_ask]
  rfl

theorem mid_callP (q s) : mid T X V ks (liftR (callP q) : PV T M _ _) s =
    (fun o => (o.1, s.1, o.2)) <$> scall (keysOf (sks u V.d ks)) (V.sy ks) V.Pt (.inr q) s.2 := by
  simp only [mid, liftR, callP, subst_ask, sim_ask]
  erw [hS.pass, sim_map, sim_ask, Functor.map_map]
  rfl

omit hS

theorem cost_front (x : Op (TR C N) M ⊕ TQ C N) (s) :
    (front (u := u) (β := OW C N) T x s).Cost (weight 0 wP) 0 :=
  Cost.subst (w := fun _ => 0) (by rintro ((_ | _) | _) <;> exact Cost.ask _) (Cost.zero _)

theorem mid_act (hX : X.Physical) (I : Instr M.W) (tb s) {ks' zo} :
    (mid T X V ks (front T (.inl (.act I)) tb) s).subst (route T ks' zo) =
      (fun j : Fin I.n => ((j, tb), s)) <$> op₅ T (.act (@Instr.onLeft _ (Anc u (X.reg (regV T M))) _ _ _ _ _
        (reg₂ u _).fin (reg₂ u _).dec (e₂ u _) (I.onLeft (hX.e (regV T M))))) := by
  have e : front (u := u) (β := OW C N) T (.inl (.act I)) tb = (·, tb) <$> ask
    (Q := Op (RV C N) (regV T M) ⊕ VQ C N u) (R := SumR OpR (VR C N u (OW C N))) (.inl (.act I)) := rfl
  rw [e, mid_map]
  unfold mid
  rw [sim_ask, hX.act]
  rfl

/-- After a failed read nothing changes. -/
theorem ends_dead {M : Reg (Q₂ C N)} {K G Pt} {c : Suite.QPrf.Adv (C.suite N) u (RR C N) M α}
    {s : St (C.suite N) u × SS (C.suite N) u (RR C N)} (h : s.2.ok = false) :
    (c.sim (sim4 K G M Pt).step s).Ends fun o => o.2 = s := by
  have n : ¬ s.2.ok = true := by simp [h]
  induction c with
  | pure a => exact .pure _ rfl
  | sample p k ih => exact .sample _ _ ih
  | query x k ih =>
    refine Ends.bind (P := fun o => o.2 = s) ?_ (by rintro ⟨a, _⟩ rfl; exact ih a)
    rcases x with (I | q) | q | q
    · exact Ends.bind' _ fun _ => .pure _ rfl
    · show Ends _ (_ <$> ite _ _ _)
      erw [if_neg n]; exact .pure _ rfl
    · show Ends _ (scall K G Pt (.inl q) s)
      simp only [scall, if_neg n]
      split_ifs
      · exact Ends.bind' _ fun _ => .pure _ rfl
      · exact .pure _ rfl
    · show Ends _ (scall K G Pt (.inr q) s)
      simp only [scall, if_neg n]; exact .pure _ rfl

end Sylvanite.Final.QPrf
