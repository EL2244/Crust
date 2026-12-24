import Sylvanite.Proof.Math.Uc.QFree
import Sylvanite.Proof.Math.Uc.QRel
/-! The ideal world with free inputs. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
section
variable {Q O Leak : Type} {R : Q → Type} {M : Reg Q} (free : Q → Prop) (X : QSim R O M Leak)

open Classical in
/-- Counts classical queries at free inputs. -/
noncomputable def wFree {N : Reg (Q ⊕ Point)} : Op (XR R O) N ⊕ (Q ⊕ Point) ⊕ Triple → ℕ
  | .inr (.inl (.inl x)) => if free x then 1 else 0
  | _ => 0

/-- The simulator reads no free input. -/
structure QSim.Avoids : Prop where
  dom : ∀ q, .inl q ∈ X.reg.D → ¬ free q
  wake : ∀ s, (X.wake s).Cost (wFree free) 0
  query : ∀ q s, (X.query q s).Cost (wFree free) 0
  call : ∀ q s, (X.call q s).Cost (wFree free) 0

end

variable {Q O Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [Fintype O] [Nonempty O] {M : Reg Q} {free : Q → Prop} (X : QSim R O M Leak) (bytes : O → Bytes)
  (blank : O) (S : Scheme Q R Leak)

theorem QSim.Costs.global {a c} (h : X.Costs a c) : (X.global free).Costs (a + 1) c := by
  have w : ∀ {β} {p : Prog (XR R O) X.reg _ (YR R O) β} {n}, p.Cost wOracle n →
      (p.subst (widenStep (M.D.map ⟨.inl, Sum.inl_injective⟩))).Cost wOracle n := fun hp =>
    hp.subst (by rintro ((I | q) | y) <;> exact Cost.ask _)
  refine ⟨fun s => w (h.wake s), fun q s => ?_, fun q s => ?_, fun q s => w (h.call q s)⟩
  · exact ((w (h.wake s)).bind fun s => Cost.query _ _ _ fun _ => w (h.query _ s)).mono
      (by simp [wOracle, weight, add_comm])
  · simp only [QSim.global]; split_ifs
    exacts [((Cost.ask _).map _).mono (by simp [wOracle, weight]), (w (h.hash q s)).mono (Nat.le_succ _)]

/-- The fixed oracle. -/
noncomputable abbrev fixedAt (N : Reg (Q ⊕ Point)) (ω : ∀ x, XR R O x) :=
  stepAt (M := N) (fun _ : Unit => ω) fun q u => PMF.pure (ω q, u)

variable {ω ω' : ∀ x, XR R O x} (hω : ∀ x, (∀ q, x = .inl q → ¬ free q) → ω x = ω' x)
include hω

theorem run_widen (hX : ∀ q, .inl q ∈ X.reg.D → ¬ free q)
    {c : Prog (XR R O) X.reg ((Q ⊕ Point) ⊕ Triple) (YR R O) β} (hc : c.Cost (wFree free) 0) (f u) :
    (((c.subst (widenStep _)).subst ((X.global free).emit bytes blank)).sim access f).run
      (fixedAt X.wide ω) u = ((c.subst (X.emit bytes blank)).sim access f).run (fixedAt X.reg ω') u := by
  erw [subst_subst, sim_subst, sim_subst]
  induction c generalizing f u with
  | pure a => rfl
  | sample p k ih => exact congrArg _ (funext fun b => ih b (Cost.of_sample hc b) f u)
  | query x k ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query hc
    have : (((widenStep _ x).subst ((X.global free).emit bytes blank)).sim access f).run
        (fixedAt X.wide ω) u = ((X.emit bytes blank x).sim access f).run (fixedAt X.reg ω') u := by
      rcases x with (I | q) | (q | p) | ⟨i, t, x⟩
      · rfl
      · have : q.σ (blanked blank f.locked ω) = q.σ (blanked blank f.locked ω') :=
          q.σ_congr (by
            rintro (x | p) hx
            · exact hω _ fun _ e => by cases e; exact hX _ hx
            · simp only [blanked]; rw [hω _ fun _ e => by cases e])
        show ((PMF.pure ((), Ket.perm (q.σ (blanked blank f.locked ω)) u.1)).map _).bind _ =
          ((PMF.pure ((), Ket.perm (q.σ (blanked blank f.locked ω')) u.1)).map _).bind _
        rw [this]; rfl
      · have : ω (.inl q) = ω' (.inl q) := hω _ fun _ e f => by cases e; simp [wFree, f] at h0
        show ((PMF.pure (ω (.inl q), u.2)).map _).bind _ = ((PMF.pure (ω' (.inl q), u.2)).map _).bind _
        rw [this]; rfl
      · have : ω (.inr p) = ω' (.inr p) := hω _ fun _ e => by cases e
        show Comp.run (fixedAt X.wide ω) (access (W := World.qrom R X.wide bytes blank) (.inl (.inr (.inr p))) f >>= Comp.pure) u =
          Comp.run (fixedAt X.reg ω') (access (W := World.qrom R X.reg bytes blank) (.inl (.inr (.inr p))) f >>= Comp.pure) u
        simp only [access]; split_ifs
        · rfl
        · show ((PMF.pure (ω (.inr p), u.2)).map _).bind _ = ((PMF.pure (ω' (.inr p), u.2)).map _).bind _
          rw [this]; rfl
      · have : ω (.inr (.own i, t, x)) = ω' (.inr (.own i, t, x)) := hω _ fun _ e => by cases e
        show Comp.run (fixedAt X.wide ω) (access (W := World.qrom R X.wide bytes blank) (.inr (i, t, x)) f >>= Comp.pure) u =
          Comp.run (fixedAt X.reg ω') (access (W := World.qrom R X.reg bytes blank) (.inr (i, t, x)) f >>= Comp.pure) u
        simp only [access]; split
        · show ((PMF.pure (ω _, u.2)).map _).bind _ = ((PMF.pure (ω' _, u.2)).map _).bind _
          rw [this]; rfl
        · rfl
    rw [sim_query, sim_query]
    erw [run_bind, run_bind, this]
    exact congrArg _ (funext fun o => ih _ ((hk _).mono (Nat.zero_sub _).le) _ _)

theorem sim_widen (h : X.Avoids free) (q : Q ⊕ SimQ) (hq : ∀ x, q = .inl x → ¬ free x) (t f u) :
    ((((X.global free).call q t).subst ((X.global free).emit bytes blank)).sim access f).run
      (fixedAt X.wide ω) u = (((X.call q t).subst (X.emit bytes blank)).sim access f).run (fixedAt X.reg ω') u := by
  refine Eq.trans ?_ (run_widen X bytes blank hω h.dom (h.call q t) f u)
  rcases q with q | q
  · simp only [QSim.global, if_neg (hq q rfl)]
  · rfl

theorem twin (h : X.Avoids free) : Twin ((X.global free).simulator bytes blank) (X.simulator bytes blank)
    (fixedAt X.wide ω) (fixedAt X.reg ω') fun _ t t' u u' => t = t' ∧ u = u' where
  bytes := rfl
  mono _ _ _ _ _ _ e := e
  call q t t' f := by
    rintro u _ ⟨rfl, rfl⟩
    have := sim_widen X bytes blank hω h (.inr q) (by simp) t f u
    refine Lift.mono (Φ := Eq) ?_ (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl⟩) le_rfl
    erw [sim, sim, run_map, run_map, this]
    exact Lift.refl _ fun _ _ => rfl
  read p _ t t' := by
    rintro u _ ⟨rfl, rfl⟩
    have : ω (.inr p) = ω' (.inr p) := hω _ fun _ e => by cases e
    refine Lift.mono (Φ := Eq) ?_ (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl⟩) le_rfl
    show Lift _ _ (((PMF.pure (ω _, u.2)).map _).bind _) (((PMF.pure (ω' _, u.2)).map _).bind _)
    rw [this]; exact Lift.refl _ fun _ _ => rfl

omit hω

open Classical in
/-- The free inputs among those of the ideal oracle. -/
noncomputable def freeEmbX (free : Q → Prop) : Emb R (XR R O) where
  dec | .inl q => if free q then some ⟨q, .refl _⟩ else none | .inr _ => none
  inj := by
    rintro (q | q) (q' | q') a a' h h' e <;> simp only at h h' <;> try cases h'
    · split_ifs at h h'; cases h; cases h'; exact congrArg _ e
    · cases h

theorem join_off (H : ∀ q, R q) (ω : ∀ x, XR R O x) (x) (h : ∀ q, x = .inl q → ¬ free q) :
    (freeEmbX free).join H ω x = ω x := by
  rcases x with q | p
  · simp [Emb.join, freeEmbX, h q rfl]
  · rfl

theorem join_free (H : ∀ q, R q) (ω : ∀ x, XR R O x) {q} (h : free q) :
    (freeEmbX free).join H ω (.inl q) = H q := by simp [Emb.join, freeEmbX, h]

theorem onLeft_perm {W Z W' : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Fintype W']
    [DecidableEq W'] (e : W' ≃ W × Z) (a : Equiv.Perm W) (ψ : Ket W') :
    ((Instr.perm a).onLeft e).born ψ =
      PMF.pure ((0 : Fin 1), ψ.perm (e.symm.permCongr (a.prodCongr (.refl _)))) := by
  have : (Instr.perm a).onLeft e = .perm (e.symm.permCongr (a.prodCongr (.refl _))) := by
    simp only [Instr.onLeft, Instr.perm, Instr.mk.injEq, true_and, heq_eq_eq]
    funext _; ext v w
    simp [onLeft, Equiv.eq_symm_apply, Prod.ext_iff, ← ite_and, and_comm]
  have k : ∀ (I : Instr W') (e : I.n = 1) b, I = .perm b → I.born ψ = PMF.pure (Fin.cast e.symm 0, ψ.perm b) := by
    rintro _ _ b rfl; exact born_perm b ψ
  exact k _ rfl _ this

/-- **Free inputs in the ideal world.** -/
theorem ideal_global (h : X.Avoids free) (v lim) (Z : Env (qrom R M) free Leak α) :
    ideal S ((X.global free).simulator bytes blank) v lim Z =
      ideal S (X.simulator bytes blank) v lim (envFree Z) := by
  have e : Z.sim (idealStep S ((X.global free).simulator bytes blank) v lim) (X.init, {}) =
      (Z.subst unhash).sim (idealStep S ((X.global free).simulator bytes blank) v lim) (X.init, {}) := by
    rw [sim_subst]; congr 1; funext q s
    rcases q with q | q
    · exact (sim_ask ..).symm
    cases q with
    | hash q fq =>
      refine Eq.trans ?_ (sim_ask (idealStep (free := fun _ => False) S ((X.global free).simulator bytes blank) v lim)
        (Sum.inl (Sum.inr q)) s).symm
      simp only [idealStep, sim, QSim.simulator, QSim.global, if_pos fq]
      rfl
    | cli q =>
      refine Eq.trans ?_ (sim_ask (idealStep (free := fun _ => False) S ((X.global free).simulator bytes blank) v lim)
        (Sum.inr (.cli q)) s).symm
      obtain ⟨t, f⟩ := s
      cases q
      · rfl
      · dsimp only [idealStep, functionality]
      · dsimp only [idealStep, functionality]
    | _ => exact (bind_pure' _).symm
  let _ : ∀ q : Q ⊕ Point, Fintype (XR R O q) := by rintro (q | q) <;> infer_instance
  have : ∀ q : Q ⊕ Point, Nonempty (XR R O q) := by rintro (q | q) <;> infer_instance
  rw [ideal_eq, ideal_eq]
  erw [e]
  refine (qrom_run _).trans (Eq.trans ?_ (qrom_run _).symm)
  refine local_law free (freeEmbX free) (Z.subst unhash)
    (fun ω => compose (idealStep S ((X.global free).simulator bytes blank) v lim) (fixedAt X.wide ω))
    (fun ω => compose (idealStep S (X.simulator bytes blank) v lim) (fixedAt X.reg ω))
    ((X.init, {}), X.reg.init, ()) Prod.fst (fun ω => (eval_den ..).trans ?_) (fun ω => (eval_den ..).trans ?_) ?_
  · erw [evalAt, run_map, run_sim, PMF.map_comp, PMF.map_comp]; rfl
  · erw [evalAt, run_map, run_sim, PMF.map_comp, PMF.map_comp]; rfl
  intro ω H x ⟨⟨t, f⟩, u⟩
  have hω := join_off (free := free) H ω
  have wk := fun t f u => run_widen X bytes blank hω h.dom (h.wake t) f u
  rcases x with ((I | q) | q) | g
  · simp only [freeJoined, compose, idealStep, sim, QSim.simulator]
    erw [run_map, run_map, sim_bind, sim_bind, run_bind, run_bind, wk]; rfl
  · have a : ∀ f (u : Ket X.reg.W × Unit) (b : Equiv.Perm M.W),
        ((X.emit bytes blank (.inl (.act ((Instr.perm b).onLeft X.e)))).sim access f).run (fixedAt X.reg ω) u =
        PMF.pure (((0 : Fin 1), f), u.1.perm (X.e.symm.permCongr (b.prodCongr (.refl _))), u.2) := by
      intro f u b
      show ((((Instr.perm b).onLeft X.e).born u.1).map _).bind _ = _
      erw [onLeft_perm, PMF.pure_map, PMF.pure_bind]; rfl
    have b : ∀ f (u : Ket X.reg.W × Unit), (((X.global free).emit bytes blank
        (.inl (.query (X.forward (q.within (Free free)))))).sim access f).run
        (fixedAt X.wide ((freeEmbX free).join H ω)) u = PMF.pure (((), f),
          u.1.perm (X.e.symm.permCongr (((q.within (Free free)).σ H).prodCongr (.refl _))), u.2) := by
      intro f u
      have : (q.within (Free free)).σ H = (q.within (Free free)).σ fun x => (freeEmbX free).join H ω (.inl x) :=
        Equiv.ext fun w => Query.reads _ _ _ w fun x e => by
          simp only [Query.within] at e
          split_ifs at e with p
          obtain ⟨y, e', fy⟩ := p
          cases e'.symm.trans e
          exact (join_free H ω fy).symm
      rw [this]
      show ((PMF.pure _).map _).bind _ = _
      erw [PMF.pure_map, PMF.pure_bind]; rfl
    have c := fun q t f u => run_widen X bytes blank hω h.dom (h.query q t) f u
    simp only [freeJoined, freeTwo, compose, idealStep, sim, QSim.simulator]
    erw [run_map, run_map, sim_bind, run_bind, sim_map, run_map, subst_bind, sim_bind, run_bind, wk]
    simp only [PMF.map_bind, PMF.bind_bind]
    congr 1; funext o
    erw [sim_map, run_map, a, subst_bind, sim_bind, run_bind, subst_ask, b, PMF.pure_bind, c]
    simp only [sim_map]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind, run_map, run_map]
    rfl
  · simp only [freeJoined]; split_ifs with fq
    · simp only [compose, idealStep, sim, QSim.simulator, QSim.global, if_pos fq]
      rw [← join_free (O := O) H ω fq]
      symm
      show PMF.map _ (((PMF.pure _).map _).bind _) = _
      erw [PMF.pure_map, PMF.pure_bind, PMF.pure_map]
    · simp only [compose, idealStep, sim, QSim.simulator]
      erw [run_map, run_map, sim_widen X bytes blank hω h (.inl q) (by simpa using fq)]; rfl
  · have := (twin X bytes blank hω h).functionality S v lim g (fun _ e => e.elim) t t f u u ⟨rfl, rfl⟩
    exact close_zero (this.symm.close fun _ _ e => by
      obtain ⟨a, b, c, d⟩ := e
      exact Prod.ext a.symm (Prod.ext (Prod.ext c.symm b.symm) d.symm))

end Sylvanite.Final.Uc
