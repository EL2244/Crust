import Sylvanite.Proof.Math.Quantum.ThinMore
import Sylvanite.Proof.Math.Quantum.Window
/-! The algorithm on two lists, when the outer oracle is a fixed function. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q T D β Y α σ : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {DT : Finset T}
  [DecidableEq T] [Fintype D] [Nonempty D] [∀ q, Nonempty (R q)]
  (S : Carve R T D) (hD : S.Dom M DT)

/-- The Kraus operators of each call when the outer oracle is `H` and `g` answers `Y`. -/
noncomputable def Carve.kraus (H : ∀ q, R q) (g : ∀ y, σ → PMF (RY y × σ)) :
    ∀ x : TQry R M T D β Y, Log T (fun _ => D) × σ →
    KProg (Bas (fun _ : T => D) (M.on DT)) (TAns RY x × (Log T (fun _ => D) × σ))
  | .inl (.inl (.inl (.act I))), s => .query ⟨I.n, fun j => onW (M := M.on DT) (I.K j)⟩
      fun j => .pure (j, s)
  | .inl (.inl (.inl (.query q))), s => (·, s) <$> apply (cquery s.1 ((S.mixed hD q).q H))
  | .inl (.inl (.inr (.inl t))), s => (fun o => (o.1, o.2, s.2)) <$> cread t s.1
  | .inl (.inl (.inr (.inr q))), s => .pure (H q, s)
  | .inl (.inr e), s => (·, s) <$> cmeas e s.1
  | .inr y, s => (fun o => (o.1, s.1, o.2)) <$> coin (g y s.2)

variable [DecidableEq Q] {H : ∀ q, R q} {hash : ∀ q, Comp (Q ⊕ Y) (SumR R RY) (R q)}
  {g : ∀ y, σ → PMF (SumR R RY y × σ)}

theorem Carve.wp_compile (hh : ∀ q s, (hash q).run g s = PMF.pure (H q, s))
    (h₁ : ∀ q s, g (.inl q) s = PMF.pure (H q, s)) (x : TQry R M T D β Y) (L t f ψ) :
    wp ((S.compile hD x L).sim (kop hash g) t)
      (fun o φ => o.1.elim 0 fun a => f (a.1, a.2, o.2) φ) ψ =
      wp (S.kraus hD H (fun y => g (.inr y)) x (L, t)) f ψ := by
  rcases x with (((I | q) | t' | q) | e) | y
  · simp only [Carve.compile, wp_sim_map]; rfl
  · simp only [Carve.compile, wp_sim_map, wp_mixed, Carve.kraus, wp_map, wp_apply]
    have key : ∀ H', (∀ w c, q.at' w = some c → H' c = H c) →
        (S.mixed hD q).q H' = (S.mixed hD q).q H := fun H' e => by
      have : ((S.mixed hD q).q H').σ = ((S.mixed hD q).q H).σ := funext fun G => Equiv.ext fun w =>
        (S.mixed hD q).reads G _ _ w (e w)
      simp only [Carve.mixed] at this ⊢
      congr 1
    unfold Mixed.co
    split
    · rename_i e
      rw [wp_map, wp_apply, Mixed.any, key _ fun w c e' => by cases (e w).symm.trans e']; rfl
    · obtain ⟨H', e, hH⟩ := run_readAll_at hh M.D.toList t
      rw [e, wp_sample, ex_pure, wp_map, wp_apply, key H' fun w c e' =>
        hH c (Finset.mem_toList.2 (q.dom w c e'))]; rfl
  · simp only [Carve.compile, Carve.kraus, wp_map]; exact wp_ap hash g (.ask t') L t f ψ
  · simp only [Carve.compile, wp_sim_map, sim_ask, kop, h₁, wp_coin, ex_pure]; rfl
  · simp only [Carve.compile, wp_sim_map, Carve.kraus, wp_map]; rfl
  · simp only [Carve.compile, wp_sim_map, sim_ask, kop, Carve.kraus, wp_map]; rfl

/-- The value of a program: the weight of the runs that end in `true`. -/
noncomputable def Carve.val (H : ∀ q, R q) (G : ∀ y, RY y) (c : TProg R M T D β Y RY Bool) : ℝ≥0∞ :=
  wp (c.sim (S.kraus hD H fun y (u : Unit) => PMF.pure (G y, u)) ([], ()))
    (out fun o => if o.1 then 1 else 0) (start _ _)

/-- Reads pass to the outer oracle; the other calls are answered by `G`. -/
def fixCalls (G : ∀ y, RY y) : ∀ x : Q ⊕ Y, Comp Q R (SumR R RY x)
  | .inl q => ask q
  | .inr y => .pure (G y)

/-- A program with its register as a classical program on the oracle. -/
noncomputable def flat {N : Reg Q} (G : ∀ y, RY y) (c : Prog R N (Q ⊕ Y) (SumR R RY) α) : Comp Q R α :=
  (den (fun q => ask (R := SumR R RY) (.inl q)) c).subst (fixCalls G)

theorem eval_flat {N : Reg Q} (G : ∀ y, RY y) (c : Prog R N (Q ⊕ Y) (SumR R RY) α) (H) :
    (flat G c).eval H = ((den (fun q => ask (R := SumR R RY) (.inl q)) c).run
      (fun x (u : Unit) => PMF.pure (joinH H G x, u)) ()).map Prod.fst := by
  rw [flat, eval_subst_of (joinH H G) _ _ (by rintro (_ | _) <;> rfl), eval_eq_run, PMF.map_comp]
  exact (PMF.map_id _).symm

theorem eval_lazily [∀ q, Fintype (R q)] {N : Reg Q} (G : ∀ y, RY y)
    (c : Prog R N (Q ⊕ Y) (SumR R RY) α) (L) :
    (lazily c L).eval G = Sylvanite.out (unif R) (flat G c) L := by
  rw [lazily, eval_map, eval_sim, Sylvanite.out, flat, run_subst]
  congr 2
  funext q t
  rcases q with q | q <;> simp [keepR, fixCalls, PMF.pure_map]

theorem Carve.ex_ops (G : ∀ y, RY y) (c : TProg R M T D β Y RY Bool) (H) :
    Ex ((flat G (S.ops hD c).run).eval H) (fun b => if b then 1 else 0) = S.val hD H G c := by
  rw [eval_flat, ex_map, ex_den, wp_run, Carve.ops, wp_sim_map, Carve.val]
  refine Eq.trans ?_ (wp_simE _ _ _ (S.wp_compile hD (H := H)
    (hash := fun q => ask (R := SumR R RY) (.inl q))
    (g := fun x (u : Unit) => PMF.pure (joinH H G x, u)) (fun _ _ => by simp [joinH]) fun _ _ => rfl)
    c [] () _ _)
  refine congrArg (wp _ · _) ?_
  funext o φ
  rcases o with ⟨_ | a, t⟩
  · simp [out]
  · rfl

/-- What each call costs, at any prices of the operations and weights of the classical calls. -/
def Price.thin (p : Price) (w : Q ⊕ Y → ℕ) : TQry R M T D β Y → ℕ
  | .inl (.inl (.inl (.act _))) => p.act
  | .inl (.inl (.inl (.query _))) => 2 * p.swap + max p.ctrl p.oracle
  | .inl (.inl (.inr (.inl _))) => p.read
  | .inl (.inl (.inr (.inr q))) => w (.inl q)
  | .inl (.inr _) => p.meas
  | .inr y => w (.inr y)

theorem Carve.cost_ops (p : Price) (w : Q ⊕ Y → ℕ) {c : TProg R M T D β Y RY Bool} {n}
    (h : c.Cost (p.thin w) n) : (S.ops hD c).Cost (Sum.elim p.op w) n := by
  refine (Cost.simE (fun x L => ?_) h _).map _
  rcases x with (((I | q) | t | q) | e) | y
  · exact (cost_cop p w (.act (M := M.on DT) I)).map _
  · refine ((cost_mixed p w _ L).map _).mono ?_
    simp only [Price.mixed, Price.thin]; split_ifs <;> omega
  · exact cost_ap p w (.ask t) L
  · exact (Cost.ask _).map _
  · exact (cost_cop p w (.meas e L)).map _
  · exact (Cost.ask _).map _

/-- Counts the superposition queries. -/
def wQuery : TQry R M T D β Y → ℕ
  | .inl (.inl (.inl (.query _))) => 1
  | _ => 0

theorem cost_runS {Q₂ K : Type} {R₂ : Q₂ → Type} [∀ q, Nonempty (R₂ q)] [∀ q, Fintype (R q)]
    {D₂ : Finset Q₂} [LinearOrder K] (κ : M.D ↪ K) (n₁ : ℕ) (w : Y → ℕ)
    {c : CProg β R R₂ M D₂ Y RY α} {n}
    (h : c.Cost (Sum.elim (Price.op ⟨0, 0, 0, 1, 0, 0⟩) w) n) : (c.runS κ n₁).Cost (weight 1 w) n := by
  refine Cost.subst (fun x => ?_) h
  rcases x with (_ | _ | _ | _ | _ | _) | y
  all_goals first
    | exact Cost.ask _
    | exact .query' (n := 0) (fun _ => .pure _ _) le_rfl

variable [∀ q, Fintype (R q)] {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : DT ↪ K₁)
  (κ₂ : M.D ↪ K₂)

/-- With `n` superposition queries, lists of `2n + 1` entries suffice. -/
theorem Carve.eval_algo {c : TProg R M T D β Y RY Bool} {n} (h : c.Cost wQuery n) (L) (G : ∀ y, RY y) :
    (S.algo hD κ₁ κ₂ (2 * n + 1) (2 * n + 1) c L).den.eval G =
      Sylvanite.out (unif R) (flat G (S.ops hD c).run) L := by
  rw [Carve.algo, eval_freeS _ _ (n := n) (cost_runS _ _ _ (S.cost_ops hD _ _ (h.mono_weight fun x => by
    rcases x with (((_ | _) | _ | _) | _) | _ <;> simp [Price.thin, wQuery]))) (Nat.lt_succ_self _),
    eval_lazily]
  refine out_congr_eval fun H => ?_
  rw [eval_flat, eval_flat, den_runS _ _ (n := 2 * n) (cost_swaps (S.cost_ops hD _ _
    ((h.smul 2).mono_weight fun x => by
      rcases x with (((_ | _) | _ | _) | _) | _ <;> simp [Price.thin, wQuery]))) (Nat.lt_succ_self _)]

end Sylvanite.Quantum
