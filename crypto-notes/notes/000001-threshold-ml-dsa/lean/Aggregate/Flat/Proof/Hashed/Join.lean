import Aggregate.Flat.Proof.Hashed.Run
import Aggregate.Outer.Statement.Built

/-! # From a plan to completeness on the hash -/

noncomputable section
namespace Aggregate.Hashed
open Classical Common Function
open Common.LowBits (le_chance_bind chance_pure chance_bind_le_bad chance_not chance_le_one chance_nonneg)

variable {C V O : Type}

/-- The calls that a plan makes on a path: one for each ask, and all tries of each search. -/
def Plan.Cost : Plan C V O → ℕ → Prop
  | .done _, _ => True
  | .ask _ k, m => 1 ≤ m ∧ ∀ v, (k v).Cost (m - 1)
  | .seek n _ _ _ k, m => ∃ m', n + m' ≤ m ∧ ∀ i < n, ∀ v, (k i v).Cost m'

theorem calls_mono {Q α : Type} {R : Q → Type} {o : Q → Bool} : ∀ {p : Prog Q R α} {m m' : ℕ}, p.Calls o m → m ≤ m' →
    p.Calls o m'
  | .ret _, _, _, _, _ => trivial
  | .draw _ k, _, _, h, hm => fun b => calls_mono (h b) hm
  | .ask x k, _, _, h, hm => ⟨h.1.trans hm, fun r => calls_mono (h.2 r) (by omega)⟩

theorem tries_calls {n : ℕ} {cell : ℕ → C} {good : V → Prop} {k : ℕ → V → Prog C (fun _ => V) (Option O)} {m' : ℕ}
    (hk : ∀ i < n, ∀ v, (k i v).Calls (fun _ => true) m') : ∀ j i, i + j = n →
      (tries n cell good k i).Calls (fun _ => true) (j + m')
  | 0, i, e => by rw [tries, if_neg (by omega)]; trivial
  | j + 1, i, e => by
    rw [tries, if_pos (by omega)]
    refine ⟨by simp only [Bool.toNat_true]; omega, fun v => ?_⟩
    simp only [Bool.toNat_true]
    split_ifs
    · exact calls_mono (hk i (by omega) v) (by omega)
    · have := tries_calls (cell := cell) (good := good) hk j (i + 1) (by omega)
      rwa [show j + 1 + m' - 1 = j + m' by omega]

theorem calls_map {Q α β : Type} {R : Q → Type} {o : Q → Bool} (f : α → β) : ∀ {p : Prog Q R α} {m : ℕ},
    p.Calls o m → (f <$> p).Calls o m
  | .ret _, _, _ => trivial
  | .draw _ k, _, h => fun b => calls_map f (h b)
  | .ask x k, _, h => ⟨h.1, fun r => calls_map f (h.2 r)⟩

theorem Plan.calls : ∀ {p : Plan C V O} {m : ℕ}, p.Cost m → p.run.Calls (fun _ => true) m
  | .done _, _, _ => trivial
  | .ask _ k, m, h => ⟨by simpa using h.1, fun v => by simpa using Plan.calls (h.2 v)⟩
  | .seek n _ _ _ k, m, ⟨m', hm, hk⟩ => calls_mono (tries_calls (fun i hi v => Plan.calls (hk i hi v)) n 0 (by omega)) hm

/-- **(1 - δ)^n is small** once `n δ` is large. -/
theorem pow_le_exp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) : (1 - δ) ^ n ≤ Real.exp (-(n * δ)) := by
  rw [show -(n * δ) = n * (-δ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) n

theorem pow_small {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {n : ℕ} (h : 32 ≤ n * δ) : (1 - δ) ^ n ≤ 1 / 2 ^ 46 := by
  refine (pow_le_exp h0 h1 n).trans ?_
  have e1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e32 : (2.718 : ℝ) ^ 32 ≤ Real.exp 32 := by
    rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) e1 32
  have : Real.exp (-(n * δ)) ≤ Real.exp (-32) := Real.exp_le_exp.2 (by linarith)
  refine this.trans ?_
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) (le_trans ?_ e32)
  norm_num

/-- The program ends with the answers of `D`, which holds each of its calls. -/
theorem serve_ends {Q α : Type} [Fintype V] [Nonempty V] (D : Q → Option V) :
    ∀ {q : Prog Q (fun _ => V) α} {a : α}, NoDraw q → Outer.Ends D q a →
      lw (q.serve host D) = .pure (a, D)
  | .ret _, _, _, h => by subst h; exact lw_ret _
  | .draw .., _, h, _ => h.elim
  | .ask c k, a, hn, ⟨v, hv, h⟩ => by
    show lw ((host c D).bind fun r => (k r.1).serve host r.2) = _
    rw [lw_bind]
    have : lw (host c D) = .pure (v, D) := by
      simp only [host, keeps, hv]
      exact lw_ret _
    rw [this, PMF.pure_bind]
    exact serve_ends D (hn v) h

theorem lw_bind' {α β : Type} (q : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    lw (q >>= f) = (lw q).bind fun a => lw (f a) := lw_bind q f

/-- **Completeness from a plan.** If each proof that the plan reaches on a log makes the verifier end with true on it,
the plan's program is complete with its risk and its count of calls. -/
theorem completes_of_plan {Stmt : Type} (S : ProofSystem Stmt) (x : Stmt) [Nonempty S.Pf]
    (p : Plan S.In S.Out S.Pf) (n : ℕ) (ε : ℝ) (hf : p.Fresh ∅) (hr : p.Risk ε) (hc : p.Cost n)
    (hnd : ∀ π, NoDraw (S.verify x π)) (hacc : ∀ D π, p.Reaches D π → Outer.Ends D (S.verify x π) True) :
    Completes S x n ε := by
  refine ⟨(fun o => o.getD (Classical.arbitrary _)) <$> p.run, ?_, ?_⟩
  · exact calls_map _ (Plan.calls hc)
  · have hg := run_good p ε (fun _ => none) (by simpa using hf) hr
    have e : ∀ q : Prog Empty (fun _ => Unit) (S.Pf × (S.In → Option S.Out)),
        (do let (π, log) ← q; let (ok, _) ← (S.verify x π).serve S.oracle log; pure ok) =
        (q >>= fun r => (S.verify x r.1).serve host r.2) >>= fun s => pure s.1 := fun q => by
      rw [bind_assoc]
      congr 1
    rw [e, chance_lw, lw_bind', show ((fun o => o.getD (Classical.arbitrary S.Pf)) <$> p.run) =
      p.run >>= fun o => pure (o.getD (Classical.arbitrary S.Pf)) from rfl, Common.LowBits.serve_bind]
    simp only [Common.LowBits.serve_pure]
    rw [show (S.oracle : (c : S.In) → _ → Prog Empty (fun _ => Unit) _) = host from rfl, lw_bind']
    simp only [lw_ret, PMF.pure_bind, PMF.bind_bind]
    have hb := chance_bind_le_bad (p := lw (p.run.serve host fun _ => none)) (E := fun r => ¬ Good p (fun _ => none) r)
      (f := fun r => lw ((S.verify x (r.1.getD (Classical.arbitrary S.Pf))).serve host r.2))
      (G := fun s : Prop × (S.In → Option S.Out) => ¬ s.1) (r := 0) le_rfl fun r _ hr => by
        obtain ⟨a, h1, h2, -⟩ := not_not.1 hr
        show Common.LowBits.chance (lw ((S.verify x (r.1.getD _)).serve host r.2)) _ ≤ 0
        rw [h1, Option.getD_some, serve_ends r.2 (hnd a) (hacc _ _ h2), chance_pure]
        simp
    rw [chance_not, chance_not] at hb
    have e2 : ∀ a : Option S.Pf × (S.In → Option S.Out), (lw (pure (a.1.getD (Classical.arbitrary S.Pf), a.2) :
        Prog Empty (fun _ => Unit) _)).bind (fun a => lw (Prog.serve host (S.verify x a.1) a.2)) =
        lw (Prog.serve host (S.verify x (a.1.getD (Classical.arbitrary S.Pf))) a.2) := fun a => by
      rw [show (pure _ : Prog Empty (fun _ => Unit) _) = .ret _ from rfl, lw_ret, PMF.pure_bind]
    simp only [e2]
    push_cast
    linarith
/-! ## Verifiers with no draws -/

theorem noDraw_bind {Q α β : Type} {R : Q → Type} {f : α → Prog Q R β} (hf : ∀ a, NoDraw (f a)) :
    ∀ {p : Prog Q R α}, NoDraw p → NoDraw (p >>= f)
  | .ret a, _ => hf a
  | .draw .., h => h.elim
  | .ask _ k, h => fun v => noDraw_bind hf (h v)

theorem noDraw_map {Q α β : Type} {R : Q → Type} (f : α → β) {p : Prog Q R α} (h : NoDraw p) : NoDraw (f <$> p) :=
  noDraw_bind (f := fun a => .ret (f a)) (fun _ => (trivial : True)) h

theorem noDraw_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x, NoDraw (h x)) : ∀ {p : Prog Q R α}, NoDraw p → NoDraw (p.via h)
  | .ret _, _ => trivial
  | .draw .., hp => hp.elim
  | .ask x k, hp => noDraw_bind (fun r => noDraw_via hh (hp r)) (hh x)

theorem noDraw_prog {O : Type} : ∀ p : Reader.Calls O, NoDraw (Outer.prog p)
  | .ret _ => trivial
  | .call _ n => fun v => noDraw_prog (n v)

/-- A keyed check draws nothing if its rest draws nothing. -/
theorem noDraw_keyed {T : Iop.Compile.Sorts} {Stmt I : Type} (X : Outer.Check T Stmt) (key : T.Val → I)
    (h : ∀ x π u, NoDraw (X.rest x π u)) (x : Stmt) (π : X.Pf) : NoDraw ((X.keyed key).verify x π) :=
  fun u w => noDraw_via (h := fun c => Common.call _) (fun _ v => (trivial : True)) (h x π u)

end Aggregate.Hashed
