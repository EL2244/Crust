import Sylvanite.Proof.Math.Cost.Law
/-! Time, oracle calls and law of a machine built from a program and a table. -/
namespace Sylvanite.Cost
open Final _root_.Sylvanite.Comp Privacy
variable {X τ α β : Type} {RX : X → Type}

/-- The weight of `Machine.Time`. -/
abbrev wTime : Op ⊕ X → ℕ := Sum.elim (fun | .tick n => n | .word => 1) fun _ => 1

namespace Upper
variable {tab : ∀ q : TOp, τ → Machine X RX (q.Ans × τ)} {U : Upper X RX α} {v : TOp → ℕ}

/-- Each operation `q` takes `c q` steps, while the budget `v` lasts. -/
theorem machine_time {c : TOp → ℕ} (I : ℕ → τ → Prop)
    (hI : ∀ m m' s, m ≤ m' → I m' s → I m s)
    (ht : ∀ q s m, I (v q + m) s → (tab q s).Bound wTime (c q) fun o => I m o.2)
    {n m s P} (hU : U.Bound (Sum.elim c fun _ => 1) n P) (hv : U.Cost (Sum.elim v fun _ => 0) m)
    (hs : I m s) : (U.machine tab s).Bound wTime n fun o => P o.1 ∧ I 0 o.2 :=
  Bound.sim (v := Sum.elim v fun _ => 0) I (by
    rintro (q | x) s m h
    exacts [ht q s m h, (Bound.ask _).map _ fun _ _ => by simpa using h]) hI hU hv hs

theorem machine_calls (ht : ∀ q s, (tab q s).Calls 0) {n s}
    (hU : U.Cost (Sum.elim (fun _ => 0) fun _ => 1) n) : (U.machine tab s).Calls n :=
  Cost.sim (by rintro (q | x) s; exacts [ht q s, (Cost.ask _).map _]) hU s

/-- A table that represents the ideal ones, while the budget `v` lasts, gives the ideal law. -/
theorem machine_eval (G : ∀ x, RX x) (Rep : ℕ → τ → Tabs → Prop)
    (hI : ∀ m s t, Rep m s t → Rep 0 s t)
    (ht : ∀ q s t m, Rep (v q + m) s t →
      Lift (fun o o' => o.1 = o'.1 ∧ Rep m o.2 o'.2) 0 ((tab q s).prog.eval G) (sem q t))
    {m s t} (hv : U.Cost (Sum.elim v fun _ => 0) m) (hs : Rep m s t) :
    Lift (fun o o' => o.1 = o'.1 ∧ Rep 0 o.2 o'.2) 0 ((U.machine tab s).prog.eval G)
      (U.run (semG G) t) := by
  rw [machine, Machine.prog, subst_sim, eval_sim]
  induction U generalizing m s t with
  | pure a => exact .pure ⟨rfl, hI _ _ _ hs⟩
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hv.of_query
    refine (Lift.bind (ε := 0) (δ := 0) (Φ := fun o o' => o.1 = o'.1 ∧ Rep _ o.2 o'.2) ?_
      fun o _ o' _ h => h.1 ▸ ih o.1 (h2 _) h.2).mono (fun _ _ h => h) (by simp)
    rcases q with q | x
    · exact ht q s t _ (by erw [Nat.add_sub_cancel' h1]; exact hs)
    · exact .pure ⟨rfl, hs⟩
  | sample p k ih => exact .bind_same p fun b _ => ih b (hv.of_sample b) hs

theorem op_cost (w : TOp ⊕ X → ℕ) (q : TOp) : (op q : Upper X RX _).Cost w (w (.inl q)) := Cost.ask _

/-- The cost of code over the tables, on every path. -/
theorem lift_tree {f : Code α} (hs : f.Seq) (ht : f.Total) {g : Bytes → Upper X RX Block}
    {w : TOp ⊕ X → ℕ} {u W n : ℕ} {c : Bytes → ℕ} {P : Option α → Prop}
    (hu : ∀ k, w (.inl (.tick k)) ≤ u * k) (hg : ∀ b, (g b).Cost w (c b))
    (hh : ∀ H, (f H).asked.length ≤ n)
    (hW : ∀ H, u * (f H).steps + ((f H).asked.map c).sum ≤ W) (hP : ∀ H, P (f H).val) :
    (lift g (f.tree n [])).Bound w W P :=
  (tree_bound hs ht hh hW hP).subst (by
    rintro (k | b); exacts [(op_cost w _).mono (hu k), hg b])

/-- Under fixed functions, code over the tables returns its value. -/
theorem runF_lift (G : ∀ x, RX x) {f : Code α} (hs : f.Seq) (ht : f.Total)
    {g : Bytes → Upper X RX Block} {H : Fun2} {O : Bytes → Block}
    (hg : ∀ b, (g b).run (semF G) H = PMF.pure (O b, H)) {n} (hn : (f O).asked.length ≤ n) :
    (lift g (f.tree n [])).run (semF G) H = PMF.pure ((f O).val, H) := by
  have : ∀ c : Ticking (Option α), (lift g c).run (semF G) H = (c.eval (untick O)).map (·, H) := by
    intro c
    induction c with
    | pure a => simp [lift, PMF.pure_map]
    | query q k ih =>
      rcases q with n | b
      · exact (PMF.pure_bind ..).trans (ih ())
      · rw [lift, subst_query, run_bind, hg, PMF.pure_bind]; exact ih _
    | sample p k ih =>
      simp only [lift, subst_sample, run_sample, eval_sample, PMF.map_bind] at ih ⊢; simp only [ih]
  rw [this, tree_eval hs ht hn, PMF.pure_map]

end Upper
end Sylvanite.Cost
