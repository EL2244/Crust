import Proof.Encoding
import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
open Sylvanite
namespace Upgrade.Sharing
variable {sha : Bytes → Digest} {verify : Key → Digest → Bytes → Prop}

/-- A request that produced the exhibited message had the same form and supplied the description. -/
theorem supplied {l} (C : Clear sha l) {c : Check} {p} {r : Request} (h : c.Passes sha verify p)
    (f : ∀ d ∈ r.descs, d.Fits) (s : checkHashed sha c.K c.d p ⊆ l) (s' : r.hashed sha c.K ⊆ l)
    (e : r.message sha c.K = (exhibit sha c.K (sighash sha c.d) p).1) : c.d ∈ r.descs ∧
      p.elim (fun _ => r = .ordinary c.d) fun ρ => ∃ ds, r = .record ds ∧ ρ.list = ds.map (sighash sha) := by
  obtain ⟨⟨fc, -⟩, -, -, a⟩ := h
  rcases p with σ | ρ <;> rcases r with d | ds <;>
    simp only [checkHashed, Request.hashed, List.cons_subset, Request.message, exhibit, Request.descs] at s s' e f ⊢
  · obtain rfl := sighash_inj C (f d (by simp)) fc s' s e
    simp
  · exact (forms_differ C s s'.2.1 s'.1 e.symm).elim
  · exact (forms_differ C s' s.2.1 s.1 e).elim
  · have := listHash_inj C s'.2.1 s.2.1 e
    obtain ⟨d, m, e'⟩ := List.mem_map.1 (this ▸ a.2.1)
    have := sighash_inj C (f d m) fc (fun x k => s'.2.2 (List.mem_flatMap.2 ⟨d, m, k⟩)) s.2.2 e'
    exact ⟨this ▸ m, ds, rfl, ‹_ = ρ.list›.symm⟩

theorem Accepts.verifies {K m p} (a : Accepts sha verify K m p) :
    verify K (exhibit sha K m p).1 (exhibit sha K m p).2 := by
  cases p
  exacts [a, a.2.2]

variable {Q : Type} {R : Q → Type} (W : World Q R) (msg : Key → Request → Digest) {α : Type}

/-- The world's list of messages is the signer's list of requests. -/
theorem run_logged (A : Comp (Call Q Request) (Answer R) α) (l : List (Key × Request)) (s : W.State) :
    (A.sim (signer msg) l).run W.logged (s, l.map fun x => (x.1, msg x.1 x.2)) =
      ((A.sim (signer msg) l).run W.answer s).map fun o => (o.1, o.2, o.1.2.map fun x => (x.1, msg x.1 x.2)) := by
  induction A generalizing l s with
  | pure a => simp [PMF.pure_map]
  | sample p k ih => simp [ih, PMF.map_bind]
  | query c k ih =>
    rcases c with q | x
    · simp [signer, World.logged, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
    · by_cases f : ∀ d ∈ x.2.descs, d.Fits
      · have := fun r : Option Bytes => ih r (if r.isSome then x :: l else l)
        simp only [apply_ite (List.map _), List.map_cons] at this
        simp [signer, ite_eq_left f, World.logged, PMF.map_bind, PMF.bind_map, Function.comp_def, this]
      · simp [signer, ite_eq_right f, ih]

theorem run_fits (A : Comp (Call Q Request) (Answer R) α) (l : List (Key × Request)) (s : W.State)
    (h : ∀ x ∈ l, ∀ d ∈ x.2.descs, d.Fits) :
    ∀ o ∈ ((A.sim (signer msg) l).run W.answer s).support, ∀ x ∈ o.1.2, ∀ d ∈ x.2.descs, d.Fits := by
  induction A generalizing l s with
  | pure a => simpa using h
  | sample p k ih =>
    intro o m
    simp only [Comp.sim_sample, Comp.run_sample, PMF.mem_support_bind_iff] at m
    obtain ⟨b, -, m⟩ := m
    exact ih b l s h o m
  | query c k ih =>
    intro o m
    rcases c with q | x
    · simp only [Comp.sim_query, signer, Comp.query_bind, Comp.pure_bind', Comp.run_query, PMF.mem_support_bind_iff] at m
      obtain ⟨b, -, m⟩ := m
      exact ih _ l _ h o m
    · by_cases f : ∀ d ∈ x.2.descs, d.Fits
      · simp only [Comp.sim_query, signer, ite_eq_left f, Comp.query_bind, Comp.pure_bind', Comp.run_query,
          PMF.mem_support_bind_iff] at m
        obtain ⟨b, -, m⟩ := m
        refine ih _ _ _ ?_ o m
        split
        exacts [List.forall_mem_cons.2 ⟨f, h⟩, h]
      · simp only [Comp.sim_query, signer, ite_eq_right f, Comp.pure_bind'] at m
        exact ih _ l _ h o m

theorem authorizes (A : Attacker Q R) :
    unauthorized W (fun K r => r.message sha K) (Check.Passes sha verify) A ≤
      forgery verify W (forger sha A) + collides sha W (finder sha A) := by
  classical
  have L := fun s => run_logged W (fun K r => r.message sha K) A [] s
  simp only [List.map_nil] at L
  simp only [unauthorized, forgery, collides, forger, finder, pr_bind_ex, ← ex_add]
  refine ex_mono _ fun s _ => ?_
  rw [show ∀ c f, Comp.bind c f = c >>= f from fun _ _ => rfl, show ∀ c f, Comp.bind c f = c >>= f from fun _ _ => rfl,
    Comp.run_bind, Comp.run_bind, L, pr_bind_ex, pr_bind_ex, ex_map, ← ex_add, pr_eq_ex]
  refine ex_mono _ ?_
  rintro ⟨⟨⟨c, p⟩, l⟩, s'⟩ m
  have f := run_fits W _ A [] s (by simp) _ m
  simp only [Comp.run_pure, pr_eq_ex, ex_pure]
  split; swap; · simp
  split; · simp
  split; · simp
  rename_i h h₁ h₂; exfalso
  obtain ⟨g, ps, n⟩ := h
  rcases clear_or (sha := sha) (checkHashed sha c.K c.d p ++ l.flatMap fun x => x.2.hashed sha x.1) with C | C
  swap; · exact h₂ C
  refine h₁ ⟨g, ps.2.2.2.verifies, fun k => ?_⟩
  obtain ⟨⟨K, r⟩, m, e⟩ := List.mem_map.1 k
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact n r m (supplied C ps (f _ m) (List.subset_append_left ..)
    (fun x k => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, k⟩)) e).1

/-- Each call of the attacker is at most one call of the same kind. -/
theorem signer_cost (w : Q ⊕ Key → ℕ) {A : Comp (Call Q Request) (Answer R) α} {n β}
    (h : A.Cost (fun c => w (c.map id (·.1))) n) (f : _ → β) :
    ((A.sim (signer msg) []).bind fun o => .pure (f o)).Cost (fun c => w (c.map id (·.1))) n := by
  refine (Comp.Cost.sim (fun c l => ?_) h _).map f
  rcases c with q | x
  · exact .query' (n := 0) (fun _ => .pure ..) le_rfl
  · simp only [signer]
    split_ifs
    exacts [.query' (n := 0) (fun _ => .pure ..) le_rfl, .pure ..]

end Upgrade.Sharing
