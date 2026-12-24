import ExactSeeds.SlotRuns.Proof.LuckPaths
/-! A new call of the oracle raises the potential by the chance of lucky coins at most. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {σ σ' : ℕ → Option X.G.Dg} {r r' : RunReq X.Γ.N} {u u' : X.G.Sight} {z : X.G.Hash} {y : z.Ans}
  {pl pl' : X.G.Plan}
section Picks
variable (G : Ground m st T) (p : Picks m st σ) (p' : Picks m st σ')
include G p p'
/-- A digest belongs to one batch under all choices. -/
theorem pick_batch {b b' d} (e : σ b = some d) (e' : σ' b' = some d) : b = b' := by
  rcases p b with k | ⟨g, k, -, -, y, o, rfl⟩ <;> rcases p' b' with k' | ⟨g', k', -, -, y', o', rfl⟩
  · exact G.tidy.batches _ _ d (k ▸ e) (k' ▸ e')
  · obtain rfl : g' = d := Option.some.inj (k'.symm.trans e')
    exact (G.tidy.offers _ _ _ (k ▸ e) o').symm
  · obtain rfl : g = d := Option.some.inj (k.symm.trans e)
    exact G.tidy.offers _ _ _ (k' ▸ e') o
  · obtain rfl : g = d := Option.some.inj (k.symm.trans e)
    obtain rfl : g' = g := Option.some.inj (k'.symm.trans e')
    rw [Option.some.inj (o.symm.trans o')]
theorem pick_names {l l' : List Name} (k : ∀ x ∈ l, x.2 < 2 ^ 16 ∧ σ x.1 ≠ none) (k' : ∀ x ∈ l', x.2 < 2 ^ 16 ∧ σ' x.1 ≠ none)
    (e : l.map (picked m σ).tag = l'.map (picked m σ').tag) : l = l' ∧ ∀ x ∈ l, σ' x.1 = σ x.1 := by
  induction l generalizing l' with
  | nil => exact ⟨(List.map_eq_nil_iff.1 e.symm).symm, by simp⟩
  | cons x l ih =>
    rcases l' with _ | ⟨x', l'⟩
    · cases e
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, q⟩ := ih (fun y hy => k y (by simp [hy])) (fun y hy => k' y (by simp [hy])) e.2
    obtain ⟨h₁, h₂⟩ := k x (by simp)
    obtain ⟨h₁', h₂'⟩ := k' x' (by simp)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h₂
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 h₂'
    have e := e.1
    simp only [Mem.tag, hd, hd', Option.getD_some, Prod.mk.injEq] at e
    obtain rfl : x = x' := by
      refine Prod.ext (pick_batch G p p' hd (e.1 ▸ hd')) ?_
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e.2
      rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₁'] at this
    exact ⟨rfl, List.forall_mem_cons.2 ⟨by rw [hd, hd', e.1], q⟩⟩
theorem pick_naming (h : X.Named (picked m σ) r) (h' : X.Named (picked m σ') r')
    (e : (picked m σ).naming r pl = (picked m σ').naming r' pl') :
    r = r' ∧ pl = pl' ∧ ∀ x ∈ r.attempts ++ r.gates, σ' x.1 = σ x.1 := by
  obtain ⟨_, _, _, as, gs, _⟩ := r
  obtain ⟨_, _, _, as', gs', _⟩ := r'
  simp only [Mem.naming, Named.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e, e', rfl, rfl⟩ := e
  obtain ⟨rfl, q⟩ := pick_names G p p' (fun x k => h.2.2.2.1 x (List.mem_append_left _ k))
    (fun x k => h'.2.2.2.1 x (List.mem_append_left _ k)) e
  obtain ⟨rfl, q'⟩ := pick_names G p p' (fun x k => h.2.2.2.1 x (List.mem_append_right _ k))
    (fun x k => h'.2.2.2.1 x (List.mem_append_right _ k)) e'
  exact ⟨rfl, rfl, fun x k => (List.mem_append.1 k).elim (q x) (q' x)⟩
/-- A digest fixes the view under all choices, and the choice on the batches that the view names. -/
theorem pick_unique (h : X.Leads (picked m σ) T u) (h' : X.Leads (picked m σ') T u') (e : u.g = u'.g) :
    u = u' ∧ ∀ x ∈ u.req.attempts ++ u.req.gates, σ' x.1 = σ x.1 := by
  revert u'
  refine h.induction (P := fun u => ∀ {u'}, X.Leads (picked m σ') T u' → u.g = u'.g →
    u = u' ∧ ∀ x ∈ u.req.attempts ++ u.req.gates, σ' x.1 = σ x.1) (fun r l d n c u' h' e => ?_) fun w x y _ _ c ih u' h' e => ?_
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', -, -, c', rfl⟩
    · obtain rfl : d = d' := e
      obtain ⟨rfl, rfl, q⟩ := pick_naming G p p' n n' (Hash.name.inj (G.tidy.calls _ _ _ _ c c' rfl))
      exact ⟨((root_congr (m' := picked m σ') n fun x k => ⟨q x k, rfl⟩).2.2 d).symm, q⟩
    · cases G.tidy.calls _ _ _ _ c c' e
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', l', -, c', rfl⟩
    · cases G.tidy.calls _ _ _ _ c c' e
    · obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (G.tidy.calls _ _ _ _ c c' e)
      obtain ⟨rfl, q⟩ := ih l' e₁
      obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
      exact ⟨rfl, q⟩
omit p' in
/-- Two choices that agree on the batches of a view give it the same values. -/
theorem pick_alike (h : X.Leads (picked m σ) T u) (q : ∀ x ∈ u.req.attempts ++ u.req.gates, σ' x.1 = σ x.1) (D) :
    Alike u (guess μ m st.values σ D) (guess μ m st.values σ' D) := by
  obtain ⟨d, -, w⟩ := h.called
  refine alike_of G p h.named (path_after w) (fun x k => ?_) fun _ _ => rfl
  have e : source m σ D x.1 = source m σ' D x.1 := by
    rcases k with k | ⟨x', k, e⟩
    · simp only [source, if_neg k]
    · simp only [source, ← e, q x' k]
  simp only [merge, e, and_self]
end Picks

/-- Off a clash, no call follows the digest that a new answer gives. -/
theorem not_after (n : ¬ X.ClashCall T z y) {k e y'} : update T z (some y) (.chain k (gives z y) e) ≠ some y' := fun c => by
  by_cases q : .chain k (gives z y) e = z
  · exact n (.inr ⟨k, e, .inr q.symm⟩)
  · rw [update_of_ne q] at c
    exact n (.inr ⟨k, e, .inl (by simp [c])⟩)
theorem new_entry {z' y'} (c : update T z (some y) z' = some y') : T z' = some y' ∨ (z' = z ∧ HEq y' y) := by
  by_cases q : z' = z
  · subst q
    rw [update_self] at c
    exact .inr ⟨rfl, heq_of_eq (Option.some.inj c).symm⟩
  · exact .inl (by rwa [update_of_ne q] at c)
theorem old_path (n : ¬ X.ClashCall T z y) (h : X.Leads m (update T z (some y)) u) : X.Leads m T u ∨ u.g = gives z y := by
  refine h.induction (P := fun u => X.Leads m T u ∨ u.g = gives z y) (fun r l d k c => ?_) fun w x y' _ k c ih => ?_
  · rcases new_entry c with c | ⟨rfl, c⟩
    exacts [.inl (.start k c), .inr (eq_of_heq c)]
  · have l := ih.resolve_right fun e => not_after n (e ▸ c)
    rcases new_entry c with c | ⟨rfl, c⟩
    exacts [.inl (l.step ⟨x, y', k, c, rfl⟩), .inr (congrArg Prod.fst (eq_of_heq c))]

variable (μ m st T) in
/-- The new call goes on from a path, with lucky coins. -/
def NewLuck (D : X.G.Dg → Lot) : (z : X.G.Hash) → z.Ans → Prop
  | .name _, _ => False
  | .chain k g e, y => ∃ σ u, Picks m st σ ∧ X.Leads (picked m σ) T u ∧ u.round + 1 = k ∧ u.g = g ∧ X.Takes u e y ∧
      (guess μ m st.values σ D).Luck u e y
theorem lucky_update (n : ¬ X.ClashCall T z y) {D} (h : Lucky μ m st (update T z (some y)) D) :
    Lucky μ m st T D ∨ NewLuck μ m st T D z y := by
  obtain ⟨σ, p, h⟩ := h
  simp only [Safe, not_forall, not_not] at h
  obtain ⟨u, e, y', l, k, c, w⟩ := h
  have l' := (old_path n l).resolve_right fun q => not_after n (q ▸ c)
  rcases new_entry c with c | ⟨rfl, c⟩
  · exact .inl ⟨σ, p, fun s => s u e y' l' k c w⟩
  · obtain rfl := eq_of_heq c
    exact .inr ⟨σ, u, p, l', rfl, rfl, k, w⟩
theorem fresh_rare (G : Ground m st T) (D z) :
    mean (X.G.uniform z) (fun y => ind (NewLuck μ m st T D z y)) ≤ .ofReal X.G.perCall := by
  rcases z with x | ⟨k, g, e⟩
  · exact mean_le _ fun _ _ => (ind_neg id).le.trans zero_le
  by_cases h : ∃ y, NewLuck μ m st T D (.chain k g e) y
  · obtain ⟨y₀, σ₀, u₀, p₀, l₀, -, g₀, t₀, -⟩ := h
    refine (mean_unif_prod _).le.trans (mean_le _ fun d _ => le_trans (mean_ind_mono _ fun c _ => ?_)
      (luckRare X (guess μ m st.values σ₀ D) u₀ e d l₀.grown ⟨y₀, t₀⟩))
    rintro ⟨σ, u, p, l, -, q, t, w⟩
    obtain ⟨rfl, a⟩ := pick_unique G p p₀ l l₀ (q.trans g₀.symm)
    exact ⟨t.2.2, (luck_congr l.grown t (pick_alike G p l a D)).1 w⟩
  · exact mean_le _ fun y _ => (ind_neg fun q => h ⟨y, q⟩).le.trans zero_le
theorem phi_call (G : Ground m st T) (z) :
    mean (X.G.uniform z) (fun y => if X.ClashCall T z y then 0 else Phi μ m st (update T z (some y))) ≤
      Phi μ m st T + .ofReal X.G.perCall := by
  calc _ ≤ mean (X.G.uniform z) fun y => Phi μ m st T +
        mean (Subgaussian.pi (lots m st.values)) fun D => ind (NewLuck μ m st T D z y) := mean_mono _ fun y _ => by
        split_ifs with n
        · exact zero_le
        · exact (mean_ind_mono _ fun D _ => lucky_update n).trans (mean_ind_or_le _ _ _)
    _ ≤ _ := by
        rw [mean_add, mean_const, mean_comm]
        exact add_le_add le_rfl (mean_le _ fun D _ => fresh_rare G D z)
end ExactSeeds.SlotRuns.Proof.Setup
