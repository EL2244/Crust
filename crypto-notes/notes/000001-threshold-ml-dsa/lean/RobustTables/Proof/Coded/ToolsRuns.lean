import RobustTables.Proof.Coded.Yields

/-! # Runs: counts under one law, and hosts that agree on a view -/
noncomputable section
namespace RobustTables.Coded
open Common Function Classical

section Counts
variable {Q α : Type} {R : Q → Type} (o : Q → Bool) (some' : ∀ x, R x)
/-- A host that follows a script of replies and counts the marked calls. -/
def scripted (x : Q) (u : List ((x : Q) × R x) × ℕ) : PMF (R x × List ((x : Q) × R x) × ℕ) :=
  .pure ((u.1.head?.map fun y => if h : y.1 = x then h ▸ y.2 else some' x).getD (some' x), u.1.tail, u.2 + (o x).toNat)
theorem scripted_le {P : Prog Q R α} {n : ℕ} (h : Law.Calls o P n) (u : List ((x : Q) × R x) × ℕ) :
    ∀ r ∈ (lawWith (scripted o some') P u).support, r.2.2 ≤ u.2 + n := by
  induction P generalizing n u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right ..
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hl) u r hb
  | ask x k ih =>
    intro r hr
    rw [lawWith, scripted, PMF.pure_bind] at hr
    have := ih _ (h.2 _) _ r hr
    have := h.1
    simp only at *
    omega
theorem scripted_ge (P : Prog Q R α) (u : List ((x : Q) × R x) × ℕ) : ∀ r ∈ (lawWith (scripted o some') P u).support, u.2 ≤ r.2.2 :=
  lawWith_inv (Inv := fun t : List ((x : Q) × R x) × ℕ => u.2 ≤ t.2) (fun x t ht r hr => by
    rw [scripted, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ht.trans (Nat.le_add_right ..)) P le_rfl
theorem scripted_over {P : Prog Q R α} {n : ℕ} (h : ¬ Law.Calls o P n) (c : ℕ) :
    ∃ l, ∃ r ∈ (lawWith (scripted o some') P (l, c)).support, c + n < r.2.2 := by
  induction P generalizing n c with
  | ret a => exact (h trivial).elim
  | draw l k ih =>
    simp only [Law.Calls, not_forall] at h
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨s, r, hr, lt⟩ := ih b h c
    exact ⟨s, r, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩, lt⟩
  | ask x k ih =>
    by_cases le : (o x).toNat ≤ n
    · have : ∃ v, ¬ Law.Calls o (k v) (n - (o x).toNat) := not_forall.1 fun all => h ⟨le, all⟩
      obtain ⟨v, h⟩ := this
      obtain ⟨s, r, hr, lt⟩ := ih v h (c + (o x).toNat)
      refine ⟨⟨x, v⟩ :: s, r, ?_, by omega⟩
      rw [lawWith, scripted, PMF.pure_bind]
      simpa using hr
    · obtain ⟨r, hr⟩ := (lawWith (scripted o some') (k (some' x)) ([], c + (o x).toNat)).support_nonempty
      refine ⟨[], r, ?_, ?_⟩
      · rw [lawWith, scripted, PMF.pure_bind]; exact hr
      · have := scripted_ge o some' _ _ r hr
        simp only at this
        omega
end Counts

theorem sameCalls : SameCalls := fun Q α R o P P' n full same calls => by
  by_contra h
  obtain ⟨l, r, hr, lt⟩ := scripted_over o (fun x => (full x).some) h 0
  rw [← same] at hr
  have := scripted_le o _ calls _ r hr
  simp only at this
  omega

/-- Two binds agree if their first parts have one image, and their second parts agree over each point of it. -/
theorem bind_glue {A B C D : Type} {p : PMF A} {p' : PMF B} {a : A → C} {b : B → C} (e : p.map a = p'.map b) {f : A → PMF D} {f' : B → PMF D}
    (h : ∀ x ∈ p.support, ∀ y, a x = b y → f x = f' y) : p.bind f = p'.bind f' := by
  have other (y : B) (hy : y ∈ p'.support) : ∃ x ∈ p.support, a x = b y := by
    have : b y ∈ (p.map a).support := e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩
    exact (PMF.mem_support_map_iff _ _ _).1 this
  have back (x : A) (hx : x ∈ p.support) : ∃ y, b y = a x := by
    have : a x ∈ (p'.map b).support := e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩
    obtain ⟨y, -, hy⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    exact ⟨y, hy⟩
  obtain ⟨y₀, -⟩ := p'.support_nonempty
  let F (c : C) : PMF D := if k : ∃ y, b y = c then f' k.choose else f' y₀
  have left : p.bind f = (p.map a).bind F := by
    rw [PMF.bind_map]
    refine bind_congr_support _ fun x hx => ?_
    have k := back x hx
    simp only [Function.comp, F, dif_pos k]
    exact h x hx _ k.choose_spec.symm
  have right : p'.bind f' = (p'.map b).bind F := by
    rw [PMF.bind_map]
    refine bind_congr_support _ fun y hy => ?_
    have k : ∃ z, b z = b y := ⟨y, rfl⟩
    obtain ⟨x, hx, ex⟩ := other y hy
    simp only [Function.comp, F, dif_pos k]
    exact (h x hx y ex).symm.trans (h x hx _ (ex.trans k.choose_spec.symm))
  rw [left, right, e]

theorem follows : Follows := fun Q Z σ σ' τ α R V h h' φ φ' I step A => by
  induction A with
  | ret a => intro s s' _ e; exact .of_eq (congrArg (fun t => Prog.ret (a, t)) e)
  | draw l k ih => intro s s' i e ρ g t; exact congrArg l.bind (funext fun b => ih b s s' i e ρ g t)
  | ask x k ih =>
    intro s s' i e ρ g t
    obtain ⟨same, keeps⟩ := step x s s' i e
    have := same ρ g t
    rw [lawWith_map, lawWith_map] at this
    show lawWith g (_ <$> (h x s >>= fun r => (k r.1).serve h r.2)) t = lawWith g (_ <$> (h' x s' >>= fun r => (k r.1).serve h' r.2)) t
    rw [_root_.map_bind, _root_.map_bind, lawWith_seq, lawWith_seq]
    refine bind_glue this ?_
    rintro ⟨⟨r, u⟩, w⟩ hr ⟨⟨r', u'⟩, w'⟩ c
    simp only [Prod.mk.injEq] at c
    obtain ⟨⟨rfl, c⟩, rfl⟩ := c
    exact ih r u u' (keeps.law g t _ hr) c ρ g w

end RobustTables.Coded
