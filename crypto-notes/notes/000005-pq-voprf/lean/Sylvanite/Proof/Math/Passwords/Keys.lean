import Sylvanite.Proof.Math.Passwords.Hide
/-! Keyed hashing when only the hash function and the secrets are random. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Final.Uc Sylvanite.Comp Privacy
set_option linter.unusedSectionVars false
variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) {G G' σ α : Type} {RG : G → Type}
  {RG' : G' → Type}

/-- Programs with further calls `G`. -/
abbrev GProg (G : Type) (RG : G → Type) := Comp (G ⊕ HSig ef) (SumR RG (HAns ef))

def glower : ∀ q : G ⊕ HSig ef, ef.τ → Comp (G ⊕ Bytes) (SumR RG H) (SumR RG (HAns ef) q × ef.τ)
  | .inl g, t => (·, t) <$> Comp.ask (Q := G ⊕ Bytes) (R := SumR RG H) (.inl g)
  | .inr q, t => liftR (hlower ef q t)

def gflat (c : GProg ef G RG α) : Comp (G ⊕ Bytes) (SumR RG H) α := Prod.fst <$> c.sim (glower ef) ef.t₀

/-- Hash queries of a classical program, as calls. -/
def upG : ∀ q : G ⊕ Bytes, GProg ef G RG (SumR RG H q)
  | .inl g => Comp.ask (Q := G ⊕ HSig ef) (R := SumR RG (HAns ef)) (.inl g)
  | .inr s => Comp.ask (Q := G ⊕ HSig ef) (R := SumR RG (HAns ef)) (.inr (.inr s))

/-- The further calls go to `k`. -/
def onG {Y : Type} {RY : Y → Type} (k : ∀ q, σ → Comp (G' ⊕ Y) (SumR RG' RY) (RG q × σ)) :
    ∀ q : G ⊕ Y, σ → Comp (G' ⊕ Y) (SumR RG' RY) (SumR RG RY q × σ)
  | .inl g, s => k g s
  | .inr y, s => (·, s) <$> Comp.ask (Q := G' ⊕ Y) (R := SumR RG' RY) (.inr y)

variable {ef}
theorem sim_upG (c : Comp (G ⊕ Bytes) (SumR RG H) α) (t) :
    (c.subst (upG ef)).sim (glower ef) t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => rcases q with g | s <;> exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem sim_onG_liftR {Y : Type} {RY : Y → Type} (k : ∀ q, σ → Comp (G' ⊕ Y) (SumR RG' RY) (RG q × σ))
    (c : Comp Y RY α) (s : σ) : (liftR c).sim (onG k) s = (·, s) <$> liftR c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem gflat_sim (k : ∀ q, σ → Comp (G' ⊕ Bytes) (SumR RG' H) (RG q × σ)) (c : GProg ef G RG α) (s) :
    gflat ef (c.sim (onG fun q s => (k q s).subst (upG ef)) s) = (gflat ef c).sim (onG k) s := by
  have : ∀ s t, (c.sim (onG fun q s => (k q s).subst (upG ef)) s).sim (glower ef) t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> (c.sim (glower ef) t).sim (onG k) s := by
    induction c with
    | pure a => exact fun _ _ => rfl
    | sample p f ih => exact fun s t => congrArg (Comp.sample p) (funext fun b => ih b s t)
    | query q f ih =>
      intro s t
      simp only [sim_query, sim_bind, ih, map_bind]
      rcases q with g | q
      · simp [onG, glower, sim_upG]
      · simp [onG, glower, sim_onG_liftR]
  simp [gflat, this]

theorem eval_gflat (ω : ∀ q : G ⊕ Bytes, SumR RG H q) (c : GProg ef G RG α) :
    (gflat ef c).eval ω = (c.run (fun q t => (glower ef q t).eval ω) ef.t₀).map Prod.fst := by
  rw [gflat, eval_map, eval_sim]

abbrev wG (ef : Effect O) : G ⊕ HSig ef → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun e => ef.cost e.1) fun _ => 1)

/-- The oracle with hash function `h` and points `φ`. -/
def both (h : Bytes → Block) (φ : Point → O) : ∀ x, RX O x
  | .inl s => h s
  | .inr p => φ p

/-- The further calls are answered by `Γ`; the others name the values at the points. -/
noncomputable def toI (Γ : ∀ g, RG g) : ∀ q : G ⊕ HSig ef,
    Comp (ISig ef (Point → O)) (IAns ef) (SumR RG (HAns ef) q)
  | .inl g => .pure (Γ g)
  | .inr (.inl e) => Comp.ask (R := IAns ef) (.inl e)
  | .inr (.inr s) => Comp.ask (R := IAns ef) (.inr (.inl s, fun _ => Classical.arbitrary O))

theorem run_toI (c : GProg ef G RG α) (ω : ∀ q : G ⊕ Bytes, SumR RG H q) :
    ((c.subst (toI fun g => ω (.inl g))).run (stepJ ef (both fun s => ω (.inr s))) ef.t₀).map Prod.fst =
      (gflat ef c).eval ω := by
  rw [eval_gflat, run_subst]
  congr 2; funext q t
  rcases q with g | e | s
  · simp [toI, glower, PMF.pure_map]
  · simp only [toI, glower, hlower, run_ask, stepJ, liftR, subst_subst]
    exact (eval_subst_of _ _ _ (by rintro (s | p) <;> simp [atPoints, both]) _).symm
  · simp [toI, glower, hlower, stepJ, liftR, both, PMF.pure_map]

theorem cost_toI {c : GProg ef G RG α} {T} (h : c.Cost (wG ef) T) (Γ) : (c.subst (toI Γ)).Cost (wI ef) T :=
  h.subst (by rintro (g | e | s); exacts [.pure _ _, Cost.ask (R := IAns ef) _, Cost.ask (R := IAns ef) _])

section
variable {J Rest A K : Type} (ins : Rest → A → Bytes)

/-- The keyed call reads the secret and hashes. -/
def kf : ∀ _ : J × Rest, Unit → Comp ((J × Unit) ⊕ Bytes) (SumR (fun _ => A) H) (Block × Unit)
  | (j, r), u => Comp.query (R := SumR (fun _ => A) H) (.inl (j, ())) fun a =>
      Comp.query (R := SumR (fun _ => A) H) (.inr (ins r a)) fun b => .pure (b, u)

open Classical in
/-- The hash function read through the table of keyed hashes. -/
noncomputable def patch (κ : J × Unit → A) : ∀ q : (J × Rest) ⊕ Bytes,
    Comp ((J × Rest) ⊕ Bytes) (SumR (fun _ => Block) H) (SumR (fun _ => Block) H q)
  | .inl q => Comp.ask (R := SumR (fun _ => Block) H) (.inl q)
  | .inr s => if h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = s then
      Comp.ask (R := SumR (fun _ => Block) H) (.inl h.choose)
    else Comp.ask (R := SumR (fun _ => Block) H) (.inr s)

variable [DecidableEq J] [DecidableEq Rest] [Fintype A] [Nonempty A] {ins} {π : A → K} {lam : ℝ≥0∞}
  (hi : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
include hi

theorem out_patch {κ : J × Unit → A} (hκ : Function.Injective fun j => π (κ j))
    (d : Comp ((J × Rest) ⊕ Bytes) (SumR (fun _ => Block) H) α) :
    out (unif _) ((Prod.fst <$> d.sim (onG (kf ins)) ()).subst (fixC κ)) [] =
      out (unif _) (d.subst (patch ins κ)) [] := by
  classical
  rw [← out_rename (R' := SumR (fun _ : J × Rest => Block) H) (fun s => patch ins κ (.inr s))
    (fun s q' => Sum.elim (fun q => ins q.2 (κ (q.1, ())) = s) (· = s) q')]
  · congr 1
    induction d with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih =>
      rcases q with ⟨j, r⟩ | s
      · have h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = ins r (κ (j, ())) := ⟨(j, r), rfl⟩
        have e : h.choose = (j, r) :=
          Prod.ext (Prod.mk.inj (hκ (hi _ _ _ _ h.choose_spec).2)).1 (hi _ _ _ _ h.choose_spec).1
        have e2 : patch ins κ (.inr (ins r (κ (j, ())))) = patch ins κ (.inl (j, r)) := by
          exact (dif_pos h).trans (by rw [e]; rfl)
        simp [onG, kf, fixC, e2, ← ih]
      · simp [onG, fixC, ← ih]
  · rintro s s' (q | q) h h' <;> exact h.symm.trans h'
  · intro s
    by_cases h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = s
    · exact ⟨.inl h.choose, h.choose_spec, id, by simp [patch, h], PMF.map_id _⟩
    · exact ⟨.inr s, rfl, id, by simp [patch, h], PMF.map_id _⟩

variable [Fintype J] (hl : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
include hl

omit hi in
theorem pr_cell (j : J) (k : (J → A) → K) (hk : ∀ κ a, k (Function.update κ j a) = k κ) :
    Pr (PMF.uniformOfFintype (J → A)) (fun κ => π (κ j) = k κ) ≤ lam := by
  rw [pr_eq_ex, Hidden.ex_update (M := fun _ => A) j]
  refine ex_le_of_le _ fun κ _ => ?_
  refine le_trans (le_of_eq ?_) ((pr_eq_ex _ _).ge.trans (hl (k κ)))
  exact ex_congr _ fun a _ => by rw [hk, Function.update_self]

omit hi in
theorem pr_not_inj : Pr (PMF.uniformOfFintype (J → A)) (fun κ => ¬ Function.Injective fun j => π (κ j)) ≤
    (Fintype.card J : ℝ≥0∞) ^ 2 * lam := by
  refine (Pr_mono _ (F := fun κ => ∃ p : J × J, p.1 ≠ p.2 ∧ π (κ p.1) = π (κ p.2))
    fun κ _ h => ?_).trans ((Pr_exists_le _ _).trans ?_)
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, e, h⟩ := h
    exact ⟨(a, b), h, e⟩
  refine (Finset.sum_le_card_nsmul _ _ lam fun p _ => ?_).trans_eq (by simp [sq])
  by_cases e : p.1 = p.2
  · simp [e, Pr]
  · exact (Pr_mono _ fun _ _ h => h.2).trans
      (pr_cell hl p.1 (fun κ => π (κ p.2)) fun κ a => by rw [Function.update_of_ne (Ne.symm e)])

theorem keys_fin {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {c : GProg ef (J × Rest) (fun _ => Block) α} {T : ℕ} (hc : c.Cost (wG ef) T) :
    Close (g T (T * (Fintype.card J * lam)) + (Fintype.card J : ℝ≥0∞) ^ 2 * lam)
      (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) := by
  classical
  let μ := PMF.uniformOfFintype (J × Unit → A)
  have h1 : Close ((Fintype.card J : ℝ≥0∞) ^ 2 * lam)
      (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) [])
      (out (unif _) (.sample μ fun κ => (gflat ef c).subst (patch ins κ)) []) := by
    rw [out_eager, out_sample]
    have := pr_not_inj (J := J × Unit) hl
    simp only [Fintype.card_prod, Fintype.card_unique, mul_one] at this
    simpa using Close.bind_of_bad (ε := 0) _ this fun κ h => .of_eq (out_patch hi (not_not.1 h) _)
  rw [add_comm]
  refine h1.trans (Close.of_le fun E => ?_)
  have key : ∀ ω, Pr ((Comp.sample μ fun κ => (gflat ef c).subst (patch ins κ)).eval ω) E ≤
      Pr ((gflat ef c).eval ω) E + g T (T * (Fintype.card J * lam)) := fun ω => by
    let ω' : (J × Unit → A) → ∀ q : (J × Rest) ⊕ Bytes, SumR (fun _ => Block) H q := fun κ => fun
      | .inl q => ω (.inl q)
      | .inr s => if h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = s then ω (.inl h.choose) else ω (.inr s)
    have e : ∀ κ, ((gflat ef c).subst (patch ins κ)).eval ω = (gflat ef c).eval (ω' κ) := fun κ =>
      eval_subst_of _ _ _ (by
        rintro (q | s)
        · simp [patch, ω']
        · simp only [patch, ω']; split_ifs <;> exact eval_ask _ _) _
    have := (hides hp hf μ (fun κ => both fun s => ω' κ (.inr s)) (both fun s => ω (.inr s))
      (fun κ _ x => ∃ q : J × Rest, x = .inl (ins q.2 (κ (q.1, ())))) (p := Fintype.card J * lam)
      (w := wI ef) ?_ ?_ (fun _ => .inr le_rfl) (cost_toI hc fun g => ω (.inl g)) fun _ => E).1
    · simp only [ex_const] at this
      rw [← run_toI, Pr_map, Comp.eval, pr_bind_ex]
      simp only [e, ← run_toI, Pr_map]
      exact hf.add this (ex_le_of_le _ fun _ _ => Pr_le_one _ _) (Pr_le_one _ _)
    · rintro κ φ (s | p) h
      · exact dif_neg fun ⟨q, e⟩ => h ⟨q, by rw [e]⟩
      · rfl
    · intro _ x
      refine (Pr_mono _ (F := fun κ => ∃ j, ∃ r, x = .inl (ins r (κ (j, ())))) fun κ _ ⟨q, h⟩ =>
        ⟨q.1, q.2, h⟩).trans ((Pr_exists_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ lam fun j _ => ?_).trans_eq (by simp)
      by_cases h : ∃ r a, x = .inl (ins r a)
      · obtain ⟨r, a, rfl⟩ := h
        exact (Pr_mono _ fun κ _ ⟨r', h⟩ => (hi _ _ _ _ (Sum.inl.inj h)).2.symm).trans
          (pr_cell hl (j, ()) (fun _ => π a) fun _ _ => rfl)
      · rw [pr_eq_zero fun κ _ ⟨r, e⟩ => h ⟨r, _, e⟩]; exact zero_le
  simpa using out_transfer (ι := Unit) Finset.univ (A := fun _ => α) (d := fun _ => gflat ef c)
    (F := fun _ => E) (by simpa using key)

omit hi hl [Fintype J] in
/-- From `N + 1` secrets to at most `N` keyed calls. -/
theorem keys_flat_of {T N : ℕ} {Ψ : PMF α → PMF α → Prop}
    (h : ∀ c : GProg ef (Fin (N + 1) × Rest) (fun _ => Block) α, c.Cost (wG ef) T →
      c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N →
      Ψ (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []))
    {c : GProg ef (J × Rest) (fun _ => Block) α} (hc : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N) :
    Ψ (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) := by
  have hd : (gflat ef c).Cost (Sum.elim (fun _ => 1) fun _ => 0) N :=
    (hN.sim (by
      rintro (q | q) t
      exacts [(Cost.ask (R := SumR _ H) (.inl q)).map _, Cost.liftR (Cost.zero _)]) _).map _
  have hd' : (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()).Cost (Sum.elim (fun _ => 1) fun _ => 0) N :=
    (hd.sim (by
      rintro (⟨j, r⟩ | q) t
      exacts [.query _ _ 0 fun _ => .query _ _ 0 fun _ => .pure _ _,
        (Cost.ask (R := SumR _ H) (.inr q)).map _]) _).map _
  have ea : alloc (U := J) (Z := Rest) (B := Block) (R := H) N = onG fun q => alloc N (.inl q) := by
    funext q l; rcases q with q | q <;> rfl
  have := h (Prod.fst <$> c.sim (onG fun q l => (alloc (B := Block) (R := H) N (.inl q) l).subst (upG ef)) [])
    ((hc.sim (by
      rintro (q | q) l
      exacts [.query _ _ 0 fun _ => .pure _ _, (Cost.ask (R := SumR _ (HAns ef)) (.inr q)).map _]) _).map _)
    ((hN.sim (by
      rintro (q | q) l
      exacts [.query _ _ 0 fun _ => .pure _ _, (Cost.ask (R := SumR _ (HAns ef)) (.inr q)).map _]) _).map _)
  rw [show ∀ c' : GProg ef (Fin (N + 1) × Rest) (fun _ => Block) (α × List J),
    gflat ef (Prod.fst <$> c') = Prod.fst <$> gflat ef c' from fun _ => by simp [gflat], gflat_sim, ← ea,
    out_alloc N hd] at this
  rw [← out_alloc N hd']
  convert this using 2
  generalize gflat ef c = d, ([] : List J) = l
  induction d generalizing l with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b l)
  | query q k ih =>
    rcases q with ⟨j, r⟩ | s <;> simp [onG, kf, alloc] at ih ⊢ <;> simp [ih]
    simp [map_def, Comp.ask]

omit [Fintype J] in
theorem keys_flat {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {c : GProg ef (J × Rest) (fun _ => Block) α} {T N : ℕ} (hc : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N) :
    Close (g T (T * ((N + 1) * lam)) + (N + 1) ^ 2 * lam)
      (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) :=
  keys_flat_of (Ψ := Close _) (fun _ h _ => by simpa using keys_fin hi hl hp hf h) hc hN
end

/-- Every event is at most `k` times as likely, up to `δ`. -/
def AtMostTimes (k : ℕ) (δ : ℝ≥0∞) (p p' : PMF α) : Prop := ∀ E, Pr p E ≤ k * Pr p' E + δ

/-! ### Without injectivity -/
section
variable {J Rest A : Type} (ins : Rest → A → Bytes)

noncomputable def patch' (κ : J × Unit → A) : ∀ q : (J × Rest) ⊕ Bytes,
    Comp ((J × Rest) ⊕ Bytes) (SumR (fun _ => Block) H) (SumR (fun _ => Block) H q)
  | .inl q => patch ins κ (.inr (ins q.2 (κ (q.1, ()))))
  | .inr s => patch ins κ (.inr s)

/-- A keyed call is a query under an index of its own. -/
noncomputable def toI' : ∀ q : (J × Rest) ⊕ HSig ef,
    Comp (ISig ef ((Point → O) ⊕ J × Rest)) (IAns ef) (SumR (fun _ => Block) (HAns ef) q)
  | .inl q => Comp.ask (R := IAns ef) (.inr (.inl [], .inr q))
  | .inr (.inl e) => Comp.ask (R := IAns ef) (.inl (e.1, .inl e.2))
  | .inr (.inr s) => Comp.ask (R := IAns ef) (.inr (.inl s, .inl fun _ => Classical.arbitrary O))

noncomputable def both' (ω : ∀ q : (J × Rest) ⊕ Bytes, SumR (fun _ => Block) H q) :
    (Point → O) ⊕ J × Rest → ∀ x, RX O x
  | .inl φ => both (fun s => ω (.inr s)) φ
  | .inr q => both (fun _ => ω (.inl q)) fun _ => Classical.arbitrary O

theorem run_toI' (c : GProg ef (J × Rest) (fun _ => Block) α) (ω) :
    ((c.subst toI').run (stepJ ef (both' ω)) ef.t₀).map Prod.fst = (gflat ef c).eval ω := by
  rw [eval_gflat, run_subst]
  congr 2; funext q t
  rcases q with g | e | s
  · simp [toI', glower, PMF.pure_map, stepJ, both', both]
  · simp only [toI', glower, hlower, run_ask, stepJ, liftR, subst_subst]
    exact (eval_subst_of _ _ _ (by rintro (s | p) <;> simp [atPoints, both, both']) _).symm
  · simp [toI', glower, hlower, stepJ, liftR, both, both', PMF.pure_map]

variable [DecidableEq J] [DecidableEq Rest] [Fintype A] [Nonempty A] {ins} {lam : ℝ≥0∞}

theorem out_patch' (κ : J × Unit → A) (d : Comp ((J × Rest) ⊕ Bytes) (SumR (fun _ => Block) H) α) :
    out (unif _) ((Prod.fst <$> d.sim (onG (kf ins)) ()).subst (fixC κ)) [] =
      out (unif _) (d.subst (patch' ins κ)) [] := by
  classical
  rw [← out_rename (R' := SumR (fun _ : J × Rest => Block) H) (fun s => patch ins κ (.inr s))
    (fun s q' => Sum.elim (fun q => ins q.2 (κ (q.1, ())) = s) (· = s) q')]
  · congr 1
    induction d with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih => rcases q with ⟨j, r⟩ | s <;> simp [onG, kf, fixC, patch', ← ih]
  · rintro s s' (q | q) h h' <;> exact h.symm.trans h'
  · intro s
    by_cases h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = s
    · exact ⟨.inl h.choose, h.choose_spec, id, by simp [patch, h], PMF.map_id _⟩
    · exact ⟨.inr s, rfl, id, by simp [patch, h], PMF.map_id _⟩

theorem pr_cell' [Fintype J] (j : J) (E : (J → A) → Prop)
    (h : ∀ κ, Pr (PMF.uniformOfFintype A) (fun a => E (Function.update κ j a)) ≤ lam) :
    Pr (PMF.uniformOfFintype (J → A)) E ≤ lam := by
  rw [pr_eq_ex, Hidden.ex_update (M := fun _ => A) j]
  exact ex_le_of_le _ fun κ _ => (pr_eq_ex _ _).ge.trans (h κ)

variable (h1 : ∀ s, Pr (PMF.uniformOfFintype A) (fun a => ∃ r, ins r a = s) ≤ lam)
  (h2 : ∀ r, Pr (PMF.uniformOfFintype A) (fun a => ∃ r', r' ≠ r ∧ ins r' a = ins r a) ≤ lam)
include h1 h2

theorem keys_near [Fintype J] {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {c : GProg ef (J × Rest) (fun _ => Block) α} {T N k : ℕ} {δ} (hc : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N)
    (hk : ∀ a b, a ≤ f (T + N) ((T + N : ℕ) * (Fintype.card J * lam)) b → a ≤ 1 → b ≤ 1 → a ≤ k * b + δ) :
    AtMostTimes k δ (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) := by
  classical
  let μ := PMF.uniformOfFintype (J × Unit → A)
  rw [show out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) [] =
      out (unif _) (.sample μ fun κ => (gflat ef c).subst (patch' ins κ)) [] by
    rw [out_eager, out_sample]; simp only [out_patch']; rfl]
  intro E
  have key : ∀ ω, Pr ((Comp.sample μ fun κ => (gflat ef c).subst (patch' ins κ)).eval ω) E ≤
      k * Pr ((gflat ef c).eval ω) E + δ := fun ω => by
    let h : (J × Unit → A) → Bytes → Block := fun κ s =>
      if h : ∃ q : J × Rest, ins q.2 (κ (q.1, ())) = s then ω (.inl h.choose) else ω (.inr s)
    let ω' : (J × Unit → A) → ∀ q : (J × Rest) ⊕ Bytes, SumR (fun _ => Block) H q := fun κ => fun
      | .inl q => h κ (ins q.2 (κ (q.1, ())))
      | .inr s => h κ s
    have e : ∀ κ, ((gflat ef c).subst (patch' ins κ)).eval ω = (gflat ef c).eval (ω' κ) := fun κ =>
      eval_subst_of _ _ _ (by
        rintro (q | s) <;> simp only [patch', patch, ω', h] <;> split_ifs <;> exact eval_ask _ _) _
    have := (hides hp hf μ (fun κ => both' (ω' κ)) (both' ω)
      (fun κ i x => Sum.elim (fun _ => ∃ q : J × Rest, x = .inl (ins q.2 (κ (q.1, ()))))
        (fun q => ∃ q' : J × Rest, q' ≠ q ∧ ins q'.2 (κ (q'.1, ())) = ins q.2 (κ (q.1, ()))) i)
      (p := Fintype.card J * lam) (w := wI ef) (T := T + N) (c := c.subst toI') ?_ ?_
      (fun _ => .inr le_rfl) ?_ fun _ => E).1
    · simp only [ex_const] at this
      rw [← run_toI', Pr_map, Comp.eval, pr_bind_ex]
      simp only [e, ← run_toI', Pr_map]
      exact hk _ _ this (ex_le_of_le _ fun _ _ => Pr_le_one _ _) (Pr_le_one _ _)
    · rintro κ (φ | q) (s | p) hh
      · exact dif_neg fun ⟨q, e⟩ => hh ⟨q, by rw [e]⟩
      · rfl
      · have h0 : ∃ q' : J × Rest, ins q'.2 (κ (q'.1, ())) = ins q.2 (κ (q.1, ())) := ⟨q, rfl⟩
        refine (dif_pos h0).trans ?_
        rw [show h0.choose = q from not_not.1 fun e => hh ⟨_, e, h0.choose_spec⟩]; rfl
      · rfl
    · rintro (φ | ⟨j, r⟩) x
      · refine (Pr_mono _ (F := fun κ => ∃ j, ∃ r, x = .inl (ins r (κ (j, ())))) fun κ _ ⟨q, h⟩ =>
          ⟨q.1, q.2, h⟩).trans ((Pr_exists_le _ _).trans ?_)
        refine (Finset.sum_le_card_nsmul _ _ lam fun j _ => ?_).trans_eq (by simp)
        refine pr_cell' (j, ()) _ fun κ => ?_
        rcases x with s | p
        · exact (Pr_mono _ fun a _ ⟨r, e⟩ => ⟨r, by simpa using e.symm⟩).trans (h1 s)
        · rw [pr_eq_zero fun a _ ⟨r, e⟩ => by simp at e]; exact zero_le
      · refine (Pr_mono _ (F := fun κ => ∃ j', ∃ r', (j', r') ≠ (j, r) ∧
          ins r' (κ (j', ())) = ins r (κ (j, ()))) fun κ _ ⟨q, h⟩ => ⟨q.1, q.2, h⟩).trans
          ((Pr_exists_le _ _).trans ?_)
        refine (Finset.sum_le_card_nsmul _ _ lam fun j' _ => ?_).trans_eq (by simp)
        refine pr_cell' (j', ()) _ fun κ => ?_
        by_cases e : j' = j
        · subst e
          exact (Pr_mono _ fun a _ ⟨r', e, e'⟩ => ⟨r', by simpa using e, by simpa using e'⟩).trans (h2 r)
        · refine (Pr_mono _ fun a _ ⟨r', _, e'⟩ => ⟨r', ?_⟩).trans (h1 (ins r (κ (j, ()))))
          rwa [Function.update_self, Function.update_of_ne (by simpa using Ne.symm e)] at e'
    · exact Cost.subst (by rintro (g | e | s) <;> exact (Cost.ask (R := IAns ef) _).mono (by simp)) (hc.add hN)
  simpa using out_transfer (ι := Fin k) Finset.univ (A := fun _ => α) (d := fun _ => gflat ef c)
    (F := fun _ => E) (by simpa using key)

theorem keys_fin' [Fintype J] {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {c : GProg ef (J × Rest) (fun _ => Block) α} {T N : ℕ} (hc : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N) :
    Close (g (T + N) ((T + N : ℕ) * (Fintype.card J * lam)))
      (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) :=
  Close.of_le fun E => by simpa using keys_near h1 h2 hp hf (k := 1) hc hN (fun _ _ h a b => by simpa using hf.add h a b) E

theorem keys_flat' {f g} (hp : ef.Peeks f) (hf : Concave f g)
    {c : GProg ef (J × Rest) (fun _ => Block) α} {T N : ℕ} (hc : c.Cost (wG ef) T)
    (hN : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N) :
    Close (g (T + N) ((T + N : ℕ) * ((N + 1) * lam)))
      (out (unif _) (Prod.fst <$> (gflat ef c).sim (onG (kf ins)) ()) []) (out (unif _) (gflat ef c) []) :=
  keys_flat_of (Ψ := Close _) (fun _ h h' => by simpa using keys_fin' h1 h2 hp hf h h') hc hN
end
end Sylvanite.Pw
