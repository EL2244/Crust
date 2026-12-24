import RangeKeys.Proof.GuessStep
import Common.Tools.Encoding
/-! # The last hop: a forgery in one session wins the game of one signer -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {g : Cells G} {a : Rho × Mat} {τ : Fin G.U} {E : Fin G.f ↪ Party G} {n : ℕ}
  {s : State G} {u : Shown G} {T T' : Vecs G} {st : Signs G}

theorem only_lowH (p : P α) : Only Still (p.via (lowH (G := G))) := only_via (only_true p) fun _ _ => only_call trivial
/-- One move, with the calls below met by the reduction. -/
def moveBy (E : Fin G.f ↪ Party G) (a : Rho × Mat) (k : Pairs G) (τ : Option (Fin G.U)) :=
  meetAll (R' := ShortLived.Move.Reply) lowH (fun A x u => simulated E A τ x u) a.2 k
theorem host_after (hG : G.Fit E n) (k : Pairs G) (h : Rel g a τ s u T st T') (x : Move G) :
    After g a τ ((host a x s).serve (moveBy E a k none)) ((host a x s).serve (moveBy E a k (some τ))) u T st T' := by
  have need {β : Type} (p : Step G β) (τ') : (p.via fun y => call (Sum.inl y)).serve (moveBy E a k τ') = run a E τ' p := by
    funext u; rw [serve_via]; simp only [serve_call]; rfl
  have one (y : Need G) (hy : Quiet y) : After g a τ (((·, s) <$> call (Sum.inl y) : Prog _ (Below G) _).serve (moveBy E a k none))
      (((·, s) <$> call (Sum.inl y) : Prog _ (Below G) _).serve (moveBy E a k (some τ))) u T st T' := by
    have := steps_quiet (E := E) (f := fun r => pure (r, s)) (only_call hy) (noDraw_call y) (steps_pure _ h)
    rwa [Steps, ← need, ← need] at this
  cases x with
  | hash x => exact one (.hash x) trivial
  | commit e op => exact one (.commit e op) trivial
  | ask κ l x =>
    simp only [host]; split
    · exact Coupled.pure ⟨rfl, h⟩
    · rw [need, need]; exact act_steps hG h ‹_› x
  | sign i m =>
    simp only [host]; split
    · unfold After
      simp only [serve_map, serve_call, moveBy, meetAll, lawWith_map, law_still g (fun _ _ x => evL_still g x _) (only_lowH _),
        law_still g (fun _ _ x => evR_still g a x _) (only_lowH _), PMF.map_comp]
      exact coupled_same _ fun _ => Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h⟩
theorem serve_after (hG : G.Fit E n) (k : Pairs G) (p : Prog (Move G) Move.Reply α) (h : Rel g a τ s u T st T') :
    After g a τ ((p.serve (host a) s).serve (moveBy E a k none)) ((p.serve (host a) s).serve (moveBy E a k (some τ))) u T st T' := by
  induction p generalizing s u T st T' with
  | ret x => exact Coupled.pure ⟨rfl, h⟩
  | draw l f ih => exact coupled_same l fun b => ih b h
  | ask x f ih =>
    unfold After
    rw [Prog.serve, Law.serve_bind, Law.serve_bind, lawWith_bind, lawWith_bind]
    refine coupled_seq (host_after hG k h x) fun r r' c => ?_
    rw [← c.1]; exact ih _ c.2
theorem rel_start : Rel g a τ .empty (fun _ => none) (fun _ => none) (start G) fun _ => none :=
  ⟨inv_empty, fun _ => .inl rfl, fun _ h => (h.elim (· rfl) (· rfl)).elim, fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim,
    fun h => (h rfl).elim, fun _ _ _ _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
theorem body_both (hG : G.Fit E n) (𝒜 : Adversary G) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel g a τ r.1.2.1.2 r.1.2.2 r.2 r'.2.1 r'.2.2) 1 0
      (lawWith (evL g) (simRun E none 𝒜 a) fun _ => none) (lawWith (evR g a) (simRun E (some τ) 𝒜 a) (start G, fun _ => none)) := by
  have ks : Only Still (each G.N fun _ => G.Γ.keygen.via (lowH (G := G))) := only_each fun _ => only_lowH _
  simp only [simRun, middle, lawWith_seq, lawWith_map, law_still g (fun _ _ x => evL_still g x _) ks,
    law_still g (fun _ _ x => evR_still g a x _) ks, PMF.bind_map]
  refine coupled_same _ fun k => Coupled.map (coupled_weaken (serve_after hG k _ rel_start) fun r r' c => ⟨?_, c.2⟩)
  rw [c.1]

/-! ## The end of the run -/
theorem noDraw_mapM {ι : Type} {f : ι → P α} (h : ∀ i, NoDraw (f i)) (l : List ι) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_digest (k m) : NoDraw (digest call k m : P _) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_recompute (k m σ) : NoDraw (recompute call k m σ : P _) :=
  noDraw_bind (noDraw_digest k m) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem noDraw_accepts (k m σ) : NoDraw (accepts call 55 k m σ : P _) :=
  noDraw_bind (noDraw_bind (noDraw_recompute k m σ) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) fun _ => trivial
theorem noDraw_points (k m l) : NoDraw (points call k m l) := noDraw_mapM (fun σ => noDraw_map _ (noDraw_recompute k m σ)) l
/-- `Core`, for a key of session `τ`. -/
def CoreAt (τ : Fin G.U) (r : (Rho × Mat) × Forgery G × Facts × State G) : Prop :=
  r.2.2.1.ok ∧ r.2.2.1.ws.Nodup ∧ ∃ l t, (r.2.2.2.proc τ l).t = some t ∧ (PK.of r.1 t).encode = r.2.1.pk.encode ∧
    #{y ∈ r.2.2.2.heldAt r.1 r.2.1.pk r.2.2.1.mu | y.1 = τ} < r.2.1.sigs.length
theorem end_le (h : Rel g a τ s u T st T') (pub : Keys G) (f : Forgery G) :
    mean (fixed (gH g) (facts a pub f)) (fun x => ind (CoreAt τ (a, f, x, s))) ≤
      mean (fixed (gH g) (winsWith G.signer call a (f.msg, f.sigs) st.t st.sessions)) ind := by
  have acc (k) := fixed_eval (gH g) (noDraw_mapM (noDraw_accepts k f.msg) f.sigs)
  have pts (k) := fixed_eval (gH g) (noDraw_points k f.msg f.sigs)
  have dg (k) := fixed_eval (gH g) (noDraw_digest k f.msg)
  simp only [facts, passes, Hop.fixed_bind, acc, pts, dg, Hop.fixed_pure, PMF.pure_bind, mean_bind, mean_pure]
  refine mean_le _ fun card _ => ?_
  refine (Classical.em _).elim (fun c => ?_) fun c => (ind_neg c).le.trans zero_le
  obtain ⟨⟨-, c1, -, c2⟩, c3, l, t, c5, c6, c4⟩ := c
  obtain ⟨e1, e2⟩ := PK.encode_inj c6
  have pk : PK.of a t = f.pk := by
    have e3 := c1 e1.symm
    cases hf : f.pk; rw [hf] at e1 e2 e3; simp only [PK.of] at e1 e2 e3 ⊢; rw [e1, e2, e3]
  refine (ind_le_one _).trans (le_of_eq ?_)
  rw [h.t l t c5]
  simp only [winsWith, pk, Hop.fixed_bind, acc, pts, dg, Hop.fixed_pure, PMF.pure_bind, mean_pure]
  refine (ind_pos ⟨c2, c3, lt_of_le_of_lt ?_ c4⟩).symm
  refine card_le_card_of_injOn (τ, ·) (fun k hk => ?_) fun _ _ _ _ e => congrArg Prod.snd e
  obtain ⟨hk, e, he, hm⟩ := mem_filter.1 hk
  obtain ⟨π, x, y, z⟩ := h.slotted k (by simp [Option.mem_def.1 he])
  obtain ⟨-, l', r, _, hr, -, b⟩ := h.slot π k x y z
  obtain ⟨t', ht⟩ := Option.ne_none_iff_exists'.1 ((h.inv.proc τ l').req k (by simp [hr.2.1])).1
  obtain rfl : t' = t := Option.some.inj ((h.t l' t' ht).symm.trans (h.t l t c5))
  have em := congrArg Session.mu (Option.some.inj ((Option.mem_def.1 he).symm.trans b))
  exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hk⟩, l', π, r, t', hr, em.symm.trans hm, ht, c6⟩, rfl⟩
theorem one_le (hG : G.Fit E n) (𝒜 : Adversary G) (τ : Fin G.U) :
    mean (lazy (Cell.law G) (leftRun E 𝒜) fun _ => none) (fun r => ind (CoreAt τ r)) ≤
      mean (lazy (Cell.law G) (rightRun E τ 𝒜) fun _ => none) ind := by
  refine lazy_le_of_cells fun g => ?_
  simp only [leftRun, rightRun, mean_lawWith_sample_seq]
  refine mean_mono _ fun a _ => ?_
  simp only [mean_lawWith_seq, lawWith_via, mean_lawWith_serve, cells_onH, mean_map, mean_lawWith_pure]
  have := body_both (g := g) (a := a) (τ := τ) hG 𝒜
    (fun r => mean (fixed (gH g) (facts a r.1.1 r.1.2.1.1)) fun x => ind (CoreAt τ (a, r.1.2.1.1, x, r.1.2.1.2)))
    (fun r => mean (fixed (gH g) (winsWith G.signer call a (r.1.2.1.1.msg, r.1.2.1.1.sigs) r.2.1.t r.2.1.sessions)) ind)
    (fun _ => mean_ind_le_one _ _) fun r r' c => c.1 ▸ end_le c.2 _ _
  rw [one_mul, add_zero] at this
  exact this
theorem guesses : Guesses := fun G E n hG 𝒜 => by
  rw [left_eq]
  simp only [right_eq]
  rw [← ENNReal.toReal_sum fun _ _ => mean_ne_top _ ind_le_one]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ne_top _ ind_le_one) ?_
  refine le_trans (mean_ind_mono _ fun r _ c => ?_) ((mean_ind_exists_le univ _ CoreAt).trans
    (sum_le_sum fun τ _ => one_le hG 𝒜 τ))
  obtain ⟨κ, c'⟩ := c.2.2
  exact ⟨κ, mem_univ _, c.1, c.2.1, c'⟩
end RangeKeys
