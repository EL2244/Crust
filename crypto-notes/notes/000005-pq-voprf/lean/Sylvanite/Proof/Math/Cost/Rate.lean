import Sylvanite.Proof.Math.Cost.RateCode
/-! The loop of attempts of the reduction on strings. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge
open Sylvanite.Comp hiding pure
open Privacy
variable {S : Suite} {Z : Seeding S} {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}
  {c : List Word → Str Bool} {c₀ : ℕ} {X : Type} {RX : X → Type}

theorem run_draw (G : ∀ x : X, RX x) (n : ℕ) (t : Tabs) :
    (draw n : Upper X RX (List Word)).run (semG G) t = (Sampler.words n).dist.map (·, t) := by
  induction n with
  | zero => simp [draw, Sampler.words, Sampler.dist, PMF.pure_map]
  | succ n ih =>
    simp [draw, op, semG, sem, Sampler.words, Sampler.dist, Sampler.dist_bind, ih, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def]
    rfl

/-- The handler of an attempt on the private and the shared table. -/
noncomputable abbrev both (Y : Parts S) := compose (inner Y) (ro (unif (RB Bytes Block)))

theorem run_route {α} (G : ∀ x : X, RX x) (d : Str α) (L sv P : Table) :
    (route Y d : Upper X RX α).run (semG G) ⟨L, sv, P⟩ =
      (d.run (both Y) (P, L)).map fun o => (o.1, ⟨o.2.2, sv, o.2.1⟩) := by
  rw [route, run_subst]
  refine (run_proj (fun s : Table × Table => (⟨s.2, sv, s.1⟩ : Tabs)) (fun b s => ?_) d (P, L)).symm
  unfold both compose inner
  split <;> simp [op, semG, sem, PMF.map_comp, Function.comp_def]

theorem tries_succ (G : ∀ x : X, RX x) (k : Upper X RX Bool) (n : ℕ) (L sv P : Table) :
    Upper.out G (tries Y c k (n + 1)) ⟨L, sv, P⟩ true =
      Ex (Sampler.words num(digestWords)).dist fun ws => Ex ((c ws).run (both Y) ([], L)) fun o =>
        if o.1 then Upper.out G k ⟨L, L, o.2.1⟩ true
        else Upper.out G (tries Y c k n) ⟨o.2.2, L, o.2.1⟩ true := by
  simp only [tries, Upper.out_bind, op, run_ask, semG, sem, PMF.pure_bind, run_draw, run_route,
    PMF.bind_map, bind_apply_ex, Function.comp_def]
  congr 1; funext ws; congr 1; funext ⟨b, s⟩
  cases b
  · rfl
  · simp only [if_true, Upper.out_bind, run_ask, semG, sem, PMF.pure_bind]

theorem both_inv {α} {d : Str α} (hd : d.QBound c₀) {P L : Table} (hL : Shared Y L) :
    ∀ o ∈ (d.run (both Y) (P, L)).support, Shared Y o.2.2 ∧ o.2.2.length ≤ L.length + c₀ := by
  have step : ∀ b (s : Table × Table), ∀ o ∈ (both Y b s).support,
      o.2.2 = s.2 ∨ Y.shared b = true ∧ o.2.2 = ⟨b, o.1⟩ :: s.2 := by
    intro b s o ho
    unfold both compose inner at ho
    split at ho
    · simp only [run_map, run_ask, PMF.map_comp, PMF.support_map] at ho
      obtain ⟨x, hx, rfl⟩ := ho
      rcases mem_support_ro _ hx with ⟨-, e⟩ | ⟨-, -, e⟩
      exacts [.inl e, .inr ⟨‹_›, e⟩]
    · simp only [run_coin, PMF.map_comp, PMF.support_map] at ho
      obtain ⟨x, -, rfl⟩ := ho
      exact .inl rfl
  intro o ho
  refine ⟨run_inv _ (fun s : Table × Table => Shared Y s.2) (fun b s hs o ho => ?_) d _ hL o ho,
    Cost.run_measure (fun s : Table × Table => s.2.length) (fun b s o ho => ?_) hd _ o ho⟩
  · rcases step b s o ho with e | ⟨h, e⟩ <;> rw [e]
    · exact hs
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h, hs x hx]
  · rcases step b s o ho with e | ⟨h, e⟩ <;> simp [e]

theorem rateIdeal (hc : ∀ ws, (c ws).QBound c₀) {T₀ : ℕ} (h₀ : S.P.keyTries * c₀ ≤ T₀) :
    RateIdeal Y c T₀ := by
  intro I ν k G y h
  have : ∀ n L sv P, Shared Y L → L.length + n * c₀ ≤ T₀ →
      (Ex ν fun i => outU (tries Y c k n) (G i) ⟨L, sv, P⟩ true) ≤ y := by
    intro n
    induction n with
    | zero => intro L sv P _ _; simp [tries, Upper.out, PMF.pure_map, ex_const]
    | succ n ih =>
      intro L sv P hL hT
      simp only [outU, tries_succ]
      rw [ex_swap]
      refine ex_le_of_le _ fun ws _ => ?_
      rw [ex_swap]
      refine ex_le_of_le _ fun ⟨b, s⟩ ho => ?_
      obtain ⟨h1, h2⟩ := both_inv (hc ws) hL _ ho
      rw [add_mul] at hT
      cases b
      · exact ih _ _ _ h1 (by dsimp only at h2 ⊢; omega)
      · exact h L _ _ hL (by omega)
  exact this _ [] [] [] (by simp [Shared]) (by simpa using h₀)

/-- A public program depends on the shared table only. -/
theorem Public.out {α} {k : U S α} (hk : Public k) (G) (L sv P sv' P' : Table) :
    outU k G ⟨L, sv, P⟩ = outU k G ⟨L, sv', P'⟩ := by
  induction k generalizing L sv sv' with
  | pure a => simp [Upper.out, PMF.pure_map]
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hk.of_query
    have ih := fun r => ih r (by simpa [Public] using h2 r)
    simp only [outU, Upper.out] at ih
    rcases q with (_ | _ | b | b | ⟨b, v⟩ | _ | _) | x <;>
      simp only [outU, Upper.out, run_query, semG, sem, PMF.pure_bind, PMF.bind_map, PMF.map_bind,
        Function.comp_def] <;> first
      | exact ih ..
      | (congr 1; funext o; exact ih ..)
      | simp at h1
  | sample p k ih =>
    simp only [outU, Upper.out, run_sample, PMF.map_bind] at ih ⊢
    congr 1; funext b; exact ih b (hk.of_sample b) ..

theorem Public.plain {α} {k : U S α} (hk : Public k) : Upper.Plain k :=
  hk.mono_weight (by rintro ((_ | _ | _ | _ | _ | _ | _) | _) <;> simp [wMark])

theorem ex_att (L : Table) (f : Bool × Table → ℝ≥0∞) :
    Ex ((att Y c).run (ro (unif _)) L) f = Ex (Sampler.words num(digestWords)).dist fun ws =>
      Ex ((c ws).run (both Y) ([], L)) fun o => f (o.1, o.2.2) := by
  simp only [att, coin_bind, run_sample, ex_bind, run_map, run_sim, ex_map]

/-- Do `j` runs in a row fail? -/
def failsB (p : Str Bool) : ℕ → Str Bool
  | 0 => pure true
  | j + 1 => p >>= fun b => if b then pure false else failsB p j

theorem strs_fails (j : ℕ) : strs β (fails S j) = failsB (strs β (attemptOk S)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [strs, lift, fails, failsB, subst_bind] at ih ⊢
    congr 1; funext b; cases b; exacts [ih, rfl]

theorem failsB_close {p p' : Str Bool} {ε} {H} (h : Close ε (p.eval H) (p'.eval H)) (j : ℕ) :
    Close (j * ε) ((failsB p j).eval H) ((failsB p' j).eval H) := by
  induction j with
  | zero => exact .refl _ _
  | succ j ih =>
    simp only [failsB, eval_bind]
    refine (h.bind (δ := j * ε) fun b => ?_).mono (by push_cast; rw [add_mul, one_mul, add_comm])
    cases b; exacts [ih, .refl _ _]

theorem outF_bind {α γ} (G : ∀ x : X, RX x) (U : Upper X RX α) (k : α → Upper X RX γ) (H) :
    Upper.outF G (U >>= k) H = (U.run (semF G) H).bind fun o => (k o.1).outF G o.2 := by
  simp [Upper.outF, PMF.map_bind]

variable {sd a₀ Dcl Dpk} {ε a : ℝ≥0∞} {T₀ : ℕ}

theorem rateReal (hc : CodeLaw β c sd a₀ c₀) (hF : Fits β Y) (hZ : Z.Faithful Dcl Dpk ε)
    (hP : LowerPlain β Y) (h₀ : S.P.keyTries * c₀ ≤ T₀) (ha : S.KeyRate T₀ a) :
    RateReal β Y c a (S.P.keyTries * (S.P.keyTries + 1) * ε) := by
  intro k hk G
  set n := S.P.keyTries
  let W : Table → ℝ≥0∞ := fun L => outU k G ⟨L, [], []⟩ true
  let F : ℕ → Table → ℝ≥0∞ := fun j L =>
    Ex ((failsB (att Y c) j).run (ro (unif _)) L) fun o => if o.1 then W o.2 else 0
  have a1 : a ≤ 1 := (ha _ (leftover_nil _)).trans (Pr_le_one _ _)
  have rate : ∀ L, Shared Y L → L.length ≤ T₀ → a ≤ out (unif _) (att Y c) L true + ε := by
    intro L hL hT
    obtain ⟨μ, h1, h2⟩ := hP L hL
    have h3 : a ≤ out (unif _) (strs β (attemptOk S)) L true := by
      rw [h2 _ keyOnly_attemptOk, bind_apply_ex, ← ex_const μ a]
      exact ex_mono _ fun T hT' => outS_attemptOk T ▸ ha T ((h1 T hT').mono hT)
    refine h3.trans ?_
    simpa [pr_true_eq] using Final.out_le_add (unif (RB Bytes Block)) (c := strs β (attemptOk S))
      (c' := att Y c) (c'' := .pure ()) (E := (· = true)) (E' := (· = true))
      (E'' := fun _ => False) (L := L) (ε := ε) fun H _ => by
        simpa [pr_true_eq] using (att_close hc hF hZ (L.overlay H) (· = true)).2
  have loop : ∀ m L sv P, Shared Y L → L.length + m * c₀ ≤ T₀ →
      a * ∑ j ∈ Finset.range m, F j L ≤ outU (tries Y c k m) G ⟨L, sv, P⟩ true + m * ε := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro L sv P hL hT
      rw [add_mul] at hT
      have e : ∀ j, F (j + 1) L = Ex ((att Y c).run (ro (unif _)) L) fun o =>
          if o.1 then 0 else F j o.2 := fun j => by
        simp only [F, failsB, run_bind, ex_bind]
        congr 1; funext ⟨b, L'⟩; cases b <;> simp [ex_pure]
      have e0 : F 0 L = W L := by simp [F, failsB, ex_pure]
      rw [Finset.sum_range_succ', add_comm, mul_add, e0]
      simp only [e, sum_ex_range, const_mul_ex]
      calc _ ≤ (out (unif _) (att Y c) L true * W L + ε) + Ex ((att Y c).run (ro (unif _)) L) fun o =>
            if o.1 then 0 else a * ∑ j ∈ Finset.range m, F j o.2 := by
            refine add_le_add ?_ (le_of_eq ?_)
            · grw [rate L hL (by omega), add_mul]
              gcongr
              exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
            · congr 1; funext ⟨b, L'⟩; cases b <;> simp
        _ = (Ex ((att Y c).run (ro (unif _)) L) fun o =>
            if o.1 then W L else a * ∑ j ∈ Finset.range m, F j o.2) + ε := by
            rw [ex_ite _ (W L) fun L => a * ∑ j ∈ Finset.range m, F j L, out, add_right_comm]
        _ ≤ (outU (tries Y c k (m + 1)) G ⟨L, sv, P⟩ true + m * ε) + ε := by
            gcongr
            rw [ex_att, outU, tries_succ]
            refine ex_le_add _ fun ws _ => ex_le_add _ fun ⟨b, s⟩ ho => ?_
            obtain ⟨h1, h2⟩ := both_inv (hc.bound ws) hL _ ho
            cases b
            · exact ih _ _ _ h1 (by dsimp only at h2 ⊢; omega)
            · exact le_add_right (DFunLike.congr_fun (hk.out ..) _).le
        _ = _ := by push_cast; ring
  have pl : ∀ p : Str Bool, Upper.Plain (onPub p >>= fun b => if b then k else pure false) :=
    fun p => Cost.bind' (plain_onPub p) (fun b => by cases b; exacts [.pure _ _, hk.plain]) le_rfl
  have spec : ∀ j ∈ Finset.range n,
      outU (onPub (strs β (fails S j)) >>= fun b => if b then k else pure false) G {} true
        ≤ F j [] + n * ε := by
    intro j hj
    have h1 := Upper.close G (pl (strs β (fails S j))) (pl (failsB (att Y c) j)) (ε := j * ε)
      (fun H => by
        simp only [outF_bind, runF_onPub, PMF.bind_map, strs_fails]
        exact (failsB_close (att_close hc hF hZ _).symm j).bind_same _) {}
    have h2 := (h1 (· = true)).1
    rw [pr_true_eq, pr_true_eq] at h2
    refine h2.trans (add_le_add (le_of_eq ?_) ?_)
    · rw [Upper.out_bind, run_onPub, PMF.bind_map, bind_apply_ex]
      congr 1; funext ⟨b, L⟩
      cases b
      · simp [Upper.out, PMF.pure_map]
      · rfl
    · gcongr; exact (Finset.mem_range.1 hj).le
  calc _ ≤ a * ∑ j ∈ Finset.range n, (F j [] + n * ε) := by gcongr with j hj; exact spec j hj
    _ ≤ a * ∑ j ∈ Finset.range n, F j [] + 1 * (n * (n * ε)) := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
    _ ≤ _ := by
        grw [loop n [] [] [] (by simp [Shared]) (by simpa using h₀)]
        exact le_of_eq (by ring)

end Sylvanite.Cost
