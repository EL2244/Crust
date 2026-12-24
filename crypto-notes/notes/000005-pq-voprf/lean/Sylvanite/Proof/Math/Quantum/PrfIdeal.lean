import Sylvanite.Proof.Math.Quantum.PrfIdealCall
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Final.SlimCost
import Sylvanite.Proof.Math.Quantum.O2hLaw
/-! Game R4, and its bound by the ideal world of the simulator. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (X : QExtractor C N u) (V : Par C N u) {M : Reg (TQ C N)} {α : Type}
  (A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α)

/-- The keys that `V` makes. -/
noncomputable def keysV : ℕ → Comp (Q₂ C N) (R₂ C N) (List (Made C N))
  | 0 => pure []
  | n + 1 => do let ks ← keysV n; let k ← V.make ks; pure (ks ++ [k])

/-- Game R4 on the functions `H` and `Z`; a failed read counts as zero. -/
noncomputable def at4 (ks : List (Made C N)) (g : α × X.τ → ℝ≥0∞) (Z : Outs (C.suite N) u)
    (H : ∀ q, R₂ C N q) : ℝ≥0∞ :=
  Ex (run4 (keysOf (sks u V.d ks)) (V.sy ks) V.Pt Z H (advB T X V.d A₁ ks (secs u ks)))
    fun o => if o.1.2.2.ok then g o.1.1 else 0

noncomputable def ans4 (Z : Outs (C.suite N) u) : ∀ y : Y (C.suite N) u (QR C N),
    Comp (Q₂ C N) (R₂ C N) (RY (C.suite N) u (RR C N) y)
  | .inl (.inl q) => ask q
  | .inl (.inr p) => pure (some (Z p))
  | .inr p => pure (Z p)

noncomputable def prog4Z (ks : List (Made C N)) (Z : Outs (C.suite N) u) :
    Comp (Q₂ C N) (R₂ C N) ((α × X.τ) × St (C.suite N) u × SS (C.suite N) u (RR C N)) :=
    (den (fun q => ask (R := RY (C.suite N) u (RR C N)) (.inl q))
      ((advB T X V.d A₁ ks (secs u ks)).sim (Y4 T X V M ks).step ({}, {}))).subst (ans4 Z)

noncomputable def prog4 (ks : List (Made C N)) :
    Comp (Q₂ C N) (R₂ C N) ((α × X.τ) × St (C.suite N) u × SS (C.suite N) u (RR C N)) :=
  coin (PMF.uniformOfFintype (Outs (C.suite N) u)) >>= prog4Z T X V A₁ ks

/-- The value of game R4 with outputs `Z`, from the table `L`. -/
noncomputable def val4Z (ks : List (Made C N)) (g : α × X.τ → ℝ≥0∞) (Z : Outs (C.suite N) u)
    (L : Log (Q₂ C N) (R₂ C N)) : ℝ≥0∞ :=
  Ex (Sylvanite.out (unif (R₂ C N)) (prog4Z T X V A₁ ks Z) L) fun o => if o.2.2.ok then g o.1 else 0

/-- The value of game R4 from the table `L`. -/
noncomputable def val4 (ks : List (Made C N)) (g : α × X.τ → ℝ≥0∞) (L : Log (Q₂ C N) (R₂ C N)) :
    ℝ≥0∞ :=
  Ex (Sylvanite.out (unif (R₂ C N)) (prog4 T X V A₁ ks) L) fun o => if o.2.2.ok then g o.1 else 0

variable {T X V A₁}

theorem eval_prog4Z (ks g Z H) : Ex ((prog4Z T X V A₁ ks Z).eval H)
    (fun o => if o.2.2.ok then g o.1 else 0) = at4 T X V A₁ ks g Z H := by
  simp only [prog4Z, at4]
  erw [eval_subst_of (H := ans Z H) _ _ (by rintro ((q | p) | p) <;> simp [ans4, ans, joinH]),
    eval_eq_run', run_den (H := fun _ => joinH H (some ∘ Z)) (by intro q s; simp [ans]), ex_map, ex_map]
  rfl

theorem eval_prog4 (ks g H) : Ex ((prog4 T X V A₁ ks).eval H) (fun o => if o.2.2.ok then g o.1 else 0) =
    Ex (PMF.uniformOfFintype _) fun Z => at4 T X V A₁ ks g Z H := by
  simp only [prog4, eval_bind, eval_coin, ex_bind, eval_prog4Z]

theorem mean_at4 (ks) {g : α × X.τ → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (Z L) :
    Mean (fun H => at4 T X V A₁ ks g Z (L.overlay H)) (val4Z T X V A₁ ks g Z L) :=
  (mean_out _ (fun o => by split_ifs; exacts [hg _, zero_le]) L).congr fun _ => eval_prog4Z ..

theorem val4_eq (ks g L) : val4 T X V A₁ ks g L =
    Ex (PMF.uniformOfFintype _) fun Z => val4Z T X V A₁ ks g Z L := by
  simp only [val4, val4Z, prog4, Sylvanite.out, run_bind, run_coin, PMF.bind_map, PMF.map_bind, ex_bind,
    Function.comp_def]

theorem prfSim_steady (hX : X.Physical) : (prfSim T X V M hX).Steady := by
  have r : ∀ {β} (s : State T X) (c : PV T M (OW C N) β), (s.run V c).Ends fun o => o.2.cs = s.cs :=
    fun s c => Ends.bind' _ fun _ => .pure _ rfl
  rintro (q | q) s hq
  · exact (r s _).bind fun _ h => .pure _ h
  cases q with
  | key =>
    refine Ends.bind' _ fun k => ?_
    unfold State.push
    dsimp only
    split_ifs
    · exact .sample _ _ fun _ => .pure _ rfl
    · exact .pure _ rfl
  | corrupt i => exact (hq i rfl).elim
  | upkeep => exact r s _
  | accept => exact (r s _).bind fun _ h => .pure _ h
  | respond =>
    show Ends _ (Option.elim _ _ _)
    cases s.acc; exacts [.pure _ rfl, (r s _).bind fun _ h => .pure _ h]
  | permit i t len =>
    show Ends _ (Option.elim _ _ _)
    cases pos u s.ks i; · exact .pure _ rfl
    cases partialInv T.W.tag t; · exact .pure _ rfl
    dsimp only [Option.elim]; split_ifs; exacts [.pure _ rfl, Ends.bind' _ fun _ => .pure _ rfl]
  | _ => exact .pure _ rfl

/-- The state of the R4 simulator once the listed keys are corrupt. -/
abbrev start4 (l : List (Fin u)) : St (C.suite N) u × SS (C.suite N) u (RR C N) := ({ cor := l }, {})

theorem sim_corruptAll {M : Reg (Q₂ C N)} {K G Pt} (l c : List (Fin u)) :
    (corruptAll (M := M) l).sim (sim4 K G M Pt).step (start4 c) = .pure ((), start4 (l.reverse ++ c)) := by
  induction l generalizing c with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (j :: c)

theorem at4_eq (ks g Z zo H) : at4 T X V A₁ ks g (mixZ ks Z zo) H =
    Ex (Comp.run (stepL (T := T) V ks Z zo H) (A₁ (shown ks))
      (([], []), (X.init, start4 (failed u ks).reverse), (reg₂ u _).init))
      fun o => if o.2.2.1.2.2.ok then g (o.1, o.2.2.1.1) else 0 := by
  have e : (advB T X V.d A₁ ks (secs u ks)).sim (Y4 T X V M ks).step (start4 []) =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> mid T X V ks (Comp.subst (trans T (pos u ks) (pubs V.d ks)
        (secs u ks) id) (advV T (A₁ (shown ks)))) (X.init, start4 (failed u ks).reverse) := by
    unfold advB mid
    erw [sim_bind, sim_corruptAll, List.append_nil]
    simp only [map_def, bind_assoc', pure_bind']
    exact (Comp.bind_pure' _).symm
  unfold at4 run4
  erw [e, trans_advV, mid_map, mid_sim, run_map, run_map, run_map, run_sim, ex_map, ex_map, ex_map, ex_map]
  refine Eq.trans ?_ (congrArg (Ex · _) (run_map_state' (h' := stepL V ks Z zo H)
    (h := compose (fun x (s : Tabs T × Back X) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      mid T X V ks (pre T V ks (secs u ks) x s.1) s.2) (h4 (mixZ ks Z zo) H _))
    (fun s : (Tabs T × Back X) × KetT T X M × Unit => (s.1.1, s.1.2, s.2.1)) (fun x s => ?_) _
    ((([], []), X.init, start4 (failed u ks).reverse), (reg₂ u _).init, ())))
  · symm
    refine (ex_map _ _ _).trans ?_
    rfl
  · unfold compose stepL runL
    rw [run_map, PMF.map_comp, PMF.map_comp]; rfl

variable (hX : X.Physical) {dl cm : ℕ → ℕ → ℝ≥0∞} {Rel} (hS : X.Sound Rel dl cm)
  (hPt : ∀ p, V.Pt.grp p = (p.1, p.2.1)) (hA : ∀ m, Calls (A₁ m) Srv.wFat 0)

include hS hPt in
theorem run_inStep {ks Z zo H} {A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α} (hA : Calls A Srv.wFat 0)
    {s : SL T X M} {s'} (h : InStep ks Z zo s s') :
    Lift (fun o o' => o.2.2.1.2.2.ok = false ∨ o.1 = o'.1) 0
      (Comp.run (stepL V ks Z zo H) A s) (Comp.run (stepR V hX H) A s') := by
  refine (run_lift_bad (w := fun _ => 0) (ε := 0) (fun m s s' => m = 0 ∧ InStep ks Z zo s s')
    (fun s => s.2.1.2.2.ok = false) (fun _ => False) ?_ (by simp) ?_ (Cost.zero _) hA ⟨rfl, h⟩).mono
    (fun _ _ h => h.imp_right fun h => (h.resolve_left id).1) (by simp)
  · intro x s hs o ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    have : (mid T X V ks (pre T V ks (secs u ks) x s.1) s.2.1).Ends fun o => o.2.2 = s.2.1.2 :=
      (ends_dead hs).bind fun _ h => .pure _ h
    exact (congrArg (fun s : _ × SS (C.suite N) u (RR C N) => s.2.ok)
      (Ends.support this _ _ o ho')).trans hs
  · rintro x m ⟨tb, bk, ψ⟩ ⟨⟨b, ⟨σ, ψ'⟩, f⟩, L⟩ ⟨hm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hb⟩⟩ hok -
    have hok := Bool.of_not_eq_false hok
    obtain ⟨hx, rfl⟩ := Nat.add_eq_zero_iff.1 hm
    have : Goal (V := V) (Z := Z) (H := H) hX x σ ψ' b f := by
      rcases x with x | g
      · exact goal_hash hX hS hb x
      cases g with
      | corrupt => exact goal_corrupt hX hS hb hPt hok _
      | upkeep => exact goal_upkeep hX hS hb _
      | eval => exact goal_eval hX hS hb hPt hok _ _ _
      | value => exact goal_value hX hS hb hok _ _ _
      | _ => cases hx
    exact this.mono (fun _ _ h => .inr (.inr ⟨h.1, rfl, h.2⟩)) (by simp)

theorem runR_make {Z : Outs (C.suite N) u} {H b cs} (c : Comp (Q₂ C N) (R₂ C N) α) (ψ : KetT T X M) (f) :
    runR Z H b cs (c.subst fun q => ask₅ T (.inl q)) ψ f =
      (c.eval H).map fun a => (((a, ψ), f), tape T Z) := by
  induction c with
  | pure a => rw [eval_pure, PMF.pure_map]; rfl
  | sample p k ih =>
    refine (runR_bind b cs (coin p) _ ψ f).trans ?_
    unfold runR
    erw [runI_coin, PMF.bind_map, eval_sample, PMF.map_bind]
    exact congrArg _ (funext ih)
  | query q k ih =>
    refine (runR_bind b cs (ask₅ T (.inl q)) _ ψ f).trans ?_
    rw [runR_ask, PMF.pure_bind]
    exact ih _

variable (T X) in
/-- The simulator's state after the keys `ks`. -/
noncomputable def afterKeys (ks : List (Made C N)) : PMF (State T X) :=
  if ks.length = u ∧ failed u ks ≠ [] then (PMF.uniformOfFintype (Outs (C.suite N) u)).map fun zo =>
    { ks := ks, zo := zo, back := (X.init, start4 (failed u ks).reverse) }
  else PMF.pure { ks := ks, back := (X.init, start4 []) }

theorem keysV_length {H n ks} (h : ks ∈ ((keysV V n).eval H).support) : ks.length = n := by
  induction n generalizing ks with
  | zero => simpa [keysV] using h
  | succ n ih =>
    simp only [keysV, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨a, h1, b, -, h2⟩ := h
    simp at h2; simp [h2, ih h1]

theorem stepR_newKeys {Z : Outs (C.suite N) u} {H} (ψ : KetT T X M) {n} (hn : n ≤ u) :
    Comp.run (stepR V hX H) (Scheme.newKeys (M := qrom (TR C N) M) n)
      (({}, ({ back := (X.init, {}, {}) }, ψ), {}), tape T Z) =
    ((keysV V n).eval H).bind fun ks => (afterKeys T X ks).map fun σ =>
      (shown ks, ({ keys := n }, (σ, ψ), {}), tape T Z) := by
  induction n with
  | zero =>
    have : failed u ([] : List (Made C N)) ≠ [] → ¬ 0 = u := by rintro h rfl; exact h rfl
    simp only [keysV, pure_def, eval_pure, PMF.pure_bind, afterKeys]
    rw [if_neg fun h => this h.2 h.1, PMF.pure_map]; rfl
  | succ n ih =>
    erw [Scheme.newKeys, run_bind, ih (by omega), keysV]
    simp only [eval_bind, PMF.bind_bind]
    refine bind_congr_support _ fun ks hk => ?_
    have hl := keysV_length hk
    rw [afterKeys, if_neg fun h => by omega, PMF.pure_map, PMF.pure_bind]
    erw [run_map, run_ask, stepR_srv, Scheme.idealCallO, simStep_srv hX]
    simp only [simCall]
    erw [runR_bind, runR_make, PMF.bind_map]
    simp only [PMF.map_bind]
    refine (congrArg _ (PMF.map_bind _ _ _)).trans ((PMF.map_bind _ _ _).trans ?_)
    refine congrArg _ (funext fun k => ?_)
    simp only [Function.comp, pure_def, eval_pure, PMF.pure_bind, afterKeys, State.push, runI_map]
    split_ifs
    · erw [runI_map, runI_coin]
      simp only [PMF.map_comp, shown, List.map_append]
      refine (congrArg _ (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans ?_)
      rfl
    · erw [runI_pure]
      simp only [PMF.pure_map, shown, List.map_append]
      refine (congrArg _ (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans ?_)
      rfl

theorem ex_afterKeys {ks : List (Made C N)} (hl : ks.length = u) (F : Outs (C.suite N) u → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype _) F =
      Ex (PMF.uniformOfFintype _) fun Z => Ex (afterKeys T X ks) fun σ => F (mixZ ks Z σ.zo) := by
  unfold afterKeys
  split_ifs with h
  · simp only [ex_map]
    refine (Hidden.ex_piecewise (M := fun _ => (C.suite N).H.Out) {p | (key? ks p.1.1).isSome} F).trans ?_
    refine congrArg _ (funext fun Z => congrArg _ (funext fun zo => congrArg F (funext fun p => ?_)))
    simp [mixZ, Set.piecewise]
  · simp only [ex_pure]
    refine congrArg _ (funext fun Z => congrArg F (funext fun p => (if_pos ?_).symm))
    have := List.filter_eq_nil_iff.1 (not_not.1 fun e => h ⟨hl, e⟩) p.1 (List.mem_finRange _)
    simpa [Option.isSome_iff_ne_none] using this

include hS hPt hA

open Classical in
theorem tail_le (H : ∀ q, R₂ C N q) (E : α → Prop) (ks Z zo) :
    at4 T X V A₁ ks (fun o => if E o.1 then 1 else 0) (mixZ ks Z zo) H ≤
      Pr (Comp.run (stepR (T := T) V hX H) (A₁ (shown ks)) (({ keys := u },
        ({ ks := ks, zo := zo, back := (X.init, start4 (failed u ks).reverse) }, (reg₂ u _).init), {}),
        tape T Z)) fun o => E o.1 := by
  have h : InStep (T := T) (X := X) (M := M) ks Z zo
      (([], []), (X.init, start4 (failed u ks).reverse), (reg₂ u _).init) (({ keys := u },
        ({ ks := ks, zo := zo, back := (X.init, start4 (failed u ks).reverse) }, (reg₂ u _).init), {}),
        tape T Z) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj hm => ?_, fun _ h => (nomatch h), le_rfl,
      fun _ => Nat.zero_le _, fun _ _ _ h => nomatch h⟩
    have := (List.mem_filter.1 (List.mem_reverse.1 hj)).2
    simp [Option.isNone_iff_eq_none.1 this] at hm
  rw [at4_eq, pr_eq_ex]
  refine (run_inStep hX hS hPt (hA _) h _ _ (fun _ => ?_) fun a b h => ?_).trans_eq (add_zero _)
  · split_ifs <;> simp
  · rcases h with h | h
    · simp [h]
    · rw [← h]; split_ifs <;> simp

open Classical in
/-- On a fixed function `H`, the value of game R4 is at most the chance of `E` in the ideal world. -/
theorem ideal_at (H : ∀ q, R₂ C N q) (E : α → Prop) :
    (Ex ((keysV V u).eval H) fun ks => Ex (PMF.uniformOfFintype _) fun Z =>
      at4 T X V A₁ ks (fun o => if E o.1 then 1 else 0) Z H) ≤
    Ex (PMF.uniformOfFintype (Outs (C.suite N) u)) fun Z => Pr ((((tsch T).idealO (prfSim T X V M hX).simulator
      (Scheme.newKeys u >>= A₁))).run (fixFn (tsch T) H) (tape T Z)) fun o => E o.1.1 := by
  have e : ∀ Z : Outs (C.suite N) u, Pr ((((tsch T).idealO (prfSim T X V M hX).simulator
      (Scheme.newKeys u >>= A₁))).run (fixFn (tsch T) H) (tape T Z)) (fun o => E o.1.1) =
      Ex ((keysV V u).eval H) fun ks => Ex (afterKeys T X ks) fun σ => Pr (Comp.run (stepR V hX H)
        (A₁ (shown ks)) (({ keys := u }, (σ, (reg₂ u _).init), {}), tape T Z)) fun o => E o.1 := by
    intro Z
    unfold Scheme.idealO
    rw [run_sim, pr_eq_ex, ex_map]
    erw [run_bind, stepR_newKeys hX _ le_rfl, ex_bind, ex_bind]
    refine congrArg _ (funext fun ks => (ex_map _ _ _).trans ?_)
    simp only [pr_eq_ex]
    rfl
  simp only [e]
  refine le_of_le_of_eq ?_ (Hidden.ex_comm _ _ _)
  refine ex_mono _ fun ks hk => ?_
  rw [ex_afterKeys (T := T) (X := X) (keysV_length hk)]
  refine ex_mono _ fun Z _ => ex_mono _ fun σ hσ => ?_
  have : σ = { ks := ks, zo := σ.zo, back := (X.init, start4 (failed u ks).reverse) } := by
    unfold afterKeys at hσ
    split_ifs at hσ with h
    · obtain ⟨zo, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hσ; rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hσ
      rw [not_not.1 fun e => h ⟨keysV_length hk, e⟩]; rfl
  rw [this]
  exact tail_le hX hS hPt hA H E ks Z σ.zo

open Classical in
theorem ideal_ge_V (E : α → Prop) :
    (Ex ((keysV V u).run (ro (unif (R₂ C N))) []) fun o =>
      val4 T X V A₁ o.1 (fun o => if E o.1 then 1 else 0) o.2) ≤
    Pr ((tsch T).ideal (prfSim T X V M hX).simulator (Scheme.newKeys u >>= A₁)) E := by
  have one : ∀ a, (if E a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun a => by split_ifs <;> simp
  have m := mean_lazyFn (tsch T) (enc_inj T (u := u)) (d := encD) rfl ((tsch T).idealO
    (prfSim T X V M hX).simulator (Scheme.newKeys u >>= A₁)) (g := fun o => if E o.1 then 1 else 0)
    fun _ => one _
  have m' := mean_out (keysV V u >>= prog4 T X V A₁)
    (g := fun o => if o.2.2.ok then (if E o.1.1 then 1 else 0) else 0)
    (fun o => by split_ifs <;> simp) []
  have := m'.le_add m (ε := 0) fun H => by
    simp only [Log.overlay_nil, eval_bind, ex_bind, add_zero]
    refine le_trans (le_of_eq ?_) ((ideal_at (T := T) hX hS hPt hA H E).trans_eq ?_)
    · exact congrArg _ (funext fun ks => eval_prog4 ks (fun o => if E o.1 then 1 else 0) H)
    · simp only [pr_eq_ex]; rfl
  rw [add_zero] at this
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · simp only [val4, Sylvanite.out, run_bind, ex_map, ex_bind]
  · rw [Scheme.ideal_eq, pr_eq_ex]
    erw [PMF.pure_bind, ex_map]

omit hS hPt hA in
theorem keysV_real (d Pt) (n) : keysV (Par.real T (u := u) d Pt) n = keysQ T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [keysV, ih]; unfold keysQ; erw [Scheme.keys, subst_bind]
                 exact congrArg _ (funext fun ks => by erw [subst_bind]; rfl)

end Sylvanite.Final.QPrf
