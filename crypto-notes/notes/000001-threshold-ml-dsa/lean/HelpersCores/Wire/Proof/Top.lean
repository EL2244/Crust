import HelpersCores.Wire.Proof.Steps
import HelpersCores.Wire.Proof.Late
/-! # The theorem on messages -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Vault)
open NunatakCores.Plain (Widths Ask Seen truly Shut newKey ruled accepted pr_matrix law_play seeds trueEntry game)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} (ω : Widths) (g : Bytes → Out) (Q : ℕ) (ε : ℝ)

theorem shape_ok (okΓ : Γ.Ok) (okL : L.Ok ε) : (shape C K).Ok ε where
  held := by rintro ⟨k, r⟩; cases r <;> first | exact ⟨_, okΓ.hidden _⟩ | exact singleton_nonempty _
  reads := by
    rintro ⟨k, l⟩ y hy
    cases l <;> simp only [shape, List.mem_append, List.mem_map, List.not_mem_nil] at hy
    · rcases hy with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact Subset.refl _
    all_goals obtain ⟨a, -, rfl⟩ := hy; exact Subset.refl _
  lead := by
    rintro ⟨k, l⟩ r hr
    cases l <;> simp only [shape, Option.mem_def, reduceCtorEq] at hr
    · cases hr; exact ⟨Subset.refl _, trivial⟩
    · split_ifs at hr with z; cases hr; exact ⟨singleton_subset_iff.2 z, trivial⟩
  large := by
    have onto {A : Type} [AddCommGroup A] [Fintype A] (f : C.U →+ A) (hf : Surjective f) (e : 1 / (Fintype.card A : ℝ) ≤ ε) (φ : C.U → C.U) (γ : C.U) (c : A)
        (h : ∀ s, φ s = γ → f s = c) : (unif C.U).map φ γ ≤ .ofReal ε := by
      rw [← mean_hit]
      refine (mean_ind_mono _ fun s _ => h s).trans ((Channels.Pads.mean_unif_onto f hf fun a => ind (a = c)).le.trans ?_)
      rw [mean_ind_eq, unif, PMF.uniformOfFintype_apply]
      exact inv_le e Fintype.card_pos
    rintro ⟨k, r⟩ γ h
    cases r with
    | pair =>
      exact onto ((AddMonoidHom.fst ..).comp ((AddMonoidHom.fst ..).comp ((AddMonoidHom.snd ..).comp ((AddMonoidHom.snd ..).comp ((AddMonoidHom.snd ..).comp (.snd ..))))))
        (fun x => ⟨(0, 0, 0, 0, (x, 0), 0), rfl⟩) okL.first.large.1 _ γ γ.2.2.2.2.1.1 fun s e => congrArg (·.2.2.2.2.1.1) e
    | top | mask | sub => exact onto (.fst ..) Prod.fst_surjective (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact_mod_cast okL.first.large.2) _ γ γ.1 fun s e => congrArg (·.1) e
    | _ => exact h.elim

variable (expandA : Rho → Mat)
theorem step_calls' (pub z) (k : Fin K) (x : Move C) (W : Book p Γ × Desk C) :
    (step ω g Q pub z k x W).Calls (fun y => y.elim (fun _ => false) Op.isPeek) x.isAsk.toNat := by
  have batch {β : Type} (x : Code p Γ L β) : (onBatch (C := C) (K := K) x).Calls (fun y => y.elim (fun _ => false) Op.isPeek) 0 :=
    by induction x with
    | ret a => trivial
    | draw l f ih => exact ih
    | ask y f ih => exact ⟨le_rfl, ih⟩
  have run (B D) (l : List (Act C)) : (runAll ω pub z B D k l).Calls (fun y => y.elim (fun _ => false) Op.isPeek) 0 := by
    induction l with
    | nil => trivial
    | cons y l ih => exact Prog.Calls.bind (a := 0) (b := 0) (by cases y <;> exact Prog.Calls.call_zero rfl _) fun _ => ih.bind (b := 0) fun _ => trivial
  obtain ⟨B, D⟩ := W
  cases x with
  | name => trivial
  | sees => exact (run ..).map
  | call x =>
    refine .ite trivial ?_
    cases x with
    | move n y => exact (batch _).bind (b := 0) fun _ => .ite trivial ((batch _).bind (b := 0) fun _ => (run ..).map)
    | _ => exact (batch _).map
  | hand n a ν =>
    simp only [step]
    cases B.requests[n]? with
    | none => trivial
    | some r => exact .ite (run ..).map trivial
  | ask t γ =>
    simp only [step]
    cases B.requests[t.name.1]? with
    | none => trivial
    | some r => exact (Prog.Calls.call_one _).map
  | look t =>
    refine .ite trivial ?_
    cases B.requests[t.name.1]? with
    | none => trivial
    | some r =>
      cases t with
      | mask => exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.map (.ite (batch _).map trivial)) fun _ => (run ..).map
      | _ => exact (run ..).map
theorem play_calls' {A : Player C K} {Qg : ℕ} (h : A.Asks Qg) : (play ω g Q expandA A).Calls Op.isPeek Qg := by
  refine Prog.Calls.sample_bind fun key => Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (k := 1) (fun x st => ?_) (h _) _) (fun _ => trivial) (by omega)
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y t => ?_) (step_calls' ω g Q _ _ _ x.2 _) _).mono (by simp))
  cases y with
  | inl y => exact Prog.Calls.sample _ _
  | inr y => exact ((Prog.Calls.call _).mono (by simp)).map

/-- All keys, beside the layer with no key and its record. -/
def anyLate (key : Fin K → Key) (x : Fin K × Move C) (s : (Fin K → State C) × Lay C K) : PMF (x.2.Reply × (Fin K → State C) × Lay C K) :=
  (lawWith (both (freeLaw ω g (key x.1)) (lateHost ε)) (step ω g Q (key x.1).pub (secrets ω (key x.1) (s.1 x.1).2) x.1 x.2 (s.1 x.1).1) ((s.1 x.1).2, s.2)).map
    fun r => (r.1.1, update s.1 x.1 (r.1.2, r.2.1), r.2.2)
def AllGood (key : Fin K → Key) (s : (Fin K → State C) × Lay C K) : Prop := (∀ k, Good ω Q g (key k) k (s.1 k).1 (s.1 k).2 s.2) ∧ ¬ s.2.2.unfit
abbrev start : (Fin K → State C) × Lay C K := (fun _ => (({}, {}), fun _ => {}, {}, {}), {}, {})
theorem good_start (key : Fin K → Key) : AllGood ω g Q key (start (C := C)) :=
  ⟨fun _ => ⟨⟨Whole.start, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, ⟨fun _ h => absurd rfl h, fun _ _ h => absurd rfl h, nofun,
    fun _ _ _ _ h => absurd rfl h, nofun⟩, nofun⟩, id⟩
variable (ok : C.Ok) (okΓ : Γ.Ok) (okL : L.Ok ε)
include ok okΓ okL
theorem good_stays (key : Fin K → Key) (x : Fin K × Move C) (s) (h : AllGood ω g Q key s) : ∀ r ∈ (anyLate ω g Q ε key x s).support, AllGood ω g Q key r.2 := fun r hr => by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨a, b⟩, c⟩ := ((walks_step ok okΓ okL (h.1 x.1) x.2).same h.2).2 o ho
  refine ⟨fun k => ?_, c⟩
  by_cases e : k = x.1
  · subst e; simpa only [update_self] using a
  · simp only [update_of_ne e]; exact ⟨(h.1 k).fine, b.2 k e _ _ _ _ (h.1 k).laid, b.rowed (h.1 k).rowed⟩
def won (key : Key) (m : Bytes × Sig) (s : State C) : ℝ≥0∞ := accepted g key.pub.pk m * ind (m.1 ∉ s.1.1.signed)
variable (A : Player C K)
theorem law_late (φ : Prop → Prop → Prop) : mean (lawWith (lateHost ε) (play ω g Q expandA A) ({}, {})) (fun r => ind (φ r.1 r.2.2.unfit)) =
    mean (each K fun _ => newKey expandA) fun key => mean (lawWith (anyLate ω g Q ε key) (A fun k => (key k).pub) start) fun r =>
      ind (φ (Accepts g (key r.1.1).pub.pk r.1.2 ∧ r.1.2.1 ∉ (r.2.1 r.1.1).1.1.signed) False) := by
  simp only [play, mean_lawWith_sample, mean_lawWith_seq, mean_lawWith_serve, accepts_eq, mean_lawWith_pure]
  refine congrArg _ (funext fun key => ?_)
  rw [show Common.under _ _ = anyLate ω g Q ε key from funext fun x => funext fun s => ?_]
  · exact mean_congr _ fun r hr => by rw [eq_false (lawWith_inv (good_stays ω g Q ε ok okΓ okL key) _ (good_start ω g Q key) r hr).2]
  · simp only [Common.under, anyLate, lawWith_map, lawWith_serve, PMF.map_comp, comp_def]
    congr 2
    funext y u
    cases y with
    | inl y => simp only [lawWith_sample, both, PMF.map_comp, comp_def]; cases y <;> rfl
    | inr y => simp only [lawWith_map, lawWith_call, both, PMF.map_comp, comp_def]
omit ok okΓ okL in
theorem mean_abs {X σ τ α : Type} {R : X → Type} {h : (x : X) → σ → PMF (R x × σ)} {h' : (x : X) → τ → PMF (R x × τ)} (abs : σ → τ) {I : σ → Prop}
    (e : ∀ x s, I s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (keeps : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (P : Prog X R α) (φ : α × τ → ℝ≥0∞) {s : σ} (hs : I s) : mean (lawWith h P s) (fun r => φ (r.1, abs r.2)) = mean (lawWith h' P (abs s)) φ := by
  induction P generalizing s with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind, ih _ hs]
  | ask x k ih => simp only [lawWith, mean_bind]; rw [← e x s hs, mean_map]; exact mean_congr _ fun r hr => ih r.1 (keeps x s hs r hr)
/-- The run of the reduction at the place `n` is the run with many keys. -/
theorem place_value [NeZero K] (k₀ : Key) : NunatakCores.Plain.value ω Q (truly ω g k₀) {} (reduce ω g Q expandA A k₀.pub) (NunatakCores.Plain.wins g k₀.pub.pk) =
    mean (unif (Fin K)) fun n => mean (each K fun _ => newKey expandA) fun k =>
      mean (lawWith (anyLate ω g Q ε (update k n k₀)) (A fun j => (update k n k₀ j).pub) start) fun r => won g k₀ r.1.2 (r.2.1 n) := by
  simp only [NunatakCores.Plain.value, reduce, mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg _ (funext fun n => congrArg _ (funext fun k => ?_))
  have pubs : update (fun j => (k j).pub) n k₀.pub = fun j => (update k n k₀ j).pub := funext fun j => (apply_update (fun _ (x : Key) => x.pub) k n k₀ j).symm
  rw [pubs]
  let abs (s : (Fin K → State C) × Lay C K) : ((Fin K → State C) × Public' C K) × Seen p × Vault p :=
    ((update s.1 n ((s.1 n).1, (s.1 n).2.1, {}, {}), s.2.1), (s.1 n).2.2)
  rw [show ((((fun _ => (({}, {}), fun _ => {}, {}, {}), {}) : (Fin K → State C) × Public' C K), {}, {}) : _ × Seen p × Vault p) = abs start by
    simp only [abs, update_eq_self]]
  refine (mean_abs abs (I := AllGood ω g Q (update k n k₀)) (fun x s h => ?_)
    (good_stays ω g Q ε ok okΓ okL _) _ _ (good_start ω g Q _)).symm.trans (mean_congr _ fun r hr => ?_)
  swap
  · have := ((lawWith_inv (good_stays ω g Q ε ok okΓ okL _) _ (good_start ω g Q _) r hr).1 n).fine.whole.base.linked.signed
    simp only [won, NunatakCores.Plain.wins, abs, this]
  obtain ⟨j, x⟩ := x
  simp only [Common.under, anyLate, lawWith_map, lawWith_serve, PMF.map_comp, comp_def]
  by_cases e : j = n
  · subst e
    have walk := (walks_step ok okΓ okL (h.1 j) x).same h.2
    simp only [update_self] at walk
    simp only [abs, update_self, walk.1]
    refine Eq.trans ?_ (congrArg (PMF.map _) (lawWith_abs (h := both (keptLaw ω Q g k₀) (shape C K).sim)
      (fun v : Below p Γ L × Public' C K => (((v.1.1, ({} : Seen p), ({} : Vault p)), v.2), v.1.2)) (fun y v => ?_)
      (step ω g Q k₀.pub blank j x (s.1 j).1) ((s.1 j).2, s.2.1)))
    · rw [← twin_step (z := secrets ω k₀ (s.1 j).2), ← law_drop (ε := ε) _ _ _ s.2]
      simp only [PMF.map_comp, comp_def, update_idem, update_self]
    · cases y <;> simp only [both, Common.under, if_true, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
      rfl
  · simp only [abs, update_of_ne e]
    refine Eq.trans ?_ (congrArg (PMF.map _) (lawWith_abs (h := both (freeLaw ω g (k j)) (shape C K).sim)
      (fun v : Below p Γ L × Public' C K => (v, (s.1 n).2.2)) (fun y v => ?_) (step ω g Q (k j).pub blank j x (s.1 j).1) ((s.1 j).2, s.2.1)))
    · rw [← twin_step (z := secrets ω (k j) (s.1 j).2), ← law_drop (ε := ε) _ _ _ s.2]
      simp only [PMF.map_comp, comp_def, update_of_ne (Ne.symm e), update_comm e]
    · cases y with
      | inl y => simp only [both, Common.under, if_neg e, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]; cases y <;> rfl
      | inr y => simp only [both, Common.under, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]

theorem wins_le [NeZero K] {Qg : ℕ} (h : A.Asks Qg) :
    wins ω g Q expandA A ≤ K * (World.plain g expandA).Pr (game ω g expandA Q (reduce ω g Q expandA A)) + Qg * ε := by
  have e0 : 0 ≤ ε := le_trans (by positivity) okL.large
  refine (layerHolds _ _ _ _ _ (shape C K) _ ε _ Qg e0 (shape_ok ε okΓ okL) (play_calls' ω g Q expandA h)).trans (add_le_add ?_ le_rfl)
  rw [show game ω g expandA Q (reduce ω g Q expandA A) = (World.plain g expandA).matrix >>= fun a => (sample Stock.key >>= fun s =>
    NunatakCores.Plain.play ω g expandA Q (reduce ω g Q expandA A) (a, s) (fun _ => trueEntry ω a.2) fun _ => True : Shut Prop) from rfl, pr_matrix,
    ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (NunatakCores.Plain.mean_law_ne_top _ _)) ?_
  have : (mean (seeds expandA) fun a => LowerBounds.Exact.law (sample Stock.key >>= fun s =>
      NunatakCores.Plain.play ω g expandA Q (reduce ω g Q expandA A) (a, s) (fun _ => trueEntry ω a.2) fun _ => True : Shut Prop) True) =
      mean (newKey expandA) fun k₀ => NunatakCores.Plain.value ω Q (truly ω g k₀) {} (reduce ω g Q expandA A k₀.pub) (NunatakCores.Plain.wins g k₀.pub.pk) := by
    simp only [law_play ω g expandA Q _ (fun M _ => trueEntry ω M), newKey, seeds, mean_bind', mean_pure', mean_map]
  rw [this, law_late ω g Q ε expandA ok okΓ okL A Or]
  simp only [or_false, ind_and, ← accepted_eq, place_value ω g Q ε expandA ok okΓ okL]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun n => won g (k n) r.1.2 (r.2.1 n)) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun n _ => le_of_eq ?_
  rw [mean_each_update _ n]; simp only [update_self]
omit ok okΓ okL in
theorem unforgeable : Unforgeable := fun p _ _ _ ε ω H expandA Q P _ _ _ A ok _ okΓ okL okC h hP =>
  (wins_le ω H Q ε expandA okC okΓ okL A h).trans (add_le_add (mul_le_mul_of_nonneg_left
    (NunatakCores.Plain.Main.unforgeable p ω H expandA Q P _ ok hP) (Nat.cast_nonneg _)) le_rfl)
omit ok okΓ okL in
theorem inNumbers : InNumbers := fun p Γ L C ω H expandA Q P K Qg _ A η δ ok hT okΓ okL okC h hP => by
  refine ⟨fun hg => (unforgeable p Γ L C _ ω H expandA Q P K Qg A ok hT okΓ okL okC h hP).trans (add_le_add le_rfl ?_), fun hQ hg hδ hη =>
    (wins_le ω H Q _ expandA okC okΓ okL A h).trans (add_le_add (mul_le_mul_of_nonneg_left
      (NunatakCores.Plain.Main.inNumbers p ω H expandA Q P _ η δ ok hP hQ hδ hη) (Nat.cast_nonneg _)) ?_)⟩
  · have : (Qg : ℝ) < q ^ 11 := by exact_mod_cast hg
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) Qg])
  · have : (Qg : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hg
    calc (Qg : ℝ) * (1 / q ^ 11) ≤ 2 ^ 128 * (1 / q ^ 11) := by gcongr
      _ ≤ 1 / 2 ^ 124 := by norm_num [q]
omit ok okΓ okL in
theorem allFit : AllFit := fun _ _ _ _ ε ω H expandA Q _ A okΓ okL ok r hr bad => by
  have := law_late ω H Q ε expandA ok okΓ okL A fun _ b => b
  simp only [ind_neg id, mean_const] at this
  exact hr (by simpa only [ind_pos bad, mul_one] using ENNReal.tsum_eq_zero.1 this r)
end HelpersCores.Wire
