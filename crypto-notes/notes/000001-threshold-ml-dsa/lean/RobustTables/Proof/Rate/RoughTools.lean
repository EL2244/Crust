import RobustTables.Proof.Rate.PlanSigns
import RobustTables.Proof.Rate.Touch
import RobustTables.Proof.Rate.Paths
import RobustTables.Proof.Luck.FramesWalk
import RobustTables.Proof.Sound.Session
import RobustTables.Proof.Sound.CleanForms

/-! # The noise of honest code on one attempt, as cells of a random table -/
noncomputable section
namespace RobustTables.Rate.Rough
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck (fore filled cellLaw Tabs)
open RobustTables.Luck.Frame (Walks)
open MoulinTables.Rate (Brief)
open scoped ENNReal

section General
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem mean_tsum {ι : Type} (l : PMF α) (f : ι → α → ℝ≥0∞) : mean l (fun a => ∑' x, f x a) = ∑' x, mean l (f x) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
/-- A bound under all fixed functions holds from each table on. -/
theorem lazy_le (c : Prog Z V α) (d : Prog Z V β) (T : Tab V) {F : α → ℝ≥0∞} {G : β → ℝ≥0∞}
    (h : ∀ g, ∀ a ∈ (fixed g c).support, ∀ b ∈ (fixed g d).support, F a ≤ G b) : mean (lazy ν c T) F ≤ mean (lazy ν d T) G := by
  have e₁ : mean (lazy ν (c >>= fun a => (a, ·) <$> d) T) (fun r => F r.1) = mean (lazy ν c T) F := by
    simp only [mean_lazy_seq, mean_lazy_map, mean_const]; exact (mean_lazy ..).symm
  have e₂ : mean (lazy ν (c >>= fun a => (a, ·) <$> d) T) (fun r => G r.2) = mean (lazy ν d T) G := by
    simp only [mean_lazy_seq, mean_lazy_map]; exact touch ..
  rw [← e₁, ← e₂]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨g, -, -, hr⟩ := fixed_of_lazy hr
  obtain ⟨a, ha, hr⟩ := mem_fixed_bind.1 hr
  obtain ⟨b, hb, rfl⟩ := mem_fixed_map.1 hr
  exact h g a ha b hb
/-- Distinct cells that are empty give independent draws. -/
theorem lazy_each {n : ℕ} (z : Fin n → Z) (f : ∀ i, V (z i) → β) (inj : Injective z) {T : Tab V} (h : ∀ i, T (z i) = none) (φ : (Fin n → β) → ℝ≥0∞) :
    mean (lazy ν (each n fun i => f i <$> call (z i)) T) φ = mean (each n fun i => (ν (z i)).map (f i)) φ := by
  induction n generalizing T with
  | zero => exact (mean_lazy_pure ..).trans (mean_pure ..).symm
  | succ n ih =>
    rw [each, each, mean_lazy_seq, mean_lawWith_map, lawWith_call, ro_none ν (h 0), mean_map, mean_bind', mean_map]
    refine mean_congr _ fun v _ => ?_
    rw [bind_pure_comp, mean_lazy_map, bind_pure_comp, Common.mean_map']
    exact ih (fun i => z i.succ) (fun i => f i.succ) (inj.comp (Fin.succ_injective n))
      (fun i => (update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..).trans (h _)) _
/-- What a walk says of a run beside a random table. -/
theorem walks_mem {ok : Z → Prop} {post : α → Prop} {c : Prog Z V α} (w : Walks ok post c) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) c T).support) :
    post r.1 ∧ ∀ z, r.2 z ≠ none → T z ≠ none ∨ ok z := by
  induction c generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; exact ⟨w, fun _ => .inl⟩
  | draw μ k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (w b) hr
  | ask x k ih =>
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih o.1 (w.2 _) hr).imp_right fun e z hz => (e z hz).elim (fun u => ?_) .inr
    rw [(mem_ro ν ho).1] at u
    by_cases y : z = x
    · exact .inr (y ▸ w.1)
    · exact .inl (by rwa [update_of_ne y] at u)
theorem mean_coord {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K] (i : ι) (b : K) :
    mean (unif (ι → K)) (fun k => ind (k i = b)) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  refine (mean_unif_congr (Equiv.funSplitAt i K) fun y => ind (y.1 = b)).trans ?_
  rw [mean_unif_prod]
  simp only [mean_const]
  exact (mean_ind_eq _ b).trans (unif_apply b)
end General

variable {p : Profile} {X : Firm p} (C' : Finset p.Party) (H : Bytes → Out) (ν : Shares → PMF Pair)
/-- The cell of the keys of an attempt. -/
abbrev keyCell (a : Name) : Luck.Cell X := .inr (.inr a)
/-- The cell of the noise of `j` under the keys `k`. -/
abbrev noiseCell (m : Named X.R) (a : Name) (x : Pair) (j : p.Party) (η : X.R.K) : Luck.Cell X :=
  fore (.noise a j η (m.share₁ C' a x.1 j, m.share₂ C' a x.2 j))
/-- The noises of all parties under the true keys and shares. -/
def noises (m : Named X.R) (a : Name) (x : Pair) : X.Whole (p.Party → Pair) := do
  let k ← keysOf a
  each p.N fun j => id <$> call (R := Luck.Cell.Val) (noiseCell C' m a x j (k (.inl j)))
def bad (a : Name) (x : Pair) (y : p.Party → Pair) : ℝ≥0∞ := ind ¬ (Brief (panelSum a y) ∧ Tight x (panelSum a y))
/-- The chance of wide noise, from the table `T` on. -/
def val (m : Named X.R) (a : Name) (x : Pair) (T : Tabs X) : ℝ≥0∞ := mean (lazy (cellLaw H ν) (noises C' m a x) T) (bad a x)
/-- A cell of noise for an attempt in `S`. -/
def Noisy (S : Name → Prop) (z : Luck.Cell X) : Prop := ∃ a j η c, z = fore (.noise a j η c) ∧ S a

/-- While the keys are not drawn, the noise is fresh but for a guess of a key. -/
theorem val_le {ε : ℝ} (ok : X.Ok ε) {τ : ℝ≥0∞} {m : Named X.R} {a : Name} {x : Pair}
    (h : mean (each p.N fun j => ν (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val)) (bad a x) ≤ τ)
    {T : Tabs X} (hT : T (keyCell a) = none) : val C' H ν m a x T ≤ τ + .ofReal ε * filled (Noisy (· = a)) T := by
  let S : Finset (p.Party × X.R.K) := {y | T (noiseCell C' m a x y.1 y.2) ≠ none}
  have cnt : (#S : ℕ∞) ≤ filled (Noisy (· = a)) T := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard_of_injOn (f := fun y => noiseCell C' m a x y.1 y.2) (fun y hy => ⟨⟨_, _, _, _, rfl, rfl⟩, by simpa [S] using hy⟩) ?_
    rintro ⟨j, η⟩ - ⟨j', η'⟩ - e
    simp only [Sum.inr.injEq, Sum.inl.injEq, Early.noise.injEq] at e
    rw [e.2.1, e.2.2.1]
  rw [val, noises, mean_lazy_seq, keysOf, own, lawWith_call]
  erw [ro_none _ hT]
  rw [mean_map]
  refine (mean_le_add_bad (B := fun k : X.Keys => ∃ y ∈ S, k (.inl y.1) = y.2) (g' := fun _ => τ) _ (fun _ => mean_le_one _ fun _ => ind_le_one _)
    fun k _ n => ?_).trans ?_
  · refine (lazy_each (cellLaw H ν) (fun j => noiseCell C' m a x j (k (.inl j))) (fun _ => id) (fun j l e => ?_) (fun j => ?_) _).trans_le ?_
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Early.noise.injEq] at e; exact e.2.1
    · exact by_contra fun e => n ⟨(j, k (.inl j)), by simpa [S] using e, rfl⟩
    · simp only [PMF.map_id]; exact h
  · rw [mean_const]
    refine add_le_add_right ((mean_ind_exists_le ..).trans ?_) _
    have one : (Fintype.card X.R.K : ℝ≥0∞)⁻¹ ≤ .ofReal ε := by
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal ok.rings.large.1)
      rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
    refine (sum_le_card_nsmul _ _ (.ofReal ε) fun y _ => (mean_coord (ι := Owner p) (.inl y.1) y.2).trans_le one).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_right (by exact_mod_cast ENat.toENNReal_le.2 cnt) _

/-- Pads toward parties that are no members are not read. -/
theorem terms_congr {ε : ℝ} (ok : X.Ok ε) (A : Mat) (a : Name) (j : p.Party) (μ : Vec 5 Fq) (y : Pair) {π π' : p.Party → Vec 5 Fq × Vec 6 Fq}
    (h : ∀ l ∈ (members a).erase j, π l = π' l) : X.commitTerms A a j μ y π = X.commitTerms A a j μ y π' := by
  obtain ⟨w, n, -⟩ := ok.panels a
  have e (O : Finset p.Party) (hO : O ⊆ members a) : ∑ l ∈ O.erase j, SeedEngine.signed j l (π l) = ∑ l ∈ O.erase j, SeedEngine.signed j l (π' l) :=
    sum_congr rfl fun l hl => by rw [h l (erase_subset_erase _ hO hl)]
  simp only [commitTerms, Label.gather, w, n, e _ (subset_union_left : p.wide a 0 ⊆ members a), e _ (subset_union_right : p.narrow a 0 ⊆ members a)]
/-- The attempts with wide noise among those that were given, from a table on. -/
theorem rough_le {ε : ℝ} (ok : X.Ok ε) (hf : #C' = p.f) (key : Key) (F : X.Front) (V : Vault p) (B : Books p) (T : Tabs X) :
    mean (lazy (cellLaw H ν) (honestly C' key F V (B.given.map (·.attempt))) T) (fun m => rough X key V B m) ≤
      ((B.given.map (·.attempt)).map fun a => val C' H ν (F.at' (some (.attempt a))) a (V.nonces a).x T).sum := by
  have one (a) (ha : a ∈ B.given.map (·.attempt)) : mean (lazy (cellLaw H ν) (honestly C' key F V (B.given.map (·.attempt))) T)
      (fun m => ind ¬ Shapely X key.1.2 (X.stocked key.1.2 a (m a)) (V.nonces a)) ≤ val C' H ν (F.at' (some (.attempt a))) a (V.nonces a).x T := by
    refine lazy_le _ _ _ T fun g m hm y hy => ind_mono fun n s => n ?_
    simp only [noises, mem_fixed_bind, mem_keysOf, exists_eq_left, id_map, mem_fixed_each, mem_fixed_call] at hy
    have e : m a = fun j => X.cut (X.commitTerms key.1.2 a j ((F.at' (some (.attempt a))).atZero C' (V.nonces a).mask j) (y j)
        fun l => Fixed.early g (.pad a s(j, l) (Fixed.keys g a (.inr s(j, l))))) := by
      rw [Sound.Session.mem_honestly hm a ha]
      funext j
      rw [hy j]
      exact congrArg X.cut (terms_congr ok _ a j _ _ fun l hl => by rw [if_pos hl]; simp only [Fixed.truth, claimed]; rw [if_pos hl])
    obtain ⟨u, d, v₁, v₂, v₃⟩ := cleanForms p X ε C' key.1.2 a (F.at' (some (.attempt a))) (V.nonces a).mask y
      (fun e => Fixed.early g (.pad a e (Fixed.keys g a (.inr e)))) ok hf
    rw [e]
    exact ⟨panelSum a y, d, u, v₁, v₂, v₃, s⟩
  have sum (l : List Stock) (hl : ∀ y ∈ l, y ∈ B.given) : mean (lazy (cellLaw H ν) (honestly C' key F V (B.given.map (·.attempt))) T)
      (fun m => (l.countP fun y => decide (¬ Shapely X key.1.2 (X.stocked key.1.2 y.attempt (m y.attempt)) (V.nonces y.attempt)) : ℕ)) ≤
      ((l.map (·.attempt)).map fun a => val C' H ν (F.at' (some (.attempt a))) a (V.nonces a).x T).sum := by
    induction l with
    | nil => simp [mean_const]
    | cons y l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      refine le_trans (le_of_eq ?_) (add_le_add (one _ (List.mem_map_of_mem (hl y List.mem_cons_self))) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      rw [← mean_add]
      refine mean_congr _ fun m _ => ?_
      rw [List.countP_cons, Nat.cast_add, add_comm]
      congr 1
      simp [ind]
  exact sum _ fun _ h => h

end RobustTables.Rate.Rough
