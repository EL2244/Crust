import Sylvanite.Witness.OmuTerms
/-!
A typed forger that never hashes the tag `t` of its forgery, sends no request under it and asks no
test wins the games of the reductions only by chance: the tag value is drawn after its last move.
-/
open ENNReal
namespace Sylvanite.Witness.TagKey
open Suite Privacy Params
open Sylvanite.Comp hiding pure
variable {S : Suite} (t : S.H.Tag)

/-- Hashes of the tag, requests under it, and tests under any tag. -/
def touch : S.OQ → ℕ
  | .hash (.inl (.ht _ u)) | .eval u _ => if u = t then 1 else 0
  | .check .. => 1
  | _ => 0

/-- At most `n` entries, and none for the hash of the tag. -/
def Untouched (L : S.Logs) (n : ℕ) : Prop := L.1.length ≤ n ∧ ∀ kid, L.1.get (.ht kid t) = none

variable {t}
theorem Untouched.mono {L : S.Logs} {n m} (h : Untouched t L n) (e : n ≤ m) : Untouched t L m :=
  ⟨h.1.trans e, h.2⟩

theorem Untouched.hash {L : S.Logs} {n q} (h : Untouched t L n) (hq : ∀ kid, .ht kid t ≠ q) :
    ∀ o ∈ (S.rom (.inl q) L).support, Untouched t o.2 (n + 1) := by
  simp only [rom, sumH, PMF.support_map]
  rintro _ ⟨u, hu, rfl⟩
  rcases mem_support_ro _ hu with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [Untouched, e]
  · exact ⟨h.1.trans (by omega), h.2⟩
  · exact ⟨by simpa using h.1, fun kid => (Log.get_cons_ne (hq kid) ..).trans (h.2 kid)⟩

theorem Untouched.rom {L : S.Logs} {n q} (h : Untouched t L n) (hq : touch t (.hash q) = 0) :
    ∀ o ∈ (S.rom q L).support, Untouched t o.2 (n + 1) := by
  rcases q with q | q
  · exact h.hash (by rintro kid rfl; simp [touch] at hq)
  · simp only [Suite.rom, sumH, PMF.support_map]
    rintro _ ⟨u, -, rfl⟩; exact h.mono (by omega)

theorem ext_untouched (ext k) (q) (s : S.ExtState) {n} (hq : touch t q = 0) (h : Untouched t s.logs n) :
    Always (fun o => Untouched t o.2.logs (n + (q.wH + 2 * q.wE))) (S.extOracle ext k q s) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  cases q with
  | hash q => exact (Always.coin (h.rom hq)).map fun _ => id
  | check => cases hq
  | eval u req =>
    have hu : ∀ kid, HQ.ht k.kid t ≠ .ht kid u ∧ ∀ kid', HQ.ht kid' t ≠ .ht kid u := fun kid => by
      constructor <;> intros <;> (intro e; cases e; simp [touch] at hq)
    refine Always.bind (P := fun o => Untouched t o.2 (n + 1)) (Always.coin fun o ho => ?_) ?_
    · rw [run_map, PMF.mem_support_map_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      exact h.hash (hu _).2 o (run_ask S.rom _ _ ▸ ho)
    rintro ⟨_ | a, L⟩ hL; · exact hL.mono (by simp [OQ.wE])
    refine Always.bind (P := fun o => Untouched t o.2 (n + 1)) (Always.coin fun o ho => ?_) ?_
    · rw [run_liftCl_rom, PMF.mem_support_map_iff] at ho
      obtain ⟨o, -, rfl⟩ := ho; exact hL
    rintro ⟨_ | _, L⟩ hL; · exact hL.mono (by simp [OQ.wE])
    refine (any _).bind fun c _ => Always.bind (P := fun o : S.Response × S.Logs => Untouched t o.2 (n + 1 + 1))
      (Always.coin fun o ho => ?_) fun ⟨_, _⟩ ho => ho
    unfold respondSym at ho
    split_ifs at ho
    · obtain rfl : o = _ := by simpa using ho
      exact hL.mono (by omega)
    · simp only [run_bind, PMF.mem_support_bind_iff, pure_def, run_pure, PMF.mem_support_pure_iff] at ho
      obtain ⟨o', ho, rfl⟩ := ho
      replace ho := run_ask S.rom _ _ ▸ ho
      exact hL.hash (q := .hc ..) (fun _ e => by cases e) o' ho

theorem sim_untouched (ext k) {α} {c : Comp S.OQ S.OR α} (h0 : c.Cost (touch t) 0) {m}
    (hc : c.Cost (fun q => q.wH + 2 * q.wE) m) (s : S.ExtState) {n} (h : Untouched t s.logs n) :
    Always (fun o => Untouched t o.2.logs (n + m)) (c.sim (S.extOracle ext k) s) := by
  induction hc generalizing s n with
  | pure a m => exact h.mono (by omega)
  | query q c m _ ih =>
    obtain ⟨h1, h2⟩ := h0.of_query
    rw [← add_assoc]
    exact (ext_untouched ext k q s (by omega) h).bind fun o ho => ih _ ((h2 _).mono (by omega)) _ ho
  | sample p c m _ ih => exact fun b _ => ih b (h0.of_sample b) s h

variable {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) {k₀ : S.P.F} {k₁ : Fin S.P.e → S.P.F}

/-- The chance of a forgery. -/
noncomputable def chance (S : Suite) (εT : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  n * S.P.g * εT + (Fintype.card S.H.Out : ℝ≥0∞)⁻¹

theorem card_fibre (F : S.P.F) : (Finset.univ.filter fun z => S.P.chi z = F).card ≤ S.P.g := by
  have hg : 0 < S.P.g := Nat.pos_of_ne_zero fun e => by
    have := S.P.hlg; rw [e] at this; exact S.P.primep.out.ne_one (by omega)
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots S.P.g F))
  exact Finset.card_le_card fun z hz => by
    simpa [Polynomial.mem_nthRoots hg, chi] using (Finset.mem_filter.1 hz).2

include hS in
theorem hit_le (hk : k₁ ≠ 0) (L : Log S.HQ S.HR) (kid x) (a : S.P.F) :
    Pr (PMF.uniformOfFintype S.H.RT) (fun r => ∃ h, S.H.toH r = some h ∧
      L.get (.h2 kid t x (S.P.chi (k₀ + (a + h ⬝ᵥ k₁)))) ≠ none) ≤ L.length * S.P.g * εT := by
  classical
  have one : ∀ F, Pr (PMF.uniformOfFintype S.H.RT) (fun r => ∃ h, S.H.toH r = some h ∧
      S.P.chi (k₀ + (a + h ⬝ᵥ k₁)) = F) ≤ S.P.g * εT := fun F => by
    refine (Pr_mono _ (F := fun r => ∃ z : {z // S.P.chi z = F}, ∃ h, S.H.toH r = some h ∧
      h ⬝ᵥ k₁ = z - k₀ - a) fun r _ ⟨h, e, e'⟩ => ⟨⟨_, e'⟩, h, e, by simp⟩).trans
      ((Pr_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ εT fun z _ => hS.h _ _ hk).trans ?_))
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_subtype]
    gcongr; exact_mod_cast card_fibre F
  induction L with
  | nil => exact (pr_eq_zero (by simp [Log.get])).le.trans zero_le
  | cons e L ih =>
    have : ∃ F, ∀ F', HQ.h2 kid t x F' = e.1 → F' = F := by
      by_cases h : ∃ F, HQ.h2 kid t x F = e.1
      · obtain ⟨F, hF⟩ := h
        exact ⟨F, fun F' h' => by have := h'.trans hF.symm; cases this; rfl⟩
      · exact ⟨0, fun F' h' => (h ⟨_, h'⟩).elim⟩
    obtain ⟨F, hF⟩ := this
    refine (Pr_mono _ fun r _ ⟨h, e₁, e₂⟩ => ?_).trans ((Pr_or ..).trans ((add_le_add ih (one F)).trans_eq (by simp [add_mul, mul_assoc])))
    · by_cases c : HQ.h2 kid t x (S.P.chi (k₀ + (a + h ⬝ᵥ k₁))) = e.1
      · exact .inr ⟨h, e₁, hF _ c⟩
      · exact .inl ⟨h, e₁, fun z => e₂ ((Log.get_cons_ne c ..).trans z)⟩

include hS in
theorem check_le (hk : k₁ ≠ 0) {L : S.Logs} {n} (h : Untouched t L n) (kid x y) :
    Pr ((S.checkSym kid t x y L).eval fun q => S.P.chi (k₀ + (q.2 + q.1 ⬝ᵥ k₁))) (·.1 = true)
      ≤ chance S εT n := by
  classical
  have step : ∀ r, Pr ((match (S.H.toH r : Option _) with
      | some h => (S.onLogs (S.H.toX <$> hash (.h1 kid t x)) (⟨.ht kid t, r⟩ :: L.1, L.2) >>= fun o => do
        let F ← Comp.ask (h, o.1)
        if o.1 = 0 ∨ F = 0 then pure (false, o.2) else
        S.onLogs ((fun o => decide (o = y)) <$> hash (.h2 kid t x F)) o.2)
      | _ => pure (false, (⟨.ht kid t, r⟩ :: L.1, L.2)) : S.Sym _).eval
        fun q => S.P.chi (k₀ + (q.2 + q.1 ⬝ᵥ k₁))) (·.1 = true) ≤
      Ex (ro (unif S.HR) (.h1 kid t x) L.1) (fun o => if ∃ h, S.H.toH r = some h ∧
        L.1.get (.h2 kid t x (S.P.chi (k₀ + (S.H.toX o.1 + h ⬝ᵥ k₁)))) ≠ none then 1 else 0) +
      (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ := fun r => by
    split; swap; · simp
    rename_i a ha
    have last : ∀ (r₁ : S.H.R1) (L' : Log S.HQ S.HR), (∀ F, L'.get (.h2 kid t x F) = L.1.get (.h2 kid t x F)) →
        Pr ((do
          let F ← Comp.ask (a, S.H.toX r₁)
          if S.H.toX r₁ = 0 ∨ F = 0 then pure (false, (L', L.2)) else
          S.onLogs ((fun o => decide (o = y)) <$> hash (.h2 kid t x F)) (L', L.2) : S.Sym _).eval
          fun q => S.P.chi (k₀ + (q.2 + q.1 ⬝ᵥ k₁))) (·.1 = true) ≤
        (if ∃ h, S.H.toH r = some h ∧
          L.1.get (.h2 kid t x (S.P.chi (k₀ + (S.H.toX r₁ + h ⬝ᵥ k₁)))) ≠ none then 1 else 0) +
        (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ := fun r₁ L' e => by
      split_ifs with c; · exact le_add_right (Pr_le_one ..)
      simp only [eval_bind, eval_ask, PMF.pure_bind]
      split_ifs; · simp
      have z := (e _).trans (not_not.1 fun z => c ⟨a, ha, z⟩)
      simp only [onLogs, eval_coin, run_map, zero_add]
      erw [run_hash_rom, ro_of_none _ z]
      simp only [Pr_map]
      exact Pr_uniform_le_inv _ fun a b u v => by simp at u v; rw [u, v]
    simp only [onLogs, eval_bind, eval_coin, run_map, pr_bind_ex, ex_map] at last ⊢
    erw [run_hash_rom, ex_map]
    have g : Log.get (⟨.ht kid t, r⟩ :: L.1) (.h1 kid t x) = L.1.get (.h1 kid t x) := Log.get_cons_ne (fun e => by cases e) ..
    cases e : L.1.get (.h1 kid t x) with
    | some r₁ =>
      rw [ro_of_some _ e, ro_of_some _ (g.trans e), ex_pure, ex_pure]
      exact last r₁ _ fun F => Log.get_cons_ne (fun e => by cases e) ..
    | none =>
      rw [ro_of_none _ e, ro_of_none _ (g.trans e), ex_map, ex_map]
      exact ex_le_add _ fun r₁ _ => last r₁ _ fun F => (Log.get_cons_ne (fun e => by cases e) ..).trans (Log.get_cons_ne (fun e => by cases e) ..)
  simp only [checkSym, onLogs, eval_bind, eval_coin, run_map, pr_bind_ex, ex_map]
  erw [run_hash_rom, ro_of_none _ (h.2 kid), ex_map, ex_map]
  refine (ex_mono _ fun r _ => le_of_eq_of_le ?_ (step r)).trans ?_
  · dsimp only; cases S.H.toH r <;> simp only [onLogs, run_map]
  rw [ex_add, ex_const]
  refine add_le_add ?_ le_rfl
  rw [ex_comm_kg]
  refine ex_le_of_le _ fun o _ => ?_
  rw [ex_ite_eq_pr]
  exact (hit_le hS hk ..).trans (by gcongr; exact h.1)

/-- The forger makes no call that `touch` counts, and its list is empty or under that tag. -/
def Avoids (t : S.H.Tag) (A : S.OmuAdv) : Prop := ∀ pk π,
  (A pk π).Cost (touch t) 0 ∧ Always (fun f => f.2 ≠ [] → f.1 = t) (A pk π)

theorem always_sim {Q Q' R R' α σ} {p : α → Prop} {c : Comp Q R α} (h : Always p c)
    (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : Always (fun o => p o.1) (c.sim g s) := by
  induction c generalizing s with
  | pure a => exact h
  | query q k ih => exact (Always.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun o _ => ih _ (h _) _
  | sample p k ih => exact fun b m => ih b (h b m) s

theorem always_and {Q R α} {p p' : α → Prop} {c : Comp Q R α} (h : Always p c) (h' : Always p' c) :
    Always (fun a => p a ∧ p' a) c := by
  induction c with
  | pure a => exact ⟨h, h'⟩
  | query q k ih => exact fun r => ih r (h r) (h' r)
  | sample p k ih => exact fun b m => ih b (h b m) (h' b m)

variable {qH qE qV T₀ : ℕ} (C : S.Setup) (hA : C.A.Bounded qH qE qV) (ht : Avoids t C.A)
  (hL : ∀ L ∈ C.DL.support, S.Leftover T₀ L)
include hS hA ht

theorem extPlay_le (hk : k₁ ≠ 0) (k) {L : S.Logs} {n} (h : Untouched t L n) :
    Pr ((S.extPlay C.A C.ext k L).eval fun q => S.P.chi (k₀ + (q.2 + q.1 ⬝ᵥ k₁))) (· = true)
      ≤ chance S εT (n + (qH + 2 * qE)) := by
  have := always_and (always_sim (ht k.pk k.π).2 (S.extOracle C.ext k) ⟨fun _ => 0, fun _ _ => none, L⟩)
    (sim_untouched C.ext k (ht k.pk k.π).1 ((hA k.pk k.π).1.add ((hA k.pk k.π).2.1.smul 2)) _ h)
  rw [extPlay, eval_bind, pr_bind_ex]
  refine ex_le_of_le _ fun ⟨⟨u, l⟩, s⟩ ho => ?_
  obtain ⟨a, b⟩ := this.eval _ _ ho
  dsimp only; split_ifs with c; swap; · simp
  rcases l with _ | ⟨io, l⟩; · simp [OneMore] at c
  obtain rfl : u = t := a nofun
  refine le_trans ?_ (check_le (k₀ := k₀) hS hk b k.kid io.1 io.2)
  rw [checkAll, eval_bind, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun ⟨v, L⟩ _ => ?_
  cases v
  · simp
  · simpa using PMF.coe_le_one ..

include hL

theorem play_le (hk : k₁ ≠ 0) (A mat) :
    Pr ((C.play A mat).eval fun q => S.P.chi (k₀ + (q.2 + q.1 ⬝ᵥ k₁))) (· = true)
      ≤ chance S εT (T₀ + 2 + (qH + 2 * qE)) := by
  simp only [Setup.play, eval_bind, eval_coin, pr_bind_ex]
  iterate 6 refine ex_le_of_le _ fun _ _ => ?_
  rename_i L₀ hL₀ seed _ raw _ ρ _ z _ o _
  obtain ⟨_ | π, Lpk⟩ := o
  · simp
  simp only [onLogs, eval_bind, eval_coin, pr_bind_ex]
  refine ex_le_of_le _ fun o ho => extPlay_le hS C hA ht hk _ ?_
  replace ho := run_ask S.rom _ _ ▸ ho
  refine Untouched.hash (q := .kid ..) (n := T₀ + 1) ⟨by simpa using (hL _ hL₀).2.1, fun kid => ?_⟩
    (fun _ e => by cases e) o ho
  refine (Log.get_cons_ne (fun e => by cases e) ..).trans (List.dlookup_eq_none.2 fun m => ?_)
  obtain ⟨x, hx, e⟩ := List.mem_map.1 m
  obtain ⟨_, e'⟩ := (hL _ hL₀).1 x hx
  cases e'.symm.trans e

variable (he : S.P.e ≠ 0)
include he

omit hS hA ht hL in
theorem avg_le {c : ℝ≥0∞} {f : (Fin S.P.e → S.P.F) → ℝ≥0∞} (h1 : ∀ k, f k ≤ 1)
    (h : ∀ k, k ≠ 0 → f k ≤ c) : Ex (PMF.uniformOfFintype _) f ≤ (S.P.p : ℝ≥0∞)⁻¹ + c := by
  classical
  refine le_trans (ex_le_add _ (g := fun k => if k = 0 then 1 else 0) fun k _ => ?_) (add_le_add ?_ le_rfl)
  · split_ifs with e; exacts [le_add_right (h1 k), (h k e).trans le_add_self]
  · rw [ex_ite_eq_pr]
    refine (Pr_uniform_le_inv _ fun a b x y => x.trans y.symm).trans (ENNReal.inv_le_inv.2 ?_)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast Nat.le_self_pow he _

theorem keyed_le {Ck} (hk : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a) (A)
    (f : (S.P.Blk → S.P.F) → S.P.PubMat) : Ex (piPMF fun _ => S.Dk) (fun k => C.playKey k A (f k) true)
      ≤ Ck ^ (S.P.e + 1) * ((S.P.p : ℝ≥0∞)⁻¹ + chance S εT (T₀ + 2 + (qH + 2 * qE))) := by
  refine (ex_pi_dom hk _).trans ?_
  rw [piPMF_uniform, Fintype.card_fin, ex_unif_equiv (Fin.consEquiv fun _ : S.P.Blk => S.P.F), ex_unif_prod]
  refine mul_le_mul' le_rfl (ex_le_of_le _ fun k₀ _ => avg_le he (fun _ => PMF.coe_le_one ..) fun k₁ e => ?_)
  refine le_trans (le_of_eq ?_) (play_le (k₀ := k₀) hS C hA ht hL e A (f (Fin.cons k₀ k₁)))
  simp only [← tagKey_cons, pr_true_eq]; rfl

omit hS hA ht hL he in
theorem adv_le_both {p p' : PMF Bool} {ε} (h : p true ≤ ε) (h' : p' true ≤ ε) : adv p p' ≤ ε :=
  sup_le (tsub_le_self.trans h) (tsub_le_self.trans h')

/-- All three assumption terms are small. -/
theorem hard_le [Nonempty (Fin S.P.m)] {Ck} (hk : ∀ a, S.Dk a ≤ Ck * PMF.uniformOfFintype S.P.F a)
    (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) {ε}
    (h₁ : Ck ^ (S.P.e + 1) * ((S.P.p : ℝ≥0∞)⁻¹ + chance S εT (T₀ + 2 + (qH + 2 * qE))) ≤ ε)
    (h₂ : (S.P.p : ℝ≥0∞)⁻¹ + chance S εT (T₀ + 2 + (qH + 2 * qE)) ≤ ε)
    (h₃ : idealBound S ε₁ εT qH qE qV + (S.symQueries qE qV : ℕ) ^ 2 / (2 * S.P.p) ≤ ε) :
    C.hard 1 ≤ (S.P.m + (S.P.e + 1) * S.P.m + 1 : ℕ) * ε := by
  have col : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
      (B : Matrix ι (Fin S.P.n) S.P.Rq → Matrix ι κ S.P.Rq → PMF Bool),
      (∀ A Y, B A Y true ≤ ε) → mlweAdv S.P S.η ι (oneColumn S.P S.η B) ≤ ε := fun B hB => by
    refine adv_le_both ?_ ?_ <;> simp only [oneColumn, bind_apply_ex]
    · iterate 5 refine ex_le_of_le _ fun _ _ => ?_
      exact hB ..
    · iterate 4 refine ex_le_of_le _ fun _ _ => ?_
      exact hB ..
  have ev : ∀ H : S.P.F → S.P.F, C.redPrf.eval H true = Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F))
      fun k₁ => C.playUniform.eval (fun q => H (q.2 + q.1 ⬝ᵥ k₁)) true := fun H => by
    unfold Setup.redPrf
    generalize C.playUniform = c
    rw [Comp.coin_bind, Comp.eval_sample, bind_apply_ex]
    congr 1; funext k₁
    rw [Comp.eval_subst_of (fun q : S.SymQ => H (q.2 + q.1 ⬝ᵥ k₁)) H _ fun _ => rfl]
  have prf : prfAdv S.P C.redPrf ≤ ε := by
    refine adv_le_both ?_ ?_ <;> simp only [bind_apply_ex, ev]
    · refine ex_le_of_le _ fun k₀ _ => (avg_le he (fun _ => PMF.coe_le_one ..) fun k₁ e => ?_).trans h₂
      simp only [← pr_true_eq, Setup.playUniform, eval_bind, eval_coin, pr_bind_ex]
      iterate 4 refine ex_le_of_le _ fun _ _ => ?_
      exact play_le hS C hA ht hL e ..
    · rw [ex_comm_kg]
      exact (C.tweak_le (C.playUniform_qbound hA)).trans
        ((add_le_add (C.ideal_le hS hl hA hL) le_rfl).trans h₃)
  rw [Setup.hard]
  grw [prf, col _ fun A Y => ?_, col _ fun A Y => ?_]
  · push_cast; exact le_of_eq (by ring)
  all_goals
    simp only [Setup.redB, Setup.redUV, bind_apply_ex, ex_keyCoins]
    iterate 5 refine ex_le_of_le _ fun _ _ => ?_
    exact (keyed_le hS C hA ht hL he hk ..).trans h₁

end Sylvanite.Witness.TagKey
