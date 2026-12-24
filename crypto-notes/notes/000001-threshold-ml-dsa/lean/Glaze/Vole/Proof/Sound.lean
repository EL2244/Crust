import Glaze.Vole.Proof.Check
import Common.Tools.OracleTable
/-! # Soundness over chains of stores -/
noncomputable section
namespace Glaze.Vole
open Common Finset Polynomial Function Scene
open scoped Classical ENNReal
variable {F K V L : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype L] {Γ : Scene F V L}

abbrev Table (Γ : Scene F V L) (K : Type) := Γ.Input → Option (L → K)
abbrev draw (x : Γ.Input) (T : Table Γ K) : PMF ((L → K) × Table Γ K) := (Env.random fun _ => unif (L → K)).answer x T
/-- The chance that a check on the chain `c` meets a root of a polynomial that is not zero. -/
def rooted (c : Γ.Chain) (Δ : Γ.Store → K) : Prog (Γ.Call K) (Γ.Reply K) Unit → Table Γ K → Set Γ.Chain → ℝ≥0∞
  | .ret _, _, _ => 0
  | .draw p k, T, E => mean p fun b => rooted c Δ (k b) T E
  | .ask (.guess s G) k, T, E => rooted c Δ (k (Γ.chain s ∉ E ∧ Δ s ∈ G)) T (if Γ.chain s ∉ E ∧ Δ s ∈ G then E else insert (Γ.chain s) E)
  | .ask (.weigh x) k, T, E => mean (draw x T) fun r => rooted c Δ (k r.1) r.2 E
  | .ask (.check x m M U Y) k, T, E => mean (draw x T) fun r => let G := gap (Γ.f x) r.1 m (Γ.w x) M U Y
    if Γ.chain (Γ.store x) = c ∧ c ∉ E ∧ G ≠ 0 ∧ G.eval (Δ (Γ.store x)) = 0 then 1 else rooted c Δ (k (Γ.chain (Γ.store x) ∉ E ∧ G.eval (Δ (Γ.store x)) = 0)) r.2 E

theorem rooted_ended {c : Γ.Chain} (Δ : Γ.Store → K) (p : Prog (Γ.Call K) (Γ.Reply K) Unit) : ∀ T E, c ∈ E → rooted c Δ p T E = 0 := by
  induction p with
  | ret => intros; rfl
  | draw p k ih => intro T E h; simp only [rooted, ih _ T E h, mean_const]
  | ask x k ih =>
    intro T E h
    cases x with
    | guess s G => exact ih _ _ _ (by split_ifs; exacts [h, .inr h])
    | weigh x => exact (mean_congr _ fun r _ => ih _ _ E h).trans (mean_const _ _)
    | check x m M U Y => exact (mean_congr _ fun r _ => (if_neg fun n => n.2.1 h).trans (ih _ _ E h)).trans (mean_const _ _)

theorem mean_root {G : K[X]} (h0 : G ≠ 0) (hd : G.natDegree ≤ 19) : mean (unif K) (fun d => ind (G.eval d = 0)) ≤ 19 / Fintype.card K := by
  refine (mean_unif_set {d | G.eval d = 0} 19 ?_).trans_eq (by norm_num)
  have : {d | G.eval d = 0} = G.roots.toFinset := Set.ext fun d => by simp [h0]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' G).trans hd)

variable [Fintype Γ.Store]
/-- The keys of the chain `c` from `b`, and the others from `a`. -/
def mix (c : Γ.Chain) (a b : Γ.Store → K) (s : Γ.Store) : K := if Γ.chain s = c then b s else a s
theorem rooted_le (hf : ∀ x l, (Γ.f x l).totalDegree ≤ 19) (c : Γ.Chain) (a : Γ.Store → K) (p : Prog (Γ.Call K) (Γ.Reply K) Unit) :
    ∀ q T E, p.Calls (checks {c}) q → mean (unif (Γ.Store → K)) (fun b => rooted c (mix c a b) p T E) ≤ q * (19 / Fintype.card K) := by
  induction p with
  | ret => intros; simp [rooted]
  | draw p k ih => intro q T E h; simp only [rooted]; rw [mean_comm]; exact mean_le _ fun b _ => ih b q T E (h b)
  | ask x k ih =>
    intro q T E h
    cases x with
    | guess s G =>
      by_cases e : Γ.chain s = c
      · refine (mean_mono _ fun b _ => ?_).trans (ih True q T E (h.2 _))
        simp only [rooted]
        by_cases ok : Γ.chain s ∉ E ∧ mix c a b s ∈ G
        · rw [if_pos ok, eq_true ok]
        · rw [if_neg ok, rooted_ended _ _ _ _ (.inl e.symm)]; exact zero_le
      · simp only [rooted, mix, if_neg e]; exact ih _ q T _ (h.2 _)
    | weigh x => simp only [rooted]; rw [mean_comm]; exact mean_le _ fun r _ => ih _ q _ E (h.2 _)
    | check x m M U Y =>
      simp only [rooted]; rw [mean_comm]
      refine mean_le _ fun r _ => ?_
      by_cases e : Γ.chain (Γ.store x) = c
      · have one : (checks (K := K) {c} (.check x m M U Y)).toNat = 1 := by simp [checks, e]
        obtain ⟨h1, h2⟩ := h
        rw [one] at h1 h2
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h1
        by_cases z : gap (Γ.f x) r.1 m (Γ.w x) M U Y = 0
        · simp only [z, ne_eq, not_true, false_and, and_false, if_false, eval_zero]
          exact (ih _ q _ E (h2 _)).trans (by gcongr; omega)
        · have root := mean_root z (top_gap (χ := r.1) (hf x) m (Γ.w x) M U Y).1
          rw [← mean_apply (Γ.store x)] at root
          rw [Nat.cast_succ, add_mul, one_mul]
          refine le_trans ?_ (add_le_add (ih False q r.2 E (h2 _)) root)
          rw [← mean_add]
          refine mean_mono _ fun b _ => ?_
          simp only [mix, if_pos e]
          by_cases y : (gap (Γ.f x) r.1 m (Γ.w x) M U Y).eval (b (Γ.store x)) = 0
          · rw [ind_pos y]
            split_ifs with n
            · exact le_add_self
            · rw [rooted_ended _ _ _ _ (by_contra fun d => n ⟨e, d, z, y⟩)]; exact zero_le
          · simp only [y, and_false, if_false]; exact le_self_add
      · have none : (checks (K := K) {c} (.check x m M U Y)).toNat = 0 := by simp [checks, e]
        simp only [e, false_and, if_false, mix]
        exact ih _ q _ E (by simpa only [none, Nat.sub_zero] using h.2 _)
omit [Algebra F K] [Fintype L] in
theorem mean_mix (c : Γ.Chain) (g : (Γ.Store → K) → ℝ≥0∞) :
    mean (unif (Γ.Store → K)) g = mean (unif (Γ.Store → K)) fun a => mean (unif (Γ.Store → K)) fun b => g (mix c a b) := by
  let φ : (Γ.Store → K) × (Γ.Store → K) →+ (Γ.Store → K) := .mk' (fun x => mix c x.1 x.2) fun x y => funext fun s => by
    simp only [mix, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  exact (mean_hom φ (fun y => ⟨(y, y), funext fun s => ite_self _⟩) g).symm.trans (mean_unif_prod _)

omit [Fintype Γ.Store] in
/-- The table holds weights under which false constraints cancel. -/
def Cancels (T : Table Γ K) : Prop := ∃ x χ, T x = some χ ∧ (∃ l, MvPolynomial.eval (Γ.w x) (Γ.f x l) ≠ 0) ∧ ∑ l, MvPolynomial.eval (Γ.w x) (Γ.f x l) • χ l = 0
omit [Fintype Γ.Store] in
theorem draw_cancels (x : Γ.Input) (T : Table Γ K) (b : Prop) : mean (draw x T) (fun r => ind (b ∨ Cancels r.2)) ≤ ind (b ∨ Cancels T) + (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rcases h : T x with _ | v
  · rw [show draw x T = _ from ro_none _ h, mean_map]
    by_cases n : ∃ l, MvPolynomial.eval (Γ.w x) (Γ.f x l) ≠ 0
    · rw [← mean_form n 0, ← mean_const (unif (L → K)) (ind (b ∨ Cancels T)), ← mean_add]
      refine mean_mono _ fun v _ => (ind_mono ?_).trans (ind_or_le _ _)
      rintro (hb | ⟨y, χ, e, f⟩)
      · exact .inl (.inl hb)
      by_cases s : y = x
      · subst s; simp only [update_self, Option.some.injEq] at e; subst e; exact .inr f.2
      · exact .inl (.inr ⟨y, χ, (update_of_ne s _ _).symm.trans e, f⟩)
    · refine (mean_le _ fun v _ => ind_mono (Or.imp_right ?_)).trans le_self_add
      rintro ⟨y, χ, e, f⟩
      exact ⟨y, χ, (update_of_ne (by rintro rfl; exact n f.1) _ _).symm.trans e, f⟩
  · rw [show draw x T = _ from ro_some _ h, mean_pure]; exact le_self_add

omit [Fintype Γ.Store] in
theorem run_le [Fintype Γ.Chain] (hf : ∀ x l, (Γ.f x l).totalDegree ≤ 19) (Δ : Γ.Store → K) (p : Prog (Γ.Call K) (Γ.Reply K) Unit) : ∀ h T E b, p.Calls hashes h →
    mean (lawWith (host Δ) p ((T, E), b)) (fun r => ind r.2.2) ≤ ind (b ∨ Cancels T) + h * (Fintype.card K : ℝ≥0∞)⁻¹ + ∑ c, rooted c Δ p T E := by
  induction p with
  | ret => intro h T E b _; exact (mean_pure ..).trans_le ((ind_mono .inl).trans (le_self_add.trans le_self_add))
  | draw p k ih =>
    intro h T E b hp
    simp only [rooted, ← mean_sum]
    rw [← mean_const p (ind _ + _), ← mean_add]
    exact (mean_bind ..).trans_le (mean_mono _ fun a _ => ih a h T E b (hp a))
  | ask x k ih =>
    intro h T E b hp
    have step {g : (L → K) × Table Γ K → ℝ≥0∞} {R : Γ.Chain → (L → K) × Table Γ K → ℝ≥0∞} (x : Γ.Input) {h : ℕ} (h1 : 1 ≤ h)
        (le : ∀ r ∈ (draw x T).support, g r ≤ ind (b ∨ Cancels r.2) + (h - 1 : ℕ) * (Fintype.card K : ℝ≥0∞)⁻¹ + ∑ c, R c r) :
        mean (draw x T) g ≤ ind (b ∨ Cancels T) + h * (Fintype.card K : ℝ≥0∞)⁻¹ + ∑ c, mean (draw x T) (R c) := by
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (mean_mono _ le).trans ?_
      rw [mean_add, mean_add_const, mean_sum, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
      gcongr; exact draw_cancels x T b
    cases x with
    | guess s G => exact (mean_bind ..).trans_le ((mean_pure' ..).trans_le (ih _ h T _ b (hp.2 _)))
    | weigh x => exact (mean_bind ..).trans_le ((mean_map ..).trans_le (step x hp.1 fun r _ => ih _ _ _ E b (hp.2 _)))
    | check x m M U Y =>
      refine (mean_bind ..).trans_le ((mean_map ..).trans_le (step x hp.1 fun r hr => ?_))
      simp only [passes_iff]
      by_cases root : Γ.chain (Γ.store x) ∉ E ∧ gap (Γ.f x) r.1 m (Γ.w x) M U Y ≠ 0 ∧ (gap (Γ.f x) r.1 m (Γ.w x) M U Y).eval (Δ (Γ.store x)) = 0
      · refine (mean_ind_le_one ..).trans (le_add_left (le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (mem_univ (Γ.chain (Γ.store x))))))
        exact (if_pos ⟨rfl, root⟩).symm
      · refine (ih _ _ r.2 E _ (hp.2 _)).trans (add_le_add (add_le_add_left (ind_mono ?_) _) (sum_le_sum fun c _ => le_of_eq (if_neg ?_).symm))
        · rintro ((hb | ⟨ok, n | n⟩) | d)
          · exact .inl hb
          · exact absurd ⟨ok.1, n, ok.2⟩ root
          · refine .inr ⟨x, r.1, by rw [(mem_ro _ hr).1, update_self], n, ?_⟩
            rw [← (top_gap (χ := r.1) (hf x) m (Γ.w x) M U Y).2, by_contra fun z => root ⟨ok.1, z, ok.2⟩, coeff_zero]
          · exact .inr d
        · rintro ⟨rfl, n⟩; exact root n

theorem sound : Sound := by
  intro F K V L _ _ _ _ _ Γ _ _ adv q h hf hq hh
  have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by simp
  refine (chance_le (c := h * (Fintype.card K : ℝ≥0∞)⁻¹ + Fintype.card Γ.Chain * (q * (19 / Fintype.card K))) (by finiteness) ?_).trans_eq ?_
  · rw [mean_bind]
    refine (mean_mono _ fun Δ _ => run_le hf Δ adv h _ _ _ hh).trans ?_
    rw [ind_neg (by rintro (b | ⟨x, χ, e, -⟩); exacts [b, nomatch e]), zero_add, mean_add, mean_const, mean_sum]
    refine add_le_add_right ((sum_le_card_nsmul _ _ _ fun c _ => ?_).trans_eq (nsmul_eq_mul ..)) _
    rw [mean_mix c]
    exact mean_le _ fun a _ => rooted_le hf c a adv q _ _ (hq c)
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    ring

abbrev sc (F : Type) [Field F] (n : ℕ) : Scene F Unit Unit := ⟨Fin n, Fin n, Fin n, id, id, fun _ _ => 1, fun _ _ => 0⟩
/-- One check for each block of 19 keys, on one store and one weight. -/
def checksQ (F : Type) [Field F] {K : Type} [Field K] {n : ℕ} (s : Fin n) (χ : Unit → K) : List (Finset K) → Prog ((sc F n).Call K) ((sc F n).Reply K) Unit
  | [] => .ret ()
  | B :: l => .ask (.check s 0 0 0 fun e => (C (χ ()) * (X ^ 19 - ∏ r ∈ B, (X - C r))).coeff e) fun _ => checksQ F s χ l
def triesQ (F : Type) [Field F] {K : Type} [Field K] (Bs : List (Finset K)) (G : Finset K) {n : ℕ} : List (Fin n) → Prog ((sc F n).Call K) ((sc F n).Reply K) Unit
  | [] => .ret ()
  | s :: l => .ask (.guess s G) fun ok : Prop => if ok then .ask (.weigh s) fun χ : Unit → K => checksQ F s χ Bs else triesQ F Bs G l
theorem shortQ (F K : Type) [Field F] [Field K] [Algebra F K] [Fintype K] (n : ℕ) (Bs : List (Finset K)) (G : Finset K) (size : ∀ B ∈ Bs, #B = 19) (cover : ∀ x ∈ G, ∃ B ∈ Bs, x ∈ B) :
    ∃ adv : Prog ((sc F n).Call K) ((sc F n).Reply K) Unit, adv.Calls (Scene.checks .univ) Bs.length ∧ adv.Calls Scene.hashes (Bs.length + 1) ∧
      n * (#G / Fintype.card K : ℝ) - n.choose 2 * (#G / Fintype.card K : ℝ) ^ 2 ≤ @Scene.fooled F _ _ _ (sc F n) K _ _ _ _ (Fin.fintype n) adv := by
  have callsC (o : (sc F n).Call K → Bool) (s : Fin n) (χ : Unit → K) (l : List (Finset K)) : ∀ m, l.length ≤ m → (checksQ F s χ l).Calls o m := by
    induction l with
    | nil => intros; trivial
    | cons B l ih =>
      intro m hm
      rw [List.length_cons] at hm
      have b := Bool.toNat_le (o (.check s 0 0 0 fun e => (C (χ ()) * (X ^ 19 - ∏ r ∈ B, (X - C r))).coeff e))
      exact ⟨by omega, fun _ => ih _ (by omega)⟩
  have calls (o : (sc F n).Call K → Bool) (m : ℕ) (ho : ∀ s G, o (.guess s G) = false) (hm : ∀ s, (o (.weigh s)).toNat + Bs.length ≤ m) (l) : (triesQ F Bs G l).Calls o m := by
    induction l with
    | nil => trivial
    | cons s l ih =>
      refine ⟨by simp [ho], fun ok : Prop => ?_⟩
      rw [ho]
      beta_reduce
      by_cases h : ok
      · rw [if_pos h]; exact ⟨le_of_add_le_left (hm s), fun _ => callsC o s _ _ _ (Nat.le_sub_of_add_le' (hm s))⟩
      · rw [if_neg h]; exact ih
  have low (B : Finset K) (hB : #B = 19) (c : K) : (C c * (X ^ 19 - ∏ r ∈ B, (X - C r))).natDegree < 19 := by
    have m : (∏ r ∈ B, (X - C r)).Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r
    have d : (∏ r ∈ B, (X - C r)).natDegree = 19 := by rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]; simp [hB]
    refine (natDegree_C_mul_le ..).trans_lt (Nat.lt_succ_iff.2 (natDegree_le_pred (n := 19) ((natDegree_sub_le (X ^ 19) (∏ r ∈ B, (X - C r))).trans (by simp [d])) ?_))
    rw [coeff_sub, coeff_X_pow_self, ← d, m.coeff_natDegree, sub_self]
  have runs (Δ : Fin n → K) (s : Fin n) (χ : Unit → K) (E : Set (Fin n)) (hs : s ∉ E) (l : List (Finset K)) : ∀ (T : Fin n → Option (Unit → K)) (bad : Prop), T s = some χ → (∀ B ∈ l, #B = 19) →
      ind (bad ∨ ∃ B ∈ l, Δ s ∈ B) ≤ mean (lawWith (host (Γ := sc F n) Δ) (checksQ F s χ l) ((T, E), bad)) fun r => ind r.2.2 := by
    induction l with
    | nil => intro T bad _ _; exact (ind_mono fun h => h.resolve_right (by simp)).trans (Eq.ge (mean_pure ..))
    | cons B l ih =>
      intro T bad hT sz
      refine le_trans ?_ ((mean_bind ..).trans (mean_map ..)).ge
      refine le_mean _ fun r hr => ?_
      have same : r.1 = χ := (mem_ro _ hr).2 _ hT
      have keep : r.2 s = some χ := by rw [(mem_ro _ hr).1]; simp [same]
      refine le_trans (ind_mono ?_) (ih r.2 _ keep fun B' h => sz B' (by simp [h]))
      rintro (b | ⟨B', hB', z⟩)
      · exact .inl (.inl b)
      rcases List.mem_cons.1 hB' with rfl | h
      · refine .inl (.inr ⟨⟨hs, ?_⟩, .inr ⟨(), by simp⟩⟩)
        show side _ r.1 (Δ s) _ _ = ∑ e : Fin 19, (C (χ ()) * (X ^ 19 - ∏ r ∈ B', (X - C r))).coeff e * Δ s ^ e.val
        refine Eq.trans ?_ ((eval_eq_sum_range' (low _ (sz _ (by simp)) _) (Δ s)).trans (sum_range fun e => (C (χ ()) * (X ^ 19 - ∏ r ∈ B', (X - C r))).coeff e * Δ s ^ e))
        rw [same]
        simp [side, sum_range_succ, MvPolynomial.homogeneousComponent_eq_zero, eval_prod, prod_eq_zero z]
      · exact .inr ⟨B', h, z⟩
  have wins (Δ : Fin n → K) (l : List (Fin n)) : ∀ E : Set (Fin n), l.Nodup → (∀ s ∈ l, s ∉ E) →
      ind (∃ s ∈ l, Δ s ∈ G) ≤ mean (lawWith (host (Γ := sc F n) Δ) (triesQ F Bs G l) ((fun _ => none, E), False)) fun r => ind r.2.2 := by
    induction l with
    | nil => intros; simp
    | cons s l ih =>
      intro E nd free
      refine le_trans ?_ ((mean_bind ..).trans (mean_pure' ..)).ge
      by_cases z : Δ s ∈ G
      · have ok : (sc F n).chain s ∉ E ∧ Δ s ∈ (G : Set K) := ⟨free s (by simp), z⟩
        simp only [if_pos ok]
        refine (ind_le_one _).trans (le_trans ?_ ((mean_bind ..).trans (mean_map ..)).ge)
        refine le_mean _ fun r hr => le_trans (le_of_eq (ind_pos (.inr (cover _ z))).symm) (runs Δ s r.1 E ok.1 Bs r.2 False ?_ size)
        rw [(mem_ro _ hr).1]; simp
      · have no : ¬ ((sc F n).chain s ∉ E ∧ Δ s ∈ (G : Set K)) := fun h => z h.2
        simp only [if_neg no]
        refine le_trans (ind_mono (p' := ∃ s ∈ l, Δ s ∈ G) fun ⟨t, ht, e⟩ => ⟨t, (List.mem_cons.1 ht).resolve_left fun d => z (d ▸ e), e⟩) (ih _ nd.of_cons fun t ht => ?_)
        rintro (rfl | h)
        exacts [nd.notMem ht, free t (by simp [ht]) h]
  refine ⟨triesQ F Bs G (List.finRange n), calls _ _ (fun _ _ => rfl) (fun _ => by simp [Scene.checks]) _, calls _ _ (fun _ _ => rfl) (fun _ => by simp [Scene.hashes, add_comm]) _, ?_⟩
  refine (chance_some n G).trans ?_
  have all (Δ : Fin n → K) := (ind_mono (p := ∃ s, Δ s ∈ G) fun ⟨s, e⟩ => ⟨s, List.mem_finRange s, e⟩).trans (wins Δ _ ∅ (List.nodup_finRange _) fun _ _ h => h)
  generalize triesQ F Bs G (List.finRange n) = p at all
  rw [fooled, chance_eq, chance_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (le_of_le_of_eq ?_ (mean_bind ..).symm)
  convert mean_mono (unif (Fin n → K)) fun Δ _ => all Δ
theorem short : Short := fun F K _ _ _ _ => shortQ F K

end Glaze.Vole
