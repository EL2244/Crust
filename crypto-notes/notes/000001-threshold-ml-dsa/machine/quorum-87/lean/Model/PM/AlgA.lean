import Model.PM.Stmt
import Model.Sign.Encode
/-! Two signatures with one point. -/
namespace E2E.PM.Al
open Lean.Grind Sig Sig.Pack Sig.Encode Sig.Assemble
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

theorem coef_ext {a b : Rq} (h : ∀ j, j < 256 → coef a j % 𝐪 = coef b j % 𝐪) : a = b := by
  rw [← ofInts_coef a, ← ofInts_coef b]; exact ofInts_congr h
theorem ofInts_sub (f g : Nat → Int) : ofInts (fun j => f j - g j) = ofInts f - ofInts g :=
  coef_ext (fun j hj => by rw [coef_sub, coef_ofInts _ hj, coef_ofInts _ hj, coef_ofInts _ hj]; omega)
theorem matVec_sub (A : Nat → Nat → Rq) (y u : Nat → Rq) (i : Nat) :
    matVec A (fun l => y l - u l) i = matVec A y i - matVec A u i := by
  unfold matVec; rw [← sumTo_sub]; exact sumTo_congr (fun _ _ => by grind)
theorem matVec_congr (A : Nat → Nat → Rq) {y u : Nat → Rq} (h : ∀ l, l < 7 → y l = u l) (i : Nat) :
    matVec A y i = matVec A u i := by
  unfold matVec; exact sumTo_congr (fun l hl => by rw [h l hl])
theorem z_le {σ : Bytes} (s : ShortZ (sigZ σ)) {l j : Nat} (hl : l < 7) (hj : j < 256) :
    -524167 ≤ sigZ σ l j ∧ sigZ σ l j ≤ 524167 := by
  have r := sigZ_range σ l j
  have s := s l hl j hj
  rw [norm_centred _ (by omega)] at s
  omega
theorem hint_unique (r w1 : Int) (h : Bool) (e : MLDSA.useHint 261888 h r = w1) : h = hintBit r w1 := by
  have sp := MLDSA.decompose_spec valid r
  have u := MLDSA.useHint_cases 261888 h r
  rw [e] at u
  unfold hintBit
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceNeg] at sp u
  rcases u with ⟨rfl, u⟩ | ⟨rfl, -, u⟩ | ⟨rfl, -, u⟩
  · simp [u]
  · symm; rw [bne_iff_ne]; omega
  · symm; rw [bne_iff_ne]; omega
theorem useHints_range (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : 0 ≤ useHints A t1 c z h i j ∧ useHints A t1 c z h i j < 16 :=
  MLDSA.useHint_range valid _ _
theorem window_of_useHint (r : Int) (h : Bool) : Window r (MLDSA.useHint 261888 h r) := by
  have e := hint_unique r _ h rfl
  exact (hint_exact r _ (MLDSA.useHint_range valid h r)).1 (by rw [← e])
theorem window_width {r r' w1 : Int} (a : Window r w1) (b : Window r' w1) :
    -1047552 ≤ cmod (r' - w1 * 523776) 𝐪 - cmod (r - w1 * 523776) 𝐪 ∧
    cmod (r' - w1 * 523776) 𝐪 - cmod (r - w1 * 523776) 𝐪 ≤ 1047552 := by
  unfold Window at a b
  generalize cmod (r - w1 * 523776) 𝐪 = x at *
  generalize cmod (r' - w1 * 523776) 𝐪 = y at *
  by_cases h0 : w1 = 0
  · rw [if_pos h0, if_neg (by omega)] at a b; omega
  · by_cases h15 : w1 = 15
    · rw [if_neg h0, if_pos h15] at a b; omega
    · rw [if_neg h0, if_neg h15] at a b; omega
theorem window_cancel (a b : Rq) (w : Nat → Int) :
    a - b + ofInts (fun j => cmod (coef b j - w j * 523776) 𝐪 - cmod (coef a j - w j * 523776) 𝐪) = 0 := by
  refine coef_ext (fun j hj => ?_)
  rw [coef_add, coef_sub, coef_ofInts _ hj, coef_zero]
  have c1 := (cmod_q (coef a j - w j * 523776)).2.2
  have c2 := (cmod_q (coef b j - w j * 523776)).2.2
  generalize cmod (coef a j - w j * 523776) 𝐪 = x at *
  generalize cmod (coef b j - w j * 523776) 𝐪 = y at *
  generalize coef a j = r at *
  generalize coef b j = r' at *
  generalize w j = v at *
  omega
theorem approx_sub (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z z' : Nat → Nat → Int) (i : Nat) :
    matVec A (fun l => ofInts (fun j => z l j - z' l j)) i = approx A t1 c z i - approx A t1 c z' i := by
  rw [matVec_congr A (fun l _ => ofInts_sub (z l) (z' l)), matVec_sub]
  unfold approx
  generalize matVec A (fun l => ofInts (z l)) i = x
  generalize matVec A (fun l => ofInts (z' l)) i = y
  generalize t1 i = t
  grind

theorem w1_spec {E : Env} {k : Key} {σ : Bytes} {w} (h : sigW1 E k σ = some w) : σ.length = 4627 ∧ ShortZ (sigZ σ) ∧
    ∃ g, sigH σ = some g ∧ w = useHints (E.xa k.ρ) (fun i => ofInts fun j => k.t1 i j) (toq (E.sib (sigC σ))) (sigZ σ) g := by
  unfold sigW1 at h
  split at h
  · next c =>
    obtain ⟨g, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c.1, c.2, g, e, rfl⟩
  · cases h

theorem z_ne {E : Env} {k : Key} {σ σ' : Bytes} {w w'} (b : IsBytes σ) (b' : IsBytes σ') (ne : σ ≠ σ') (h : sigW1 E k σ = some w)
    (h' : sigW1 E k σ' = some w') (e : w1Encode w = w1Encode w') (c : sigC σ = sigC σ') : ∃ n, n < 1792 ∧ sigFlat σ n ≠ sigFlat σ' n := by
  obtain ⟨l, s, g, u, rfl⟩ := w1_spec h
  obtain ⟨l', s', g', u', rfl⟩ := w1_spec h'
  rw [← c] at e
  have hw := w1Encode_inj (useHints_range _ _ _ _ _) (useHints_range _ _ _ _ _) e
  apply Classical.byContradiction
  intro hn
  have hz : ∀ l j, l < 7 → j < 256 → sigZ σ l j = sigZ σ' l j := fun l j hl hj =>
    Classical.byContradiction fun x => hn ⟨256 * l + j, by omega, by
      unfold sigFlat; rwa [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]⟩
  have hh : ∀ i j, i < 8 → j < 256 → g i j = g' i j := fun i j hi hj => by
    have e := hw i j hi hj
    unfold useHints at e
    rw [← approx_congr _ _ _ hz] at e
    exact MLDSA.useHint_inj valid _ _ _ e
  apply ne
  rw [← sig_canonical σ l b g u, ← sig_canonical σ' l' b' g' u', ← c]
  exact sigEncode_congr _ hz hh
theorem flat_le {E : Env} {k : Key} {σ : Bytes} {w} (h : sigW1 E k σ = some w) {n : Nat} (hn : n < 1792) :
    -524167 ≤ sigFlat σ n ∧ sigFlat σ n ≤ 524167 := z_le (w1_spec h).2.1 (by omega) (by omega)
theorem polys_cmod (D : Nat → Rq) (i : Nat) : polysQ (fun n => cmod (coef (D (n / 256)) (n % 256)) 8380417) i = D i := by
  rw [← ofInts_cmod (D i)]
  exact ofInts_congr fun j hj => by dsimp only; rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem cmod_le {x u : Int} {β : Nat} (h : x % 8380417 = u % 8380417) (a : -(β : Int) ≤ u ∧ u ≤ β) (b : β ≤ 4000000) :
    (cmod x 8380417).natAbs ≤ β := by
  have := cmod_q x
  generalize cmod x 8380417 = y at *
  omega
theorem twin {E : Env} {k : Key} {σ σ' : Bytes} {w w'} (b : IsBytes σ) (b' : IsBytes σ') (ne : σ ≠ σ') (h : sigW1 E k σ = some w)
    (h' : sigW1 E k σ' = some w') (e : w1Encode w = w1Encode w') (c : sigC σ = sigC σ') (t : List Fields.Fq) :
    (sisOf E ⟨k.ρ, []⟩ σ σ' 0 0).Ok sisStd (E.xa k.ρ) t := by
  obtain ⟨n0, n1, n2⟩ := z_ne b b' ne h h' e c
  have c0 : ∀ n, (E.sib (sigC σ) - E.sib (sigC σ')).coeff n = 0 := fun n => by
    rw [c, show E.sib (sigC σ') - E.sib (sigC σ') = 0 by grind]; exact NP.zero_f _
  have c1 : ofInts (E.sib (sigC σ) - E.sib (sigC σ')).coeff = 0 :=
    coef_ext fun j hj => by rw [coef_ofInts _ hj, c0, coef_zero]; rfl
  unfold sisOf Sis.Ok
  dsimp only
  rw [c1]
  refine ⟨fun n hn => ?_, fun n _ => by rw [c0]; exact Nat.le_refl 0, fun n hn => ?_, .inl ⟨n0, n1, by omega⟩, fun i _ => ?_⟩
  · have := flat_le h hn; have := flat_le h' hn; show _ ≤ 1048334; omega
  · obtain ⟨l, s, g, u, rfl⟩ := w1_spec h
    obtain ⟨l', s', g', u', rfl⟩ := w1_spec h'
    rw [← c] at e
    have hw := w1Encode_inj (useHints_range _ _ _ _ _) (useHints_range _ _ _ _ _) e (n / 256) (n % 256) (by omega) (by omega)
    generalize (fun i => ofInts fun j => (k.t1 i j : Int)) = t1 at *
    generalize toq (E.sib (sigC σ)) = ch at *
    have z : polysQ (fun n => sigFlat σ n - sigFlat σ' n - offV 0 n + offV 0 n) = fun l => ofInts fun j => sigZ σ l j - sigZ σ' l j :=
      funext fun l => ofInts_congr fun j hj => by
        unfold sigFlat; dsimp only; rw [show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]; congr 1; omega
    rw [z, approx_sub _ t1 ch]
    have x := window_cancel (approx (E.xa k.ρ) t1 ch (sigZ σ) (n / 256)) (approx (E.xa k.ρ) t1 ch (sigZ σ') (n / 256))
      (useHints (E.xa k.ρ) t1 ch (sigZ σ) g (n / 256))
    have y := window_width (w1 := useHints (E.xa k.ρ) t1 ch (sigZ σ) g (n / 256) (n % 256)) (window_of_useHint _ (g (n / 256) (n % 256)))
      (by rw [hw]; exact window_of_useHint _ (g' (n / 256) (n % 256)))
    refine cmod_le (β := 1047552) ?_ y (by omega)
    generalize approx (E.xa k.ρ) t1 ch (sigZ σ) (n / 256) = p at *
    generalize approx (E.xa k.ρ) t1 ch (sigZ σ') (n / 256) = p' at *
    generalize polyQ _ 0 (n / 256) = r
    have v : ∀ o : Rq, p - p' + o = 0 → 0 * r - (p - p') = o := fun o _ => by grind
    rw [v _ x, coef_ofInts _ (show n % 256 < 256 by omega)]
    omega
  · rw [polys_cmod fun i => 0 * polyQ (fun x => ([] : List Fields.Fq).getD x 0) 0 i - matVec (E.xa k.ρ) _ i]
    grind

end E2E.PM.Al
