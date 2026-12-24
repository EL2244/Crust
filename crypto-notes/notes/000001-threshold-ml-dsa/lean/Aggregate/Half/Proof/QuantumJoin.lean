import Aggregate.Half.Proof.QuantumCode
open Aggregate.Half.Proof Aggregate.Quantum.Tables

/-! # The half aggregate for quantum adversaries that call SHAKE256: means and claims -/

noncomputable section
namespace Aggregate.Half
open Classical Common MeasureTheory Aggregate.Form Function Finset Digest.Family _root_.Quantum Aggregate.Quantum Aggregate.Proof
open Aggregate.Quantum.Tables hiding forger
open Common.Threshold.Witness (measurable_fixed lazy_eq_lintegral)
open Fips204 (real Bound Long xofOf world tables)
open Aggregate.Flat (addr Addr)
open Aggregate.Flat.Ring (source)
open scoped ENNReal
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

/-! ## Means over the oracle -/
instance : IsProbabilityMeasure tables := by unfold tables; infer_instance
theorem mean_under {ι : Type} [Fintype ι] {adv : (Bytes → Long) → ℝ} {c : ℝ} {a p f : ι → (Bytes → Long) → ℝ≥0∞} {w x : ι → ℝ}
    (ma : ∀ i, Measurable (a i) ∧ ∀ T, a i T ≤ 1) (mp : ∀ i, Measurable (p i) ∧ ∀ T, p i T ≤ 1)
    (mf : ∀ i, Measurable (f i) ∧ ∀ T, f i T ≤ 1) (h0 : ∀ T, 0 ≤ adv T)
    (h : ∀ T, adv T ≤ c + ∑ i, ((a i T).toReal - (p i T).toReal + (f i T).toReal + w i))
    (hx : ∀ i, (∫⁻ T, a i T ∂tables).toReal - (∫⁻ T, p i T ∂tables).toReal + (∫⁻ T, f i T ∂tables).toReal + w i ≤ x i) :
    MeanUnder adv (c + ∑ i, x i) := by
  have one {g : (Bytes → Long) → ℝ≥0∞} (u : Measurable g ∧ ∀ T, g T ≤ 1) : Integrable (fun T => (g T).toReal) tables ∧
      ∫ T, (g T).toReal ∂tables = (∫⁻ T, g T ∂tables).toReal :=
    ⟨integrable_toReal_of_lintegral_ne_top u.1.aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono u.2).trans (by simp))),
      integral_toReal u.1.aemeasurable (.of_forall fun T => (u.2 T).trans_lt ENNReal.one_lt_top)⟩
  have each (i) : Integrable (fun T => (a i T).toReal - (p i T).toReal + (f i T).toReal + w i) tables :=
    (((one (ma i)).1.sub (one (mp i)).1).add (one (mf i)).1).add (integrable_const _)
  have all := (integrable_const (μ := tables) c).add (integrable_finsetSum univ fun i _ => each i)
  refine ⟨fun T => ENNReal.ofReal (c + ∑ i, ((a i T).toReal - (p i T).toReal + (f i T).toReal + w i)),
    (measurable_const.add (Finset.measurable_sum _ fun i _ => ((((ma i).1.ennreal_toReal.sub (mp i).1.ennreal_toReal).add
      (mf i).1.ennreal_toReal).add measurable_const))).ennreal_ofReal, fun T => ENNReal.ofReal_le_ofReal (h T), ?_⟩
  refine (ofReal_integral_eq_lintegral_ofReal all (.of_forall fun T => (h0 T).trans (h T))).ge.trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (integral_add (integrable_const c) (integrable_finsetSum univ fun i _ => each i)).le.trans (add_le_add (by simp) ?_)
  refine (integral_finsetSum _ fun i _ => each i).le.trans (sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hx i))
  refine (integral_add (((one (ma i)).1.sub (one (mp i)).1).add (one (mf i)).1) (integrable_const _)).trans
    (congrArg₂ (· + ·) ((integral_add ((one (ma i)).1.sub (one (mp i)).1) (one (mf i)).1).trans (congrArg₂ (· + ·)
      ((integral_sub (one (ma i)).1 (one (mp i)).1).trans (congrArg₂ (· - ·) (one (ma i)).2 (one (mp i)).2)) (one (mf i)).2))
    (by simp))
section Tables
variable {Place E κ : Type} (p : Prog (Place ⊕ Bytes) (Two (fun _ => E) fun _ => Long) Prop)
/-- The chance of a test on tables from `μ`, with SHAKE256 fixed. -/
def chanceAt (μ : PMF κ) (tab : κ → Place → E) (T : Bytes → Long) : ℝ≥0∞ := ∑' k, μ k * wp (p.via (tabled (tab k) T)) ind
theorem chanceAt_mean (μ : PMF κ) (tab : κ → Place → E) : (Measurable (chanceAt p μ tab) ∧ ∀ T, chanceAt p μ tab T ≤ 1) ∧
    ∫⁻ T, chanceAt p μ tab T ∂tables = ∑' k, μ k * wp (Lazy.Proof.onTable (aside (fun _ => unif Long) p) (tab k)) ind := by
  let low (T₀ : Place → E) : (c : Place ⊕ Bytes) → Prog Bytes (fun _ => Long) (Two (fun _ => E) (fun _ => Long) c) :=
    fun | .inl β => .ret (T₀ β) | .inr y => call y
  have pt (a : Prop) : (PMF.pure a) True = ind a := by
    rw [PMF.pure_apply, ind]; exact ite_congr (propext ⟨fun e => e ▸ trivial, fun e => (eq_true e).symm⟩) (fun _ => rfl) fun _ => rfl
  have fx (T₀ T) (p : Prog (Place ⊕ Bytes) (Two (fun _ => E) fun _ => Long) Prop) : fixed T (p.via (low T₀)) True = wp (p.via (tabled T₀ T)) ind := by
    induction p with
    | ret a => exact pt a
    | draw ν k ih => exact (PMF.bind_apply ..).trans (tsum_congr fun x => congrArg _ (ih x))
    | ask c k ih => rcases c with β | y <;> exact ih _
  have lz (T₀ L) (p : Prog (Place ⊕ Bytes) (Two (fun _ => E) fun _ => Long) Prop) : lazy (fun _ => unif Long) (p.via (low T₀)) L True =
      wp (Lazy.Proof.onTable (Prod.fst <$> p.serve (keeps fun _ => unif Long) L) T₀) ind := by
    induction p generalizing L with
    | ret a => exact pt a
    | draw ν k ih => exact (PMF.bind_apply ..).trans (tsum_congr fun x => congrArg _ (ih x L))
    | ask c k ih =>
      rcases c with β | y
      · exact ih _ L
      · change lazy _ (.ask y fun v => (k v).via (low T₀)) L True = wp (Lazy.Proof.onTable (Prod.fst <$>
          (keeps (V := fun _ : Place => E) _ (.inr y) L).bind fun r => (k r.1).serve (keeps fun _ => unif Long) r.2) T₀) ind
        cases e : L y with
        | some v => simp only [lazy, keeps, e]; exact ih v L
        | none => simp only [lazy, keeps, e]; exact (PMF.bind_apply ..).trans (tsum_congr fun x => congrArg _ (ih x _))
  let q : Prog Bytes (fun _ => Long) Prop := .draw μ fun k => p.via (low (tab k))
  have e : chanceAt p μ tab = fun T => fixed T q True :=
    funext fun T => ((PMF.bind_apply ..).trans (tsum_congr fun k => congrArg _ (fx _ T p))).symm
  rw [e]
  exact ⟨⟨Threshold.Witness.measurable_fixed q True, fun T => PMF.coe_le_one _ _⟩, (lazy_eq_lintegral (fun _ => unif Long) q True fun _ => none).symm.trans
    ((PMF.bind_apply ..).trans (tsum_congr fun k => congrArg _ (lz _ _ p)))⟩
end Tables

/-! ## The solver of ring-LWE -/
section Solver
variable {I G Z Z' E κ α : Type} {RG : G → Type} {V : Z → Type} {V' : Z' → Type}
/-- Answers of the first family by `g`, with the second family passed on. -/
def past (g : I → Prog G RG E) : (c : I ⊕ Z) → Prog (G ⊕ Z) (Two RG V) (Two (fun _ => E) V c)
  | .inl i => (g i).via fun x => call (R := Two RG V) (.inl x)
  | .inr z => call (R := Two RG V) (.inr z)
theorem aside_past (ν : (z : Z) → PMF (V z)) (g : I → Prog G RG E) (p : Prog (I ⊕ Z) (Two (fun _ => E) V) α) :
    (aside ν p).via g = aside ν (p.via (past g)) := by
  have up' {β : Type} (r : Prog G RG β) (L) : (r.via fun x => call (R := Two RG V) (.inl x)).serve (keeps ν) L = (·, L) <$> r := by
    induction r with
    | ret a => rfl
    | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, aside, via_map, via_serve, serve_via]
  refine congrArg (fun h => _ <$> Prog.serve h p _) (funext₂ fun c L => ?_)
  rcases c with i | z
  · exact ((via_map ..).trans (congrArg _ (via_call ..))).trans (up' _ L).symm
  · refine Eq.trans ?_ (serve_call (keeps ν) (.inr z) L).symm
    simp only [keeps]; split <;> rfl
theorem beside_relay (first : PMF κ) (ans : κ → I → Prog G RG E) (a : Unit → Prog (I ⊕ Z) (Two (fun _ => E) V) Prop) :
    (Tables.beside V (relaying first ans)).run a () = .draw first fun x => (a ()).via (past (ans x)) := by
  refine congrArg (Prog.draw first) (funext fun x => ?_)
  show ((a ()).serve _ x).bind _ = _
  induction a () with
  | ret r => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask c f ih =>
    rcases c with i | z
    · refine (bind_assoc' ..).trans ((congrArg (Prog.bind · _) (via_map ..)).trans ((bind_assoc' ..).trans ?_))
      exact congrArg (Prog.bind _) (funext ih)
    · exact congrArg (Prog.ask (R := Two RG V) (.inr z)) (funext ih)
theorem joined_run (a : Unit → Prog ((G ⊕ Z) ⊕ Z') (Two (Two RG V) V') α) :
    Tables.joined.run a () = thru toJoint (a ()) := by
  show ((a ()).serve _ ()).bind _ = _
  induction a () with
  | ret r => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask c f ih => rcases c with (x | z) | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem layer_caps {X : Attacker Unit (I ⊕ Z) (Two (fun _ => E) V) Prop} {G' : Type} {RG' : G' → Type} {Z₁ : Type} {V₁ : Z₁ → Type}
    (first : PMF κ) (ans : κ → I → Prog (G' ⊕ Z₁) (Two RG' V₁) E) (hp : ∀ x i, Law.Plain (fun _ => true) (ans x i) 2) {j q d n}
    (hX : X.Caps (fun _ => true) j q d n) (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν : (z : Z) → PMF (V z)) :
    let Y := (X.inside (Tables.beside V (relaying first ans))).inside Tables.joined
    Y.Caps (fun _ => true) (j * 2) q d (2 * n) ∧ Same (.draw first fun x => aside ν₁ ((aside ν (X.shadow ())).via (ans x)))
      (aside (both ν₁ ν) (Y.shadow ())) := by
  intro Y
  have pw : Law.Pointwise (fun _ => true) (fun _ => true) 2 (Tables.beside V (relaying first ans)).host := by
    rintro (i | z) x -
    · exact ⟨_, all_eq ▸ Tables.plain_up (hp x i), via_map ..⟩
    · exact ⟨call (R := Two _ V) (.inr z), by exact ⟨rfl, two_pos, fun _ => trivial⟩, rfl⟩
  have c₁ : (X.inside (Tables.beside V (relaying first ans))).Caps (fun _ => true) (j * 2) q d (2 * n) :=
    caps_inside (n := 0) X _ hX (fun _ => ends_true _) (fun _ _ _ => trivial) (fun c x => by
      obtain ⟨f, hf, e⟩ := pw c x rfl
      exact e ▸ ((plain_map _).2 hf).calls) (fun _ _ _ => trivial) fun f x hf => _root_.Quantum.plain_served pw hf x
  have c₂ := (joined_light (I := Unit) (α := Prop) (RG := RG') (V := V₁) (V' := V) fun _ => true)
  simp only [all_eq] at c₂
  refine ⟨c₂.caps c₁ fun _ => ends_true _, ?_⟩
  have s : Same (Y.shadow ()) (.draw first fun x => thru toJoint ((X.shadow ()).via (past (ans x)))) := by
    refine Same.trans' (inside_same _ _ c₁ c₂.point ()) (Same.trans' (run_same _ (fun i => inside_same X _ hX pw i) ()) ?_)
    rw [joined_run, beside_relay]; exact Same.refl' _
  refine Same.trans' ?_ (Same.symm' (Same.aside _ s))
  exact fun σ h s => congrArg first.bind (funext fun x => (congrArg (fun r => lawWith h (aside ν₁ r) s)
    (aside_past ν (ans x) _)).trans ((aside_joint ν₁ ν _).lawWith_eq h s))
theorem solver_same {p : Digest.Family.Params} {Place : Type} [Fintype Place] (S : Streams.Source (KeyMatrix p))
    {X : Attacker Unit (Place ⊕ Z) (Two (fun _ => S.X) V) Prop} {t e n} (hX : X.Caps (fun _ => true) 1 t e n)
    (ν : (z : Z) → PMF (V z)) (r : Fin p.width) (hp : ∀ {β : Type} (f : Fin p.width → Prog ((Place × Fin p.width) ⊕ Place)
      (Two (fun _ => Sample p) fun _ => Tables.Own p) β) (k : (Fin p.width → β) → Prog _ _ (KeyMatrix p)),
      (∀ i, Law.Plain (fun _ => true) (f i) 1) → (∀ x, Law.Plain (fun _ => true) (k x) 1) →
      Law.Plain (fun _ => true) ((each _ f).bind k) 2) :
    let Y := (((X.inside (Tables.beside _ (writing S.write))).inside Tables.joined).inside
      (Tables.beside _ (mixing p r))).inside Tables.joined
    Y.Caps (fun _ => true) 4 t e (4 * n) ∧ Lazy.lwe p (Lazy.mix p r (Streams.written S (aside ν (X.shadow ())))) =
      Lazy.lwe p (aside (both (fun _ => unif (Tables.Own p)) (both (fun _ => unif S.X) ν)) (Y.shadow ())) := by
  have one := layer_caps (.pure ()) (fun _ β => do
    let G ← call (R := Two (fun _ : Place => KeyMatrix p) fun _ : Place => S.X) (.inl β)
    pure (S.write (← call (R := Two _ _) (.inr β)) G)) (fun _ _ => ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩)
    hX (fun _ => unif S.X) ν
  have two := layer_caps (unif (Fin p.width → Secret p)) (fun k β => do
    let z ← each _ fun c => call (R := Two (fun _ : Place × Fin p.width => Sample p) fun _ : Place => Tables.Own p) (.inl (β, c))
    let y ← call (R := Two _ _) (.inr β)
    pure (Digest.Family.stack p (fun c => (z c).1) fun r' c => if r' < r then Digest.Family.lwe p (k r') (z c).1 (y r' c).1
      else if r' = r then (z c).2 else (y r' c).2))
    (fun _ _ => hp _ _ (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) fun _ => ⟨rfl, one_pos, fun _ => trivial⟩)
    one.1 (fun _ => unif (Tables.Own p)) (both (fun _ => unif S.X) ν)
  refine ⟨⟨two.1.1, fun i => (two.1.2 i).mono (fun _ v => v) le_rfl le_rfl (by omega)⟩,
    gap_congr _ fun T => Same.wp' (Same.via' ?_ _) _⟩
  have w : Same (Streams.written S (aside ν (X.shadow ()))) _ := Same.trans' (fun σ h s => by simp only [lawWith, PMF.pure_bind]; rfl) one.2
  refine Same.trans' ?_ two.2
  exact fun σ h s => congrArg (PMF.bind _) (funext fun k => Same.aside _ (Same.via' w _) σ h s)
end Solver
theorem plain_each {Q β : Type} {A : Q → Type} (f : Fin 1 → Prog Q A β) (hf : ∀ i, Law.Plain (fun _ => true) (f i) 1) :
    Law.Plain (fun _ => true) (each 1 f) 1 := (hf 0).bind (b := 0) fun _ => trivial
attribute [local irreducible] Flat.Ring.source in
theorem ring_term {X : Attacker Unit (Addr ⊕ Bytes) (Two (fun _ => source.X) fun _ => Long) Prop} {t e n}
    (hX : X.Caps (fun _ => true) 1 t e n) : (∀ r, (ringSolver X r).Caps (fun _ => true) 4 t e (4 * n)) ∧
    Lazy.gap (Streams.pointwise source Addr).make (aside (fun _ => unif Long) (X.shadow ())) ≤ ringTerm X := by
  have one (r) := solver_same source hX (fun _ => unif Long) r fun f k hf hk =>
    Law.Plain.bind (a := 1) (b := 1) (plain_each f hf) hk
  refine ⟨fun r => (one r).1, (Flat.carried.2.2.2.2 _).1.trans (sum_le_sum fun r _ => (one r).2.le.trans (le_of_eq ?_))⟩
  exact congrArg (fun ν => Lazy.lwe flatRing (aside ν _)) (funext fun z => by rcases z with _ | _ | _ <;> rfl)

/-! ## Small facts -/
section Facts
variable {Place : Type} [Fintype Place] {D : DigestScheme Place} (Wp : Lazy.Pointwise D)
theorem places_le (x : Shown) (hx : #x.signers ≤ 1024) : x.places.length ≤ 1024 := by
  rw [Flat.Shown.places, List.length_map, length_sort]; exact hx
theorem euf_one {Γ : Scheme} (f) : ENNReal.ofReal (Γ.euf .closed f) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _))
theorem euf_real {Γ : Scheme} (f) : Γ.euf .closed f =
    (0 : ℝ≥0∞).toReal - (0 : ℝ≥0∞).toReal + (ENNReal.ofReal (Γ.euf .closed f)).toReal + 0 := by
  rw [ENNReal.toReal_ofReal (by exact ENNReal.toReal_nonneg)]; simp
/-- The planted table that the coins `z` give. -/
def plantedBy (z : Wp.Secret × (Place → Wp.Coins)) (β : Place) : D.Entry := Wp.make z.1 (z.2 β)
theorem tilt_eq (hP : Wp.Lawful) {test : D.Table → Closed Prop} {p T} (e : ∀ T₀, wp (test T₀) ind = wp (p.via (tabled T₀ T)) ind) :
    onUniform test = (chanceAt p (unif D.Table) id T).toReal ∧ onPlanted test = (chanceAt p (unif _) (plantedBy Wp) T).toReal := by
  rw [onUniform, onPlanted, Aggregate.chance_eq, Aggregate.chance_eq, hP.1]
  simp only [bind_eq, sample_bind, wp_draw, e, Lazy.Proof.tsum_map, chanceAt]
  exact ⟨rfl, rfl⟩
theorem tilt_mean (p) : (∫⁻ T, chanceAt p (unif D.Table) id T ∂tables).toReal -
    (∫⁻ T, chanceAt p (unif _) (plantedBy Wp) T ∂tables).toReal ≤ Lazy.gap Wp.make (aside (fun _ => unif Long) p) := by
  rw [(chanceAt_mean ..).2, (chanceAt_mean ..).2, Lazy.gap, Lazy.Proof.onDemand_unif, Lazy.Proof.onDemand_eq,
    Lazy.Proof.unif_prod, abs_sub_comm]
  exact le_abs_self _
theorem MeanUnder.mono {adv x y} (v : MeanUnder adv x) (le : x ≤ y) : MeanUnder adv y :=
  v.imp fun _ w => ⟨w.1, w.2.1, w.2.2.trans (ENNReal.ofReal_le_ofReal le)⟩
end Facts

/-! ## The claims -/
variable {U : ℕ} {W : Type} [Fintype W] {K : ℕ} [Fintype system.In] [LinearOrder system.In] [Inhabited system.Out]
  [AddCommGroup system.Out] {Place : Type} [Fintype Place] {D : DigestScheme Place} (P : Shape D) {names : Shown → List Place}
  (b : Bound) {B : Seeker U W K D} {g : Budget} {h s : ℕ}
theorem hashing_shadow (kh T pk) : ((B.at P names b T).hashing kh (0 : ℕ → Digits flatRing)).shadow pk =
    ((B.hashing P names kh).shadow pk).via (answer P b T) :=
  (congrArg (Tree.shadow · B.start) (hashing_at P names b B kh T pk)).trans ((Fips204.Derived.shadow_serve ..).trans (id_map _))
theorem recording_shadow (T pk) : ((B.at P names b T).recording g (@compiled (shakeAt T)).extract).shadow pk =
    ((B.recording P names g).shadow pk).via (answer P b T) :=
  (congrArg (Tree.shadow · _) (recording_at P names b B g T pk)).trans ((Fips204.Derived.shadow_serve ..).trans (id_map _))
variable (hB : B.Meets g h s) (hn : ∀ x : Shown, #x.signers ≤ 1024 → (names x).length ≤ 1024) (hb : Bounded b)
  (Wp : Lazy.Pointwise D) (aim : (Fin U → Bytes) → Place) (u : Fin U)
theorem calls_eq : h + 4096 + 13 * U + (7 * b.tries + 2) * s = hashCalls b U h s := by unfold hashCalls; omega
include hB hn hb in
theorem hashing_reduces (kh kc) : ReducesQuantum b g.t g.e (hashCalls b U h s) s (querier P names b Wp aim u (B.hashing P names kh) kc)
    fun T => (Tables.forger Wp ((B.at P names b T).hashing kh (0 : ℕ → Digits flatRing)) aim (· = u) u kc).shadow :=
  have f := hashing_fair P hB hn kh
  reducesQuantum_of b hb _ (fun T => querier_same P b f Wp aim u T (hashing_shadow P b kh T)
    (hashing_reads (meets_at P b hB hn T) _) kc) (calls_eq (U := U) b ▸ querier_counts P b f Wp aim u kc)
include hB hn hb in
theorem recording_reduces (hL : ∀ T, (layoutAt P names b T).Local) (kc) : ReducesQuantum b g.t g.e (hashCalls b U h s) s
    (querier P names b Wp aim u (B.recording P names g) kc) fun T => (Tables.forger (F := formAt P b T) Wp
      ((B.at P names b T).recording g (@compiled (shakeAt T)).extract) aim (· = u) u kc).shadow :=
  have f := recording_fair P hB hn
  reducesQuantum_of b hb _ (fun T => querier_same P b f Wp aim u T (recording_shadow P b T)
    ((cores_claim _ g (hL T) (meets_at P b hB hn T)).1 _).2 kc) (calls_eq (U := U) b ▸ querier_counts P b f Wp aim u kc)
theorem plain_local (M T) : (layoutAt (plainShape b M) (fun _ => [()]) b T).Local := short _ _ fun T T' o _ => by
  obtain rfl : T = T' := funext fun _ => rfl
  exact ⟨fun _ => rfl, fun _ => .rfl, fun _ _ _ _ => rfl⟩
theorem digest_near (T) : (layoutAt (digestShape b) (·.places) b T).Local := short _ _ (@digest_local (shakeAt T) b)
theorem one_le (x : Shown) (_ : #x.signers ≤ 1024) : [()].length ≤ 1024 := by decide
theorem quantumJoined : QuantumJoined U W K := fun b _ _ _ u hb => ⟨fun _ _ => ⟨rfl, rfl, rfl⟩,
  fun _ kh kc hB => ⟨meets_at (digestShape b) b hB places_le, hashing_reduces (digestShape b) b hB places_le hb planted _ u kh kc⟩,
  fun M _ kc hB => ⟨meets_at (plainShape b M) b hB one_le,
    recording_reduces (plainShape b M) b hB one_le hb bare _ u (plain_local b M) kc⟩⟩
include hB hn hb in
/-- Both bounds by the digest, for each shape whose form meets the premises at each table. -/
theorem digest_means (hP : Wp.Lawful) (hL : ∀ T, (layoutAt P names b T).Local) {addr : Bytes → Place}
    (hp : ∀ o e, P.place o e = addr e.1) (hd : ∀ o w w' e, P.digest o w e = P.digest o w' e) {narrow wide}
    (hbd : D.Binds narrow) (hw : D.wide narrow ≤ wide) (hf : ∀ T, (formAt P b T).Faithful) {ε}
    (hE : ∀ T t s', QExtracts ((formAt P b T).at t s') (@compiled (shakeAt T)).extract ε) {kh kc}
    (wc : Keyed.Wise kc (2 * g.t + (g.m + 2 * g.L))) (wh : Keyed.Wise kh (2 * g.q + (g.n + g.c))) :
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let adv T := advantage (B.at P names b T).whole.shadow.machine
    let gap (R : OpenCore U D) strict u := Lazy.gap Wp.make (aside (fun _ => unif Long)
      ((R.inside (openTesting P names b Wp (aim u) u strict)).shadow ()))
    let rest u := priced b g.t g.e (hashCalls b U h s) s (querier P names b Wp (aim u) u (B.hashing P names kh) kc) + wide
    MeanUnder adv (ε g.q g.d g.n + ∑ u, (gap (B.recording P names g) True u + rest u)) ∧
    MeanUnder adv (U * ε g.q g.d g.n + ∑ u, (gap (B.hashing P names kh) False u + rest u)) := by
  intro aim adv gap rest
  have m := meets_at P b hB hn
  have J u := (hashing_reduces P b hB hn hb Wp (aim u) u kh kc).2.2
  have C T := cores_claim _ g (hL T) (m T)
  have S T := signed_readers (F := formAt P b T) (B.at P names b T) hP (hL T) (m T) (hE T) (addr := addr) hp hd hbd hw (hf T)
    (0 : ℕ → Digits flatRing) wc wh
  have fin {c : ℝ} (R : OpenCore U D) (strict) := fun H => mean_under (adv := adv) (c := c) (w := fun _ => wide)
    (x := fun u => gap R strict u + rest u) (fun u => (chanceAt_mean ((R.inside (openTesting P names b Wp (aim u) u strict)).shadow ())
      (unif D.Table) id).1) (fun u => (chanceAt_mean ((R.inside (openTesting P names b Wp (aim u) u strict)).shadow ())
      (unif _) (plantedBy Wp)).1) (fun u => ⟨(J u).1, fun T => euf_one _⟩) (fun _ => advantage_nonneg _) H
    fun u => (add_assoc ..).le.trans (add_le_add (tilt_mean Wp _) (add_le_add (J u).2 le_rfl))
  refine ⟨fin _ True fun T => ?_, fin _ False fun T => ?_⟩
  · refine (S T).1.trans (add_le_add le_rfl (sum_le_sum fun u _ => le_of_eq ?_))
    have e := tilt_eq Wp hP (tester_chance P b Wp (aim u) u (recording_fair P hB hn).caps T (recording_shadow P b T)
      ((C T).1 _).2 ((C T).1 _).1 hP (hL T) True)
    exact congrArg₂ (· - · + _ + wide) e.1 e.2
  · refine (S T).2.trans (add_le_add le_rfl (sum_le_sum fun u _ => le_of_eq ?_))
    have e := tilt_eq Wp hP (tester_chance P b Wp (aim u) u (hashing_fair P hB hn kh).caps T (hashing_shadow P b kh T)
      ((C T).2 kh _ wh).1 ((C T).2 kh _ wh).2 hP (hL T) False)
    exact congrArg₂ (· - · + _ + wide) e.1 e.2
theorem plain_mean (P : Shape (noDigest Loose)) {B : Seeker U W K (noDigest Loose)} (hB : B.Meets g h s) (hb : Bounded b)
    (hL : ∀ T, (layoutAt P (fun _ => [()]) b T).Local) (hf : ∀ T, (formAt P b T).Faithful) {ε}
    (hE : ∀ T t s', QExtracts ((formAt P b T).at t s') (@compiled (shakeAt T)).extract ε) {kc}
    (wc : Keyed.Wise kc (2 * g.t + (g.m + 2 * g.L))) :
    MeanUnder (fun T => advantage (B.at P (fun _ => [()]) b T).whole.shadow.machine) (ε g.q g.d g.n + ∑ u,
      priced b g.t g.e (hashCalls b U h s) s (querier P (fun _ => [()]) b bare (fun _ => ()) u
        (B.recording P (fun _ => [()]) g) kc)) := by
  have J u := (recording_reduces P b hB one_le hb bare (fun _ => ()) u hL kc).2.2
  refine mean_under (a := fun _ _ => 0) (p := fun _ _ => 0) (w := fun _ => 0) (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩)
    (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩) (fun u => ⟨(J u).1, fun T => euf_one _⟩)
    (fun _ => advantage_nonneg _) (fun T => ?_) fun u => le_trans (by simp) (J u).2
  have F := Tables.flat (B := B.at P (fun _ => [()]) b T)
  exact (F.2 g _ ε ⟨_, _, id⟩ kc ⟨F.1, hL T, meets_at P b hB one_le T, hE T, wise_whole _, wc⟩ (hf T)).trans
    (add_le_add le_rfl (sum_le_sum fun u _ => (euf_real _).le))
end Aggregate.Half

namespace Aggregate.Half
open Aggregate.Quantum
variable [Shake] (b : Fips204.Bound) [i : Fintype system.In] [g : AddCommGroup system.Out] {a e : ℝ} (ha : 0 < a) (he : 0 < e)
include ha he
theorem plain_extracts (M t s) : QExtracts ((byExtraction b M).at t s) compiled.extract (Flat3.quantumError a e) :=
  Flat.on_mono' (under_all M) (@(extracts M).2 i g a e ha he)
attribute [local irreducible] Flat.Ring.source in
theorem digest_extracts (t s) : QExtracts ((byDigest b).at t s) compiled.extract (Flat3.quantumError a e) :=
  Flat.on_mono' (ok' := fun y => ∃ o, y = (byDigest b).stmt t () o) (fun _ ⟨_, e⟩ => by rw [e]; exact Flat.under_cut _ _)
    (@(extracts _).2 i g a e ha he)
end Aggregate.Half

namespace Aggregate.Half
open Finset Aggregate.Quantum.Tables
open Aggregate.Flat (addr)
set_option maxRecDepth 10000
variable {U K : ℕ} {W : Type} [Fintype W] [i₁ : Fintype system.In] [LinearOrder system.In] [Inhabited system.Out]
  [i₂ : AddCommGroup system.Out]
attribute [local irreducible] Flat.Ring.source in
theorem quantumAveraged : QuantumAveraged U W K := by
  intro b g h s a e hb ha he ε H N
  refine ⟨fun M B kc hB wc => plain_mean b _ hB hb (plain_local b M) (fun T => @extraction_faithful (shakeAt T) b M)
    (fun T => @plain_extracts (shakeAt T) b i₁ i₂ a e ha he M) wc, fun B kh kc hB wc wh => ?_⟩
  · intro P aim adv test rest
    have r := digest_means P b hB places_le hb planted Flat.carried.2.2.2.1 (digest_near b) (addr := addr) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) binds Flat.tails.2 (fun T => @digest_faithful (shakeAt T) b)
      (fun T => @digest_extracts (shakeAt T) b i₁ i₂ a e ha he) wc wh
    have c {R} (f : Fair R g.t g.e (g.m + g.L) (h + 4096) s) (strict u) : (test R strict u).Caps (fun _ => true) 1 g.t g.e
        (H + 4096 + g.m + 2 * g.L) := let v := tester_caps P b f planted (aim u) u places_le strict
      ⟨v.1, fun i => (v.2 i).mono (fun _ v => v) le_rfl le_rfl (by have := hB.2.1; simp only [H, hashCalls]; omega)⟩
    have f₁ := recording_fair P hB places_le
    have f₂ := hashing_fair P hB places_le kh
    refine ⟨r.1.mono (add_le_add le_rfl (sum_le_sum fun u _ => add_le_add (ring_term (c f₁ _ u)).2 le_rfl)),
      r.2.mono (add_le_add le_rfl (sum_le_sum fun u _ => add_le_add (ring_term (c f₂ _ u)).2 le_rfl)), fun R hR strict u => ?_⟩
    rcases List.mem_pair.1 hR with rfl | rfl
    exacts [(ring_term (c f₁ _ u)).1, (ring_term (c f₂ _ u)).1]
theorem seeks : Seeks U := by
  let x : Shown := ⟨⟨⟨[], ∅, fun _ => [], false⟩, []⟩, fun _ => []⟩
  let f (_ : system.In) : Common.Prog ((Ask U ⊕ (Flat.Addr ⊕ Unit)) ⊕ system.In) (Common.Two (Open U tagged) fun _ => system.Out)
    system.Out := .ask (.inl (.inl (.inl []))) fun _ => .ret 0
  have nf : ¬ f = Quantum.query := fun e => nomatch congrFun e (none, .keys (none, x.words))
  classical
  have one {S : _root_.Quantum.Regs} [DecidableEq S.Basis] (z : S.Basis) : _root_.Quantum.mass (Pi.single z 1 : S.Basis → ℂ) = 1 := by
    unfold _root_.Quantum.mass
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  refine ⟨⟨Pi.single (fun _ => (none, .keys (none, x.words)), 0, ()) 1, fun _ => .layer {0} f (.ret (x, []))⟩,
    ⟨?_, le_rfl, le_rfl, fun _ => ⟨?_, Nat.zero_le _, trivial, trivial, trivial⟩⟩, fun h => ?_⟩
  · exact one _
  · rw [Quantum.Spends, if_neg nf]
    exact ⟨fun _ => ⟨⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩
  · have := (h.2.2.2 fun _ => []).1
    rw [Quantum.Spends, if_neg nf] at this
    exact absurd this.2.1 (by simp)
end Aggregate.Half
