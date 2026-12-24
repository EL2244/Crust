import Aggregate.Half.Proof.LatticesQuantum
import Aggregate.Half.Proof.QuantumCore

/-! # The half aggregate for quantum adversaries that call SHAKE256: forgers and testers -/

noncomputable section
namespace Aggregate.Half
open Classical Common MeasureTheory Aggregate.Form Function Finset Digest.Family _root_.Quantum Aggregate.Quantum
open Aggregate.Quantum.Tables hiding forger
open Quantum.Extract (empty Ends)
open Fips204 (real Bound Long xofOf world tables)
open Aggregate.Flat (addr Addr)
open scoped ENNReal
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {U : ℕ} {Place : Type} [Fintype Place] {D : DigestScheme Place} (P : Shape D) (names : Shown → List Place) (b : Bound)

/-! ## Code -/
theorem target_at (S : Shake) (aim : (Fin U → Bytes) → Place) (u : Fin U) (x : Shown) (a : Prop) (w) (signed : List (Fin U × Bytes))
    (corrupt : List (Fin U)) (l) (pk : Fin U → Bytes) :
    Run.target (F := P.form S b) aim (· = u) ⟨x, a, w, ⟨signed, corrupt, l⟩⟩ pk = (List.finRange U ×ˢ x.pairs).find? fun y =>
      y.1 = u ∧ (a ∧ y.2 ∈ x.pairs ∧ y.2.1 = pk y.1 ∧ y.1 ∉ corrupt ∧ (y.1, y.2.2) ∉ signed) ∧ P.place x y.2 = aim pk :=
  congrArg (List.find? · _) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem bind_known {G G' α β : Type} {RG : G → Type} {RG' : G' → Type} {σ : (x : G) → Prog G' RG' (RG x)} {p : Prog G RG α} {a}
    (h : p.via σ = .ret a) (f : α → Prog G RG β) : (p >>= f).via σ = (f a).via σ :=
  (Common.via_bind ..).trans (congrArg (Prog.bind · fun x => (f x).via σ) h)
theorem code_same (T : Bytes → Long) {I G G₂ G' κ β : Type} {RG : G → Type} {RG₂ : G₂ → Type} {RG' : G' → Type}
    {first : I → Prog G RG κ} {keys : κ → Fin U → Bytes × Bytes} {read : κ → (z : Place ⊕ Unit) → Prog G RG (Entries D z)}
    {out : κ → (formAt P b T).Run U → ((z : Place ⊕ Unit) → Entries D z) → β} {sign : κ → Fin U → Bytes → Prog G RG (Option Loose)}
    {salt} (σ₁ : (x : G) → Prog G' RG' (RG x)) {first' : I → Prog G₂ RG₂ κ} {hash sign' read' last'}
    (σ₂ : (x : G₂) → Prog G' RG' (RG₂ x)) (X : κ → (z : Place ⊕ Unit) → Entries D z)
    (h1 : ∀ i, ((first i).via σ₁).Same ((first' i).via σ₂)) (h2 : ∀ y, (hash y).via σ₂ = pure (T y))
    (h3 : ∀ k u m, ((sign k u m).via σ₁).Same ((sign' k u m).via σ₂)) (h4 : ∀ k z, (read k z).via σ₁ = .ret (X k z))
    (h4' : ∀ k z, (read' k z).via σ₂ = .ret (X k z))
    (h5 : ∀ k (r : Result) (v : (formAt P b T).View U) (Y : (z : Place ⊕ Unit) → Entries D z),
      (last' k (r, v.signed, v.corrupt) fun β => Y (.inl β)).via σ₂ =
        pure (out k ⟨r.1, r.2.1 ∧ P.admitted (fun β => Y (.inl β)) r.1, r.2.2, v⟩ Y))
    (p : (Fin U → Bytes) → Prog (Ask U ⊕ (Place ⊕ Unit)) (Open U D) Result) (i : I) :
    (((Tables.code (Y := layoutAt P names b T) first keys read out sign salt).run (fun pk => (p pk).via (answer P b T)) i).via
      σ₁).Same (((openCode names first' keys hash sign' read' last').run p i).via σ₂) := by
  let c := Tables.code (Y := layoutAt P names b T) first keys read out sign salt
  let c' := openCode names first' keys hash sign' read' last'
  let abs (s : κ × (formAt P b T).View U) : κ × Kept U := (s.1, s.2.signed, s.2.corrupt)
  refine (Prog.Same.of_eq ((congrArg (Prog.via σ₁) (bind_map_left ..)).trans (Common.via_bind ..))).trans
    (.trans ?_ (.of_eq ((congrArg (Prog.via σ₂) (bind_map_left ..)).trans (Common.via_bind ..)).symm))
  refine (h1 i).bind fun k => ?_
  refine (Prog.Same.of_eq ((Common.via_bind ..).trans (congrArg (· >>= _) ((congrArg (Prog.via σ₁) (serve_via ..)).trans
    (via_serve ..))))).trans (.trans ?_ (.of_eq ((Common.via_bind ..).trans (congrArg (· >>= _) (via_serve ..))).symm))
  refine .trans (.of_eq ?_) ((serve_maps abs (h := fun x s => ((answer P b T x).serve c.host s).via σ₁)
    (h' := fun x s => (c'.host x s).via σ₂) (fun x s => ?_) (p _) (k, ⟨[], [], []⟩)).left _)
  · refine Eq.trans (congrArg (_ >>= ·) (funext fun r => ?_)) (bind_map_left ..).symm
    refine (bind_known (Tables.look_via σ₁ (h4 r.2.1) _) _).trans (Eq.symm ?_)
    exact (bind_known (Tables.look_via σ₂ (h4' r.2.1) _) _).trans (h5 _ _ _ _)
  · rcases x with (y | r | j) | z
    · exact .of_eq (Eq.symm (bind_known (h2 y) _))
    · refine (Prog.Same.of_eq (congrArg (fun q => _ <$> Prog.via σ₁ q) (serve_call ..))).trans ?_
      refine .trans (.of_eq ?_) (((h3 s.1 r.1 r.2).map _).trans (.of_eq (via_map ..).symm))
      exact (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (Common.via_bind ..)))).trans
        ((Functor.map_map ..).trans (_root_.map_bind ..))
    · exact .refl _
    · refine .of_eq ((congrArg (fun q => _ <$> Prog.via σ₁ q) (serve_call ..)).trans ?_)
      refine (congrArg (_ <$> ·) (bind_known (h4 s.1 z) _)).trans (Eq.symm ?_)
      exact bind_known (h4' s.1 z) _
variable {names} {R : OpenCore U D} {t e m h s : ℕ} (hR : Fair R t e m h s)
theorem open_same (hR : R.Meets (fun _ => false) (Law.Plain isOracle · 1) t e 0) {I G β : Type} {RG : G → Type} (c : Code (Fin U → Bytes) (Open U D) Result I RG β) {a k}
    (pw : Law.Pointwise isOracle a k c.host) (i : I) : Same ((R.inside c).shadow i) (c.run R.shadow i) := by
  refine Same.symm' (same_of_alike ?_)
  refine Alike.trans ?_ (Extract.alike_eq (_root_.Quantum.shadow_after (S := R.S) _ _ R.start).symm)
  exact Alike.bind_right _ fun y => shadow_serve c.last (hR.2 y.1) (fun f hf => stays_plain pw hf) _ _
include hR in
theorem open_meets {I G β : Type} {RG : G → Type} (c : Code (Fin U → Bytes) (Open U D) Result I RG β) {a o : G → Bool}
    (pw : Law.Pointwise isOracle a 1 c.host) {x y z f n : ℕ} (hf : ∀ j, (c.first j).Calls o f)
    (hh : ∀ q v, (c.host q v).Calls o (x * q.isRight.toNat + y * (isHash q).toNat + z * (isSign q).toNat))
    (hl : ∀ r v, #r.1.signers ≤ 1024 → (c.last r v).Calls o n) :
    (R.inside c).Meets o (Law.Plain a · 1) t e (f + (x * m + y * h + z * s + n)) :=
  ⟨hR.caps.1, fun j => caps_of_skel (caps_after_none fun w => caps_serve c.last (hR.caps.2 w.1)
    (fun _ v u => _root_.Quantum.plain_served pw u v) w.2) ((skel_after (c.first j) _).symm ▸ law_bind (law_calls (hf j)) fun w =>
      law_ends (hR.ends w.1) (fun r v u => law_calls (hl r v u)) w.2 (law_serve hh (hR.reads _) (hR.hashes _) (hR.signs _) _))⟩
theorem open_point {I G κ β : Type} {RG : G → Type} {first : I → Prog G RG κ} {keys hash sign read}
    {last : κ → Result × Kept U → D.Table → Prog G RG β} {a : G → Bool} (h1 : ∀ y, Law.Plain a (hash y) 1)
    (h2 : ∀ k z, Law.Plain a (read k z) 1) : Law.Pointwise isOracle a 1 (openCode names first keys hash sign read last).host := by
  rintro ((y | r | i) | z) v hx
  exacts [⟨_, h1 y, rfl⟩, (nomatch hx), (nomatch hx), ⟨_, h2 v.1 z, rfl⟩]

/-! ## Forgers -/
variable (Wp : Lazy.Pointwise D) (aim : (Fin U → Bytes) → Place) (u : Fin U)
theorem forging_point : Law.Pointwise isOracle (Sum.elim Sum.isLeft fun _ => true) 1 (openForging P names b Wp aim u).host :=
  open_point (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) (by rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
include hR in
theorem querier_same (T) {RT : Core U (layoutAt P names b T)} (e₀ : ∀ pk, RT.shadow pk = (R.shadow pk).via (answer P b T))
    {t' e' m' L} (hT : RT.Reads t' e' m' L) (kc pk) :
    Prog.Same ((Tables.forger (F := formAt P b T) Wp RT aim (· = u) u kc).shadow pk)
      (((querier P names b Wp aim u R kc).shadow pk).via (given T)) := by
  refine (Prog.Same.of_eq (shadow_serves ..)).trans (.trans ?_ (.of_eq (congrArg (Prog.via _) (shadow_serves ..)).symm))
  refine Prog.Same.right (sample kc.ω) fun κ => ?_
  have lf {α : Type} (p : Asked α) : (p.via fun c => call (R := Two _ (Private Wp)) (Sum.inl c)).via
      (fun c => (Tables.side (kc.tab κ) c).via (given T)) = p.via (given T) :=
    (Common.via_via ..).trans (congrArg (Prog.via · p) (funext fun c => (via_call ..).trans (via_call ..)))
  refine Prog.Same.trans (Same.via' (inside_same RT _ hT.1 (forging_light (F := formAt P b T) u L).point pk) _) ?_
  refine .trans ?_ (Prog.Same.symm (Same.via' (Same.via' (open_same hR.caps _ (forging_point P b Wp aim u) pk) _) _))
  refine .trans (.of_eq (congrArg (fun p => Prog.via _ (Code.run _ p pk)) (funext e₀))) (.trans ?_ (.of_eq (Common.via_via ..).symm))
  unfold openForging
  dsimp only
  refine code_same P names b T (κ := (Fin U → Bytes × Bytes) × Wp.Secret) _ _ (fun x => fun
    | .inl β => Wp.at (aim fun i => (x.1 i).1) β (Wp.make x.2 (kc.tab κ (.inl β))) | .inr y => kc.tab κ (.inr y))
    (fun pk => ?_) (fun y => (lf _).trans (via_call ..)) (fun x i m => ?_) ?_ ?_ (fun k r v Y => ?_) _ _
  · refine (Prog.Same.of_eq (Common.via_bind ..)).trans (.trans ?_ (.of_eq ((Common.via_bind ..).trans
      (congrArg (· >>= _) (lf _))).symm))
    refine Prog.Same.left ?_ _
    exact (Prog.Same.of_eq ((inside_via ..).trans (via_each ..))).trans ((same_each fun _ => (key_given T).symm).trans
      (.of_eq (via_each ..).symm))
  · refine .trans ?_ (.of_eq (lf _).symm)
    by_cases e : i = u
    · exact .of_eq ((congrArg (Prog.via _) (if_pos e)).trans (Eq.symm ((congrArg (Prog.via (given T)) (if_pos e)).trans rfl)))
    · exact (Prog.Same.of_eq ((congrArg (Prog.via _) (if_neg e)).trans (inside_via ..))).trans ((sign_given T _ _).symm.trans
        (.of_eq (congrArg (Prog.via (given T)) (if_neg e)).symm))
  · rintro x (β | y) <;> rfl
  · rintro x (β | y) <;> rfl
  · obtain ⟨signed, corrupt, l⟩ := v
    refine congrArg Prog.ret ?_
    rw [out]
    refine congr (congrArg₂ Option.elim ((target_at ..).trans (Eq.symm (target_at ..))) rfl) ?_
    unfold Form.decoded
    rfl
theorem plain_not {Q α : Type} {A : Q → Type} {o : Q → Bool} {p : Prog Q A α} {n} (v : Law.Plain o p n) :
    Law.Calls (!o ·) p 0 := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact v.elim
  | ask x k ih => exact ⟨by simp [v.1], fun r => law_mono (ih r (v.2.2 r)) (Nat.zero_le _)⟩
include hR in
theorem querier_counts (kc) : Fips204.Counts (querier P names b Wp aim u R kc) 1 t e (h + 13 * U + (7 * b.tries + 2) * s) s := by
  have lf {α : Type} {o : Bytes ⊕ Bytes → Bool} {p : Asked α} {n} (v : p.Calls o n) :
      (p.via fun c => call (R := Two _ (Private Wp)) (Sum.inl c)).Calls (Sum.elim o fun _ => false) n := calls_up' v
  have one (o : Bytes ⊕ Bytes → Bool) (y z f : ℕ) (hf : (up (keyH b)).Calls o f) (hy : ∀ c, (o (.inl c)).toNat ≤ y)
      (hz : ∀ c, (o (.inr c)).toNat ≤ z) (hs : ∀ sk m, (up (signH b sk m)).Calls o z) :
      (querier P names b Wp aim u R kc).Meets o (Law.Plain Sum.isLeft · 1) t e (f * U + 0 + (0 * m + y * h + z * s + 0)) := by
    refine caps_serves (c' := Sum.elim o fun _ => false) kc (open_meets hR _ (forging_point P b Wp aim u)
      (fun j => Prog.Calls.map (calls_bind (lf (calls_each' fun _ => hf)) fun _ _ => trivial)) ?_ fun r v _ => ?_)
      (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf
    · rintro ((c | r | i) | z') v
      · exact ⟨by simpa [isHash, isSign] using hy c, fun _ => trivial⟩
      · refine Prog.Calls.map (lf ?_)
        split
        · exact ⟨by simpa [isHash, isSign] using hz _, fun _ => trivial⟩
        · exact calls_mono (hs _ _) (by simp [isHash, isSign])
      · trivial
      · rcases z' with β | y' <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact calls_mono (calls_bind (b := 0) (calls_look (c := 0) (by rintro (β | y') <;> exact ⟨le_rfl, fun _ => trivial⟩) _)
        fun _ => trivial) (by omega)
  have a := one Sum.isLeft 1 (7 * b.tries + 2) 13 (up_left key_calls) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    fun _ _ => up_left (sign_calls _ _)
  have c := one (!·.isLeft) 0 1 0 (by simpa using up_right key_calls) (fun _ => le_rfl) (fun _ => le_rfl)
    fun _ _ => calls_mono (by simpa using up_right (sign_calls _ _)) (Nat.zero_le _)
  exact ⟨⟨a.1, fun i => (a.2 i).mono (fun _ v => v) le_rfl le_rfl (by omega)⟩,
    fun i => law_mono (_root_.Quantum.calls_shadow (c.2 i) (fun _ v => plain_not v) _) (by simp)⟩
omit [Fintype Place] in
theorem reducesQuantum_of (hb : Bounded b) {q d h N : ℕ} {f} (𝒜 : Querier)
    (same : ∀ T pk, Prog.Same (f T pk) ((𝒜.shadow pk).via (given T))) (c : Fips204.Counts 𝒜 1 q d h N) :
    ReducesQuantum b q d h N 𝒜 f := by
  have g (T) : given T = fun | .inl y => pure (T y) | .inr m => call (Sum.inr m) := funext fun c => by cases c <;> rfl
  refine ⟨fun T pk => g T ▸ same T pk, c, ?_⟩
  have e (T) : (relaxedAt (xofOf T real.G) b).euf .closed (f T) = (relaxedAt (xofOf T real.G) b).euf .closed fun pk =>
      (𝒜.shadow pk).via fun | .inl y => pure (T y) | .inr m => call (Sum.inr m) :=
    (Prog.Same.right _ fun k => ((g T ▸ same T k.1).serve _ _).left _).pr _
  have e' := funext fun T => congrArg ENNReal.ofReal (e T)
  refine ⟨e' ▸ ?_, (congrArg (fun f => (∫⁻ T, f T ∂tables).toReal) e').trans_le ?_⟩
  · exact (funext fun T => (congrArg _ (fixed_told (G := real.G) (b := b) (B := 𝒜.shadow) T)).trans
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))).symm ▸ Common.Threshold.Witness.measurable_fixed _ _
  · exact (Real.sq_sqrt ENNReal.toReal_nonneg).ge.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Proof.fromLatticesQuantum real.G b q d h N 𝒜 hb.1 hb.2.1 hb.2.2 c) 2)

/-! ## Testers -/
/-- Both tables, as answers. -/
def tabled {E : Type} (T₀ : Place → E) (T : Bytes → Long) : (c : Place ⊕ Bytes) → Closed (Two (fun _ => E) (fun _ => Long) c)
  | .inl β => .ret (T₀ β) | .inr y => .ret (T y)
theorem testing_point (strict) : Law.Pointwise isOracle (fun _ => true) 1 (openTesting P names b Wp aim u strict).host :=
  open_point (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) (by
    rintro _ (β | y)
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, trivial])
theorem tester_chance (hR : R.Meets (fun _ => false) (Law.Plain isOracle · 1) t e 0) (T) {RT : Core U (layoutAt P names b T)} (e₀ : ∀ pk, RT.shadow pk = (R.shadow pk).via (answer P b T))
    {t' e' m' L M} (hT : RT.Reads t' e' m' L) (hM : RT.Plays M) (hP : Wp.Lawful) (hL : (layoutAt P names b T).Local) (strict : Prop)
    (T₀ : D.Table) : wp (Form.tester M aim (· = u) (fun x w => strict → (formAt P b T).proof.rel x w) T₀) ind =
      wp (((R.inside (openTesting P names b Wp aim u strict)).shadow ()).via (tabled T₀ T)) ind := by
  let ρ : (z : Place ⊕ Unit) → Closed (Entries D z) := fun | .inl β => .ret (T₀ β) | .inr y => .ret y
  let good (x) (w) : Prop := strict → (formAt P b T).proof.rel x w
  have pt := (testing_light (Y := layoutAt P names b T) (P := Wp) (aim := aim) (users := (· = u)) good L).point
  have lo {α : Type} (p : Fips204.Derived.LongProg α) : (p.via fun y => call (R := Two (fun _ : Place => D.Entry) fun _ => Long)
      (Sum.inr y)).via (tabled T₀ T) = p.via fun y => pure (T y) := Common.via_via ..
  have up' {α : Type} (p : Fips204.Derived.LongProg α) {q : Closed α} (v : ((up p).via (given T)).Same (inside q)) :
      Prog.Same q (p.via fun y => pure (T y)) := by
    have := Same.via' v (fun | .inl x => x.elim | .inr _ => (pure none : Closed _))
    rw [Common.via_via, Common.via_via, inside_via, inside_closed] at this
    exact Prog.Same.symm this
  refine Eq.trans ?_ (Same.wp' (Same.trans' (Same.trans' (Same.via' (inside_same RT (testing Wp aim (· = u) good) hT.1 pt ()) ρ)
    (Prog.Same.trans (.of_eq (congrArg (fun p => Prog.via ρ (Code.run _ p ())) (funext e₀))) ?_))
    (Same.symm' (Same.via' (open_same hR _ (testing_point (names := names) P b Wp aim u strict) ()) _))) ind)
  · exact (tester_at (fun _ _ => rfl) hP hL hM hT aim (· = u) good T₀ ()).trans
      (congrArg (fun g => wp (Prog.via g _) ind) (funext fun z => by cases z <;> rfl))
  unfold openTesting
  dsimp only
  refine code_same P names b T (κ := Fin U → Bytes × Bytes) ρ (tabled T₀ T)
    (fun x => fun | .inl β => Wp.at (aim fun i => (x i).1) β (T₀ β) | .inr y => y) (fun _ => ?_)
    (fun y => rfl) (fun x i m => ?_) ?_ ?_ (fun k r v Y => ?_) _ _
  · refine (Prog.Same.of_eq ((inside_via ..).trans (inside_closed _))).trans (.trans ?_ (.of_eq ((lo _).trans (via_each ..)).symm))
    exact same_each fun _ => up' _ (key_given T)
  · exact (Prog.Same.of_eq ((inside_via ..).trans (inside_closed _))).trans ((up' _ (sign_given T _ _)).trans (.of_eq (lo _).symm))
  · rintro x (β | y) <;> rfl
  · rintro x (β | y) <;> rfl
  · obtain ⟨signed, corrupt, l⟩ := v
    refine (via_map ..).trans ((congrArg (_ <$> ·) (seen_via _ T (fun _ => rfl) r.1)).trans (congrArg Prog.ret (propext ?_)))
    exact and_congr (iff_of_eq (congrArg (Option.isSome · = true) ((target_at ..).trans (Eq.symm (target_at ..))))) (imp_congr_right fun _ => holds_at (agrees T r.1) _ _)
include hR in
theorem tester_caps (hn : ∀ x : Shown, #x.signers ≤ 1024 → (names x).length ≤ 1024) (strict) :
    (R.inside (openTesting P names b Wp aim u strict)).Caps (fun _ => true) 1 t e
      (13 * U + (m + h + (7 * b.tries + 2) * s + (1025 + 4096))) := by
  have lo {α : Type} {p : Fips204.Derived.LongProg α} {n} (v : p.Calls (fun _ => true) n) :
      (p.via fun y => call (R := Two (fun _ : Place => D.Entry) fun _ => Long) (Sum.inr y)).Calls (fun _ => true) n :=
    calls_mono (Lazy.Proof.calls_via (c := 1) (fun _ => once_calls _ le_rfl) v) (by omega)
  have := open_meets hR _ (testing_point (names := names) P b Wp aim u strict) (o := fun _ => true) (x := 1) (y := 1) (z := 7 * b.tries + 2)
    (f := 13 * U) (n := 1025 + 4096) (fun _ => Prog.Calls.map (lo (calls_each' fun _ => key_calls))) ?_ fun r v hr => ?_
  · rwa [one_mul, one_mul] at this
  · rintro ((c | r | i) | β | y) v
    · exact ⟨by simp [isHash, isSign], fun _ => trivial⟩
    · exact Prog.Calls.map (calls_mono (lo (sign_calls _ _)) (by simp [isHash, isSign]))
    · trivial
    · exact ⟨by simp [isHash, isSign], fun _ => trivial⟩
    · trivial
  · refine calls_mono (calls_bind (calls_look (c := 1) (by
      rintro (β | y')
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]) _) fun _ => Prog.Calls.map (seen_calls (c := 1) (fun _ => once_calls _ le_rfl) hr)) ?_
    have := hn _ hr
    rw [List.length_cons, List.length_map]; omega
end Aggregate.Half
