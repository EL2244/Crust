import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Early
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Duo
/-! # The way back: the stack with true rows and the stack with a uniform table act alike -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Halves Public)
open Graupel.Keygen.Whole.Bridge (coupled_left)
open Graupel.Adaptive.After (fill)
open scoped ENNReal

theorem fin_pure {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (G : Floor R' α') (L : Common.Layer I R α I' R' α') {a s a'}
    (e : L.last a s = pure a') (t u) : (G.bear L).fin a (s, t, u) = G.fin a' u :=
  (congrArg (fun p => mean (lawWith (G.side L.ν) p (t, u)) fun w => G.fin w.1 w.2.2) e).trans (mean_pure ..)

/-! ## Below the three layers -/
abbrev Bottom := Floor (Tamper.Named (Signer.MidReply caps) (Fin 128 → ℝ)) Sign.Output
abbrev Mid := Prog ((Signer.Call Sign.Mid Sign.Batch ⊕ (Fin 128 → ℝ)) ⊕ Sign.Fixed)
  (Two (Tamper.Named (Signer.MidReply caps) (Fin 128 → ℝ)) (Sign.Fixed.Ans Graupel.engine.toEngine))
abbrev Plant := Sign.Plant Graupel.engine.toEngine
/-- The common host of toRows and toCore. -/
def planting : (y : Signer.Call Sign.Top Sign.Batch) → Plant → Mid (Signer.Reply caps Graupel.engine y × Plant) :=
  (Tamper.wider (Signer.toCore caps Graupel.engine) (Fin 128 → ℝ)).host
def reads (π : Plant) : (z : Sign.Top) → Mid (z.Ans Graupel.engine)
  | .inl z => .ask (.inl (.inl (.ora z))) .ret
  | .inr z => (π.read (fun z => call (R := Two (Signer.MidReply caps) (Sign.Fixed.Ans Graupel.engine.toEngine)) (Sum.inr z)) z).via Tamper.widen
theorem planting_ora (π z) : planting (.ora z) π = (·, π) <$> reads π z := by
  cases z
  exacts [rfl, via_map ..]
theorem reads_planted (π : Plant) : reads π (.inr (.a π.rho)) = pure π.A ∧ reads π (.inr (.main π.seed)) = pure π.main ∧
    reads π (.inr (.sub π.seed)) = pure π.sub := by
  simp only [reads, Sign.Plant.read, if_true]; exact ⟨rfl, rfl, rfl⟩
variable (J : Bottom) (s : Pair) (a : Halves) (rows : IdealKeygen.Choice → Gamma → PMF Halves)
abbrev withRows := J.bear (toRows s a rows)
abbrev withCore := J.bear (After.toCore exactly)
abbrev beneath := J.side (Sign.Fixed.dist Graupel.engine.toEngine)
abbrev Low := Tab (Sign.Fixed.Ans Graupel.engine.toEngine) × J.σ
variable {J}
def rowsAt (y : Bool × (Halves × Option (Fin 128 → ℝ)) × Plant ⊕ Bool × Plant) (u : Low J) : (withRows J s a rows).σ := (y, u)
def coreAt (y : Bool × (Halves × Option IdealKeygen.Choice) × Plant ⊕ Bool × Plant) (u : Low J) : (withCore J).σ := (y, u)
variable {s a rows}
theorem rows_ora (z b w π u) : (withRows J s a rows).law (.inl (.inl (.ora z))) (rowsAt s a rows (.inl (b, w, π)) u) =
    (lawWith (beneath J) (reads π z) u).map fun r => (r.1, rowsAt s a rows (.inl (b, w, π)) r.2) :=
  (congrArg (fun p => PMF.map _ (lawWith _ p _)) ((congrArg (fun p => _ <$> _ <$> p) (planting_ora π z)).trans
    ((Functor.map_map ..).trans (Functor.map_map ..)))).trans ((congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..))
theorem core_ora (z b w π u) : (withCore J).law (.inl (.inl (.ora z))) (coreAt (.inl (b, w, π)) u) =
    (lawWith (beneath J) (reads π z) u).map fun r => (r.1, coreAt (.inl (b, w, π)) r.2) :=
  (congrArg (fun p => PMF.map _ (lawWith _ p _)) ((congrArg (fun p => _ <$> _ <$> p) (planting_ora π z)).trans
    ((Functor.map_map ..).trans (Functor.map_map ..)))).trans ((congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..))
theorem rows_planted {π z w} (e : reads π z = pure w) (b y u) : (withRows J s a rows).law (.inl (.inl (.ora z)))
    (rowsAt s a rows (.inl (b, y, π)) u) = .pure (w, rowsAt s a rows (.inl (b, y, π)) u) := by rw [rows_ora, e]; exact PMF.pure_map ..
theorem core_planted {π z w} (e : reads π z = pure w) (b y u) : (withCore J).law (.inl (.inl (.ora z)))
    (coreAt (.inl (b, y, π)) u) = .pure (w, coreAt (.inl (b, y, π)) u) := by rw [core_ora, e]; exact PMF.pure_map ..
/-- The states after the change. -/
def Late (g : (withRows J s a rows).σ) (g' : (withCore J).σ) : Prop :=
  ∃ π u, g = rowsAt s a rows (.inr (true, π)) u ∧ g' = coreAt (.inr (true, π)) u
theorem late_keeps : Keeps (withRows J s a rows).law (withCore J).law Late := by
  rintro ((y | d) | c) _ _ ⟨π, u, rfl, rfl⟩
  · refine (congrArg₂ _ ((congrArg _ (lawWith_map (h := beneath J) _ (planting y π) u)).trans (PMF.map_comp ..))
      ((congrArg _ (lawWith_map (h := beneath J) _ (planting y π) u)).trans (PMF.map_comp ..))).mpr ?_
    exact Coupled.image (.refl _) fun q _ e => e ▸ ⟨rfl, q.1.2, q.2, rfl, rfl⟩
  · exact (congrArg₂ _ (PMF.pure_map ..) (PMF.pure_map ..)).mpr (Coupled.point ⟨rfl, π, u, rfl, rfl⟩)
  · exact (congrArg₂ _ (PMF.pure_map ..) (PMF.pure_map ..)).mpr (Coupled.point ⟨rfl, π, u, rfl, rfl⟩)

/-! ## The stacks -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
/-- The exchange of seeds as a floor. -/
@[reducible] def swap (G : Ground F T N) : Ground F T N :=
  ⟨((Key × Table) × After.Bodies) × G.σ, under G.law (swapping F T N), fun f u => G.fin f u.2⟩
section
variable {x : Party → RQ} {ok : Coefficients} (π : Plant) (W : Table) (δ b b' : Halves) (r : Fin 128 → ℝ) (c : IdealKeygen.Choice)
/-- The states before the change. -/
def Soon (u : (stack F T N x (withRows J s a rows)).σ) (u' : (stack F T N (flat ok) (withCore J)).σ) : Prop :=
  ∃ l C f f' t v, u = before F T N x _ true (fill b W) l C f t (rowsAt s a rows (.inl (true, (δ, some r), π)) v) ∧
    u' = before F T N (flat ok) _ true (fill b' W) l C f' t (coreAt (.inl (true, (b', some c), π)) v) ∧
    (∀ j, j ∈ C ↔ Event.corrupt j ∈ l) ∧ #C < T ∧ ∀ j ∈ C, f j = x j ∧ f' j = ringElement ok
def Fits (x : Party → RQ) (ok : Coefficients) (d d' : Tamper.Change) : Prop :=
  d.table (fill b W) = d'.table (fill b' W) ∧ (∃ g, d.handle = some g ∧ d'.handle = some g) ∧ d.keys = d'.keys ∧
    (d'.shares = fun j => x j + d.shares j - ringElement ok) ∧ (fun k => r k + d.gamma.1 k) = fun k => c.centre.1 k + d'.gamma.1 k
variable {π W δ b b' r c}
theorem soon_ora (z) {u : (stack F T N x (withRows J s a rows)).σ} {u' : (stack F T N (flat ok) (withCore J)).σ} (e : Soon π W δ b b' r c u u') :
    Coupled (fun q q' => q.1 = q'.1 ∧ Soon π W δ b b' r c q.2 q'.2) 1 0
      ((stack F T N x _).law (.inl (.inl (.oracle z))) u) ((stack F T N (flat ok) _).law (.inl (.inl (.oracle z))) u') := by
  obtain ⟨l, C, f, f', t, v, rfl, rfl, e⟩ := e
  have k : Keeps (fun (z : Sign.Top) g => (withRows J s a rows).law (.inl (.inl (.ora z))) g)
      (fun (z : Sign.Top) g => (withCore J).law (.inl (.inl (.ora z))) g)
      fun g g' => ∃ v, g = rowsAt s a rows (.inl (true, (δ, some r), π)) v ∧ g' = coreAt (.inl (true, (b', some c), π)) v := by
    rintro z _ _ ⟨v, rfl, rfl⟩
    exact (congrArg₂ _ (rows_ora ..) (core_ora ..)).mpr (Coupled.image (.refl _) fun q _ e => e ▸ ⟨rfl, q.2, rfl, rfl⟩)
  refine (congrArg₂ _ (before_ora z) (before_ora z)).mpr (Coupled.image ((Twin.refl (early z)).law (k.side _) (t, _) (t, _) ⟨rfl, v, rfl, rfl⟩) ?_)
  rintro ⟨y, t, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, v, ⟨⟩, ⟨⟩⟩
  exact ⟨rfl, l, C, f, f', t, v, rfl, rfl, e⟩
theorem soon_planted {u : (stack F T N x (withRows J s a rows)).σ} {u' : (stack F T N (flat ok) (withCore J)).σ} (e : Soon π W δ b b' r c u u')
    {z : Sign.Fixed} {w} (p : reads π (.inr z) = pure w) :
    ∀ q ∈ ((stack F T N x _).law (.inl (.inl (.oracle (.inl (expanding z))))) u).support, q.1 = expanded z w := by
  obtain ⟨l, C, f, f', t, v, rfl, rfl, e⟩ := e
  intro q m
  exact congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 (((stack_expand z ..).trans ((congrArg _ (rows_planted p ..)).trans
    (PMF.pure_map ..))) ▸ m :))
variable (S₂ : (After.imitate After.ideal F T N).σ → (After.imitate After.ideal F T N).σ → Prop) (S₃ : Shown.Stand → Shown.Stand → Prop)
/-- The states after the change. -/
def Past (u : (stack F T N x (withRows J s a rows)).σ) (u' : (stack F T N (flat ok) (withCore J)).σ) : Prop :=
  (u.1 = u'.1 ∧ Passed u.1) ∧ u.2.1 = u'.2.1 ∧ S₂ u.2.2.1 u'.2.2.1 ∧ u.2.2.2.1 = u'.2.2.2.1 ∧ S₃ u.2.2.2.2.1 u'.2.2.2.2.1 ∧
    (show Tab Sums.Place.Ans from u.2.2.2.2.2.1) = u'.2.2.2.2.2.1 ∧ Late u.2.2.2.2.2.2 u'.2.2.2.2.2.2
variable {S₂ S₃}
theorem front_passed (y) {w : (After.front After.ideal F T N).σ} (e : Passed w) :
    Leaves (fun q => Passed q.2) ((After.front After.ideal F T N).host y w) := by
  obtain ⟨w, rfl⟩ := e
  rcases y with (y | d) | c
  exacts [Shown.leaves_image fun _ => ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
theorem past_keeps (h₂ : ∀ y s s', S₂ s s' → Twin (fun r r' => r.1 = r'.1 ∧ S₂ r.2 r'.2) ((After.imitate After.ideal F T N).host y s)
      ((After.imitate After.ideal F T N).host y s'))
    (h₃ : ∀ z s s', S₃ s s' → Twin (fun r r' => r.1 = r'.1 ∧ S₃ r.2 r'.2) (summing E T x z s) (summing E T (flat ok) z s')) :
    Keeps (stack F T N x (withRows J s a rows)).law (stack F T N (flat ok) (withCore J)).law (Past S₂ S₃) :=
  ((((((late_keeps.side Sums.Place.law).under h₃).side Wide.Cell.law).under h₂).side _).under
    (c := (After.front After.ideal F T N).host) (c' := (After.front After.ideal F T N).host) (U := fun w w' => w = w' ∧ Passed w)
    fun y _ _ e => e.1 ▸ (Twin.leaves (front_passed y e.2)).mono fun _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩ :)
theorem past_fin (p₂ : ∀ s s', S₂ s s' → Passed s ∧ Passed s') (p₃ : ∀ s s', S₃ s s' → Passed s ∧ Passed s') (f)
    {u : (stack F T N x (withRows J s a rows)).σ} {u' : (stack F T N (flat ok) (withCore J)).σ} (e : Past S₂ S₃ u u') :
    (stack F T N x _).fin f u = (stack F T N (flat ok) _).fin f u' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := u
  obtain ⟨_, _, _, _, _, _, _⟩ := u'
  obtain ⟨⟨rfl, w, rfl⟩, -, e₂, -, e₃, -, π, v, rfl, rfl⟩ := e
  obtain ⟨⟨_, rfl⟩, _, rfl⟩ := p₂ _ _ e₂
  obtain ⟨⟨_, rfl⟩, _, rfl⟩ := p₃ _ _ e₃
  obtain ⟨o, last⟩ : ∃ o, ∀ w, (After.front After.ideal F T N).last f (.inr (true, w)) = pure o := ⟨_, fun _ => rfl⟩
  have one {y G w₁ t₁ w₂ t₂ w₃ t₃ g} : (stack F T N y G).fin f (.inr (true, w₁), t₁, .inr (true, w₂), t₂, .inr (true, w₃), t₃, g) = G.fin o g :=
    (fin_pure _ (After.front After.ideal F T N) (last _) ..).trans
      ((fin_pure _ (After.imitate After.ideal F T N) (a' := o) rfl ..).trans (fin_pure G (toSign E T y) (a' := o) rfl ..))
  have l (o) : (withRows J s a rows).fin o (rowsAt s a rows (.inr (true, π)) v) = J.fin o v.2 := fin_pure J (toRows s a rows) rfl ..
  have l' (o) : (withCore J).fin o (coreAt (.inr (true, π)) v) = J.fin o v.2 := fin_pure J (After.toCore exactly) rfl ..
  exact (one.trans (l _)).trans (one.trans (l' _)).symm
theorem soon_change (s₂ : ∀ t g d C f f', #C < T → (∀ j ∈ C, f j = f' j) → S₂ (imitateAt F T N t g d C f) (imitateAt F T N t g d C f'))
    (s₃ : ∀ t v C, S₃ (signAt x t v C) (signAt (flat ok) t (fun j => x j + v j - ringElement ok) C)) {d d'} (fit : Fits W b b' r c x ok d d')
    {u : (stack F T N x (withRows J s a rows)).σ} {u' : (stack F T N (flat ok) (withCore J)).σ} (e : Soon π W δ b b' r c u u')
    {Calm : (stack F T N x (withRows J s a rows)).σ → Prop} (calm : ∀ t t' t'' g d' l C f a b c u, #C < T → (∀ j, j ∈ C ↔ Event.corrupt j ∈ l) →
      Calm (frontAt F T N t g l, a, imitateAt F T N t' g d' C f, b, signAt x t'' d.shares C, c, u)) :
    Coupled (fun q q' => Calm q.2 ∧ Past S₂ S₃ q.2 q'.2) 1 0 ((stack F T N x _).law (.inl (.inr d)) u) ((stack F T N (flat ok) _).law (.inl (.inr d')) u') := by
  obtain ⟨l, C, f, f', t, ⟨t', v⟩, rfl, rfl, same, few, shares⟩ := e
  obtain ⟨table, ⟨g, h, h'⟩, keys, named, moved⟩ := fit
  have e : (withRows J s a rows).law (.inl (.inr d.shift)) (rowsAt s a rows (.inl (true, (δ, some r), π)) (t', v)) =
      (J.law (.inr fun k => r k + d.gamma.1 k) v).map fun q => ((), rowsAt s a rows (.inr (true, π)) (t', q.2)) :=
    law_call J (toRows s a rows) (x := .inl (.inr d.shift)) (y := .inr fun k => r k + d.gamma.1 k) (fun _ => ((), .inr (true, π))) rfl ..
  have e' : (withCore J).law (.inl (.inr d'.shift)) (coreAt (.inl (true, (b', some c), π)) (t', v)) =
      (J.law (.inr fun k => c.centre.1 k + d'.gamma.1 k) v).map fun q => ((), coreAt (.inr (true, π)) (t', q.2)) :=
    law_call J (After.toCore exactly) (x := .inl (.inr d'.shift)) (y := .inr fun k => c.centre.1 k + d'.gamma.1 k)
      (fun _ => ((), .inr (true, π))) rfl ..
  rw [before_change, before_change, e, e', ← moved, ← table, PMF.map_comp, PMF.map_comp, After.handle, After.handle, h, h', named]
  have pick : imitateAt F T N (d.table (fill b W)) g d' C = imitateAt F T N (d.table (fill b W)) g d C := by
    unfold imitateAt After.picked; rw [keys]
  refine Coupled.image (.refl _) fun q _ e => e ▸ ⟨calm _ _ _ _ _ _ _ _ _ _ _ _ few same, ⟨rfl, _, rfl⟩, rfl, ?_, rfl, s₃ .., rfl, π, _, rfl, rfl⟩
  refine (congrArg (S₂ _) (congrFun pick _)).mpr (s₂ _ _ _ _ _ _ few fun j m => ?_)
  rw [Pi.add_apply, Pi.add_apply, (shares j m).1, (shares j m).2]; abel
theorem soon_fall (i) {u : (stack F T N x (withRows J s a rows)).σ} {u' : (stack F T N (flat ok) (withCore J)).σ} (e : Soon π W δ b b' r c u u') :
    Coupled (fun q q' => (q.1.isSome = q'.1.isSome ∧ ∀ w ∈ q.1, w.1.secrets.share = x i) ∧ Soon π W δ b b' r c q.2 q'.2) 1 0
      ((stack F T N x _).law (.inl (.inl (.corrupt i))) u) ((stack F T N (flat ok) _).law (.inl (.inl (.corrupt i))) u') := by
  obtain ⟨l, C, f, f', t, v, rfl, rfl, same, few, shares⟩ := e
  rw [before_fall same, before_fall same]
  refine Coupled.point ?_
  split_ifs with e
  swap; · exact ⟨⟨rfl, nofun⟩, l, C, f, f', t, v, rfl, rfl, same, few, shares⟩
  refine ⟨⟨rfl, fun _ m => Option.some.inj m ▸ rfl⟩, _, _, _, _, t, v, rfl, rfl, fun j => by simp [same],
    (card_insert_le ..).trans_lt e.2, fun j m => ?_⟩
  by_cases q : j = i
  · subst q; exact ⟨update_self .., update_self ..⟩
  · rw [update_of_ne q, update_of_ne q]; exact shares j ((mem_insert.1 m).resolve_left q)
/-- The two stacks under the exchange of the seed k for that of t. -/
def duo (im : Imitates) (re : Resplits) (ca : Calms) (h1 : 1 ≤ T) (h2 : T ≤ 128) (hx : x ∈ (sharing T ok).support) (void : Void J)
    (one : ∀ o u, J.fin o u ≤ 1) {P : Public} {k : Key} {t : Table} (e₁ : P.table.ρ = π.rho) (e₂ : P.table.seed = k) (e₃ : t.seed = π.seed)
    (e₄ : P.A = π.A) (e₅ : P.halves = (π.main, π.sub)) : Duo P x (Fits W b b' r c x ok)
      (swap (stack F T N x (withRows J s a rows))) (swap (stack F T N (flat ok) (withCore J))) :=
  let S₂ := (im E F T N).choose; let h₂ := (im E F T N).choose_spec
  let S₃ := (re E T ok h1 h2 x hx).choose; let h₃ := (re E T ok h1 h2 x hx).choose_spec
  let Calm v := (ca E F T N x v (withRows J s a rows)).choose; let h₄ v := (ca E F T N x v (withRows J s a rows)).choose_spec
  have vo : Void (withRows J s a rows) := void.bear _ fun _ s e => staged_blank (fun _ => by exact e) s
  have keeps v : Keeps (stack F T N x (withRows J s a rows)).law (stack F T N (flat ok) (withCore J)).law fun u u' => Calm v u ∧ Past S₂ S₃ u u' :=
    fun y u u' e => (coupled_left ((past_keeps h₂.1 h₃.1 y u u' e.2).mono (fun _ _ a _ => a) le_rfl le_rfl) ((h₄ v).1 y u e.1)).mono
      (fun _ _ a => ⟨a.2.1, a.1, a.2.2⟩) le_rfl le_rfl
  { Pre := fun u u' => (u.1.1 = (k, t) ∧ u'.1.1 = (k, t)) ∧ Soon π W δ b b' r c u.2 u'.2
    Post := fun v u u' => u.1.1 = u'.1.1 ∧ Calm v u.2 ∧ Past S₂ S₃ u.2 u'.2
    ora := by
      rintro z ⟨⟨_, _⟩, u⟩ ⟨⟨_, _⟩, u'⟩ ⟨⟨rfl, rfl⟩, e⟩
      have plain (y) (L : Query.Ans y → Prop) (l : ∀ q ∈ ((stack F T N x _).law (.inl (.inl (.oracle y))) u).support, L q.1) :=
        coupled_left ((soon_ora y e).mono (fun _ _ a _ => a) le_rfl le_rfl) l
      obtain ⟨p₁, p₂, p₃⟩ := reads_planted π
      rcases z with (_ | ρ | y | y | _ | _ | _ | _ | _ | _ | _ | _) | _
      case inl.expandA =>
        exact (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (plain (.inl (.expandA ρ)) (ρ = π.rho → · = π.A)
          fun q m c => by subst c; exact soon_planted e (z := .a _) p₁ q m) fun _ _ a => ⟨⟨a.2.1, fun c => (a.1 (c.trans e₁)).trans e₄.symm⟩, ⟨rfl, rfl⟩, a.2.2⟩)
      case inl.halvesSk =>
        exact (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (plain (.inl (.halvesSk (Equiv.swap k t.seed y)))
          (Equiv.swap k t.seed y = π.seed → · = π.main) fun q m c => by rw [c] at m; exact soon_planted e (z := .main _) p₂ q m)
          fun _ _ a => ⟨⟨a.2.1, fun c => (a.1 (by rw [c, e₂, Equiv.swap_apply_left, e₃])).trans (congrArg Prod.fst e₅).symm⟩, ⟨rfl, rfl⟩, a.2.2⟩)
      case inl.halvesOk =>
        exact (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (plain (.inl (.halvesOk (Equiv.swap k t.seed y)))
          (Equiv.swap k t.seed y = π.seed → · = π.sub) fun q m c => by rw [c] at m; exact soon_planted e (z := .sub _) p₃ q m)
          fun _ _ a => ⟨⟨a.2.1, fun c => (a.1 (by rw [c, e₂, Equiv.swap_apply_left, e₃])).trans (congrArg Prod.snd e₅).symm⟩, ⟨rfl, rfl⟩, a.2.2⟩)
      all_goals
        exact (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (soon_ora _ e) fun _ _ a => ⟨⟨a.1, trivial⟩, ⟨rfl, rfl⟩, a.2⟩)
    step := by
      rintro i n m ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨rfl, rfl⟩, l, C, f, f', t', v, rfl, rfl, e⟩
      exact (congrArg₂ _ ((under_ask rfl _).trans (congrArg _ (before_step ..))) ((under_ask rfl _).trans (congrArg _ (before_step ..)))).mpr
        (Coupled.image (Coupled.point (U := fun q q' => q = _ ∧ q' = _) ⟨rfl, rfl⟩) fun _ _ ⟨a, b⟩ =>
          a ▸ b ▸ ⟨rfl, ⟨rfl, rfl⟩, l, C, f, f', t', v, rfl, rfl, e⟩)
    fall := by
      rintro i ⟨⟨_, _⟩, u⟩ ⟨⟨_, _⟩, u'⟩ ⟨⟨rfl, rfl⟩, e⟩
      refine (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (soon_fall i e) ?_)
      rintro ⟨_ | w, _⟩ ⟨_ | w', _⟩ ⟨⟨a, l⟩, e⟩ <;> try cases a
      exacts [⟨⟨rfl, nofun⟩, ⟨rfl, rfl⟩, e⟩, ⟨⟨rfl, fun _ m => Option.some.inj m ▸ l w rfl⟩, ⟨rfl, rfl⟩, e⟩]
    change := by
      rintro d d' ⟨⟨_, b₁⟩, u⟩ ⟨⟨_, b₂⟩, u'⟩ ⟨table, ⟨g, h, h'⟩, rest⟩ ⟨⟨rfl, rfl⟩, e⟩
      refine (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr ?_
      refine Coupled.image (soon_change h₂.2.2 h₃.2.2
        (d := { d with handle := some (After.handle F T N d (d.table (fill b₁ (IdealKeygen.seeded k t)))) })
        (d' := { d' with handle := some (After.handle F T N d' (d'.table (fill b₂ (IdealKeygen.seeded k t)))) }) ?_ e (h₄ d.shares).2.2)
        fun _ _ a => ⟨rfl, a⟩
      exact ⟨table, ⟨g, by rw [After.handle, h]; rfl, by rw [After.handle, h']; rfl⟩, rest⟩
    post := by
      rintro v y ⟨⟨q, _⟩, u⟩ ⟨⟨_, _⟩, u'⟩ ⟨rfl, e⟩
      rcases y with (((z | z) | _ | i | ⟨_, z⟩) | d) | _
      on_goal 5 => exact z.elim
      on_goal 5 =>
        obtain ⟨_, _, _⟩ := u
        obtain ⟨_, _, _⟩ := u'
        obtain ⟨calm, ⟨rfl, w, rfl⟩, e⟩ := e
        exact (congrArg₂ _ ((under_ask rfl _).trans ((congrArg _ (law_pure _ (After.front After.ideal F T N) ((), _) rfl ..)).trans (PMF.pure_map ..)))
          ((under_ask rfl _).trans ((congrArg _ (law_pure _ (After.front After.ideal F T N) ((), _) rfl ..)).trans (PMF.pure_map ..)))).mpr
          (Coupled.point ⟨rfl, rfl, calm, ⟨rfl, w, rfl⟩, e⟩)
      on_goal 1 => cases z
      all_goals
        refine (congrArg₂ _ (under_ask rfl _) (under_ask rfl _)).mpr (Coupled.image (keeps v _ u u' e) ?_)
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟩, a⟩
        exact ⟨rfl, rfl, a⟩
    shows := by
      rintro v i ⟨q, u⟩ _ ⟨-, e, -⟩ z m w l
      rw [show (swap _).law _ _ = _ from under_ask (y := .inl (.inl (.corrupt i))) rfl _, PMF.mem_support_map_iff] at m
      obtain ⟨z, m, rfl⟩ := m
      obtain ⟨w', l', rfl⟩ := Option.map_eq_some_iff.1 l
      exact (h₄ v).2.1 i u e z m w' l'
    fin := fun _ f _ _ e => (past_fin h₂.2.1 h₃.2.1 f e.2.2).le
    idle := by
      rintro f ⟨_, _⟩ _ ⟨-, l, C, _, _, _, _, rfl, -⟩
      exact bear_zero ((vo.bear (toSign E T x) fun _ s e => staged_blank (fun _ => by exact e) s).bear (After.imitate After.ideal F T N)
        fun _ s e => staged_blank (fun _ => by exact e) s) _ (.inl rfl)
    spoilt := fun f u => stack_spoilt vo f u.2
    le_one := fun _ _ => Floor.bear_le _ _ (Floor.bear_le _ _ (Floor.bear_le _ _ (Floor.bear_le _ _ one))) .. }
end
end Graupel.Adaptive.Keygen.Back
