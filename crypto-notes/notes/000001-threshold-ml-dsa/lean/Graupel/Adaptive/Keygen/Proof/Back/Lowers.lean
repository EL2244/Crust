import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Calms
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Draws
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Imitates
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Pair
import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Resplits
import Graupel.Adaptive.Keygen.Proof.IdealStart
import Graupel.Keygen.Whole.Proof.Laws.All
/-! # The way back: true rows and given shares give way to a uniform table under the named change -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Halves Public Made Others Ideal Prepared Group Errors Stream View prepare standIn phi seeds chosenBodies valid)
open Graupel.Adaptive.After (fill)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group indep standIn prepare phi Errors.rows moved Keygen.Whole.drift
variable {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {J : Bottom}

/-- The worth of a program that also calls the private streams. -/
def value (G : Ground F T N) (p : Below T N F (Forgery types)) (u : G.σ) : ℝ≥0∞ :=
  mean (lawWith (G.side Stream.dist) p (fun _ => none, u)) fun r => G.fin r.1 r.2.2
theorem value_sample {G : Ground F T N} {β : Type} (l : PMF β) (k : β → Below T N F (Forgery types)) (u) :
    value G (sample l >>= k) u = mean l fun b => value G (k b) u := mean_bind ..
theorem value_call {G : Ground F T N} (y) (k : After.Reply After.ideal F T N y → Below T N F (Forgery types)) (u) :
    value G (call (R := Two _ Stream.Ans) (Sum.inl y) >>= k) u = mean (G.law y u) fun r => value G (k r.1) r.2 :=
  (mean_bind ..).trans ((congrArg (mean · _) (side_left G y _ u)).trans (mean_map ..))
theorem value_first {G : Ground F T N} (B : (solo T N h F c).Adversary) (t : Table) (u) :
    G.worth ((toIdeal T N h F).run B (t, fun _ => none)) u = mean (publics t) fun P => value G (Start.chosen T N h F c B P t.t) u := by
  refine (G.worth_aside ..).trans ?_
  simp only [publics, mean_bind', mean_pure']
  iterate 5 refine (value_sample ..).trans (congrArg _ (funext fun _ => ?_))
  rfl
theorem value_received {G : Ground F T N} (B : (solo T N h F c).Adversary) (P p t b u) :
    value G (Start.received T N h F P p t (some b) >>= Start.running T N h F c B) u = mean Others.law fun R =>
      let L := standIn P p.toSeen (b + p.rests.rows + phi 0 P.table p.move 0) t
      value G ((B ()).serve (answering T N h F) ⟨⟨P, p, b, R, L⟩, false, .start L.draw (R.streams h) 0, ∅, 0⟩ >>= fun r => pure (r.2.kept r.1)) u :=
  mean_bind ..
variable {x : Party → RQ} {κ : Made} {π : Plant} {W : Table} {k : Key}
theorem rows_choice {a rows δ} (d : IdealKeygen.Choice) (v : Low J) (φ) :
    mean ((swap (stack F T N x (withRows J κ.s a rows))).law (.inr d) (((k, W), 0),
      before F T N x _ false W [] ∅ 0 (fun _ => none) (rowsAt κ.s a rows (.inl (false, (δ, none), π)) v))) φ =
    mean (each 128 fun i => gauss 2 (gammaCentre κ.s i + d.centre.1 i)) fun Γ => mean (rows d Γ) fun b =>
      φ (some (b + δ), ((k, W), b + δ), before F T N x _ true (fill (b + δ) W) [] ∅ 0 (fun _ => none) (rowsAt κ.s a rows (.inl (true,
        (δ, if ∀ i, |Γ i - (gammaCentre κ.s i + d.centre.1 i)| ≤ 52 then some fun i => Γ i - gammaCentre κ.s i else none), π)) v)) := by
  refine (congrArg (mean · φ) ((under_ask rfl _).trans ((congrArg _ (before_choice d)).trans (PMF.map_comp ..)))).trans
    ((mean_map ..).trans ((mean_map ..).trans ((mean_bind ..).trans (congrArg _ (funext fun Γ => ?_)))))
  exact (mean_bind ..).trans (congrArg _ (funext fun b => mean_pure ..))
theorem core_choice {y b} (d : IdealKeygen.Choice) (v : Low J) :
    (swap (stack F T N y (withCore J))).law (.inr d) (((k, W), 0),
      before F T N y _ false W [] ∅ 0 (fun _ => none) (coreAt (.inl (false, (b, none), π)) v)) =
    .pure (some b, ((k, W), b), before F T N y _ true (fill b W) [] ∅ 0 (fun _ => none) (coreAt (.inl (true, (b, some d), π)) v)) :=
  (under_ask rfl _).trans ((congrArg _ ((before_choice d).trans ((congrArg _ (law_pure J (After.toCore exactly) (x := .inr d)
    (s := .inl (false, (b, none), π)) (some b, .inl (true, (b, some d), π)) rfl ..)).trans (PMF.pure_map ..)))).trans (PMF.pure_map ..))
/-- The two changes fit. -/
theorem fits {P : Public} {p : Prepared} {b b' R L Γ e w} {d : IdealKeygen.Choice} (centre : d.centre.1 = fun i => round (gammaCentre κ.s i) - gammaCentre κ.s i)
    (near : ∀ i, |p.centre i| ≤ 1 / 2) (tight : ∑ i, ((Γ i : ℝ) - (gammaCentre κ.s i + p.centre i)) ^ 2 ≤ 48 ^ 2) :
    let K : Keygen.Whole.Kit := ⟨P, p, b, R, L⟩; let X := Ideal.tuple ⟨p, Γ, e, w⟩
    (∀ v : View, ∑ i, shift K v i ^ 2 ≤ 11650 ^ 2 →
      ∑ i, ((X.gamma + Keygen.Whole.drift X.toSeen R v) i - round (gammaCentre κ.s i)) ^ 2 ≤ 11900 ^ 2) ∧
    ∀ (s s' : Solo) (y : Rest), s'.view = s.view → s'.given = s.given → s.lift = unlisted P ∘ x → ∑ i, shift K s.view i ^ 2 ≤ 11650 ^ 2 →
      Fits W b b' (fun i => Γ i - gammaCentre κ.s i) d x κ.ok (change K s' y) (settle κ b' s.view (X.gamma + Keygen.Whole.drift X.toSeen R s.view)
        (fun j => coefficientElement (s.point j).1 + y.shares j) y.keys (some y.handle)) := by
  intro K X
  have total (v : View) : X.gamma + Keygen.Whole.drift X.toSeen R v = Γ + shift K v := add_assoc ..
  refine ⟨fun v short => total v ▸ near_round near tight short, fun s s' y view given lift short => ?_⟩
  rw [total]
  refine ⟨?_, ⟨_, rfl, rfl⟩, rfl, funext fun j => ?_, funext fun i => ?_⟩
  · simp only [Tamper.Change.table, change, settle, IdealKeygen.fill, add_sub_cancel, view, K]
  · show coefficientElement (s.given j + s.lift j).1 + y.shares j - _ = x j + (coefficientElement (s'.given j).1 + y.shares j) - _
    rw [lift, comp_apply, Bridge.share_point, given]; abel
  · have g : (change K s' y).gamma.1 = shift K s.view :=
      (congrArg Subtype.val (dif_pos (view ▸ short.trans (by norm_num)))).trans (congrArg (shift K) view)
    rw [g, centre, show (settle κ b' s.view _ _ _ _).gamma.1 = _ from congrArg Subtype.val (dif_pos (near_round near tight short))]
    simp only [Pi.add_apply]; push_cast; ring
theorem worth_played {G : Ground F T N} (B : (solo T N h F c).Adversary) {d} (hd : rounding κ.s = some d) {b u u'}
    (e : G.law (.inr d) u = .pure (some b, u')) (P w o Γ s) (V : Solo → Prop) : G.worth (played T N h F c B P κ w o Γ s V) u =
    value G ((fun r => if V r.2.2.1 then r.1 else { r.1 with sig := ⟨[], 0, fun _ => false⟩ }) <$>
      (B ()).serve (alone T N h F P κ b w o Γ) (false, s, ∅)) u' := by
  refine (G.worth_aside ..).trans ?_
  rw [hd]
  exact (value_call ..).trans ((congrArg (mean · _) e).trans (mean_pure ..))
/-- After the two choices. -/
theorem chosen_le {G G' : Ground F T N} {P : Public} {p : Prepared} {b' Γ e w} {d : IdealKeygen.Choice} {t : Table} (B : (solo T N h F c).Adversary)
    (D : Duo P x (Fits W (chosenBodies P κ ⟨p, Γ, e, w⟩ + phi (moved t.A t.t κ.s) P.table 0 0) b' (fun i => Γ i - gammaCentre κ.s i) d x κ.ok) G G')
    (hd : rounding κ.s = some d) (centre : d.centre.1 = fun i => round (gammaCentre κ.s i) - gammaCentre κ.s i)
    (near : ∀ i, |p.centre i| ≤ 1 / 2) (tight : ∑ i, ((Γ i : ℝ) - (gammaCentre κ.s i + p.centre i)) ^ 2 ≤ 48 ^ 2) {u u₀ u'}
    (law : G'.law (.inr d) u₀ = .pure (some b', u')) (pre : D.Pre u u') :
    value G (Start.received T N h F P p t.t (some (chosenBodies P κ ⟨p, Γ, e, w⟩ + phi (moved t.A t.t κ.s) P.table 0 0)) >>=
      Start.running T N h F c B) u ≤ mean Others.law fun R => G'.worth (standRun T N h F c B t P κ (Ideal.tuple ⟨p, Γ, e, w⟩) R x) u₀ := by
  refine (value_received ..).trans_le (mean_mono _ fun R _ => ?_)
  rw [standRun, worth_played B hd law, target, rows_moved]
  obtain ⟨far, fit⟩ := fits (x := x) (W := W) (P := P) (b := chosenBodies P κ ⟨p, Γ, e, w⟩ + phi (moved t.A t.t κ.s) P.table 0 0) (b' := b')
    (R := R) (L := standIn P p.toSeen (chosenBodies P κ ⟨p, Γ, e, w⟩ + phi (moved t.A t.t κ.s) P.table 0 0 + p.rests.rows +
      phi 0 P.table p.move 0) t.t) (e := e) (w := w) centre near tight
  have seen : (Ideal.tuple ⟨p, Γ, e, w⟩).toSeen = p.toSeen := rfl
  dsimp only at far fit ⊢
  rw [seen] at far fit ⊢
  generalize standIn P p.toSeen _ t.t = L at far fit ⊢
  generalize (Ideal.tuple ⟨p, Γ, e, w⟩).gamma = g at far fit ⊢
  generalize chosenBodies P κ ⟨p, Γ, e, w⟩ + phi (moved t.A t.t κ.s) P.table 0 0 = b at D pre far fit ⊢
  exact Duo.runs (K := ⟨P, p, b, R, L⟩) (Γ := fun v => g + Keygen.Whole.drift p.toSeen R v) D fit B L.draw (R.streams h)
    (W := fun s => s.changed = true ∧ s.view.coin = P.coin ∧ s.view.table.A = P.A ∧ (s.view.table.halvesSk, s.view.table.halvesOk) = P.halves ∧
      ∑ k, ((g + Keygen.Whole.drift p.toSeen R s.view) k - round (gammaCentre κ.s k)) ^ 2 ≤ 11900 ^ 2)
    (fun s a₁ a₂ a₃ a₄ short => ⟨a₁, a₂, a₃, a₄, far _ short⟩) pre
/-- From the first states of the two stacks. -/
theorem started (fit : Fit T N h) (hx : x ∈ (sharing T κ.ok).support) (void : Void J) (one : ∀ o u, J.fin o u ≤ 1)
    (B : (solo T N h F c).Adversary) {a b' : Halves} (v : Low J) (hk : k ∈ (seeds W.ρ).support) (e₁ : W.ρ = π.rho) (e₃ : W.seed = π.seed)
    (e₄ : W.A = π.A) (e₅ : (W.halvesSk, W.halvesOk) = a) (e₆ : a = (π.main, π.sub)) {W' : Table} (e₇ : (W'.halvesSk, W'.halvesOk) = a) :
    (swap (stack F T N x (withRows J κ.s a (trueRows κ a)))).worth ((toIdeal T N h F).run B (IdealKeygen.seeded k W, fun _ => none)) (((k, W), 0),
      before F T N x _ false W [] ∅ 0 (fun _ => none) (rowsAt κ.s a _ (.inl (false, (phi (moved W.A W.t κ.s) W' 0 0, none), π)) v)) ≤
    (swap (stack F T N (flat κ.ok) (withCore J))).worth (standAll T N h F c B κ x (IdealKeygen.seeded k W, fun _ => none)) (((k, W), 0),
      before F T N _ _ false W [] ∅ 0 (fun _ => none) (coreAt (.inl (false, (b', none), π)) v)) + .ofReal (2 ^ (-144 : ℝ)) := by
  refine (value_first ..).trans_le (le_of_le_of_eq (mean_mono _ fun P hP => ?_)
    ((mean_add_const ..).trans (congrArg (· + _) (Floor.worth_sample ..).symm)))
  obtain ⟨p₁, p₂, p₃, p₄⟩ := publics_support (t := IdealKeygen.seeded k W) hk hP
  obtain rfl : P.halves = a := p₄.trans e₅
  refine (value_sample ..).trans_le (le_of_le_of_eq (mean_mono _ fun p hp => ?_)
    ((mean_add_const ..).trans (congrArg (· + _) ((Floor.worth_sample ..).trans (mean_bind ..)).symm)))
  obtain ⟨near, uniform⟩ := valid P p hp
  obtain ⟨d, hd, centre⟩ : ∃ d, rounding κ.s = some d ∧ d.centre.1 = fun i => round (gammaCentre κ.s i) - gammaCentre κ.s i :=
    ⟨_, dif_pos ⟨_, uniform⟩, rfl⟩
  rw [dif_pos ⟨fun k => (near k).trans (by norm_num), uniform⟩, LawfulMonad.bind_assoc]
  refine ((value_call ..).trans (rows_choice ..)).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (mean_bind ..).symm))
  let D (δ b r) := duo (F := F) (N := N) (s := κ.s) (a := P.halves) (rows := trueRows κ P.halves) (W := W) (δ := δ) (b := b) (b' := b') (r := r)
    (c := d) imitates resplits calms (one_le_two.trans fit.1) (fit.2.1.trans fit.2.2.1) hx void one (p₁.trans e₁) p₂ e₃ (p₃.trans e₄) e₆
  refine (mean_le_add_bad _ (B := fun Γ : Gamma => ¬ ∑ i, ((Γ i : ℝ) - (gammaCentre κ.s i + p.centre i)) ^ 2 ≤ 48 ^ 2)
    (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => (D 0 0 0).le_one ..) fun Γ _ tight => ?_).trans (add_le_add_right (wide_tail _) _)
  have tight := not_not.1 tight
  have box : ∀ i, |Γ i - (gammaCentre κ.s i + p.centre i)| ≤ 52 := fun i => abs_le_of_sq_le_sq
    ((single_le_sum (f := fun i => ((Γ i : ℝ) - (gammaCentre κ.s i + p.centre i)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (tight.trans (by norm_num))) (by norm_num)
  refine (mean_rows ..).trans_le (le_of_le_of_eq (mean_mono _ fun w _ => ?_) (mean_bind ..).symm)
  refine le_of_le_of_eq (mean_mono _ fun e _ => ?_) (mean_bind ..).symm
  rw [mean_pure', Floor.worth_sample, if_pos box]
  have same : phi (moved W.A W.t κ.s) W' 0 0 = phi (moved W.A W.t κ.s) P.table 0 0 := by
    unfold phi; rw [show W'.halvesSk = P.table.halvesSk from congrArg Prod.fst e₇, show W'.halvesOk = P.table.halvesOk from congrArg Prod.snd e₇]
  rw [same]
  exact chosen_le (t := IdealKeygen.seeded k W) B (D (phi (moved W.A W.t κ.s) P.table 0 0) _ _) hd centre near tight (core_choice d v)
    ⟨⟨rfl, rfl⟩, [], ∅, 0, 0, _, v, rfl, rfl, by simp, one_le_two.trans fit.1, nofun⟩

theorem rows_first (s a rows) (S : After.Caller After.ideal) (i : Sign.Given) (u) : J.worth ((toRows s a rows).run S i) u = mean (unif Key) fun k =>
    (withRows J s a rows).worth (S ⟨i.1, i.2.2, k, 0, 0⟩) (rowsAt s a rows (.inl (false,
      (phi (moved i.2.1 i.2.2 s) ⟨⟨i.1, 0, k, 0, 0⟩, i.2.1, a.1, a.2⟩ 0 0, none), ⟨i.1, k, i.2.1, a.1, a.2⟩)) (fun _ => none, u)) :=
  (J.worth_run ..).trans ((mean_bind ..).trans (congrArg _ (funext fun _ => mean_pure ..)))
theorem core_first (S : After.Caller After.ideal) (i : Sign.Given) (u) : J.worth ((After.toCore exactly).run S i) u = mean (unif Key) fun k =>
    mean (unif rowsSk.R) fun a => mean (unif rowsSk.R) fun b => mean (unif rowsOk.R) fun a' => mean (unif rowsOk.R) fun b' =>
      (withCore J).worth (S ⟨i.1, i.2.2, k, 0, 0⟩) (coreAt (.inl (false, ((b, b'), none), ⟨i.1, k, i.2.1, a, a'⟩)) (fun _ => none, u)) := by
  refine (J.worth_run ..).trans ((mean_bind ..).trans ((mean_unif_prod _).trans (congrArg _ (funext fun _ => (mean_unif_prod _).trans ?_))))
  refine (mean_unif_prod _).trans (congrArg _ (funext fun _ => congrArg _ (funext fun _ => (mean_unif_prod _).trans ?_)))
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_pure ..))
theorem lowers_at (fit : Fit T N h) (hx : x ∈ (sharing T κ.ok).support) (void : Void J) (one : ∀ o u, J.fin o u ≤ 1)
    (B : (solo T N h F c).Adversary) (i : Sign.Given) (u) :
    (mean (unif Halves) fun a => J.worth ((toRows κ.s a (trueRows κ a)).run (central F T N x (Solo.forger T N F c h B)) i) u) ≤
      J.worth ((After.toCore exactly).run (central F T N (flat κ.ok) (reseeded T N F (standAll T N h F c B κ x))) i) u +
        .ofReal (2 ^ (-144 : ℝ)) := by
  refine (congrArg _ (funext fun a => rows_first ..)).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (core_first ..)).symm)
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun k _ => ?_
  rw [mean_unif_prod, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  refine (mean_const (unif rowsSk.R) _).symm.trans_le (mean_mono _ fun b _ => ?_)
  rw [← mean_add_const]
  refine mean_mono _ fun a' _ => ?_
  rw [← mean_add_const]
  refine (mean_const (unif rowsOk.R) _).symm.trans_le (mean_mono _ fun b' _ => ?_)
  obtain ⟨p₁, p₂, p₃⟩ := reads_planted ⟨i.1, k, i.2.1, a, a'⟩
  refine ((worth_central (rows_planted p₁ ..) (rows_planted p₂ ..) (rows_planted p₃ ..) _).trans (worth_reseeded ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (· + _) ((worth_central (core_planted p₁ ..) (core_planted p₂ ..) (core_planted p₃ ..) _).trans
      (worth_reseeded ..))).symm)
  rw [← mean_add_const]
  exact mean_mono _ fun k' hk => started fit hx void one B _ hk rfl rfl rfl rfl rfl rfl
theorem lowers : Lowers := fun T N h E F c B κ fit _ _ _ x hx => by
  obtain ⟨μ, e⟩ := judged_floor c.late
  simp only [judged, lowered, e]
  rw [mean_comm, ← mean_add_const]
  exact mean_mono _ fun y _ => lowers_at fit hx (void_base _) (Floor.bear_le _ _ (Floor.bear_le _ _ fun _ _ => PMF.coe_le_one ..)) B y.1 y.2
end Graupel.Adaptive.Keygen.Back
