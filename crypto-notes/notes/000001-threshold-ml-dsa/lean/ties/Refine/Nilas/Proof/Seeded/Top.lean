import Refine.Nilas.Proof.Seeded.Plan
import Refine.Nilas.Proof.Game.Rules
import Refine.Nilas.Proof.Stock.Counts
/-! # The claims on the streams from the three steps -/
noncomputable section
set_option exponentiation.threshold 600
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code

/-! ## Gains pass through the core -/
section Core
variable {Y : Setting} (C : Calls Y) (g : Y.Table) (weak : Bool) (n : ℕ)
theorem calls_via_pure {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (p : Prog Q R α) (f : (x : Q) → R x)
    (o' : Q' → Bool) : (p.via fun x => (pure (f x) : Prog Q' R' (R x))).Calls o' 0 := by
  simpa using Prog.Calls.via (k := 0) (o := fun _ => false) (fun x => Prog.Calls.pure _ _) (Prog.Calls.none p 0)
theorem step_calls (s : Core) (x : Code.Move Y) : (step C g s x).Calls (onBelow Ask.isAsk) 0 :=
  calls_via_pure _ _ _
theorem bind0 {β γ : Type} {p : Over β} {f : β → Over γ} (hp : p.Calls (onBelow Ask.isAsk) 0)
    (hf : ∀ x, (f x).Calls (onBelow Ask.isAsk) 0) : (p >>= f).Calls (onBelow Ask.isAsk) 0 :=
  Prog.Calls.bind_le hp hf (by simp)
theorem box_calls {x : Ask} (h : x.isAsk = false) : (box' x).Calls (onBelow Ask.isAsk) 0 :=
  Prog.Calls.call_zero (by simpa using h) 0
theorem mapM_calls {β γ : Type} (l : List β) (f : β → Over γ) (h : ∀ b, (f b).Calls (onBelow Ask.isAsk) 0) :
    (l.mapM f).Calls (onBelow Ask.isAsk) 0 := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons b l ih =>
    rw [List.mapM_cons]
    exact bind0 (h b) fun _ => bind0 ih fun _ => Prog.Calls.pure _ _
theorem core_calls (x : Move Y) (s : Core) (hx : x.isOracle = false) :
    (coreHost weak C g x s).Calls (onBelow Ask.isAsk) 0 := by
  cases x with
  | stream z => cases hx
  | offer p x i named =>
    unfold coreHost
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.pure _ _) ?_
    split
    · split
      · exact Prog.Calls.sample_bind fun _ => bind0 (box_calls rfl) fun _ => Prog.Calls.pure _ _
      · exact (step_calls C g _ _).map
    all_goals exact Prog.Calls.pure _ _
  | commit ℓ named =>
    unfold coreHost
    refine Prog.Calls.sample_bind fun _ => ?_
    dsimp only
    split
    · exact bind0 (box_calls rfl) fun _ => Prog.Calls.pure _ _
    · exact bind0 (Prog.Calls.sample _ _) fun _ => Prog.Calls.pure _ _
  | code x =>
    cases x with
    | point z => cases hx
    | offer => exact Prog.Calls.pure _ _
    | commit => exact Prog.Calls.pure _ _
    | «open» ℓ request τ => exact (step_calls C g _ _).map
    | corrupt p =>
      unfold coreHost
      refine bind0 (step_calls C g _ _) fun y => ?_
      split
      · exact Prog.Calls.pure _ _
      · dsimp only
        split <;> refine bind0 ?_ fun n => bind0 (mapM_calls _ _ fun b => ?_) fun _ => Prog.Calls.pure _ _
        all_goals first | exact (box_calls rfl).map | exact Prog.Calls.pure _ _
    | finish => exact (step_calls C g _ _).map
    | reveal => exact (step_calls C g _ _).map
    | answer => exact (step_calls C g _ _).map
    | other => exact (step_calls C g _ _).map
theorem core_profile : (core weak C g n).Profile Move.isOracle Ask.isAsk id := fun x s hx => by
  match x, hx with
  | .stream z, _ => exact ⟨box' (.ask z), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | .code (.point z), _ => exact ⟨pure (g z), rfl, fun _ => trivial⟩
theorem core_own (A : Adversary Y) : (core weak C g n).Own Move.isOracle (onBelow Ask.isAsk) A 0 := fun i => by
  refine Law.spends_of_calls (k := 0) ?_ le_rfl fun y m _ => ?_
  · exact (Prog.Calls.sample_bind fun _ => bind0 ((Prog.Calls.each (a := 0) fun _ =>
      Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _).mono (by simp))
        fun _ => Prog.Calls.pure _ _).law
  · revert m; generalize A y.1 = p; generalize y.2 = s
    induction p generalizing s with
    | ret a => exact fun m _ => (Prog.Calls.pure _ _).law
    | draw l k ih => exact fun m hm b _ => ih b s m hm
    | ask x k ih =>
      intro m hm
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r s m hm
      · exact Law.spends_of_calls (k := 0) (core_calls C g weak x s (by simpa using hx)).law (Nat.zero_le _)
          fun r m' _ => ih r.1 r.2 m' (by simp)
theorem under_id (v : Gains) : v.under id 0 = v := by
  cases v; simp [Gains.under]
theorem bounds_core (A : Adversary Y) (v : Gains) (h : v.Bounds Move.isOracle A) :
    v.Bounds Ask.isAsk ((core weak C g n).run A) := by
  have := (Hop.passes _ _ _ _ _ _ _ _ (core weak C g n) Move.isOracle Ask.isAsk id (core_profile C g weak n)).1
    ⟨⟨(0, 0), False, ⟨[], [], fun _ => none, 0, [], false, []⟩, []⟩⟩ A v 0 (core_own C g weak n A) h
  rwa [under_id] at this
end Core

/-! ## The counts of the reduction -/
section Back
variable {Y : Setting} (weak : Bool)
variable (pr : Own → Bool)
abbrev BackCalls (c : Code.Move Y → Bool) {α : Type} (p : Back Y α) (m : ℕ) : Prop := p.Calls (Sum.elim c pr) m
theorem below_calls (c : Code.Move Y → Bool) (x : Code.Move Y) : BackCalls pr c (below x) (c x).toNat := Prog.Calls.call _
theorem own_calls (c : Code.Move Y → Bool) (z : Own) {m : ℕ} (h : (pr z).toNat ≤ m) : BackCalls pr c (own (Y := Y) z) m :=
  (Prog.Calls.call _).mono h
theorem named_calls {Q : Type} {R : Q → Type} (o : Q → Bool) (k : ℕ) (l : List (ℕ × Dig)) (m : ℕ) :
    (named (R := R) k l).Calls o m := by
  unfold named; split
  · exact Prog.Calls.pure _ _
  · exact (Prog.Calls.sample _ _).map
theorem show_calls (c : Code.Move Y → Bool) (B : Book) (b : Bool) (k m : ℕ) : BackCalls pr c (B.show (Y := Y) b k) m :=
  (named_calls _ _ _ _).map
theorem showRuns_calls (c : Code.Move Y → Bool) (l : List ((Line × ℕ) × Drawn × (ℕ → Option Drawn))) (B : Book) (m : ℕ) :
    BackCalls pr c (showRuns (Y := Y) weak l B) m := by
  induction l generalizing B with
  | nil => exact Prog.Calls.pure _ _
  | cons x l ih =>
    exact Prog.Calls.bind_le (a := 0) (b := m) (show_calls pr c _ _ _ 0) (fun n => Prog.Calls.bind_le (a := 0) (b := m)
      (show_calls pr c _ _ _ 0) (fun _ => Prog.Calls.bind_le (a := m) (b := 0) (ih _) (fun _ => Prog.Calls.pure _ 0) (by simp))
      (by simp)) (by simp)
theorem bind_calls {c : Code.Move Y → Bool} {α β : Type} {p : Back Y α} {f : α → Back Y β} {a b : ℕ} (hp : BackCalls pr c p a)
    (hf : ∀ x, BackCalls pr c (f x) b) : BackCalls pr c (p >>= f) (a + b) := Prog.Calls.bind_le hp hf le_rfl
/-- The calls below that a move makes: an Offer asks for the hash of its list, and an Open for its key id. -/
def cost (c : Code.Move Y → Bool) (pt po : ℕ) : Move Y → ℕ
  | .stream _ => po
  | .code (.offer ..) => 0
  | .code (.commit _) => 0
  | .offer p l i _ => pt + (c (.offer p l i)).toNat
  | .commit ℓ _ => (c (.commit ℓ)).toNat
  | .code (.open ℓ r τ) => (c (.open ℓ r τ)).toNat + pt
  | .code x => (c x).toNat
theorem relay_calls (c : Code.Move Y → Bool) (pt po : ℕ) (hpt : ∀ z, (c (.point z)).toNat ≤ pt) (hpo : ∀ z, (pr z).toNat ≤ po)
    (x : Move Y) (B : Book) : BackCalls pr c (relay weak x B) (cost c pt po x) := by
  cases x with
  | stream z =>
    unfold relay fromBook
    refine Prog.Calls.map ?_
    dsimp only
    split
    · rcases List.find? _ B.set with _ | y
      · exact own_calls pr c _ (hpo _)
      · exact Prog.Calls.pure _ _
    · exact own_calls pr c _ (hpo _)
  | offer p l i named =>
    unfold relay cost
    refine bind_calls pr ((below_calls pr c _).mono (hpt _)) fun h => ?_
    dsimp only
    split
    · exact Prog.Calls.pure _ _
    · exact (below_calls pr c _).map
  | commit ℓ named => exact (below_calls pr c _).map
  | code x =>
    cases x with
    | point z => exact (below_calls pr c _).map
    | offer => exact Prog.Calls.pure _ _
    | commit => exact Prog.Calls.pure _ _
    | «open» ℓ request τ =>
      unfold relay cost
      refine bind_calls pr (below_calls pr c _) fun y => ?_
      dsimp only
      split
      · split
        · exact Prog.Calls.bind_le ((below_calls pr c _).mono (hpt _)) (fun _ => Prog.Calls.pure _ 0) (by simp)
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    | corrupt p =>
      unfold relay cost
      refine Prog.Calls.bind_le (b := 0) (below_calls pr c _) (fun y => ?_) (by simp)
      split
      · exact Prog.Calls.pure _ _
      · dsimp only
        split <;> refine Prog.Calls.bind_le (a := 0) (b := 0) (m := 0) ?_ (fun n => Prog.Calls.bind_le (a := 0) (b := 0)
          (showRuns_calls weak pr c _ _ 0) (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
        · exact show_calls pr c _ _ _ 0
        · exact Prog.Calls.pure _ _
    | finish => exact (below_calls pr c _).map
    | reveal => exact (below_calls pr c _).map
    | answer => exact (below_calls pr c _).map
    | other => exact (below_calls pr c _).map
theorem cost_oracle (x : Move Y) : cost Code.Move.isOracle 1 0 x ≤ 1 := by
  cases x with
  | code x => cases x <;> simp [cost, Code.Move.isOracle]
  | _ => simp [cost, Code.Move.isOracle]
theorem cost_move (x : Move Y) : cost (fun z => !z.isOracle) 0 0 x ≤ if x.isOracle then 0 else 1 := by
  cases x with
  | code x => cases x <;> simp [cost, Code.Move.isOracle, Move.isOracle]
  | _ => simp [cost, Code.Move.isOracle, Move.isOracle]
theorem cost_offer (x : Move Y) : cost Code.Move.isOffer 0 0 x ≤ 1 * (Move.isOffer x).toNat := by
  cases x with
  | code x => cases x <;> simp [cost, Code.Move.isOffer, Move.isOffer]
  | _ => simp [cost, Code.Move.isOffer, Move.isOffer]
theorem leaves_bind' {Q α β : Type} {R : Q → Type} {P' : α → Prop} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : Leaves P' p) (h : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
theorem leaves_serve' {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve host s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind' (P' := fun _ => True) (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_toCode (A : Adversary Y) {P : Output → Prop} (i) (h : Leaves P (A i)) : Leaves P (toCode weak A i) := by
  unfold toCode Layer.run; unfold aside
  have inner : Leaves P (((A i).serve (relay weak) ⟨[], fun _ => [], []⟩ >>= fun r => pure r.1 : Back Y Output)) :=
    leaves_bind' (P := P) (P' := fun r : Output × Book => P r.1) (f := fun r => (pure r.1 : Back Y Output))
      (leaves_serve' h _ _) fun r hr => by exact hr
  exact leaves_bind' (P := P) (P' := fun r : Output × _ => P r.1) (leaves_serve' inner _ _) fun r hr => by exact hr
theorem toCode_calls (c : Code.Move Y → Bool) (pt : ℕ) (hpt : ∀ z, (c (.point z)).toNat ≤ pt) (o : Move Y → Bool) (k k' : ℕ)
    (hk : ∀ x, cost c pt 0 x ≤ if o x then k else k') (A : Adversary Y) (i) {m m' : ℕ} (hA : (A i).Calls o m)
    (hA' : (A i).Calls (!o ·) m') : (toCode weak A i).Calls c (k * m + k' * m') := by
  unfold toCode Layer.run
  refine Code.calls_aside _ ?_
  exact (show (((A i).serve (relay weak) ⟨[], fun _ => [], []⟩ >>= fun r => pure r.1 : Back Y Output)).Calls (onBelow c) _ from
    Prog.Calls.bind_le (b := 0) (Prog.Calls.serve_two (fun x s => (relay_calls weak (fun _ => false) c pt 0 hpt (fun _ => le_rfl) x s).mono (hk x)) hA hA' _)
    (fun _ => Prog.Calls.pure _ 0) (by simp))
theorem toCode_calls1 (c : Code.Move Y → Bool) (pt : ℕ) (hpt : ∀ z, (c (.point z)).toNat ≤ pt) (o : Move Y → Bool) (k : ℕ)
    (hk : ∀ x, cost c pt 0 x ≤ k * (o x).toNat) (A : Adversary Y) (i) {m : ℕ} (hA : (A i).Calls o m) :
    (toCode weak A i).Calls c (k * m) := by
  unfold toCode Layer.run
  refine Code.calls_aside _ ?_
  exact (show (((A i).serve (relay weak) ⟨[], fun _ => [], []⟩ >>= fun r => pure r.1 : Back Y Output)).Calls (onBelow c) _ from
    Prog.Calls.bind_le (b := 0) (Prog.Calls.serve (fun x s => (relay_calls weak (fun _ => false) c pt 0 hpt (fun _ => le_rfl) x s).mono (hk x)) hA _)
    (fun _ => Prog.Calls.pure _ 0) (by simp))
theorem counted_toCode (A : Adversary Y) {q qS U w : ℕ} (hM : Moves A qS U w) (hq : ∀ i, (A i).Calls Move.isOracle q) :
    Code.Counted (toCode weak A) (q + qS) qS U w := fun i => by
  obtain ⟨h1, h2, h3⟩ := hM i
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using toCode_calls weak _ 1 (fun _ => Bool.toNat_le _) Move.isOracle 1 1
      (fun x => (cost_oracle x).trans (by split <;> rfl)) A i (hq i) h1
  · simpa using toCode_calls weak _ 0 (fun _ => by simp [Code.Move.isOracle]) Move.isOracle 0 1
      (fun x => (cost_move x).trans le_rfl) A i (hq i) h1
  · simpa using toCode_calls1 weak _ 0 (fun _ => by simp [Code.Move.isOffer]) Move.isOffer 1 cost_offer A i h2
  · exact leaves_toCode weak A i h3
end Back

/-! ## The claims -/
theorem near_zero {a b E : ℝ} (h : Near a b 0 E) (hbE : 0 ≤ b + E) : a ≤ b + E := by
  unfold Near at h
  rw [add_zero] at h
  by_cases ha : 0 ≤ a
  · exact (Real.sqrt_le_sqrt_iff hbE).1 h
  · linarith
theorem ofReal_nat_div (m : ℕ) : ENNReal.ofReal ((m : ℝ) / 2 ^ 512) = (m : ENNReal) / 2 ^ 512 := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A : I → Prog Q R α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg

theorem carried_of (hr : RealSide) (hn : Nested) (hi : IdealSide) : Carried := by
  intro Y C weak n q qS U w A ok hS hM hq
  refine ⟨?_, counted_toCode weak A hM hq⟩
  have hU : ∀ i, (A i).Calls Move.isOffer U := fun i => (hM i).2.1
  have hv : (Gains.counted q).Bounds Move.isOracle A := (Hop.meets _ _ _ _ Move.isOracle).1 A q fun i => (hq i).law
  let E : ℝ := (((2 * q + n + U) * (n + U) : ℕ) : ℝ) / 2 ^ 512
  have hE : 0 ≤ E := by positivity
  have step (g : Y.Table) : (∫⁻ u, Common.fixed g (game weak u C.toOutside g n A) True
      ∂Measure.infinitePi (fun c => @PMF.toMeasure _ ⊤ (Cell.law c))) ≤
      Common.fixed g (Code.game C.toOutside g n (toCode weak A)) True + n / 2 ^ 256 + ENNReal.ofReal E := by
    have h1 := hr Y C weak n U A g ok hS hU
    have h2 := hn weak (n + U) ((core weak C g n).run A) (Gains.counted q) (bounds_core C g weak n A _ hv)
      (by simp [Gains.counted]) (by simp only [Gains.counted]; positivity)
    have h3 := hi Y C weak n U A g ok hU
    simp only [Gains.counted, mul_zero] at h2
    have h4 := near_zero h2 (by have := chance_nonneg (ideal weak (n + U)) ((core weak C g n).run A); positivity)
    replace h4 := h4.trans_eq (show _ = (ideal weak (n + U)).chance ((core weak C g n).run A) + E by
      simp only [E]; push_cast; ring)
    calc _ ≤ ENNReal.ofReal ((real weak (n + U)).chance ((core weak C g n).run A)) + n / 2 ^ 256 := h1
      _ ≤ ENNReal.ofReal ((ideal weak (n + U)).chance ((core weak C g n).run A)) + ENNReal.ofReal E + n / 2 ^ 256 := by
          gcongr
          exact (ENNReal.ofReal_le_ofReal h4).trans (ENNReal.ofReal_add (chance_nonneg _ _) hE).le
      _ ≤ _ := by rw [add_right_comm]; gcongr
  have hE' : ENNReal.ofReal E = ((2 * q + n + U) * (n + U) : ENNReal) / 2 ^ 512 := by
    rw [ofReal_nat_div]; push_cast; rfl
  unfold chance Code.chance
  refine (lintegral_mono step).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const, lintegral_const, lintegral_const,
    measure_univ, mul_one, mul_one, hE']

/-! ## Under the rules -/
/-- From a bound `a ≤ (1 + t) s + (1 + 1/t) X²` for all `t > 0`, the root form. -/
theorem root_of_all {A S X : ℝ} (hS : 0 ≤ S) (hX : 0 ≤ X) (h : ∀ t : ℝ, 0 < t → A ≤ (1 + t) * S + (1 + 1 / t) * X ^ 2) :
    √A ≤ √S + X := by
  have key : A ≤ (√S + X) ^ 2 := by
    rcases hX.eq_or_lt with hX0 | hX0
    · subst hX0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h1 := h (ε / (S + 1)) (by positivity)
      have h2 : ε * S / (S + 1) < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have h3 : (1 + ε / (S + 1)) * S = S + ε * S / (S + 1) := by ring
      rw [add_zero, Real.sq_sqrt hS]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h1
      linarith
    rcases hS.eq_or_lt with hS0 | hS0
    · subst hS0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hpos : 0 < X ^ 2 / ε + 1 := by positivity
      have h1 := h (X ^ 2 / ε + 1) hpos
      have h2 : X ^ 2 / (X ^ 2 / ε + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have : X ^ 2 = ε * (X ^ 2 / ε) := by field_simp
        nlinarith
      have h3 : (1 + 1 / (X ^ 2 / ε + 1)) * X ^ 2 = X ^ 2 + X ^ 2 / (X ^ 2 / ε + 1) := by ring
      simp only [Real.sqrt_zero, zero_add, mul_zero] at h1 ⊢
      linarith
    have hs := Real.sqrt_pos.2 hS0
    have h1 := h (X / √S) (by positivity)
    set s := √S with hsd
    have e : S = s ^ 2 := (Real.sq_sqrt hS).symm
    have e2 : (1 + X / s) * S + (1 + 1 / (X / s)) * X ^ 2 = (s + X) ^ 2 := by
      rw [e]; field_simp; ring
    linarith
  calc √A ≤ √((√S + X) ^ 2) := Real.sqrt_le_sqrt key
    _ = √S + X := Real.sqrt_sq (by positivity)
/-- `Near` at each point gives `Near` in the mean. -/
theorem near_mean {β : Type} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] (a b : β → ENNReal)
    (ha : ∀ g, a g ≤ 1) (hb : ∀ g, b g ≤ 1) {X E : ℝ} (hX : 0 ≤ X) (hE : 0 ≤ E)
    (h : ∀ g, √(a g).toReal ≤ √((b g).toReal + E) + X) : √(∫⁻ g, a g ∂μ).toReal ≤ √((∫⁻ g, b g ∂μ).toReal + E) + X := by
  refine root_of_all (by positivity) hX fun t ht => ?_
  have pt (g : β) : a g ≤ ENNReal.ofReal (1 + t) * b g + ENNReal.ofReal ((1 + t) * E + (1 + 1 / t) * X ^ 2) := by
    have hb' : b g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb g)
    have ha' : a g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha g)
    have hA := ENNReal.toReal_nonneg (a := a g)
    have hB0 := ENNReal.toReal_nonneg (a := b g)
    have hB : 0 ≤ (b g).toReal + E := by positivity
    have s2 : (a g).toReal ≤ (√((b g).toReal + E) + X) ^ 2 := by
      calc (a g).toReal = √(a g).toReal ^ 2 := (Real.sq_sqrt hA).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h g) 2
    have e : √((b g).toReal + E) ^ 2 = (b g).toReal + E := Real.sq_sqrt hB
    have amgm : 2 * √((b g).toReal + E) * X ≤ t * ((b g).toReal + E) + X ^ 2 / t := by
      have sq := sq_nonneg (t * √((b g).toReal + E) - X)
      have key : t * (2 * √((b g).toReal + E) * X) ≤ t * (t * ((b g).toReal + E) + X ^ 2 / t) := by
        rw [mul_add, mul_div_cancel₀ _ ht.ne']
        have ex : (t * √((b g).toReal + E) - X) ^ 2 = t * (t * ((b g).toReal + E)) + X ^ 2 - t * (2 * √((b g).toReal + E) * X) := by
          rw [sub_sq, mul_pow, e]; ring
        linarith
      exact le_of_mul_le_mul_left key ht
    have r : (a g).toReal ≤ (1 + t) * (b g).toReal + ((1 + t) * E + (1 + 1 / t) * X ^ 2) := by
      have : (√((b g).toReal + E) + X) ^ 2 = (b g).toReal + E + 2 * √((b g).toReal + E) * X + X ^ 2 := by rw [add_sq, e]
      have : X ^ 2 / t = 1 / t * X ^ 2 := by ring
      nlinarith
    rw [← ENNReal.ofReal_toReal ha', ← ENNReal.ofReal_toReal hb', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal r
  have bfin : ∫⁻ g, b g ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hb).trans (by simp))
  have int := (lintegral_mono pt).trans_eq (by
    rw [lintegral_add_right (μ := μ) _ measurable_const, lintegral_const_mul' (μ := μ) _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one])
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top bfin, ENNReal.ofReal_ne_top⟩) int
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top bfin) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
  linarith

theorem back_profile {Y : Setting} (weak : Bool) : (back (Y := Y) weak).Profile Move.isOracle Code.Move.isOracle (max · 1) :=
  fun x B hx => by
  cases x with
  | stream z =>
    refine ⟨_, rfl, fun k => ?_⟩
    unfold fromBook
    dsimp only
    split
    · rcases List.find? _ B.set with _ | y
      · exact ⟨le_max_right _ _, fun _ => trivial⟩
      · trivial
    · exact ⟨le_max_right _ _, fun _ => trivial⟩
  | code x =>
    cases x <;> try cases hx
    next z => exact ⟨below (.point z), rfl, fun k => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
  | offer => cases hx
  | commit => cases hx
theorem back_steps {Y : Setting} (weak : Bool) :
    (back (Y := Y) weak).Steps Move.isOracle (onBelow Code.Move.isOracle) (fun _ => True) 1 where
  first _ := Law.spends_of_calls (Prog.Calls.pure _ 1).law le_rfl fun _ _ _ => trivial
  host x s _ _ := Law.spends_of_calls ((relay_calls weak (fun _ => false) _ 1 0 (fun _ => Bool.toNat_le _) (fun _ => le_rfl) x s).mono
    (cost_oracle x)).law le_rfl
    fun _ _ _ => trivial
  last _ _ _ := (Prog.Calls.pure _ 1).law
theorem moves_toCode {Y : Setting} (weak : Bool) (A : Adversary Y) {qS U w : ℕ} (hM : Moves A qS U w) :
    Code.Moves (toCode weak A) qS U w := fun i => by
  obtain ⟨h1, h2, h3⟩ := hM i
  refine ⟨?_, ?_, leaves_toCode weak A i h3⟩
  · simpa using toCode_calls1 weak _ 0 (fun _ => by simp [Code.Move.isOracle]) (fun x => !x.isOracle) 1
      (fun x => (cost_move x).trans (by cases x.isOracle <;> simp)) A i h1
  · simpa using toCode_calls1 weak _ 0 (fun _ => by simp [Code.Move.isOffer]) Move.isOffer 1 cost_offer A i h2
theorem chance_le_one {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A : I → Prog Q R α) : Γ.chance A ≤ 1 := by
  unfold Game.chance odds
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

theorem carriedRules_of (hr : RealSide) (hn : Nested) (hi : IdealSide) : CarriedRules := by
  intro Y C weak n qS U w A v ok hS hM hv μ hX hE
  refine ⟨?_, moves_toCode weak A hM, ?_⟩
  swap
  · have own := (Hop.owns _ _ _ _ _ _ _ _ (back weak) Move.isOracle (onBelow Code.Move.isOracle) A qS
      fun i => (hM i).1.law).1 (fun _ => True) 1 (back_steps weak)
    have r := Hop.rulesPass _ _ _ _ _ _ _ _ (back weak) Move.isOracle Code.Move.isOracle (max · 1) (back_profile weak)
      ⟨⟨[], fun _ => [], []⟩⟩ A v _ own hv
    rw [one_mul] at r
    exact r
  have hU : ∀ i, (A i).Calls Move.isOffer U := fun i => (hM i).2.1
  set X := 2 * v.hideX 1 0 μ
  set E := 2 * v.hideE 1 0 μ + ((n : ℝ) + U) ^ 2 / 2 ^ 512
  have hμ : ((n + U : ℕ) : ℝ) / 2 ^ 512 = μ := by push_cast; rfl
  have hX' : 0 ≤ X := by positivity
  have hE' : 0 ≤ E := by positivity
  let _ : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  let _ : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  let a : Y.Table → ENNReal := fun g => ENNReal.ofReal ((real weak (n + U)).chance ((core weak C g n).run A))
  let b : Y.Table → ENNReal := fun g => Common.fixed g (Code.game C.toOutside g n (toCode weak A)) True
  have pt (g : Y.Table) : √(a g).toReal ≤ √((b g).toReal + E) + X := by
    have h2 := hn weak (n + U) ((core weak C g n).run A) v.toGains (bounds_core C g weak n A _ hv.1) (hμ ▸ hX) (hμ ▸ hE)
    rw [hμ, show (((n + U : ℕ) : ℝ)) ^ 2 = ((n : ℝ) + U) ^ 2 by push_cast; rfl] at h2
    have h3 := hi Y C weak n U A g ok hU
    have hb1 : b g ≠ ⊤ := PMF.apply_ne_top _ _
    have le : (ideal weak (n + U)).chance ((core weak C g n).run A) ≤ (b g).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hb1).1 h3
    rw [ENNReal.toReal_ofReal (chance_nonneg _ _)]
    have h2' : √((real weak (n + U)).chance ((core weak C g n).run A)) ≤
        √((ideal weak (n + U)).chance ((core weak C g n).run A) + E) + X := h2
    exact h2'.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl)
  have m := near_mean (Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure) a b (fun g => ENNReal.ofReal_le_one.2 (chance_le_one _ _)) (fun g => PMF.coe_le_one _ _) hX' hE' pt
  have whole : chance weak C.toOutside n A ≤ ∫⁻ g, a g ∂Measure.infinitePi (fun z => (Nilas.Point.law z).toMeasure) +
      n / 2 ^ 256 := by
    unfold chance
    refine (lintegral_mono fun g => hr Y C weak n U A g ok hS hU).trans_eq ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have afin : ∫⁻ g, a g ∂Measure.infinitePi (fun z => (Nilas.Point.law z).toMeasure) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun g => ENNReal.ofReal_le_one.2 (chance_le_one _ _)).trans
      (by simp))
  have c1 : (chance weak C.toOutside n A).toReal - n / 2 ^ 256 ≤
      (∫⁻ g, a g ∂Measure.infinitePi (fun z => (Nilas.Point.law z).toMeasure)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨afin, by finiteness⟩) whole
    rw [ENNReal.toReal_add afin (by finiteness), ENNReal.toReal_div, ENNReal.toReal_natCast] at this
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at this
    linarith
  unfold Near
  exact (Real.sqrt_le_sqrt c1).trans m
end Refine.Nilas.Seeded
