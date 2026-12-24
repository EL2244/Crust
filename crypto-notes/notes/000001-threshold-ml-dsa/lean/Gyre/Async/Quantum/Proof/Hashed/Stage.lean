import Gyre.Async.Quantum.Proof.Hashed.Steps
import Gyre.Async.Quantum.Proof.Rule.LinkLook
import Gyre.Async.Quantum.Proof.Rule.Top
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Ordinary Common Common.Coin Common.HashChain
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ahead Common.Ahead Classical
open Common (mean ind mean_le mean_mono mean_add mean_const mean_congr mean_unif_prod ind_le_one)
open Gyre.Async.Rule (near_mono near_mean)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
namespace Top
instance (I : Idx L) (T : Finset (In (V L))) : Fintype (Wide I T) :=
  have : Fintype (T → Ans L) := inferInstance
  have : Fintype (I.S → V L) := inferInstance
  instFintypeProd _ _
instance (I : Idx L) (T : Finset (In (V L))) : Nonempty (Wide I T) := ⟨(Classical.arbitrary _, 0, 0, 0)⟩
theorem avg_eq {I : Idx L} {T} (φ : Wide I T → ℝ≥0∞) : avg I T φ = mean (Common.unif (Wide I T)) φ := by
  simp only [avg, mean_unif_prod]
theorem within_resolves {σ α : Type} {C} {k : (x : Call (V L)) → σ → x.Reply × σ} {a c : Coin.Prog (Call (V L)) Call.Reply α}
    : Resolves a c → ∀ s, Within C k a s → Within C k c s := by
  induction a generalizing c with
  | ret a => rintro rfl; exact fun _ h => h
  | coin n k ih => exact fun ⟨i, h⟩ s e => ih i h s (e i)
  | ask x k ih => rintro ⟨k', rfl, h⟩ s e; exact ⟨e.1, ih _ (h _) _ e.2⟩
theorem worth_eval {σ : Type} (k : (x : Call (V L)) → σ → x.Reply × σ) (g : Forgery → σ → ℝ≥0∞) (d) {a} (ha : Base.Plain a) :
    ∀ s, worth k g a s = g (evalQ k d a s).1 (evalQ k d a s).2 := by
  induction a with
  | ret _ => exact fun _ => rfl
  | coin _ _ _ => exact ha.elim
  | ask x _ ih => exact fun s => ih _ (ha _) _
theorem core (hm : Mapped L) {E : Coupling.Env L} {I : Idx L} {T C b wit} {a : Coin.Prog (Call (V L)) Call.Reply Forgery} {test}
    (hE : E.Fit) (hc : Caught E.p E.u I.H wit) (hR : Roomy E I T C b) (hb : a.Calls (· matches .act ..) b)
    (hC : ∀ w : Wide I T, Within C (maskK E w) a (.init, [])) (ht : Allowed test) :
    avg I T (fun w => worth (maskK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])) ≤
      avg I T fun w => worth (simK E w) (fun f g => ind (simPay E w test f g.2)) a (rec0, ist0) := by
  rw [avg_eq, avg_eq]
  refine (worth_le_of_pure _ _ _ _ _ (fun _ _ _ => ind_le_one _) (fun _ _ _ => ind_le_one _) _ _ a 0 fun c hc' => ?_).trans_eq
    (add_zero _)
  obtain ⟨Ψ, inj, h⟩ := hm E I T C b wit c ⟨[], [], 0, fun _ => false⟩ hE hc'.plain hc hR (hc'.calls hb) fun w => within_resolves hc' _ (hC w)
  simp only [worth_eval _ _ ⟨[], [], 0, fun _ => false⟩ hc'.plain, add_zero]
  exact Count.mean_le_of_injOn _ _ _ _ Ψ (fun _ _ hx hy e => inj hx.2 hy.2 e)
    (fun _ _ => le_of_eq (by rw [Common.unif, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]))
    fun w hw => (h w hw.2).2.2 test ht hw.1
theorem bad_le (h1 : Local L) {E : Coupling.Env L} {I : Idx L} {T names} {wit : Wit L} {a : Coin.Prog (Call (V L)) Call.Reply Forgery}
    {b : ℕ} {g : ℝ} (hp : E.p.Ok) (hb : a.Calls (· matches .act ..) b)
    (hG : Game.Ok ⟨Common.unif (Ω I), fun y : Ans L => (y.1 : ℕ), fun _ => part, fun _ => names,
      fun ω => wit ω.τ ω.π⟩ (sizes E.p)) (hL : HashChain.Resists oracle (· matches .hash _) (ofCoins a) (sizes E.p) (2 ^ 16 * b) (31 * b) g)
    (hA : ∀ M (ω : Ω I) h, (look E.p E.u I.H ω.τ ω.ς ω.π M).Along oracle T h (ofCoins a) .init) :
    avg I T (fun w => worth (realK E w) (fun _ z => ind (Bad w wit z.2)) a (.init, [])) ≤ .ofReal g := by
  choose M hM using fun ω : Ω I => h1 E.p E.u I.H ω.τ ω.ς ω.π hp
  have e : (fun c : Call (V L) => !oracle c) = fun c => c matches .act .. := funext fun c => by cases c <;> rfl
  have lk := Link.looked _ _ _ _ _ _ _ _ _ _ (fun ω : Ω I => look E.p E.u I.H ω.τ ω.ς ω.π (M ω)) oracle _ (ofCoins a) .init
    T _ _ b g hG (fun ω => (hM ω).1) (fun ω x hx => by cases x <;> first | rfl | exact absurd rfl hx) hL (calls_coins _ _ _ (e ▸ hb)) (fun ω => (hM ω).2.1) fun ω τ => hA _ ω τ
  refine le_trans (le_of_eq (mean_congr _ fun ω _ => mean_congr _ fun f _ => ?_)) lk
  rw [val_coins, ← mean_const (Common.unif (T → Ans L)) (worth _ _ _ _)]
  refine mean_congr _ fun f' _ => ?_
  rw [← mean_const (Common.unif (I.S → V L)) (worth _ _ _ _)]
  rfl
theorem near_at {E : Coupling.Env L} {I : Idx L} {T} {wit : Wit L} {a : Coin.Prog (Call (V L)) Call.Reply Forgery} {test} {x e g : ℝ}
    {r : ℝ≥0∞} (hg : 0 ≤ g) (hr : r ≠ ⊤)
    (bad : avg I T (fun w => worth (realK E w) (fun _ z => ind (Bad w wit z.2)) a (.init, [])) ≤ .ofReal g)
    (low : avg I T (fun w => worth (maskK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])) ≤ r)
    (h : Common.Near (avg I T fun w => worth (realK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])).toReal
      (avg I T fun w => worth (maskK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])).toReal x e) :
    Common.Near ((avg I T fun w => worth (realK E w) (fun f z => ind (realPay E w test f z.1)) a (.init, [])).toReal - g) r.toReal x e := by
  have one : avg I T (fun w => worth (realK E w) (fun f z => ind (realPay E w test f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])) ≠ ⊤ :=
    (avg_eq _).trans_ne (Ahead.mean_ne_top _ fun _ => worth_le_one (fun _ _ => ind_le_one _) _ _)
  refine near_mono ?_ (ENNReal.toReal_mono hr low) h
  rw [sub_le_iff_le_add, ← ENNReal.toReal_ofReal hg, ← ENNReal.toReal_add one ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl bad))
  rw [avg_eq, avg_eq, avg_eq, ← mean_add]
  refine mean_mono _ fun w _ => ?_
  rw [← worth_add]
  refine worth_mono (J := fun _ => True) (fun _ _ _ => trivial) (fun f σ _ => le_trans (ind_mono fun k => ?_)
    (ind_or_le ..)) _ _ trivial
  exact (Classical.em _).symm.imp (fun n => ⟨k, n⟩) id
theorem staged (h1 : Local L) (h2 : Doomed L) (h3 : Mapped L) (h4 : Masked L) (h5 : Room L) (h6 : Eager L)
    (E : Coupling.Env L) (H) (𝒜 : Adv L) {b : ℕ} {x e g : ℝ} {test} (hE : E.Fit) (hb : (𝒜 E.u).Calls (· matches .act ..) b)
    (hg : 0 ≤ g) (hH : RuleCOn stem oracle (𝒜 E.u) (1 / 2 ^ 256) x e)
    (hL : HashChain.Resists oracle (· matches .hash _) (ofCoins (𝒜 E.u)) (sizes E.p) (2 ^ 16 * b) (31 * b) g) (ht : Allowed test) :
    ∀ᶠ S in Filter.atTop, Common.Near ((prob (realRest L E.p H S 𝒜 test E.u) fun _ => none).toReal - g)
      (prob (worldRest E.u (sim E.p H S 𝒜 E.u) test) fun x => some (H x)).toReal x e := by
  obtain ⟨names, wit, hc, hG⟩ := h2 E.p E.u H hE.ok
  obtain ⟨C, I₀, T₀, hI⟩ := h5 E H (𝒜 E.u) b hE
  obtain ⟨e1, I₁, e2⟩ := h6 E H 𝒜 test ht
  filter_upwards [Filter.eventually_ge_atTop ((I₀.S ∪ I₁.S, T₀, I₀.R ∪ I₁.R, I₀.P ∪ I₁.P) : Inputs L)] with S hS
  obtain ⟨I, hH', eS, u0, u1⟩ : ∃ I : Idx L, I.H = H ∧ S = (I.S, S.2.1, I.R, I.P) ∧ Under I₀ I ∧ Under I₁ I :=
    ⟨⟨S.1, ∅, I₀.M ∪ I₁.M, S.2.2.1, S.2.2.2, I₀.T ∪ I₁.T, I₀.K ∪ I₁.K, I₀.C ∪ I₁.C, H⟩, rfl, rfl,
      ⟨Finset.subset_union_left.trans hS.1, Finset.subset_union_left, Finset.subset_union_left.trans hS.2.2.1,
        Finset.subset_union_left.trans hS.2.2.2, Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right.trans hS.1, Finset.subset_union_right, Finset.subset_union_right.trans hS.2.2.1,
        Finset.subset_union_right.trans hS.2.2.2, Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right⟩⟩
  obtain ⟨hC, hR, hA⟩ := hI I S.2.1 hH' u0 hS.2.1
  rw [eS, e1 I _ hH', e2 I _ hH' u1]
  subst hH'
  exact near_at hg ((avg_eq _).trans_ne (Ahead.mean_ne_top _ fun _ => worth_le_one (fun _ _ => ind_le_one _) _ _))
    (bad_le h1 hE.ok hb (hG _ _ _ _) hL hA) (core h3 hE hc hR hb (fun w => (hC w).2) ht)
    (h4 E I _ C b wit (𝒜 E.u) x e test hE hH hb hc hR hC)
theorem over_public (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (G : Public → Coin.P Bool) (𝒮 : User) (test : Test) {c x e : ℝ} (hc : 0 ≤ c)
    (hx : 0 ≤ x) (he : 0 ≤ e) (hS : ∀ u : Com × (Omega → Game.Rho), ¬ Base.Clash u.1 → Common.Near ((prob (G (u.1, u.2, Ex)) fun _ => none).toReal - c)
      (prob (worldRest (u.1, u.2, Ex) (𝒮 (u.1, u.2, Ex)) test) fun x => some (H x)).toReal x e) :
    Common.Near (Coin.Pr (Coin.unif Com >>= fun B => Coin.unif (Omega → Game.Rho) >>= fun h => G (B, h, Ex)) - unbound - c)
      (PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex 𝒮 test B)) x e := by
  have e1 : prob (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex 𝒮 test B) (fun x => some (H x)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u =>
        prob (worldRest (u.1, u.2, Ex) (𝒮 (u.1, u.2, Ex)) test) (fun x => some (H x)) := by
    rw [prob_unif, mean_unif_prod (α := Com)]
    exact mean_congr _ fun B _ => by rw [world_eq, prob_unif]
  have e2 : mean (Common.unif Com) (fun B => ind (Base.Clash B)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u => ind (Base.Clash u.1) := by
    simp only [mean_unif_prod (α := Com), mean_const]
  have := near_mean (Common.unif _) _ _ _ (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) hc hx he hS
  rw [← e1, ← e2, ← unbound_eq, mean_unif_prod (α := Com)] at this
  rw [Pr_eq]
  simp only [prob_unif]
  exact this
theorem engine (h1 : Local L) (h2 : Doomed L) (h3 : Mapped L) (h4 : Masked L) (h5 : Room L) (h6 : Eager L)
    (rule : ∀ {p} {𝒜 : Adv L} {a x e g}, Resists p 𝒜 a x e g → ∀ u, RuleCOn stem oracle (𝒜 u) (1 / 2 ^ 256) x e) :
    Engine L := fun p H Ex 𝒜 q a x e g test hp hb hR ht => by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Base.Clash u.1 →
      Common.Near ((prob (realRest L p H S 𝒜 test (u.1, u.2, Ex)) fun _ => none).toReal - g)
        (prob (worldRest (u.1, u.2, Ex) (sim p H S 𝒜 (u.1, u.2, Ex)) test) fun x => some (H x)).toReal x e := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Base.Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    exact (staged h1 h2 h3 h4 h5 h6 ⟨p, (u.1, u.2, Ex), hp.dims⟩ H 𝒜 ⟨hp, binds_of hB⟩ (hb _).2 hR.2.2.1 (rule hR _)
      (hR.2.2.2 _).2 ht).mono fun _ h _ => h
  exact all.mono fun S hS => ⟨ENNReal.toReal_nonneg, over_public H Ex (realRest L p H S 𝒜 test) _ test hR.2.2.1 hR.1 hR.2.1 hS⟩
attribute [local irreducible] sim routed world terms Gyre.Online.toStock Circuit.keyed
theorem unforgeable (he : Engine L) (hc : Counts L) : Unforgeable L := fun p H Ex 𝒜 q a passes x e g hp hb hL hR => by
  refine ⟨(he p H Ex 𝒜 q a x e g _ hp hb hR (.inl rfl)).mono fun S h => ?_,
    fun S i => asks_le ((hc p H Ex S 𝒜 q a hb).2 i) passes⟩
  have le := Rule.ideal_le H Ex (sim p H S 𝒜) forged p.NC (fun u => ((hc p H Ex S 𝒜 q a hb).1 u).1)
    ((route_forged H Ex _ p.NG fun u => ((hc p H Ex S 𝒜 q a hb).1 u).2).trans (keyed_le (hc p H Ex S 𝒜 q a hb).2 hL))
  exact ⟨h.1.trans le, near_mono le_rfl le h.2⟩
end Top
end Gyre.Async.Hashed
