import Gyre.Async.Links.Proof.Stray
import Gyre.Async.Quantum.Proof.Hashed.Top
/-! # The wider win with hashed digests -/
open Gyre.Async.Approval Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
/-- The wider win with hashed digests. -/
def winH {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out) (u : Public) (c : Ctx Fq (V L) ℕ)
    (σ : State ℕ (V L)) (f : Forgery) : Prop := let ks := Hashed.keysIn p u c σ
  (∃ y ∈ ks, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧ Circuit.hints f.h ≤ 55 ∧
    (f.msg ∉ y.2 ∨ ¬ Backed p u c σ y.1 f.msg)) ∨ Astray p u c σ (Hashed.keysIn p u c)
namespace WideH
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Hashed Gyre.Async.Hashed.Top Gyre.Async.Ordinary Common.Coin Gyre.Async.Ahead Common.Ahead
open Gyre.Async.Rule (near_mono)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]
/-- In a run with no equal heads and no luck, the wider win is a forgery on a message that no process holds. -/
theorem narrow {S : Scene L} (ok : S.Ok) (hL : S.cN.NoLuck (S.N S.last)) {f} (w : winH S.p S.H S.u S.c S.last f) :
    forged (fun x => pure (S.H x)) (Hashed.keysIn S.p S.u S.c S.last) f = pure true := by
  have l := lifting S ok
  have r : S.cN.Reachable .none (S.N S.last) := Keyed.reach_move (Digests.rel (t := S.t) l.blind) (l.reach _ le_rfl)
  have e := keyed_of lifting S ok hL
  rcases w with ⟨y, hy, h1, h2, h3⟩ | w
  · obtain ⟨v, hv, all⟩ := forged_pure S.H (Hashed.keysIn S.p S.u S.c S.last) f
    rw [hv, all y hy h1 h2 fun hm => h3.elim (· hm) fun n => n ?_]
    have b : Backed S.p S.u S.cN (S.N S.last) y.1 f.msg := backed_of_given (p := S.q) r (e ▸ hy) hm
    exact (backed_map (G := S.O.proc) (c' := S.cN) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_open _) rfl).1
      ((backed_map (G := (Digests.mv S.q S.t).proc) (c := S.cN) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _) rfl).1 b)
  · refine absurd ?_ (not_astray (Keyed.good_cN ok) r (not_strayH (p := S.q) (u := S.u) (H := S.H) rfl (Keyed.good_cN ok)
      (Plan.bitsOk (fits_params S.q S.u S.H S.τN S.υN S.π _ (Setup.Ok.dims (p := S.q) ok.ok) Keyed.lies_tN Keyed.lies_uN)) r hL))
    refine (astray_map (p := S.p) (G := (Digests.mv S.q S.t).proc) (c := S.cN) (K := fun τ => Hashed.keysIn S.q S.u S.cN ((Digests.mv S.q S.t).state τ))
      rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _) rfl (stray_congr (holds_map (G := (Digests.mv S.q S.t).proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _))
        fun g k => by rw [Scene.N, along_move])).2 ((astray_map (G := S.O.proc) (c' := S.cN) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_open _) rfl
      (stray_congr (holds_map (G := S.O.proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_open _)) fun g k => ?_)).2 w)
    rw [along_open, ← Scene.N, Keyed.keys_lift l]
variable [Fintype L]
def rest (p : Game.Setup L) (H : Bytes → Common.Out) (S : Hashed.Inputs L) (𝒜 : Hashed.Adv L) (u : Public) : Coin.P Bool := do
  let τ := inField sidOf (table S.1 (← Coin.unif (S.1 → V L))); let h := table S.2.1 (← Coin.unif (S.2.1 → Ans L))
  let ς := bytes S.2.2.1 (← Coin.unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← Coin.unif (S.2.2.2 → V L))
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (Hashed.reply p u H h τ ς π x σ)) .init
  pure (decide (winH p H u (game p u H h τ π) σ f))
abbrev pay {I : Idx L} {T} (E : Coupling.Env L) (w : Wide I T) (f : Forgery) (σ : State ℕ (V L)) : Prop :=
  winH E.p I.H E.u (game E.p E.u I.H w.h w.1.τ w.1.π) σ f
theorem rest_eq (E : Coupling.Env L) (𝒜 : Hashed.Adv L) (I : Idx L) (T : Finset (In (V L))) :
    prob (rest E.p I.H (I.S, T, I.R, I.P) 𝒜 E.u) (fun _ => none) =
      Hashed.avg I T fun w => worth (realK E w) (fun f z => ind (pay E w f z.1)) (𝒜 E.u) (.init, []) := by
  rw [Hashed.avg, Hashed.Ahead.mean_last, rest]
  simp only [prob_unif]
  refine (mean_comm _ _ _).trans (mean_congr _ fun f _ => ?_)
  refine (mean_const _ _).symm.trans (mean_congr _ fun f' _ => (mean_const _ _).symm.trans (mean_congr _ fun g _ => ?_))
  rw [mean_omega]
  refine mean_congr _ fun x _ => (mean_const _ _).symm.trans (mean_congr _ fun y _ => (mean_const _ _).symm.trans
    (mean_congr _ fun v _ => mean_congr _ fun r _ => mean_congr _ fun w _ => (prob_serve _ _ _ _ _).trans ?_))
  refine (mean_const _ _).symm.trans (mean_congr _ fun z _ => (mean_const _ _).symm.trans (mean_congr _ fun t _ =>
    (mean_const _ _).symm.trans (mean_congr _ fun b _ => (mean_const _ _).symm.trans (mean_congr _ fun o _ => ?_))))
  let ω : Wide I T := (((x, y, z, v, r, w), t, b, o), f, f', g)
  refine Eq.trans ?_ (Hashed.Ahead.worth_over (Hashed.reply E.p E.u I.H ω.h ω.1.τ ω.1.ς ω.1.π) (realK E ω) Prod.fst (fun _ _ => rfl)
    (fun f σ => ind (pay E ω f σ)) _ (.init, []))
  exact congrArg (fun g => worth _ g (𝒜 E.u) State.init) (funext₂ fun f σ => prob_decide _ _)
theorem near_at {E : Coupling.Env L} {I : Idx L} {T} {wit : Wit L} {a : Coin.Prog (Hashed.Call (V L)) Hashed.Call.Reply Forgery} {x e g : ℝ}
    {r : ℝ≥0∞} (hE : E.Fit) (hc : Caught E.p E.u I.H wit) (hg : 0 ≤ g) (hr : r ≠ ⊤)
    (bad : Hashed.avg I T (fun w => worth (realK E w) (fun _ z => ind (Bad w wit z.2)) a (.init, [])) ≤ .ofReal g)
    (low : Hashed.avg I T (fun w => worth (maskK E w) (fun f z => ind (realPay E w forged f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])) ≤ r)
    (h : Common.Near (Hashed.avg I T fun w => worth (realK E w) (fun f z => ind (realPay E w forged f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])).toReal
      (Hashed.avg I T fun w => worth (maskK E w) (fun f z => ind (realPay E w forged f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])).toReal x e) :
    Common.Near ((Hashed.avg I T fun w => worth (realK E w) (fun f z => ind (pay E w f z.1)) a (.init, [])).toReal - g) r.toReal x e := by
  have one : Hashed.avg I T (fun w => worth (realK E w) (fun f z => ind (realPay E w forged f z.1 ∧ ¬ Bad w wit z.2)) a (.init, [])) ≠ ⊤ :=
    (avg_eq _).trans_ne (Ahead.mean_ne_top _ fun _ => worth_le_one (fun _ _ => ind_le_one _) _ _)
  refine near_mono ?_ (ENNReal.toReal_mono hr low) h
  rw [sub_le_iff_le_add, ← ENNReal.toReal_ofReal hg, ← ENNReal.toReal_add one ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl bad))
  rw [avg_eq, avg_eq, avg_eq, ← mean_add]
  refine mean_mono _ fun w _ => ?_
  rw [← worth_add]
  refine worth_mono (J := fun z => ∃ l, z = (scene E w l).at' l.length) ?_ (fun f z ⟨l, hz⟩ => le_trans (ind_mono fun k => ?_)
    (ind_or_le ..)) _ _ ⟨[], rfl⟩
  · rintro (_ | _ | _ | ⟨b, way⟩) z ⟨l, hz⟩
    iterate 3 exact ⟨l, hz⟩
    refine ⟨l ++ [(b, way)], ?_⟩
    simp only [Scene.at', scene, List.take_length, List.foldl_append, List.foldl_cons, List.foldl_nil] at hz ⊢
    rw [← hz]; rfl
  · refine (Classical.em _).symm.imp (fun n => ⟨?_, n⟩) id
    subst hz
    have ok : (scene E w l).Ok := ⟨hE.ok, hE.binds, lies_inField _ _, fun c => n (.inl c)⟩
    exact narrow ok (hc _ rfl rfl rfl ok fun D' hD x hw => n (.inr ⟨D', hD, x, hw⟩)) k
theorem staged (E : Coupling.Env L) (H) (𝒜 : Hashed.Adv L) {b : ℕ} {x e g : ℝ} (hE : E.Fit) (hb : (𝒜 E.u).Calls (· matches .act ..) b)
    (hg : 0 ≤ g) (hH : RuleCOn stem oracle (𝒜 E.u) (1 / 2 ^ 256) x e)
    (hL : HashChain.Resists oracle (· matches .hash _) (ofCoins (𝒜 E.u)) (sizes E.p) (2 ^ 16 * b) (31 * b) g) :
    ∀ᶠ S in Filter.atTop, Common.Near ((prob (rest E.p H S 𝒜 E.u) fun _ => none).toReal - g)
      (prob (worldRest E.u (sim E.p H S 𝒜 E.u) forged) fun x => some (H x)).toReal x e := by
  obtain ⟨names, wit, hc, hG⟩ := doomed E.p E.u H hE.ok
  obtain ⟨C, I₀, T₀, hI⟩ := room E H (𝒜 E.u) b hE
  obtain ⟨-, I₁, e2⟩ := Hashed.eager E H 𝒜 forged (.inl rfl)
  filter_upwards [Filter.eventually_ge_atTop ((I₀.S ∪ I₁.S, T₀, I₀.R ∪ I₁.R, I₀.P ∪ I₁.P) : Hashed.Inputs L)] with S hS
  obtain ⟨I, hH', eS, u0, u1⟩ : ∃ I : Idx L, I.H = H ∧ S = (I.S, S.2.1, I.R, I.P) ∧ Under I₀ I ∧ Under I₁ I :=
    ⟨⟨S.1, ∅, I₀.M ∪ I₁.M, S.2.2.1, S.2.2.2, I₀.T ∪ I₁.T, I₀.K ∪ I₁.K, I₀.C ∪ I₁.C, H⟩, rfl, rfl,
      ⟨Finset.subset_union_left.trans hS.1, Finset.subset_union_left, Finset.subset_union_left.trans hS.2.2.1,
        Finset.subset_union_left.trans hS.2.2.2, Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right.trans hS.1, Finset.subset_union_right, Finset.subset_union_right.trans hS.2.2.1,
        Finset.subset_union_right.trans hS.2.2.2, Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right⟩⟩
  obtain ⟨hC, hR, hA⟩ := hI I S.2.1 hH' u0 hS.2.1
  rw [eS, e2 I _ hH' u1]
  subst hH'
  rw [rest_eq]
  exact near_at hE hc hg ((avg_eq _).trans_ne (Ahead.mean_ne_top _ fun _ => worth_le_one (fun _ _ => ind_le_one _) _ _))
    (bad_le local_ hE.ok hb (hG _ _ _ _) hL hA) (core mapped hE hc hR hb (fun w => (hC w).2) (.inl rfl))
    (masked _ (named_ _ mapped) E I _ C b wit (𝒜 E.u) x e forged hE hH hb hc hR hC)
attribute [local irreducible] sim routed Game.world terms Gyre.Online.toStock Circuit.keyed
/-- The bound under the two rules on calls holds for the wider win. -/
theorem close {p : Game.Setup L} {H Ex} {𝒜 : Hashed.Adv L} {q a passes : ℕ} {x e g} (hp : p.Ok) (hb : Hashed.Bounded 𝒜 q a) (hL : 6 ≤ passes)
    (hR : Hashed.Resists p 𝒜 a x e g) : ∀ᶠ S in Filter.atTop,
    Hashed.Close x e g (Coin.Pr (Coin.unif Com >>= fun B => Coin.unif (Omega → Game.Rho) >>= fun k => rest p H S 𝒜 (B, k, Ex)))
      (Hashed.commitments p H Ex (sim p H S 𝒜) forged + terms p H Ex (sim p H S 𝒜) passes) := by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Base.Clash u.1 →
      Common.Near ((prob (rest p H S 𝒜 (u.1, u.2, Ex)) fun _ => none).toReal - g)
        (prob (worldRest (u.1, u.2, Ex) (sim p H S 𝒜 (u.1, u.2, Ex)) forged) fun x => some (H x)).toReal x e := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Base.Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    exact (staged ⟨p, (u.1, u.2, Ex), hp.dims⟩ H 𝒜 ⟨hp, binds_of hB⟩ (hb _).2 hR.2.2.1 (rule_of hR _) (hR.2.2.2 _).2).mono fun _ h _ => h
  refine all.mono fun S hS => ?_
  have hc := Hashed.counts p H Ex S 𝒜 q a hb
  have le := Rule.ideal_le H Ex (sim p H S 𝒜) forged p.NC (fun u => (hc.1 u).1)
    ((route_forged H Ex _ p.NG fun u => (hc.1 u).2).trans (keyed_le hc.2 hL))
  exact ⟨ENNReal.toReal_nonneg.trans le, near_mono le_rfl le (over_public H Ex (rest p H S 𝒜) _ forged hR.2.2.1 hR.1 hR.2.1 hS)⟩
end WideH
end Gyre.Async.Links
