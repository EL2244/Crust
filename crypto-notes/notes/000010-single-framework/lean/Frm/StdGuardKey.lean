import Frm.StdGuardEx
import Frm.StdGuardPreTop
import Frm.StdKeyBad
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Ev
variable {Pt Pb In Sl X O Out HX HY A C α : Type} {δ ε : Rat}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)}
  {bad : X → In → Out → Prop} {V : X → In → Prop} {k : X}

theorem OutSimOn.at (h : OutSimOn Γ F V D mk idx d uY sim ε) (hk : F.gen.Supp k) : OutSimOn Γ (F.at k) V D mk idx d uY sim ε where
  key k' a m τ e := h.key k' a m τ (supp_pure e ▸ hk)
  slot k' a g W m τ e := h.slot k' a g W m τ (supp_pure e ▸ hk)

section
variable (P : Pol Pt) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε)
  {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {σ : Simu A C (BN Pt (Lab Sl In) X O ⊕ SA Pt) (BD Pt (Lab Sl In) X O ⊕ (Pb ⊕ Bool))}
include hc hB hY hε

/-- **Guards, key by key.** The simulators inside T' do not depend on the key, and T may know it. -/
theorem engine_guard_key (hk : F.gen.Supp k) (hR : Realizes δ R σ ((box B).on (stdSrc (.pure k) F.pub D mk n)))
    (t : Pb → In → HP HX HY Bool) (hF : Total (F.at k) uY) (hs : Shape Γ idx (d + 1))
    (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (T : Prog _ _ α) : let T' := inside (guardPrg t Γ) P B mk idx n (guardSim sim) σ T
    Close (δ + n * ε + unsound ((guardAlg t F).at k) uY (Passes V) (toAsk T')) (T.out (scheme (guardPrg t Γ) P uY R).sys)
      (T'.out (((guardAlg t F).at k).res P Γ.once uY).sys) :=
  engine_guard (F := F.at k) P B hc hB n hY hε hR t hF hs (h.at hk) T
/-- **Restricted approvals, key by key.** -/
theorem engine_approved_key (hk : F.gen.Supp k) (hR : Realizes δ R σ ((box B).on (stdSrc (.pure k) F.pub D mk n)))
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total (F.at k) uY) (hs : Shape Γ idx d)
    (h : OutSimOn Γ F V D mk idx d uY sim ε) (T : Prog _ _ α) :
    Close (δ + n * ε + offside (F.at k) P Γ.once uY V (inside Γ P B mk idx n sim σ T)) (T.out (scheme Γ P uY R).sys)
      ((inside Γ P B mk idx n sim σ T).out ((F.at k).res P Γ.once uY).sys) :=
  engine_approved (F := F.at k) P B hc hB n hY hε hR hP hF hs (h.at hk) T

variable (hR : Realizes δ R σ ((box B).on (stdSrc F.gen F.pub D mk n)))
include hR
theorem forge_but (hs : Shape Γ idx d) (h : OutSimBut Γ F bad D mk idx d uY sim ε) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (toCma (inside Γ P B mk idx n sim σ T)) +
      (δ + n * ε + strays F P Γ.once uY bad (inside Γ P B mk idx n sim σ T)) := by
  have a := forge_mono P Γ.once vf (engine_ideal Γ P B hc hB uY hR) T
  rw [forge_absorb] at a
  have b := sim_but P B.x0 n hY hε hs h (game P Γ.once vf ((((σ.left HX HY).right _ _).comp (simRun Γ P B _ _)).absorb T)) _ (test_ind id)
  rw [← out_absorb] at b
  have c := forge_le_cma F P Γ.once uY vf (inside Γ P B mk idx n sim σ T)
  unfold inside at c
  rw [← forge_absorb] at c
  refine ar_f a (Rat.le_trans b (Rat.add_le_add_right.2 c)) (hit_game P Γ.once _ (F.res P Γ.once uY) _ vf ?_ _)
  rintro _ _ _ ⟨_, _, rfl, _⟩; exact Nat.one_pos
/-- **Forgery with a guard** is at most EUF-CMA of the guarded scheme plus δ + n ε and the soundness error of the guard. -/
theorem forge_guard (t : Pb → In → HP HX HY Bool) (hF : Total F uY) (hs : Shape Γ idx (d + 1))
    (h : OutSimOn Γ F V D mk idx (d + 1) uY sim ε) (vf : Pb → In → Option Out → Prog HX HY Bool) (T) :
    let T' := inside (guardPrg t Γ) P B mk idx n (guardSim sim) σ T
    forge P Γ.once vf (scheme (guardPrg t Γ) P uY R) T ≤
      cma (guardAlg t F) vf uY (toCma T') + (δ + n * ε + unsound (guardAlg t F) uY (Passes V) (toAsk T')) :=
  Rat.le_trans (forge_but (F := guardAlg t F) P B hc hB n hY hε hR (guard_shape t hs) (h.guard t hF hε) vf T)
    (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 (strays_le_unsound _ P _ uY _ _)))
/-- **Forgery with restricted approvals** is at most EUF-CMA plus δ + n ε and the probability of an honest approval outside V k. -/
theorem forge_approved (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hF : Total F uY) (hs : Shape Γ idx d)
    (h : OutSimOn Γ F V D mk idx d uY sim ε) (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once vf (scheme Γ P uY R) T ≤ cma F vf uY (toCma (inside Γ P B mk idx n sim σ T)) +
      (δ + n * ε + offside F P Γ.once uY V (inside Γ P B mk idx n sim σ T)) :=
  Rat.le_trans (forge_but P B hc hB n hY hε hR hs (h.but hF hε) vf T)
    (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 (strays_le_offside _ P _ uY hP V _)))
end

/-- **The game of soundness, from both sides**: one call of the algorithm wins exactly if its output is bad, and calls of H never win. -/
theorem unsound_pin (F : Alg X Pb In Out HX HY) (uY : List HY) (bad : X → In → Out → Prop) :
    (∀ m, unsound F uY bad (fun _ => call (.inr m)) =
      F.gen.E fun k => ((F.eval k m).run (lazy uY) []).Pr fun r => decide (bad k m r.1)) ∧
    ∀ B : Pb → Prog (HX ⊕ In) (HY ⊕ Out) α, (∀ p, Budget (Sum.elim (fun _ => 0) fun _ => 1) (B p) 0) → unsound F uY bad B ≤ 0 :=
  ⟨fun m => E_congr _ fun k => by
      simp only [call, hit, single, E_map]
      exact E_congr _ fun r => by by_cases e : bad k m r.1 <;> simp [e, ind],
    fun B h => E_le_const _ Rat.le_refl fun k _ => hit_zero (by rintro _ _ _ ⟨_, _, rfl, _⟩; exact Nat.one_pos) (h _) _⟩
/-- **The probability of an approval outside V, from both sides**: one approval counts exactly if the party is honest and the input is
outside V k, and nothing but approvals counts. -/
theorem offside_pin (F : Alg X Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) (V : X → In → Prop) :
    (∀ a, offside F P once uY V (call (.inl (.approve a))) = F.gen.Pr fun k => decide (P.cor a.1 = false ∧ ¬ V k a.2.1)) ∧
    ∀ T : Prog (TQ Pt In HX) (TA Pt Pb In Out HY) α, Budget (fun q => match q with | .inl (.approve _) => 1 | _ => 0) T 0 →
      offside F P once uY V T ≤ 0 :=
  ⟨fun a => (hits_res F P once uY (badA P V) _).trans (E_congr _ fun k => by
      simp only [call, hit]; rw [s_approve]
      by_cases e : P.cor a.1 = false ∧ ¬ V k a.2.1
      · rw [if_pos ⟨a, rfl, e⟩, decide_eq_true e]; rfl
      · rw [if_neg fun ⟨b, x, y⟩ => by cases x; exact e y, decide_eq_false e]; rfl),
    fun T h => E_le_const _ Rat.le_refl fun s _ => hit_zero (by rintro _ _ _ ⟨_, rfl, _⟩; exact Nat.one_pos) h s⟩

namespace Ex
variable {K : Type}
/-- **The guard is needed**: without it, a simulator that serves all keys of ks errs by 1 − 1/|ks|. -/
theorem unguarded_fails (c : K) {ks : List K} (hn : ks.Nodup) (h0 : ks ≠ []) {uY : List HY} {P : Pol Pt} {i : Pt} {W : List Pt}
    (hW : P.ok W) (hi : i ∈ W) (hc : P.cor i = false) (x0 : K) (D mk) {σ}
    (r : ∀ k ∈ ks, Realizes δ (ideal (prg c) P x0 uY (stdSrc (.pure k) (fun _ => ()) D mk 0)) σ ((alg (.pure k)).res P false uY)) :
    1 - 1 / (ks.length : Rat) ≤ δ := by
  refine guess_bound hn h0 ((σ.absorb (openKey i W true)).out
    (Alg.res ⟨.pure (), fun _ => (), fun _ _ => .ret ()⟩ P false uY).sys) id fun k hk => ?_
  have := r k hk _ (openKey i W true) _ (test_ind fun o => decide (o = some k))
  rw [out_absorb] at this
  have e := at_eqv (alg (HY := HY) (.pure k)) (k := k) (k0 := k) ⟨rfl, rfl⟩ P false (uY := uY) (σ.absorb (openKey i W true))
    fun o => ind (decide (o = some k))
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (Rat.add_le_add_right.2 (le_of_eq' e.symm)))
  have s : P.Signed false [(i, true, none)] true := ⟨W, hW, i, hi, hc, .inl List.mem_cons_self⟩
  simp [openKey, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, stdSrc, prg, inL, inR,
    HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, Dist.map, ESt.Ready, pubs, s, hc]
/-- The adversary that asks for the input true attains the soundness error of the guard. -/
theorem test_tight (gen : Dist K) (hg : gen.mass = 1) (uY : List HY) (y₀ : HY) :
    unsound (guardAlg (test y₀) (alg gen)) uY (Passes fun _ m => m = false) (fun _ => call (.inr true)) =
      (unif uY).Pr fun y => decide (y = y₀) := by
  refine (E_congr _ (g := fun _ => (unif uY).Pr fun y => decide (y = y₀)) fun k => ?_).trans
    ((E_const gen _).trans (by rw [hg, Rat.one_mul]))
  simp only [call, hit, single, E_map, guardAlg, alg, test, HP.prog, Prog.bind, E_ask, if_true]
  refine (@E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl _).trans (E_congr _ fun y => ?_)
  by_cases e : y = y₀ <;> simp [e, Prog.map, Prog.bind, E_ret, Passes, ind]
end Ex
end Frm.Std

namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X Out HX HY α : Type} (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY)

theorem hits_res (b : GSt Pt Pp In X HX HY → TQ Pt In HX → TA Pt Pb Pp In Out HY → Prop) (T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α) :
    hits (preRes F P uY).sys b T = F.gen.E fun k => hit (sS F P uY) b T { k := k } :=
  E_map (fun k => ({ k := k } : GSt Pt Pp In X HX HY)) F.gen _
/-- **The probability of a bad output of fin, from both sides**: one accepted call of fin counts exactly if its output is bad, and
nothing but calls of fin counts. -/
theorem strays_pin (bad : X → In → Out → Prop) :
    (∀ a j m, P.Signed true [a] m →
      strays F P uY bad (.ask (.inl (.approve a)) fun _ => .ask (.inr (.pre j)) fun _ => call (.inr (.fin j m))) =
        F.gen.E fun k => (F.pre (F.leaf j k)).E fun z => ((F.fin k z.1 z.2 m).run (lazy uY) []).Pr fun r => decide (bad k m r.1)) ∧
    ∀ T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α, Budget tF T 0 → strays F P uY bad T ≤ 0 :=
  ⟨fun a j m s => (hits_res F P uY (badF bad) _).trans (E_congr _ fun k => by
      simp only [call, hit]
      rw [s_approve, if_neg (by simp [badF]), s_pre, if_pos rfl]
      refine E_congr _ fun z => ?_
      rw [if_neg (by simp [badF]), s_fin (z := z) (h := by simp [put]), if_pos ⟨by simp, s⟩]
      exact E_congr _ fun r => by by_cases e : bad k m r.1 <;> simp [e, ind, badF]),
    fun T h => E_le_const _ Rat.le_refl fun s _ => hit_zero (by rintro _ _ _ ⟨_, _, _, rfl, _⟩; exact Nat.one_pos) h s⟩
/-- The probability of an approval outside V, from both sides, with presignatures. -/
theorem offside_pin (V : X → In → Prop) :
    (∀ a, offside (Out := Out) F P uY V (call (.inl (.approve a))) = F.gen.Pr fun k => decide (P.cor a.1 = false ∧ ¬ V k a.2.1)) ∧
    ∀ T : Prog (TQ Pt In HX) (TA Pt Pb Pp In Out HY) α, Budget (fun q => match q with | .inl (.approve _) => 1 | _ => 0) T 0 →
      offside F P uY V T ≤ 0 :=
  ⟨fun a => (hits_res F P uY _ _).trans (E_congr _ fun k => by
      simp only [call, hit]; rw [s_approve]
      by_cases e : P.cor a.1 = false ∧ ¬ V k a.2.1
      · rw [if_pos ⟨a, rfl, e⟩, decide_eq_true e]; rfl
      · rw [if_neg fun ⟨b, x, y⟩ => by cases x; exact e y, decide_eq_false e]; rfl),
    fun T h => E_le_const _ Rat.le_refl fun s _ => hit_zero (by rintro _ _ _ ⟨_, rfl, _⟩; exact Nat.one_pos) h s⟩
end Frm.Pre
