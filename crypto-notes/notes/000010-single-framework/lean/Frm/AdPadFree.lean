import Frm.AdPadLive
import Frm.MacFree
namespace Comp
open Skel.Prog Skel.Dist
theorem LeB.of_rel {H B A C : Type} {c : A → Nat} {n : Nat} {R R' : Res H B A C} (Rel : Nat → R.σ → R'.σ → Prop)
    (init : ∀ f f', (∀ s s', Rel n s s' → f s ≤ f' s') → R.init.E f ≤ R'.init.E f')
    (step : ∀ m s s' q, Rel m s s' → advCost H c q ≤ m → ∀ f f', (∀ a t t', Rel (m - advCost H c q) t t' → f (a, t) ≤ f' (a, t')) →
      (R.sys.step s q).E f ≤ (R'.sys.step s' q).E f') : LeB c n 0 R R' := fun α T b g _ => by
  rw [E_out, E_out, Rat.add_zero]
  refine init _ _ fun s s' h => ?_
  clear init
  induction T generalizing n s s' with
  | ret x => simp only [E_ret]; exact Rat.le_refl
  | coin d k ih => simp only [E_coin]; exact E_mono_supp fun x hx => ih x (b x hx) s s' h
  | ask q k ih => rw [E_ask, E_ask]; exact step _ _ _ _ h b.1 _ _ fun a t t' r => ih _ (b.2 _) t t' r
end Comp

namespace Frm.Ad
open Skel Skel.Prog Comp
variable {Pt Pb In HX HY Out A C α : Type} {δ : Rat} {n : Nat} {c : A → Nat}
theorem budget_hashA (P : Prog HX HY α) (n : Nat) : Budget (advCost (SH Pt In HX ⊕ Pt) c) (hashA P : GP Pt Pb In HX HY A C α) n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => unfold hashA; exact ⟨Nat.zero_le _, fun a => by dsimp only; split; exact ih _ _; exact budget_fail _ _⟩
  | coin d k ih => exact fun b _ => ih b n
theorem forgeA_leB (ok : List Pt → Prop) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)
    {R R' : Res (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) A C} (h : LeB c n δ R R') {T} (hT : Budget (advCost _ c) T n) :
    forgeA ok once vf R T ≤ forgeA ok once vf R' T + δ := by
  refine h _ _ ?_ _ (test_ind _)
  refine Prog.Budget.bind (m := 0) (Prog.Budget.via (fun _ _ => ?_) hT _) fun r => ⟨Nat.zero_le _, fun a => ?_⟩
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · dsimp only; split
    · split; trivial; exact budget_hashA _ _
    · trivial
end Frm.Ad

namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Arith Unif
open Frm.Ad.Sum (Par ofMod)
theorem engine_leB {Pt L N X O H B A C : Type} [IntModule N] [IntModule X] [IntModule O] (P : Par Pt L N X O) (fit : List Pt → Prop)
    (D : Dist N) (ps) {Z Z' : Host Pt L X H B A C} {n : Nat} {c : (EA Pt L ⊕ A) ⊕ Unit → Nat} (c0 : A → Nat)
    (h1 : ∀ e, c (.inl (.inl e)) = 0) (h2 : ∀ u, c (.inr u) = 0) (h3 : ∀ a, c (.inl (.inr a)) = c0 a)
    (Rel : Nat → Z.σ → Z'.σ → Prop) (init : ∀ f f', (∀ s s', Rel n s s' → f s ≤ f' s') → Z.init.E f ≤ Z'.init.E f')
    (same : ∀ b s s', Rel b s s' → Z'.val s' = Z.val s ∧ Z'.log s' = Z.log s)
    (hon : ∀ b k s s' q, Rel b s s' → ∀ f f', (∀ a t t', Rel b t t' → f (a, t) ≤ f' (a, t')) → (Z.hon k s q).E f ≤ (Z'.hon k s' q).E f')
    (adv : ∀ b k s s' q, Rel b s s' → c0 q ≤ b → ∀ f f', (∀ a t t', Rel (b - c0 q) t t' → f (a, t) ≤ f' (a, t')) →
      (Z.adv k s q).E f ≤ (Z'.adv k s' q).E f') : LeB c n 0 (engine P fit D ps Z) (engine P fit D ps Z') := by
  refine LeB.of_rel (fun b (s : List Pt × (N × Table L (Pads Pt O)) × Z.σ) (t : List Pt × (N × Table L (Pads Pt O)) × Z'.σ) =>
    t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ Rel b s.2.2 t.2.2)
    (fun (f : List Pt × (N × Table L (Pads Pt O)) × Z.σ → Rat) (f' : List Pt × (N × Table L (Pads Pt O)) × Z'.σ → Rat) h => ?_)
    fun b ⟨k, ⟨ω, τ⟩, s⟩ ⟨_, _, s'⟩ q ⟨e1, e2, r⟩ hb (f : AA Pt L X O B C × List Pt × (N × Table L (Pads Pt O)) × Z.σ → Rat)
      (f' : AA Pt L X O B C × List Pt × (N × Table L (Pads Pt O)) × Z'.σ → Rat) h => ?_
  · show ((Z.init.bind fun s => D.map fun ω => ((ω, []), s)).map fun s => (([] : List Pt), s)).E f ≤
      ((Z'.init.bind fun s => D.map fun ω => ((ω, []), s)).map fun s => (([] : List Pt), s)).E f'
    simp only [E_map, E_bind]
    exact init _ _ fun s s' r => E_mono _ fun _ => h _ _ ⟨rfl, rfl, r⟩
  cases e1; cases e2
  show (stR P fit D ps Z (k, (ω, τ), s) q).E f ≤ (stR P fit D ps Z' (k, (ω, τ), s') q).E f'
  rcases q with (q | i) | (e | a) | u
  · simp only [stR_hon, E_map]; exact hon _ _ _ _ _ r _ _ fun _ _ _ x => h _ _ _ ⟨rfl, rfl, x⟩
  · simp only [stR_fall, E_map]
    by_cases x : fit (i :: k) <;> simp only [x, if_true, if_false, E_pure, E_zero_dist]
    · exact h _ _ _ ⟨rfl, rfl, r⟩
    · exact Rat.le_refl
  · simp only [stR_own, E_map, aR, lab, same _ _ _ r]
    exact E_mono _ fun _ => h _ _ _ ⟨rfl, rfl, by simpa only [advCost, Sum.elim, h1, Nat.sub_zero] using r⟩
  · simp only [advCost, Sum.elim, h3] at hb h
    simp only [stR_src, E_map]; exact adv _ _ _ _ _ r hb _ _ fun _ _ _ x => h _ _ _ ⟨rfl, rfl, x⟩
  · simp only [stR_who, E_map, E_pure]; exact h _ _ _ ⟨rfl, rfl, by simpa only [advCost, Sum.elim, h2, Nat.sub_zero] using r⟩
section
variable {K Pt Pb L N X O A C : Type} [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
  (m : Nat)
/-- Keys, MACs, tags and tests with no cap: the count of tests is set back after each call. -/
@[reducible] noncomputable def free (hS : Fixed S val) (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X)) :
    Host Pt (Rq L B) (Vals m Pt X) (BH Pt L X O) (BB Pb O) (MA Pt L X O A) (MC m K Pt L X O C) :=
  { host B m 1 hS DK DM [] with
    adv := fun c s q => (adv B S val m 1 [] s.1 c s.2 q).map fun r => (r.1, (s.1, { r.2 with n := 0 }))
    keepA := fun c s q r h => by
      obtain ⟨y, hy, rfl⟩ := supp_map h
      have := adv_supp hS hy
      exact ⟨vals_eq this.1 this.2.2.1, by simp only [this.2.2.2]; exact fun _ h => h⟩ }
/-- A delivery costs 1. -/
def deliveries {E : Type} : (E ⊕ MA Pt L X O A) ⊕ Unit → Nat | .inl (.inr (.dlv ..)) => 1 | _ => 0
theorem hon_count (c) (s : MS L O S m) (k q G) :
    (hon B S m c { s with n := k } q).E G = (hon B S m c s q).E fun r => G (r.1, { r.2 with n := k }) := by
  cases q <;> simp only [hon, E_map, E_pure]
theorem adv_count {d k : Nat} (α : Pt → K) (c) (s : MS L O S m) (h0 : s.n = 0) (q) (hk : k + deliveries (E := Unit) (.inl (.inr q)) ≤ d)
    (F F' : _ → Rat) (h : ∀ a (t : MS L O S m) k', k' ≤ k + deliveries (E := Unit) (.inl (.inr q)) → F (a, t) ≤ F' (a, { t with n := k' })) :
    (adv B S val m 1 [] α c s q).E F ≤ (adv B S val m d [] α c { s with n := k } q).E F' := by
  cases q with
  | dlv j r y t =>
    have e : Can B d k c (Mac.Vs.names s.b) j r ↔ Can B 1 s.n c (Mac.Vs.names s.b) j r := by
      have : k < d := hk
      simp only [Can, h0, this, Nat.lt_one_iff]
    simp only [adv, e, show beta S val m (α j) { s with n := k } j = beta S val m (α j) s j from rfl]
    repeat' split
    all_goals simp only [E_pure]
    · exact h _ _ _ (Nat.le_refl _)
    · exact h _ _ _ (Nat.le_refl _)
    · exact h _ _ _ (Nat.le_succ _)
  | key j => simp only [adv, E_pure]; exact h _ _ _ (Nat.le_refl _)
  | got j => simp only [adv, E_pure]; exact h _ _ _ (Nat.le_refl _)
  | src a => simp only [adv, E_map]; exact E_mono _ fun _ => h _ _ _ (Nat.le_refl _)
variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)]
/-- **The cap changes nothing for an adversary that makes at most d deliveries.** -/
theorem free_le (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)) (fit : List Pt → Prop) (D : Dist N) (ps) (hS : Fixed S val)
    (DK : Dist (Pt → K)) (DM) (d : Nat) :
    LeB deliveries d 0 (engine P fit D ps (free B m hS DK DM)) (engine P fit D ps (host B m d hS DK DM [])) := by
  refine engine_leB P fit D ps (fun a => deliveries (E := Unit) (.inl (.inr a))) (fun _ => rfl) (fun _ => rfl)
    (fun a => by cases a <;> rfl) (fun b (s t : (Pt → K) × MS L O S m) => s.2.n = 0 ∧ ∃ k, k + b ≤ d ∧ t = (s.1, { s.2 with n := k }))
    (fun f f' h => E_mono_supp fun s hs => h _ _ ?_) (fun b s t ⟨_, k, _, e⟩ => by subst e; exact ⟨rfl, rfl⟩)
    (fun b c ⟨α, s⟩ _ q ⟨h0, k, hk, e⟩ (f f' : _ × (Pt → K) × MS L O S m → Rat) h => ?_)
    fun b c ⟨α, s⟩ _ q ⟨h0, k, hk, e⟩ hb (f f' : _ × (Pt → K) × MS L O S m → Rat) h => ?_
  · obtain ⟨_, _, hy⟩ := supp_bind hs
    obtain ⟨_, _, hy⟩ := supp_bind hy
    obtain ⟨_, _, rfl⟩ := supp_map hy
    exact ⟨rfl, 0, by omega, rfl⟩
  · subst e
    show ((hon B S m c s q).map fun r => (r.1, (α, r.2))).E f ≤ ((hon B S m c { s with n := k } q).map fun r => (r.1, (α, r.2))).E f'
    rw [E_map, E_map, hon_count B m c s k]
    exact E_mono_supp fun r hr => h _ _ _ ⟨(hon_supp hS hr).2.1.trans h0, k, hk, rfl⟩
  · subst e
    show ((adv B S val m 1 [] α c s q).map fun r => (r.1, (α, ({ r.2 with n := 0 } : MS L O S m)))).E f ≤
      ((adv B S val m d [] α c { s with n := k } q).map fun r => (r.1, (α, r.2))).E f'
    rw [E_map, E_map]
    exact adv_count B m α c s h0 q (by omega) _ _ fun x t k' le => h _ _ _ ⟨rfl, k', by omega, rfl⟩
end

section
variable {K Pt Pb L X O A C : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
/-- **Verified sums on shares with no cap on tests.** -/
noncomputable def uncapped (L : Type) (h : Degree K pt B m g) (hS : Fixed S val) (f : Nat) :=
  letI := ofMod K X; letI := ofMod K O
  engine (shamir L (Option Pt) h) (·.length ≤ f) (unifT _) (univ _) (free B m hS (keys K Pt) (unifT _))
theorem uncapped_le (h : Degree K pt B m g) (hS : Fixed S val) (f d : Nat) : LeB deliveries d 0 (uncapped L h hS f) (shares L h hS f d) :=
  letI := ofMod K X; letI := ofMod K O
  free_le B m _ _ _ _ hS _ _ d
end

variable {K Pt X Y In HX HY : Type} [Field K] [Mod K X] [Mod K Y] [FinT K] [FinT Pt] [FinT X] [FinT Y] {pt : Pt → K}
/-- **Schnorr signatures in two rounds on shares, with no cap**: for an adversary that makes at most d deliveries, the bound is EUF-CMA
of the single-party scheme plus d / |K|. -/
theorem schnorr_uncapped (S : Sig.Sigma K X Y In HX HY) (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g)
    (d n : Nat) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (T)
    (hT : Budget (advCost _ (Sum.elim (fun _ => 0) (Sum.elim deliveries fun _ => 0))) T d) :
    let B : BoxPar Pt X (Y × X) := wideBox K (n + 1) g
    let h : Degree K pt B (n + 1) g := wide_degree nz inj
    let hS := stdEarly_fixed S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) Sig.mkSlot n
    forgeA ok true S.vf (W.schemeA (Sig.late S) ok uY (uncapped _ h hS f)) T ≤
      cma S.alg S.vf uY (Ev.toCma ((Std.simStd (Sig.late S) (pol ok []) Sig.mkSlot some n (Sig.simLate (K := K))).absorb
        (toStill (Sig.late S) ok (·.length ≤ f) (((((sharesSim _ _ _ h d).left HX HY).right _ _).comp
          (W.simA (Sig.late S) ok B _ _)).absorb T)))) + d * (card K : Rat)⁻¹ := by
  intro B h hS
  have a := forgeA_leB ok true S.vf (((uncapped_le h hS f d).parL (oracle uY)).proto (W.runA (Sig.late S) ok)) hT
  rw [Rat.add_zero] at a
  exact Rat.le_trans a (schnorr_shares S nz inj hf d n ok hY T)
end Frm.Ad.Pad
