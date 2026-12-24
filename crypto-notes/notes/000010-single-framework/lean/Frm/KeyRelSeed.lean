import Frm.KeyRel
import Frm.SigTop
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt Tw A C : Type} [CommRing K] [Mod K X] [Mod K Y] {pr δ : Rat}

section test
variable (S : Sigma K X Y In HX HY) (t : Y → In → Y × X → HY → Prop)
/-- A verifier that calls H where the verifier of S does, and then applies the test t. -/
noncomputable def vfBy : Pub Pt Y → In → Y × X → Prog HX HY Bool
  | .key y, m, s => .ask (S.enc y s.1 m) fun h => .ret (decide (t y m s h))
  | _, _, _ => .ret false
/-- Key-only forgery for the verifier vf. -/
noncomputable def koBy (vf : Pub Pt Y → In → Y × X → Prog HX HY Bool) (uY : List HY) (B : Y → Prog HX HY (In × Y × X)) : Rat :=
  S.gen.E fun x => (((B (S.φ x)).bind fun o => vf (.key (S.φ x)) o.1 o.2).out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id
variable {S} {P : Pol Pt} {uY : List HY} {n : Nat}
theorem last_by (F : S.Fit pr) {y : Y} {b τ} (j : J S P y b τ) (o : Pt × In × Y × X) :
    ((Ev.last P true (vfBy S t) (o, b.appr)).run (stR S P uY n y) (b, τ)).E (fun r => ind (id r.1)) ≤
    ((vfBy (Pt := Pt) S t (.key y) o.2.1 o.2.2).run (lazy uY) τ).E fun r => ind (id r.1) := by
  have nn : 0 ≤ ((vfBy (Pt := Pt) S t (.key y) o.2.1 o.2.2).run (lazy uY) τ).E fun r => ind (id r.1) :=
    E_nonneg _ fun _ => ind_nonneg _
  unfold Ev.last
  rw [E_ask, r_step]
  by_cases g : o.1 ∈ b.given
  · simp only [implB, E_ret, g, if_true]
    split
    · simp only [E_ret]; exact nn
    · next c =>
      simp only [vfBy, viaHash, E_ask, r_step, implB, E_run_map, E_ret]
      cases d : look b.τ (S.enc y o.2.2.1 o.2.1) with
      | some h =>
        have : look τ (S.enc y o.2.2.1 o.2.1) = some h := (j.val _ _ d).resolve_left fun ⟨r, m, u, v⟩ => c ((F.inj _ _ _ _ _ u).2 ▸ v)
        simp only [hashB, d, E_ret, E_lazy_some this]; exact Rat.le_refl
      | none => simp only [hashB, d, E_ask, E_ret]; exact Rat.le_refl
  · simp only [implB, E_ret, g, if_false]; exact nn
theorem mid_by (F : S.Fit pr) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)) :
    S.gen.E (fun x => ((game P true (vfBy S t) T).run (stR S P uY n (S.φ x)) ({}, [])).E fun r => ind (id r.1)) ≤
      koBy S (vfBy (Pt := Pt) S t) uY (toKo S P uY n T) := by
  refine E_mono _ fun x => ?_
  show _ ≤ (Prog.out _ _).E fun b => ind (id b)
  rw [E_out]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  unfold toKo
  rw [Ev.game_last, E_run_bind, E_run_bind, E_run_map]
  refine Rat.le_trans (le_of_eq' (E_run_via note (stR S P uY n (S.φ x)) T [] ({}, []) fun r =>
    ((Ev.last P true (vfBy S t) (r.1, r.2.1)).run (stR S P uY n (S.φ x)) r.2.2).E fun r => ind (id r.1))) ?_
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (implB S P uY n (S.φ x)) (lazy uY) T {} [] fun r =>
    ((vfBy (Pt := Pt) S t (.key (S.φ x)) r.1.2.1 r.1.2.2).run (lazy uY) r.2.2).E fun r => ind (id r.1)).symm)
  refine run_sim (st' := stR S P uY n (S.φ x)) (fun a b => a.2 = b ∧ a.1 = b.1.appr ∧ J S P (S.φ x) b.1 b.2)
    (fun s s' q h f f' hf _ => ?_) T _ _ ⟨rfl, rfl, fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ _ h => (by cases h)⟩ _ _
    (fun o t' t'' h => ?_) fun _ => E_nonneg _ fun _ => ind_nonneg _
  · obtain ⟨l, s⟩ := s; obtain ⟨b, τ⟩ := s'; obtain ⟨rfl, rfl, j⟩ := h
    rw [note_eq]
    exact j_step j q fun r o => hf _ _ _ ⟨rfl, o.2.symm, o.1⟩
  · obtain ⟨l, s⟩ := t'; obtain ⟨b, τ⟩ := t''; obtain ⟨rfl, rfl, j⟩ := h
    exact last_by t F j o
theorem budget_by {c : Qy Pt In HX → Nat} {z : Nat} (hk : ∀ i, c (.inl (.key i)) = 0) (hh : ∀ x, c (.inl (.hash x)) ≤ z)
    {T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)} {q : Nat} (h : Budget c T q) :
    Budget c (game P true (vfBy S t) T) (q + z) := by
  have hn : ∀ (l : List (Appr Pt In)) (q : Qy Pt In HX), Budget c (note l q : Prog _ (An Pt X Y In HY) _) (c q) :=
    fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  rw [Ev.game_last]
  refine Budget.bind (Budget.via hn h _) fun r => ⟨by rw [hk]; omega, fun a => ?_⟩
  rw [hk]
  rcases a with (_ | _ | (_ | (y | _))) | _
  · trivial
  · trivial
  · trivial
  · show Budget c (if P.Signed true r.2 r.1.2.1 then _ else _) _
    split
    · trivial
    · simp only [vfBy, viaHash]
      refine ⟨hh _, fun a => ?_⟩
      rcases a with (_ | _ | _) | _ <;> first | trivial | exact budget_fail _ _
  · show Budget c (if P.Signed true r.2 r.1.2.1 then _ else _) _
    split <;> trivial
  · trivial
theorem seeded_by (F : S.Fit pr) (hY : uY ≠ []) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)) {qH qS : Nat}
    (bH : Budget cH T qH) (bS : Budget cS T qS) : forge P true (vfBy S t) (idl S (seeded S) P uY even n) T ≤
      koBy S (vfBy (Pt := Pt) S t) uY (toKo S P uY n T) + (qS * (qH + 1 + qS) : Nat) * pr := by
  have a := seeded_close (P := P) (n := n) F hY (game P true (vfBy S t) T)
    (budget_by t (z := 1) (fun _ => rfl) (fun _ => Nat.le_refl 1) bH) (budget_by t (z := 0) (fun _ => rfl) (fun _ => Nat.le_refl 0) bS)
    (test_ind id)
  have b := mid_by t (P := P) (uY := uY) (n := n) F T
  have c : forge P true (vfBy S t) (idl S (seeded S) P uY even n) T =
    ((game P true (vfBy S t) T).out (idl S (seeded S) P uY even n).sys).E fun x => ind (id x) := rfl
  simp only [Nat.add_zero] at a
  grind
end test

theorem absorb_budgets (S : Sigma K X Y In HX HY) (P : Pol Pt) (B : BoxPar Pt X (Y × X))
    (σ : Simu A C (BN Pt (Lab Nat In) X (Y × X) ⊕ SA Pt) (BD Pt (Lab Nat In) X (Y × X) ⊕ Option Y)) {α : Type}
    {T : Prog _ (SB (Pub Pt Y) HY ⊕ (Unit ⊕ (C ⊕ HY))) α} {q a : Nat}
    (bH : Budget tH T q) (bA : Budget tA T a) :
    Budget cH ((((σ.left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T) q ∧
      Budget cS ((((σ.left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T) a := by
  have cost : ∀ (u o : Nat), ((σ.left HX HY).right (Pt × Act Nat In) Unit).Cost
      (Sum.elim (fun _ => u * 1 + (0 + o)) (Sum.elim (fun _ => 0) fun _ => u))
      (Sum.elim (fun _ => u * 1 + (0 + o)) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 0) fun _ => u)) := fun u o =>
    Simu.Cost.right _ (Simu.Cost.left _ (fun t x => by
      have : (fun a : BN Pt (Lab Nat In) X (Y × X) ⊕ SA Pt => Sum.elim (fun _ => 0) (fun _ => 0) a) = fun _ => 0 :=
        funext fun a => by cases a <;> rfl
      exact this ▸ budget_zero _ _) fun _ => Nat.le_refl _) fun _ => Nat.le_refl _
  constructor
  · refine Simu.Cost.absorb (c' := tH) ?_ (fun x => by cases x <;> exact Nat.le_refl _) bH
    have := (cost 1 0).comp (simRun_cost (seeded_calls S) P B 1 0 0 fun _ => 0)
    have e1 : (fun a => cH (Pt := Pt) (In := In) (HX := HX) (.inr a)) = iCost 1 0 0 fun _ => 0 :=
      funext fun a => by rcases a with (_ | _ | _ | _) | _ | _ <;> rfl
    rw [e1]; exact this.mono fun a => by rcases a with _ | _ | _ <;> exact Nat.le_refl _
  · refine Simu.Cost.absorb (c' := tA) (c := cS) ?_ (fun x => Nat.le_refl 0) bA
    have := (cost 0 1).comp (simRun_cost (seeded_calls S) P B 0 0 1 fun _ => 0)
    have e1 : (fun a => cS (Pt := Pt) (In := In) (HX := HX) (.inr a)) = iCost 0 0 1 fun _ => 0 :=
      funext fun a => by rcases a with (_ | _ | _ | _) | _ | _ <;> rfl
    rw [e1]; exact this.mono fun a => by rcases a with _ | _ | _ <;> exact Nat.le_refl _

variable (S : Sigma K X Y In HX HY) (τ : Tw → X)
/-- The input names a tweak w, and H reads the derived key y + φ (τ w). The stored key and the opened maps do not change. -/
def Sigma.tweaked : Sigma K X Y (Tw × In) HX HY := { S with enc := fun y r m => S.enc (y + S.φ (τ m.1)) r m.2 }
/-- The verifier of S under the derived key. -/
noncomputable abbrev Sigma.vfD : Pub Pt Y → Tw × In → Y × X → Prog HX HY Bool := Key.relVf S.vf fun w => Key.shiftKey S (τ w)
theorem vfD_by : S.vfD (Pt := Pt) τ = vfBy (S.tweaked τ) fun y m s h => S.φ s.2 = s.1 + smul (S.chal h) (y + S.φ (τ m.1)) := by
  funext p m s; cases p <;> rfl
/-- The hypotheses of tweaked_ko hold for Schnorr signatures with any generator g of order |K|, with all values as tweaks and
pr = 1 / |K|. -/
theorem tweaked_witness {u : List K} (hn : u.Nodup) (hu : ∀ x, x ∈ u) (chal : HY → K) (g : Y)
    (i : ∀ a b : K, smul a g = smul b g → a = b) :
    let S := schnorr (In := In) (unif u) u chal g fun y r m => (y, r, m)
    S.Fit (u.length : Rat)⁻¹ ∧ (∀ w w', S.φ (id w) = S.φ (id w') → w = w') ∧
      ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y' :=
  ⟨fit_all _ hn hu i fun _ _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩, i, fun _ _ _ _ _ _ h => congrArg Prod.fst h⟩
variable {S τ}
theorem tweaked_fit (F : S.Fit pr) (hτ : ∀ w w', S.φ (τ w) = S.φ (τ w') → w = w')
    (hy : ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y') : (S.tweaked τ).Fit pr where
  ne := F.ne
  shift := F.shift
  spread := F.spread
  inj y r r' m m' h := by
    have h : S.enc (y + S.φ (τ m.1)) r m.2 = S.enc (y + S.φ (τ m'.1)) r' m'.2 := h
    have e : m.1 = m'.1 := hτ _ _ (cancel (K := K) (hy _ _ _ _ _ _ h))
    rw [← e] at h
    exact ⟨(F.inj _ _ _ _ _ h).1, Prod.ext e (F.inj _ _ _ _ _ h).2⟩

variable (F : S.Fit pr) (hτ : ∀ w w', S.φ (τ w) = S.φ (τ w') → w = w')
  (hy : ∀ y y' r r' m m', S.enc y r m = S.enc y' r' m' → y = y') (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ [])
include F hτ hy hY
/-- **Public presignatures, a seed and derived keys.** If different tweaks give different keys and the input of H names the key,
a signature under a derived key on an input that is not accepted is a key-only forgery under a tweak of the forger's choice. -/
theorem tweaked_ko (T) {qH qS : Nat} (bH : Budget cH T qH) (bS : Budget cS T qS) :
    forge P true (S.vfD τ) (idl (S.tweaked τ) (seeded (S.tweaked τ)) P uY even n) T ≤
      koBy (S.tweaked τ) (S.vfD (Pt := Pt) τ) uY (toKo (S.tweaked τ) P uY n T) + (qS * (qH + 1 + qS) : Nat) * pr := by
  rw [vfD_by]; exact seeded_by _ (tweaked_fit F hτ hy) hY T bH bS
/-- The same on any MPC layer. q counts calls of H and activations, a counts activations. -/
theorem tweaked_engine (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0)
    {R : Res (BH Pt (Lab Nat (Tw × In)) X (Y × X)) (BB (Pub Pt Y) (Y × X)) A C} {σ}
    (h : Realizes δ R σ ((box B).on (src (S.tweaked τ) even n))) (T) {q a : Nat} (bH : Budget tH T q) (bA : Budget tA T a) :
    forge P true (S.vfD τ) (scheme (seeded (S.tweaked τ)) P uY R) T ≤
      koBy (S.tweaked τ) (S.vfD (Pt := Pt) τ) uY
        (toKo (S.tweaked τ) P uY n ((((σ.left HX HY).right _ _).comp (simRun (seeded (S.tweaked τ)) P B _ _)).absorb T)) +
        (a * (q + 1 + a) : Nat) * pr + δ := by
  have e := engine_ideal (seeded (S.tweaked τ)) P B hc hB uY h
  rw [h0] at e
  have m := Ev.forge_mono P true (S.vfD τ) e T
  rw [Ev.forge_absorb] at m
  have b := absorb_budgets (S.tweaked τ) P B σ bH bA
  have k := tweaked_ko F hτ hy P n hY _ b.1 b.2
  unfold idl at k
  grind
end Frm.Sig
