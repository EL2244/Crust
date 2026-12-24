import Freshet.Dealing.Proof.RealLazy.SentLawSteps
import Common.Hops.Proof.Eval
/-! # The eager deal has the lazy deal's law (`SentLaw`)

At a fixed oracle both deals are images of independent uniform draws. The lazy deal draws digests, bodies, listed
openings, the corrupt parties' holdings and mask points, the roots of honest links and the free values of the scores. The
eager deal draws coefficients, masks, commitments, pads and roots; the steps of `SentLawSteps` turn these into the former. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} (g : (z : Point G) → z.Ans) (κ : Fin G.U) (l : Party G)
/-- The roots at a fixed oracle: its values at corrupt receivers, and `hr` at honest ones. -/
def rootsAt (held : G.C → Holding G) (mk : G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (hr : Party G → Dig)
    (j : Party G) : Dig :=
  if h : j ∈ G.C then g (.root κ l j (g (.salt κ l j)) (held ⟨j, h⟩) (mk ⟨j, h⟩)) else hr j
/-- The weights at a fixed oracle. -/
def weightsAt (cm : Lot G → Dig) (bod : Lot G → RangeKeys.Cover G.toSetting) (ls : Lot G → Op) (roots : Party G → Dig) :
    Weights G := g (.weights κ l (g (.header κ l cm bod (ls, []) roots)))
/-- What the lazy dealer sends, from its draws, at a fixed oracle. -/
def sentAt (cm : Lot G → Dig) (bod : Lot G → RangeKeys.Cover G.toSetting) (ls : Lot G → Op) (held : G.C → Holding G)
    (mk : G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (roots : Party G → Dig)
    (u0 : (Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq)) : Sent G :=
  let w := weightsAt g κ l cm bod ls roots
  let atC := fun c : G.C => (held c).scores w (mk c)
  ⟨cm, bod, ls, roots, held, mk, g (.header κ l cm bod (ls, []) roots), w, fun j => if h : j ∈ G.C then atC ⟨j, h⟩ else
    (fun r => throughC (u0.1 r) (fun c => (atC c).1 r) j, fun r => packedThroughC (u0.2 r) (fun c => (atC c).2 r) j)⟩
theorem rootsAt_mask (held : G.C → Holding G) (mk) (hr : Party G → Dig) :
    rootsAt g κ l held mk (fun j => if j ∈ G.C then 0 else hr j) = rootsAt g κ l held mk hr := by
  funext j; by_cases h : j ∈ G.C <;> simp [rootsAt, h]

/-! ## The lazy deal -/
variable {g}
theorem Still.lRead {z : Point G} (h : ¬ z.Own) : Still g (lRead z) (PMF.pure (g z)) := fun st => by
  show fixed g (Dealing.lRead z st) = _
  simp only [Dealing.lRead, if_neg h]
  rw [PMF.pure_map]; rfl
theorem Still.pure_bind {σ α β : Type} {m : StateT σ (O G) α} {a : α} {f : α → StateT σ (O G) β} {ν : PMF β}
    (h : Still g m (PMF.pure a)) (h' : Still g (f a) ν) : Still g (m >>= f) ν := fun st => by
  rw [st_bind, Hop.fixed_bind, h st, PMF.pure_map, PMF.pure_bind]; exact h' st
variable (g)
set_option synthInstance.maxSize 4000 in
/-- The mean of `F` at what the lazy dealer sends, over its uniform draws. -/
def lazyMean (F : Sent G → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Lot G → Dig)) fun cm => mean (unif (Lot G → RangeKeys.Cover G.toSetting)) fun bod =>
    mean (unif (Lot G → Op)) fun l0 => mean (unif (G.C → Parts G)) fun Y =>
      mean (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))) fun mk => mean (unif (Party G → Dig)) fun hr =>
        mean (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))) fun u0 =>
          F (sentAt g κ l cm bod (fun a => if a.val < G.ks then 0 else l0 a) (fun c => toHold (Y c)) mk
            (rootsAt g κ l (fun c => toHold (Y c)) mk hr) u0)
/-- One pass of the loop that draws the corrupt parties' holdings. -/
def heldStep (acc : G.C → Holding G) (j : Party G) : PMF (G.C → Holding G) :=
  if h : j ∈ G.C then (unif (Parts G)).map fun x => update acc ⟨j, h⟩ (toHold x) else PMF.pure acc
theorem still_drawHolding : Still g (drawHolding : LM G _) ((unif (Parts G)).map toHold) :=
  (Still.sample (unif (Parts G))).bind fun y => Still.pure (toHold y)
theorem still_held (acc : G.C → Holding G) (j : Party G) : Still g
    (if h : j ∈ G.C then (do let x ← drawHolding; pure (update acc ⟨j, h⟩ x)) else pure acc : LM G _) (heldStep acc j) := by
  unfold heldStep
  by_cases h : j ∈ G.C
  · rw [dif_pos h, dif_pos h]
    refine ((still_drawHolding g).bind fun x => Still.pure (update acc ⟨j, h⟩ x)).congr ?_
    rw [PMF.bind_map]; rfl
  · rw [dif_neg h, dif_neg h]; exact Still.pure _
theorem still_root (held : G.C → Holding G) (mk) (hr : Party G → Dig) (acc : Party G → Dig) (j : Party G) : Still g
    (if h : j ∈ G.C then (do
      let salt ← lRead (.salt κ l j); let r ← lRead (.root κ l j salt (held ⟨j, h⟩) (mk ⟨j, h⟩))
      pure (update acc j r)) else pure (update acc j (hr j)) : LM G _)
    (PMF.pure (update acc j (rootsAt g κ l held mk hr j))) := by
  by_cases h : j ∈ G.C
  · rw [dif_pos h]
    refine ((Still.lRead (z := .salt κ l j) id).bind fun salt =>
      (Still.lRead (z := .root κ l j salt (held ⟨j, h⟩) (mk ⟨j, h⟩)) fun o => o.2 h).bind fun r =>
        Still.pure (update acc j r)).congr ?_
    simp only [PMF.pure_bind, rootsAt, dif_pos h]
  · rw [dif_neg h]; simp only [rootsAt, dif_neg h]; exact Still.pure _
/-- The law of what the lazy dealer sends. -/
def lazyLaw : PMF (Sent G) :=
  (unif (Lot G → Dig)).bind fun cm => (unif (Lot G → RangeKeys.Cover G.toSetting)).bind fun bod =>
    (unif (Lot G → Op)).bind fun l0 =>
      ((List.finRange G.N).foldlM heldStep fun _ => ⟨0, 0, 0, 0, 0, []⟩).bind fun held =>
        (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))).bind fun mk => (unif (Party G → Dig)).bind fun hr =>
          (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))).bind fun u0 =>
            PMF.pure (sentAt g κ l cm bod (fun a => if a.val < G.ks then 0 else l0 a) held mk (rootsAt g κ l held mk hr) u0)
/-- The lazy deal leaves the state alone, and its law is `lazyLaw`. -/
theorem still_drawSent : Still g (drawSent κ l) (lazyLaw g κ l) := by
  unfold drawSent lazyLaw
  refine (Still.sample _).bind fun cm => ?_
  refine (Still.sample _).bind fun bod => ?_
  refine (Still.sample _).bind fun l0 => ?_
  refine (Still.foldlM (still_held g) _ _).bind fun held => ?_
  refine (Still.sample _).bind fun mk => ?_
  refine (Still.sample _).bind fun hr => ?_
  refine Still.pure_bind (a := rootsAt g κ l held mk hr) ((Still.foldlM (still_root g κ l held mk hr) _ _).congr ?_) ?_
  · rw [fold_set]; simp only [List.mem_finRange, if_true]
  refine Still.pure_bind (Still.lRead (z := .header κ l cm bod _ _) id) ?_
  refine Still.pure_bind (Still.lRead (z := .weights κ l _) id) ?_
  exact (Still.sample _).bind fun u0 => Still.pure _
set_option synthInstance.maxSize 4000 in
theorem mean_lazyLaw (F : Sent G → ℝ≥0∞) : mean (lazyLaw g κ l) F = lazyMean g κ l F := by
  unfold lazyLaw lazyMean
  simp only [mean_bind, mean_pure]
  congr 1; funext cm; congr 1; funext bod; congr 1; funext l0
  unfold heldStep
  rw [mean_fold_draw]
  simp only [List.mem_finRange, if_true]

/-! ## The eager deal -/
theorem fixed_still {α β : Type} {p : O G α} (h : NoDraw p) (k : α → O G β) :
    fixed g (p >>= k) = fixed g (k (Hop.eval g p)) := by
  rw [Hop.fixed_bind, Hop.fixed_eval g h, PMF.pure_bind]
theorem noDraw_read (z : Point G) : NoDraw (read z) := Hop.noDraw_call z
theorem eval_read (z : Point G) : Hop.eval g (read z) = g z := rfl
theorem noDraw_finish (A : Mat) (c salts y o pl rt) : NoDraw (finish A κ l c salts y o pl rt) :=
  Hop.noDraw_bind (Hop.noDraw_each fun j => by split; exacts [Hop.noDraw_call _, Hop.noDraw_pure _]) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_pure _
/-- The end of the eager deal at a fixed oracle is what the lazy dealer sends, with the shifted masks as free values. -/
theorem eval_finish (hG : G.Valid) (A : Mat) (c : Coins G) (y o pl rt) :
    Hop.eval g (finish A κ l c (fun j => g (.salt κ l j)) y o pl rt) =
      let roots := rootsAt g κ l (fun j => fullHold c y j) (fun j => c.maskAt j) rt
      let s := shift (fun a => (c.seed a).1) c.master.1 (fun v k => c.rows v k 0) y
        (weightsAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) roots)
      sentAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) (fun j => fullHold c y j) (fun j => c.maskAt j) roots
        (fun r => (c.maskF r).1 + s.1 r, fun r u => (c.maskE r).1 u + s.2 r u) := by
  set roots := rootsAt g κ l (fun j => fullHold c y j) (fun j => c.maskAt j) rt
  dsimp only
  have hr : (fun j => Hop.eval g (if j ∈ G.C then read (.root κ l j (g (.salt κ l j)) (fullHold c y j) (c.maskAt j))
      else pure (rt j) : O G Dig)) = roots := by
    funext j; by_cases h : j ∈ G.C
    · simp only [if_pos h, roots, rootsAt, dif_pos h]; rfl
    · simp only [if_neg h, roots, rootsAt, dif_neg h]; rfl
  unfold finish
  rw [Hop.eval_bind, Hop.eval_each, hr]
  show (⟨fun b => (o b).1, bodiesOf A y o, listedOf y pl, roots, fun j => fullHold c y j, fun j => c.maskAt j,
    g (.header κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl, []) roots),
    weightsAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) roots, fun j => (fullHold c y j).scores
      (weightsAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) roots) (c.maskAt j)⟩ : Sent G) = _
  unfold sentAt
  simp only [Sent.mk.injEq, true_and]
  funext j
  by_cases h : j ∈ G.C
  · rw [dif_pos h]
  · rw [dif_neg h]; exact scores_through hG c y _ j

set_option synthInstance.maxSize 4000 in
/-- For any hidden values, the rest of the eager deal has the lazy deal's law. -/
theorem mean_rest (hG : G.Valid) (A : Mat) (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F)
    (y : Lot G → G.Bits × Op) (F : Sent G → ℝ≥0∞) :
    mean (restLaw G) (fun x => mean (each G.Λ fun _ => unif (Dig × RangeKeys.Cover G.toSetting)) fun o =>
      mean (each G.Λ fun b => if b.val < G.ks then PMF.pure 0 else unif Op) fun pl =>
        mean (each G.N fun j => if j ∈ G.C then PMF.pure 0 else unif Dig) fun rt =>
          F (Hop.eval g (finish A κ l (merge σ m r0 x) (fun j => g (.salt κ l j)) y o pl rt))) = lazyMean g κ l F := by
  unfold lazyMean
  -- the value for given holdings of the corrupt parties
  let K : (G.C → Holding G) → ℝ≥0∞ := fun held =>
    mean (unif (Lot G → Dig)) fun cm => mean (unif (Lot G → RangeKeys.Cover G.toSetting)) fun bod =>
      mean (unif (Lot G → Op)) fun l0 =>
        mean (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))) fun mk => mean (unif (Party G → Dig)) fun hr =>
          mean (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))) fun u0 =>
            F (sentAt g κ l cm bod (fun a => if a.val < G.ks then 0 else l0 a) held mk (rootsAt g κ l held mk hr) u0)
  have inner : ∀ held : G.C → Holding G,
      mean (unif (Fin G.reps → Fq × (Fin G.f → Fq))) (fun mF =>
        mean (unif (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq))) fun mE =>
          mean (each G.Λ fun _ => unif (Dig × RangeKeys.Cover G.toSetting)) fun o =>
            mean (each G.Λ fun b => if b.val < G.ks then PMF.pure 0 else unif Op) fun pl =>
              mean (each G.N fun j => if j ∈ G.C then PMF.pure 0 else unif Dig) fun rt =>
                let s := shift σ m r0 y (weightsAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl)
                  (rootsAt g κ l held (maskC mF mE) rt))
                F (sentAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) held (maskC mF mE)
                  (rootsAt g κ l held (maskC mF mE) rt)
                  (fun r => (mF r).1 + s.1 r, fun r u => (mE r).1 u + s.2 r u))) = K held := by
    intro held
    simp only [mean_comm3 (unif (Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq)))]
    rw [mean_comm3]
    simp only [K]
    rw [← step_commit A y]
    congr 1; funext o
    rw [← step_list y fun ls => mean (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq))) fun mk =>
      mean (unif (Party G → Dig)) fun hr => mean (unif ((Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq))) fun u0 =>
        F (sentAt g κ l (fun b => (o b).1) (bodiesOf A y o) ls held mk (rootsAt g κ l held mk hr) u0)]
    congr 1; funext pl
    rw [each_ite (fun j : Party G => j ∈ G.C), mean_comm (unif (G.C → (Fin G.reps → Fq) × (Fin G.repsE → Fq)))]
    congr 1; funext hr
    simp only [rootsAt_mask]
    exact step_mask hG (fun mk => shift σ m r0 y (weightsAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl)
      (rootsAt g κ l held mk hr))) fun mk u0 =>
        F (sentAt g κ l (fun b => (o b).1) (bodiesOf A y o) (listedOf y pl) held mk (rootsAt g κ l held mk hr) u0)
  rw [← mean_comm3 (unif (G.C → Parts G)), ← step_held hG σ m r0 y fun Y => K fun c => toHold (Y c)]
  simp only [restLaw, mean_bind', mean_pure', eval_finish g κ l hG]
  congr 1; funext x1; congr 1; funext x2; congr 1; funext x3; congr 1; funext x4; congr 1; funext x5
  exact inner fun c => toHold (partsOf σ m r0 y x1 x2 x3 x4 x5 c)

/-- **The eager deal has the lazy deal's law.** -/
theorem sentLaw (hG : G.Valid) : SentLaw G := by
  intro g A κ l st
  rw [still_drawSent g κ l st]
  congr 1
  refine ext_mean fun F => ?_
  rw [mean_lazyLaw]
  have rest : ∀ σ m r0, mean (fixed g (sample (restLaw G) >>= fun x => pure (merge σ m r0 x))) (fun c => mean (fixed g (do
      let salts ← each G.N fun j => read (.salt κ l j)
      let y ← each G.Λ fun b => read (.draw (κ, l, b) 0)
      let o ← sample (each G.Λ fun _ => unif (Dig × RangeKeys.Cover G.toSetting))
      let pl ← sample (each G.Λ fun b => if b.val < G.ks then PMF.pure 0 else unif Op)
      let rt ← sample (each G.N fun j => if j ∈ G.C then PMF.pure 0 else unif Dig)
      finish A κ l c salts y o pl rt)) F) = lazyMean g κ l F := fun σ m r0 => by
    rw [← mean_rest g κ l hG A σ m r0 (fun b => g (.draw (κ, l, b) 0)) F]
    show mean ((restLaw G).bind fun x => PMF.pure (merge σ m r0 x)) _ = _
    simp only [mean_bind, mean_pure]
    congr 1; funext x
    rw [fixed_still g (Hop.noDraw_each fun j => noDraw_read (.salt κ l j)),
      fixed_still g (Hop.noDraw_each fun b => noDraw_read (.draw (κ, l, b) 0))]
    simp only [Hop.eval_each]
    show mean (PMF.bind _ fun o => PMF.bind _ fun pl => PMF.bind _ fun rt => fixed g (finish A κ l _ _ _ o pl rt)) F = _
    simp only [mean_bind, Hop.fixed_eval g (noDraw_finish κ l A _ _ _ _ _ _), mean_pure]
    rfl
  unfold eagerSent eagerCoins
  rw [Hop.fixed_bind, mean_bind, fixed_still g (noDraw_read _),
    fixed_still g (Hop.noDraw_each fun b => noDraw_read (.list κ l 0 b)),
    Hop.fixed_bind, mean_bind]
  simp only [rest, mean_const]
end Freshet.Dealing.RealLazy
