import Frm.AdDef
namespace Frm.Ad
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)

abbrev BxT := BSt Pt Pb (Lab Sl In) X O × S.σ
abbrev RT := (Pt → PSt Pt Pb In Sl X O) × (BxT (Sl := Sl) (In := In) (O := O) S × Table HX HY)
abbrev ET := ESt Pt Pb In Sl X O × (S.σ × Table HX HY)
abbrev IT := ST Pt Pb In Sl X O × ET (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S
abbrev NA (Pt In Sl X O HX A : Type) := (Pt × Act Sl In) ⊕ ((BN Pt (Lab Sl In) X O ⊕ A) ⊕ HX)
abbrev NC (Pt In Sl X O HY C : Type) := Unit ⊕ ((BD Pt (Lab Sl In) X O ⊕ C) ⊕ HY)
noncomputable def rH (c : List Pt) : Step (RT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX) (SB Pb HY) :=
  (scheme Γ (pol ok c) uY ((box (par B c)).on S)).hon
noncomputable def rA (c : List Pt) : Step (RT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S)
    (NA Pt In Sl X O HX A) (NC Pt In Sl X O HY C) := (scheme Γ (pol ok c) uY ((box (par B c)).on S)).adv
noncomputable def iH (c : List Pt) : Step (IT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX) (SB Pb HY) :=
  ((simRun Γ (pol ok c) (par B c) A C).on (ideal Γ (pol ok c) B.x0 uY S)).hon
noncomputable def iA (c : List Pt) : Step (IT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S)
    (NA Pt In Sl X O HX A) (NC Pt In Sl X O HY C) := ((simRun Γ (pol ok c) (par B c) A C).on (ideal Γ (pol ok c) B.x0 uY S)).adv

noncomputable def lo (c : List Pt) : Step (BxT (Sl := Sl) (In := In) (O := O) S × Table HX HY) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  (((box (par B c)).on S).par (oracle uY)).hon
noncomputable def loA : Step ((List Pt × BxT (Sl := Sl) (In := In) (O := O) S) × Table HX HY)
    ((BH Pt (Lab Sl In) X O ⊕ Pt) ⊕ HX) ((BB Pb O ⊕ Unit) ⊕ HY) := ((boxA fit B S).par (oracle uY)).hon
noncomputable def bH (c : List Pt) : Step (BxT (Sl := Sl) (In := In) (O := O) S) (BH Pt (Lab Sl In) X O) (BB Pb O) :=
  ((box (par B c)).on S).hon
noncomputable def bA (c : List Pt) : Step (BxT (Sl := Sl) (In := In) (O := O) S) (BN Pt (Lab Sl In) X O ⊕ A)
    (BD Pt (Lab Sl In) X O ⊕ C) := ((box (par B c)).on S).adv
theorem loA_box (c x τ q) : loA (Sl := Sl) (In := In) fit B uY S ((c, x), (τ : Table HX HY)) (.inl (.inl q)) =
    ((bH B S c x q).map fun r => (.inl r.1, (c, r.2))).map fun r => (.inl r.1, (r.2, τ)) := rfl
theorem loA_hash (x τ q) : loA (Sl := Sl) (In := In) fit B uY S (x, (τ : Table HX HY)) (.inr q) =
    (lazy uY τ q).map fun r => (.inr r.1, (x, r.2)) := rfl
theorem loA_fall (c x τ i) : loA (Sl := Sl) (In := In) fit B uY S ((c, x), (τ : Table HX HY)) (.inl (.inr i)) =
    (if fit (i :: c) then .pure (.inr (), (i :: c, x)) else Dist.zero).map fun r => (.inl r.1, (r.2, τ)) := rfl
theorem lo_box (c x τ q) : lo (Sl := Sl) (In := In) B uY S c (x, (τ : Table HX HY)) (.inl q) =
    (bH B S c x q).map fun r => (.inl r.1, (r.2, τ)) := rfl
theorem lo_hash (c x τ q) : lo (Sl := Sl) (In := In) B uY S c (x, (τ : Table HX HY)) (.inr q) =
    (lazy uY τ q).map fun r => (.inr r.1, (x, r.2)) := rfl
theorem E_up (c : List Pt) (p : RP Pt Pb In Sl X O HX HY α) (x τ G) :
    ((up p).run (loA fit B uY S) ((c, x), τ)).E G = (p.run (lo B uY S c) (x, τ)).E fun r => G (r.1, ((c, r.2.1), r.2.2)) := by
  induction p generalizing x τ with
  | ret y => simp only [up, Prog.run, E_pure]
  | coin d k ih => simp only [up, Prog.run, E_bind]; exact E_congr _ fun b => ih b x τ
  | ask q k ih =>
    cases q with
    | inl q => simp only [up, Prog.run, E_bind, loA_box, lo_box, E_map]; exact E_congr _ fun r => ih _ _ _
    | inr q => simp only [up, Prog.run, E_bind, loA_hash, lo_hash, E_map]; exact E_congr _ fun r => ih _ _ _
abbrev RTA := PS Pt Pb In Sl X O × ((List Pt × BxT (Sl := Sl) (In := In) (O := O) S) × Table HX HY)
def toR (c : List Pt) (x : RT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) :
    RTA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S := ((x.1, c), ((c, x.2.1), x.2.2))
noncomputable def aH : Step (RTA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) :=
  (schemeA Γ ok uY (boxA fit B S)).hon
noncomputable def aA : Step (RTA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SQ Pt In Sl X O HX A)
    (SD Pt Pb In Sl X O HY C) := (schemeA Γ ok uY (boxA fit B S)).adv
theorem aH_old (c x q G) : (aH Γ ok fit B uY S (toR S c x) (.inl q)).E G =
    (rH Γ ok B uY S c x q).E fun r => G (.inl r.1, toR S c r.2) := by
  show ((((up ((run Γ (pol ok c)).hon x.1 q)).map fun r => ((.inl r.1 : SB Pb HY ⊕ Unit), (r.2, c))).run (loA fit B uY S)
    ((c, x.2.1), x.2.2)).map fun r => (r.1.1, (r.1.2, r.2))).E G =
    (((((run Γ (pol ok c)).hon x.1 q)).run (lo B uY S c) (x.2.1, x.2.2)).map fun r => (r.1.1, (r.1.2, r.2))).E _
  refine Eq.trans ?_ (E_map _ _ _).symm
  simp only [E_map, E_run_map, E_up]; rfl
theorem aH_fall (c x i G) : (aH Γ ok fit B uY S (toR S c x) (.inr i)).E G =
    if fit (i :: c) then G (.inr (), toR S (i :: c) x) else 0 := by
  show (((Prog.ask (.inl (.inr i)) fun _ => Prog.ret ((.inr () : SB Pb HY ⊕ Unit), (x.1, i :: c))).run (loA fit B uY S)
    ((c, x.2.1), x.2.2)).map fun r => (r.1.1, (r.1.2, r.2))).E G = _
  simp only [E_map, E_ask, E_ret, loA_fall]
  split
  · simp only [E_pure]; rfl
  · simp only [E_zero_dist]
def emb : NA Pt In Sl X O HX A → SQ Pt In Sl X O HX A
  | .inl x => .inl (.inl x)
  | .inr (.inl a) => .inr (.inl (.inl a))
  | .inr (.inr x) => .inr (.inr x)
theorem aA_old (c x q G) : (aA Γ ok fit B uY S (toR S c x) (emb q)).E G =
    (rA Γ ok B uY S c x q).E fun r => G (ans r.1, toR S c r.2) := by
  rcases q with y | a | a
  · show (((((up ((run Γ (pol ok c)).net x.1 y)).map fun r => ((.inl r.1 : Unit ⊕ Option (Late.Phs Pt Pb In Sl X O)), (r.2, c))).run
      (loA fit B uY S) ((c, x.2.1), x.2.2)).map fun r => (r.1.1, (r.1.2, r.2))).map
        fun r => ((.inl r.1 : SD Pt Pb In Sl X O HY C), r.2)).E G =
      ((((((run Γ (pol ok c)).net x.1 y)).run (lo B uY S c) (x.2.1, x.2.2)).map fun r => (r.1.1, (r.1.2, r.2))).map
        fun r => ((.inl r.1 : NC Pt In Sl X O HY C), r.2)).E _
    refine Eq.trans ?_ ((E_map _ _ _).trans (E_map _ _ _)).symm
    simp only [E_map, E_run_map, E_up]; rfl
  · show ((((bA B S c x.2.1 a).map fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).map
      fun r => ((.inl r.1 : _ ⊕ HY), (r.2, x.2.2))).map fun r => ((.inr r.1 : SD Pt Pb In Sl X O HY C), ((x.1, c), r.2))).E G =
      (((bA B S c x.2.1 a).map fun r => ((.inl r.1 : _ ⊕ HY), (r.2, x.2.2))).map
        fun r => ((.inr r.1 : NC Pt In Sl X O HY C), (x.1, r.2))).E _
    simp only [E_map]; rfl
  · show (((lazy uY x.2.2 a).map fun r => ((.inr r.1 : _ ⊕ HY), ((c, x.2.1), r.2))).map
      fun r => ((.inr r.1 : SD Pt Pb In Sl X O HY C), ((x.1, c), r.2))).E G =
      (((lazy uY x.2.2 a).map fun r => ((.inr r.1 : _ ⊕ HY), (x.2.1, r.2))).map
        fun r => ((.inr r.1 : NC Pt In Sl X O HY C), (x.1, r.2))).E _
    simp only [E_map]; rfl
theorem aA_show (c x i G) : (aA Γ ok fit B uY S (toR S c x) (.inl (.inr i))).E G =
    G (.inl (.inr (if i ∈ c then some (x.1 i).ph else none)), toR S c x) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans (E_ret _ _ _ _))
theorem aA_who (c x G) : (aA Γ ok fit B uY S (toR S c x) (.inr (.inl (.inr ())))).E G = G (.inr (.inl (.inr c)), toR S c x) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))

noncomputable def eA (c : List Pt) : Step (ET (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (IA Pt In Sl HX A)
    (IC Pt Pb In O HY C) := (ideal Γ (pol ok c) B.x0 uY S).adv
noncomputable def eH (c : List Pt) : Step (ET (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX) (SB Pb HY) :=
  (ideal Γ (pol ok c) B.x0 uY S).hon
noncomputable def dA : Step (List Pt × ET (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (IA Pt In Sl HX A ⊕ Unit)
    (IC Pt Pb In O HY C ⊕ List Pt) := (idealA Γ ok fit B.x0 uY S).adv
theorem dA_who (s) : dA Γ ok fit B uY S s (.inr ()) = .pure (.inr s.1, s) := rfl
theorem E_dA (c : List Pt) (p : IP Pt Pb In Sl O HX HY A C α) (s G) :
    ((inL p).run (dA Γ ok fit B uY S) (c, s)).E G = (p.run (eA Γ ok B uY S c) s).E fun r => G (r.1, (c, r.2)) :=
  E_inL (st := dA Γ ok fit B uY S) (fun s => (c, s)) (fun _ _ _ => E_map _ _ _) p s G
abbrev ITA := ST Pt Pb In Sl X O × (List Pt × ET (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S)
def toI (c : List Pt) (x : IT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) :
    ITA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S := (x.1, (c, x.2))
noncomputable def jH : Step (ITA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) :=
  ((simA Γ ok B A C).on (idealA Γ ok fit B.x0 uY S)).hon
noncomputable def jA : Step (ITA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S) (SQ Pt In Sl X O HX A)
    (SD Pt Pb In Sl X O HY C) := ((simA Γ ok B A C).on (idealA Γ ok fit B.x0 uY S)).adv
theorem jH_old (c x q G) : (jH Γ ok fit B uY S (toI S c x) (.inl q)).E G =
    (iH Γ ok B uY S c x q).E fun r => G (.inl r.1, toI S c r.2) := by
  show (((eH Γ ok B uY S c x.2 q).map fun r => ((.inl r.1 : SB Pb HY ⊕ Unit), (c, r.2))).map fun r => (r.1, (x.1, r.2))).E G =
    ((eH Γ ok B uY S c x.2 q).map fun r => (r.1, (x.1, r.2))).E _
  simp only [E_map]; rfl
theorem jH_fall (c x i G) : (jH Γ ok fit B uY S (toI S c x) (.inr i)).E G =
    if fit (i :: c) then G (.inr (), toI S (i :: c) x) else 0 := by
  show ((if fit (i :: c) then Dist.pure ((.inr () : SB Pb HY ⊕ Unit), (i :: c, x.2)) else .zero).map fun r => (r.1, (x.1, r.2))).E G = _
  rw [E_map]; split
  · rw [E_pure]; rfl
  · rw [E_zero_dist]
theorem jA_eq (c x q G) : (jA Γ ok fit B uY S (toI S c x) q).E G =
    ((simAt Γ ok B c x.1 q).run (eA Γ ok B uY S c) x.2).E fun r => G (r.1.1, toI S c (r.1.2, r.2)) := by
  show (((Prog.ask (.inr ()) fun a => match a with | .inr c => inL (simAt Γ ok B c x.1 q) | _ => Prog.fail).run
    (dA Γ ok fit B uY S) (c, x.2)).map fun r => (r.1.1, (r.1.2, r.2))).E G = _
  rw [E_map, E_ask, dA_who, E_pure]; exact E_dA Γ ok fit B uY S c _ _ _
theorem jA_old (c x q G) : (jA Γ ok fit B uY S (toI S c x) (emb q)).E G =
    (iA Γ ok B uY S c x q).E fun r => G (ans r.1, toI S c r.2) := by
  have e : (iA Γ ok B uY S c x q).E (fun r => G (ans r.1, toI S c r.2)) =
      (((simRun Γ (pol ok c) (par B c) A C).step x.1 q).run (eA Γ ok B uY S c) x.2).E
        fun r => G (ans r.1.1, toI S c (r.1.2, r.2)) :=
    E_wrap (simRun Γ (pol ok c) (par B c) A C).step (eA Γ ok B uY S c) x.1 x.2 q _
  rw [jA_eq, e]
  rcases q with y | a | a <;> exact E_run_map _ _ _ _ _

theorem lift (Rel : List Pt → RT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S →
      IT (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S → Prop)
    (init : ∀ σ, Rel [] (fun _ => {}, ((⟨fun _ => none, [], []⟩, σ), [])) ((fun _ _ => .idle, {}), ({}, (σ, []))))
    (hon : ∀ c s s' q, Rel c s s' → ∀ f f', (∀ a t t', Rel c t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) →
      (rH Γ ok B uY S c s q).E f ≤ (iH Γ ok B uY S c s' q).E f')
    (adv : ∀ c s s' q, Rel c s s' → ∀ f f', (∀ a t t', Rel c t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) →
      (rA Γ ok B uY S c s q).E f ≤ (iA Γ ok B uY S c s' q).E f')
    (fall : ∀ c i s s', Rel c s s' → Rel (i :: c) s s')
    (shw : ∀ c s s' i, Rel c s s' → (s.1 i).ph = s'.1.1 i) :
    Realizes 0 (schemeA Γ ok uY (boxA fit B S)) (simA Γ ok B A C) (idealA Γ ok fit B.x0 uY S) := by
  let R : RTA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S → ITA (Sl := Sl) (In := In) (O := O) (HX := HX) (HY := HY) S → Prop :=
    fun s s' => ∃ c x y, s = toR S c x ∧ s' = toI S c y ∧ Rel c x y
  have h1 : ∀ (f : RTA S → Rat) (f' : ITA S → Rat), (∀ s s', R s s' → f s ≤ f' s') →
      ((((S.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb (Lab Sl In) X O), s)).map fun s => (([] : List Pt), s)).bind
        fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)).map fun s => (((fun _ => {}, []) : PS Pt Pb In Sl X O), s)).E f ≤
      ((((S.init.bind fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)).map
        fun s => (({} : ESt Pt Pb In Sl X O), s)).map fun s => (([] : List Pt), s)).map
          fun s => (((fun _ _ => .idle, {}) : ST Pt Pb In Sl X O), s)).E f' := fun f f' h => by
    simp only [E_map, E_bind, E_pure]
    exact E_mono _ fun σ => h _ _ ⟨[], _, _, rfl, rfl, init σ⟩
  have h2 : ∀ s s' q, R s s' → ∀ (f : _ × RTA S → Rat) (f' : _ × ITA S → Rat), (∀ a t t', R t t' → f (a, t) ≤ f' (a, t')) →
      (∀ r, 0 ≤ f' r) → (aH Γ ok fit B uY S s q).E f ≤ (jH Γ ok fit B uY S s' q).E f' := by
    rintro _ _ q ⟨c, x, y, rfl, rfl, h⟩ f f' hf h0
    rcases q with q | i
    · rw [aH_old, jH_old]; exact hon c x y q h _ _ (fun a t t' e => hf _ _ _ ⟨c, t, t', rfl, rfl, e⟩) fun _ => h0 _
    · rw [aH_fall, jH_fall]; split
      · exact hf _ _ _ ⟨_, x, y, rfl, rfl, fall c i x y h⟩
      · exact Rat.le_refl
  have h3 : ∀ s s' q, R s s' → ∀ (f : _ × RTA S → Rat) (f' : _ × ITA S → Rat), (∀ a t t', R t t' → f (a, t) ≤ f' (a, t')) →
      (∀ r, 0 ≤ f' r) → (aA Γ ok fit B uY S s q).E f ≤ (jA Γ ok fit B uY S s' q).E f' := by
    rintro _ _ q ⟨c, x, y, rfl, rfl, h⟩ f f' hf h0
    have old : ∀ q, (aA Γ ok fit B uY S (toR S c x) (emb q)).E f ≤ (jA Γ ok fit B uY S (toI S c y) (emb q)).E f' := fun q => by
      rw [aA_old, jA_old]; exact adv c x y q h _ _ (fun a t t' e => hf _ _ _ ⟨c, t, t', rfl, rfl, e⟩) fun _ => h0 _
    rcases q with (z | i) | (a | _) | z
    · exact old (.inl z)
    · rw [aA_show, jA_eq, shw c x y i h]
      simp only [simAt, E_ret]
      exact hf _ _ _ ⟨c, x, y, rfl, rfl, h⟩
    · exact old (.inr (.inl a))
    · rw [aA_who, jA_eq]; simp only [simAt, E_ret]; exact hf _ _ _ ⟨c, x, y, rfl, rfl, h⟩
    · exact old (.inr (.inr z))
  exact Le.of_sim R (fun f f' h _ => h1 f f' h) h2 h3

end Frm.Ad
