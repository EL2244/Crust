import Refine.Freshet.Proof.Raw.Seats
/-! # A table read from uniform bytes is a uniform table put into uniform bytes -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Refine.Nilas.Raw (fixed_via lazy_drawn)
variable [Lock] {Y : Setting}

omit [Lock] in
/-- A finite family of uniform values may be drawn whole or as it is read. -/
theorem whole_keeps {Z K P β : Type} {V : Z → Type} [Fintype (K → P)] [Fintype P] [Nonempty P] (u : (z : Z) → V z) (p : Prog (Z ⊕ K) (Two V fun _ => P) β)
    (φ : β → ℝ≥0∞) (T : K → Option P) : (mean (unif (K → P)) fun σ => mean (Common.fixed (Nilas.Raw.both u fun i => (T i).getD (σ i)) p) φ) =
      mean (Common.fixed u (p.serve (keeps fun _ => unif P) T)) fun r => φ r.1 := by
  induction p generalizing T with
  | ret a => simp only [Common.fixed, Prog.serve, mean_pure, mean_const]
  | draw l k ih => simp only [Common.fixed, Prog.serve, mean_bind, ← ih]; exact mean_comm ..
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ T
    show _ = mean (Common.fixed u (Prog.bind (keeps _ (.inr x) T) _)) _
    simp only [keeps, Common.fixed, Nilas.Raw.both]
    cases e : T x with
    | some v => exact ih v T
    | none =>
      show _ = mean (PMF.bind _ _) _
      rw [redraw (P := fun _ => P) x, mean_bind]
      refine mean_congr _ fun v _ => Eq.trans (mean_congr _ fun σ _ => ?_) (ih v _)
      rw [Option.getD_none, update_self, show (fun i => (T i).getD (update σ x v i)) = fun i => (update T x (some v) i).getD (σ i) from funext fun i => by
        by_cases c : i = x
        · subst c; rw [e, update_self, update_self]; rfl
        · rw [update_of_ne c, update_of_ne c]]

abbrev Other (Y : Setting) := {z : Point Y.G // ¬ Coded z}
abbrev Pairs' : Other Y ⊕ Pts Y → Type := Two (fun z => z.1.Ans) fun z => z.1.Ans × Own z
abbrev Halves : Other Y ⊕ Pts Y ⊕ Pts Y → Type := Two (fun z => z.1.Ans) (Two (fun z => z.1.Ans) Own)
abbrev Close : Point Y.G ⊕ Pts Y → Type := Two Point.Ans Own
abbrev Far : (Point Y.G ⊕ Spot) ⊕ (_ : Place Y) × Tail → Type := Two (Outer Y) fun c => Cell Y (c.2.at (zeros 64))
def guard (z : Pts Y) (v : z.1.Ans) (f : Own z) : Own z := fit f (mend z.1 v (flow f.1))
theorem own_spot (z : Pts Y) : spot (zeros 64) z.1 = some ((spot (zeros 64) z.1).getD ([], [])) := by
  cases e : num z.1 with
  | none => rw [view_spot z.2 e]; obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 z.2; rw [h]; rfl
  | some κ => rw [named_spot z.2 e]; rfl
theorem guard_back (ok : Y.Ok) (z : Pts Y) (v f) : got z.1 (got z.1 v (flow f.1)) (flow (guard z v f).1) = v ∧ guard z (got z.1 v (flow f.1)) (guard z v f) = f := by
  obtain ⟨a, b, c⟩ := swap_back ok (List.length_replicate ..) (own_spot z) v f.2
  have e : guard z v f = ⟨_, a⟩ := dif_pos a
  have back : (fun p : Fin (2 ^ 18) => flow f.1 p) = f.1 := funext fun p => flow_lt _ p.2
  rw [e]
  refine ⟨b, ?_⟩
  rw [guard, c, fit, dif_pos (back.symm ▸ f.2)]
  exact Subtype.ext back
/-- A point and its bytes are read from one cell. -/
def merged : (c : Point Y.G ⊕ Pts Y) → Prog (Other Y ⊕ Pts Y) Pairs' (Close c)
  | .inl z => if h : Coded z then .ask (.inr ⟨z, h⟩) fun p => .ret p.1 else .ask (.inl ⟨z, h⟩) .ret
  | .inr z => .ask (.inr z) fun p => .ret (guard z p.1 p.2)
def swap : (c : Other Y ⊕ Pts Y) → Pairs' c → Pairs' c
  | .inl _, v => v
  | .inr z, p => (got z.1 p.1 (flow p.2.1), guard z p.1 p.2)
def pairLaw : (c : Other Y ⊕ Pts Y) → PMF (Pairs' c) := laws (fun z => Point.law z.1) fun z => (Point.law z.1).bind fun y => (unif (Own z)).map (y, ·)
theorem swap_law (ok : Y.Ok) (c : Other Y ⊕ Pts Y) : (pairLaw c).map (swap c) = pairLaw c := by
  rcases c with c | z
  · exact PMF.map_id _
  obtain ⟨_, _, u⟩ : ∃ (_ : Fintype z.1.Ans) (_ : Nonempty z.1.Ans), Point.law z.1 = unif z.1.Ans := by
    obtain ⟨z, hz⟩ := z
    rcases spot_reads ok (List.length_replicate ..) (own_spot ⟨z, hz⟩) with ⟨⟨_, _, rfl⟩, -⟩ | ⟨c, -⟩
    · exact ⟨inferInstance, inferInstance, rfl⟩
    rcases z with _ | z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact c.elim
    · cases z <;> first | exact c.elim | exact ⟨inferInstance, inferInstance, rfl⟩
    · exact ⟨inferInstance, inferInstance, rfl⟩
  have inv : Involutive (swap (Y := Y) (.inr z)) := fun p => Prod.ext (guard_back ok z ..).1 (guard_back ok z ..).2
  have e : pairLaw (.inr z) = unif (z.1.Ans × Own z) := by
    show PMF.bind _ _ = _
    rw [u, unif_prod]
  rw [e]; exact unif_map_equiv inv.toPerm
def near : Other Y ⊕ Pts Y ⊕ Pts Y → Point Y.G ⊕ Pts Y | .inl z => .inl z.1 | .inr (.inl z) => .inl z.1 | .inr (.inr z) => .inr z
def nearly : (c : Other Y ⊕ Pts Y ⊕ Pts Y) → Close (near c) → Halves c | .inl _, v | .inr (.inl _), v | .inr (.inr _), v => v
theorem near_inj : Injective (near (Y := Y)) := by
  rintro (z | z | z) (z' | z' | z') e <;> simp only [near, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · rw [Subtype.ext e]
  · exact absurd (e ▸ z'.2) z.2
  · exact absurd (e ▸ z.2) z'.2
  · rw [Subtype.ext e]
  · rw [e]
def home (z : Pts Y) : (Point Y.G ⊕ Spot) ⊕ (_ : Place Y) × Tail :=
  (slot z.1).elim (.inl (.inr ((spot [] z.1).getD ([], [])))) fun i => .inr ⟨placeOf i (.inl 0), tail z.1⟩
def far : Other Y ⊕ Pts Y ⊕ Pts Y → (Point Y.G ⊕ Spot) ⊕ (_ : Place Y) × Tail
  | .inl z => .inl (.inl z.1) | .inr (.inl z) => .inl (.inl z.1) | .inr (.inr z) => home z
def block : (c : (Point Y.G ⊕ Spot) ⊕ (_ : Place Y) × Tail) → Far c → Block | .inl (.inl _), _ => 0 | .inl (.inr _), v | .inr _, v => v.1
def asCell (y : Spot) (f : Block) : Cell Y y := if h : Fits Y y f then ⟨f, h⟩ else Classical.ofNonempty
def farly : (c : Other Y ⊕ Pts Y ⊕ Pts Y) → Far (far c) → Halves c
  | .inl _, v | .inr (.inl _), v => v
  | .inr (.inr z), v => asCell _ (block (home z) v)
theorem far_inj (ok : Y.Ok) : Injective (far (Y := Y)) := by
  have off (z : Pts Y) (w) : home z ≠ .inl (.inl w) := by rw [home]; cases slot z.1 <;> nofun
  rintro (z | z | z) (z' | z' | z') e <;> simp only [far, Sum.inl.injEq] at e
  · rw [Subtype.ext e]
  · exact absurd (e ▸ z'.2) z.2
  · exact absurd e.symm (off _ _)
  · exact absurd (e ▸ z.2) z'.2
  · rw [Subtype.ext e]
  · exact absurd e.symm (off _ _)
  · exact absurd e (off _ _)
  · exact absurd e (off _ _)
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 z.2; obtain ⟨y', a'⟩ := Option.isSome_iff_exists.1 z'.2
  rw [home, home, a, a'] at e
  cases n : slot z.1 <;> cases n' : slot z'.1 <;> rw [n, n'] at e <;> simp only [Option.elim, Option.getD_some, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · exact view_inj ok n n' a (e ▸ a')
  · obtain ⟨c, d⟩ := Sigma.mk.inj e
    rcases placeOf_inj ((placeOf_slot n (.inl 1) _).trans c) with rfl | c
    · exact slot_inj ok z.2 z'.2 n n' (eq_of_heq d)
    · exact absurd (congrFun (Sum.inl.inj c) 0) (by decide)
def farLaw : (c : (Point Y.G ⊕ Spot) ⊕ (_ : Place Y) × Tail) → PMF (Far c) := laws (laws Point.law fun y => unif (Cell Y y)) fun _ => unif _
def halfLaw : (c : Other Y ⊕ Pts Y ⊕ Pts Y) → PMF (Halves c) := laws (fun z => Point.law z.1) (laws (fun z => Point.law z.1) fun z => unif (Own z))
theorem far_law (c : Other Y ⊕ Pts Y ⊕ Pts Y) : (farLaw (far c)).map (farly c) = halfLaw c := by
  rcases c with z | z | z
  iterate 2 exact PMF.map_id _
  have one (y y' : Spot) (e : ∀ f, Fits Y y f ↔ Fits Y y' f) : (unif (Cell Y y)).map (fun v => asCell y' v.1) = unif (Cell Y y') := by
    rw [show (fun v : Cell Y y => asCell y' v.1) = Equiv.subtypeEquivRight e from funext fun v => dif_pos ((e _).1 v.2)]; exact unif_map_equiv _
  have (c) (e : c = home z) : (farLaw c).map (fun v => asCell _ (block c v)) = unif (Own z) := by
    rw [home] at e
    cases n : slot z.1 <;> rw [n] at e <;> subst e
    · exact one _ _ fun f => by rw [view_spot z.2 (slot_none n).1 (zeros 64)]
    · exact one _ _ (fits_slot z n)
  exact this _ rfl
instance (c) : Countable (Outer Y c) := by
  rcases c with z | x
  · exact inferInstanceAs (Countable z.Ans)
  · infer_instance
instance (c : Point Y.G ⊕ Pts Y) : Countable (Close c) := by
  rcases c with z | x
  · exact inferInstanceAs (Countable z.Ans)
  · infer_instance
/-- The exchange, for a program Q that calls tables and the bytes of points. -/
theorem exchange (ok : Y.Ok) (Q : Prog (Point Y.G ⊕ Pts Y) Close Prop) :
    letI : ∀ c, MeasurableSpace (Outer Y c) := fun _ => ⊤; letI : ∀ c, MeasurableSpace (Close (Y := Y) c) := fun _ => ⊤
    ∃ P : Prog (Point Y.G ⊕ Spot) (Outer Y) Prop, (∀ u, Common.fixed u P True = mean (unif (Place Y → Part Y)) fun σ => let b := own (fun y => u (.inr y)) fun i => σ (placeOf i (.inl 0))
        Common.fixed (Nilas.Raw.both (whole (fun z => u (.inl z)) b) b) Q True) ∧
      ∫⁻ u, Common.fixed u P True ∂(Measure.infinitePi fun c => (laws Point.law (fun y => unif (Cell Y y)) c : PMF (Outer Y c)).toMeasure) =
      ∫⁻ u, Common.fixed (Nilas.Raw.both (fun z => u (.inl z)) fun z => guard z (u (.inl z.1)) (u (.inr z))) Q True
        ∂Measure.infinitePi fun c => (laws Point.law (fun z => unif (Own z)) c : PMF (Close (Y := Y) c)).toMeasure := by
  let P₁ := (Q.via merged).via fun c => swap c <$> call c
  let P₂ : Prog _ Far Prop := (P₁.via Hop.halved).via fun c => farly c <$> call (far c)
  let P₃ : Prog _ Close Prop := ((Q.via merged).via Hop.halved).via fun c => nearly c <$> call (near c)
  refine ⟨aside (fun _ => unif (Part Y)) (P₂.via Hop.curried), fun u => ?_, ?_⟩
  · rw [← mean_ind_true, aside, Fix.map, mean_map, ← whole_keeps]
    refine mean_congr _ fun σ _ => (mean_ind_true _).trans (congrArg (fun p : PMF Prop => p True) ?_)
    let w : (c : _) → Far (Y := Y) c := fun | .inl c => u c | .inr c => σ c.1 c.2
    let b := own (fun y => u (.inr y)) fun i => σ (placeOf i (.inl 0))
    have hb (z : Pts Y) : asCell _ (block (home z) (w (home z))) = b z := by
      have : block (home z) (w (home z)) = (b z).1 := by
        show _ = cell (fun y => u (.inr y)) (fun i => σ (placeOf i (.inl 0))) z.1
        rw [home, cell]; cases slot z.1 <;> rfl
      rw [this]; exact dif_pos (b z).2
    let cellOf : (c : Other Y ⊕ Pts Y) → Pairs' c | .inl z => u (.inl z.1) | .inr z => (u (.inl z.1), b z)
    rw [fixed_via (w := w) (by rintro (c | c) <;> rfl), fixed_via (w := fun c => farly c (w (far c))) fun _ => rfl,
      fixed_via (w := cellOf) (by
        rintro (z | z)
        · rfl
        · exact congrArg (fun v => PMF.pure (u (.inl z.1), v)) (hb z)),
      fixed_via (w := fun c => swap c (cellOf c)) fun _ => rfl]
    refine fixed_via (fun c => ?_) Q
    rcases c with z | z
    · simp only [merged, Nilas.Raw.both, whole]; split <;> rfl
    · exact congrArg PMF.pure (guard_back ok z ..).2
  · have e (u : (c : _) → Close (Y := Y) c) : Common.fixed (Nilas.Raw.both (fun z => u (.inl z)) fun z => guard z (u (.inl z.1)) (u (.inr z))) Q = Common.fixed u P₃ := by
      let cellOf : (c : Other Y ⊕ Pts Y) → Pairs' c | .inl z => u (.inl z.1) | .inr z => (u (.inl z.1), u (.inr z))
      rw [fixed_via (w := fun c => nearly c (u (near c))) fun _ => rfl, fixed_via (w := cellOf) (by rintro (z | z) <;> rfl)]
      refine (fixed_via (fun c => ?_) Q).symm
      rcases c with z | z
      · simp only [merged, Nilas.Raw.both]; split <;> rfl
      · rfl
    simp only [e]
    rw [← lazy_drawn, ← lazy_drawn, ExpandA.Swap.lazy_aside]
    refine congrArg (fun p : PMF Prop => p True) ?_
    have same (i j : Fintype (Part Y)) : @unif _ i _ = @unif _ j _ := by rw [Subsingleton.elim i j]
    refine (congrArg (fun ν : PMF (Part Y) => lazy (laws (laws Point.law fun y => unif (Cell Y y)) fun _ : Place Y => ν) (P₂.via Hop.curried) fun _ => none) (same _ _)).trans
      ((Hop.tables.2.1 _ _ _ _ _ _ (fun _ (c : Tail) => Cell Y (c.at (zeros 64))) P₂).trans ?_)
    refine (Hop.tables.1 _ _ _ Halves Far halfLaw farLaw far farly _ (far_inj ok) far_law).trans ?_
    refine (Hop.tables.2.2.1 _ _ _ _ _ _ _ _ _ P₁).trans ?_
    refine (Hop.tables.1 _ _ _ Pairs' Pairs' pairLaw pairLaw id swap _ injective_id (swap_law ok)).trans (Eq.symm ?_)
    exact (Hop.tables.1 _ _ _ Halves Close halfLaw _ near nearly _ near_inj (by rintro (z | z | z) <;> exact PMF.map_id _)).trans
      (Hop.tables.2.2.1 _ _ _ _ _ _ _ _ _ _)

end Refine.Freshet.Whole.Raw
