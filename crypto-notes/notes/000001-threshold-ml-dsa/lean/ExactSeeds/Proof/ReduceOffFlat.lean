import ExactSeeds.Proof.ReduceOffMask
/-! # With masks drawn at their read, Shift is uniform -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

section Out
variable {Z α : Type} {V : Z → Type} {K : Z → Prop} (ν : (z : Z) → PMF (V z))
theorem Once.via_out {p : Prog Z V α} {post : α → Set Z} (h : Once K p ∅ post) : p.via (drawn ν K) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    by_cases e : K z
    · exact ((if_pos e).mp h).1.elim
    · have h' := (if_neg e).mp h
      simp only [Prog.via, drawn, if_neg e]
      exact congrArg _ (funext fun v => ih v (h' v))
/-- A program that reads no cell of the class stays as it is. -/
theorem Takes.via_out {p : Prog Z V α} (h : Takes K p ∅) : p.via (drawn ν K) = p := (h ∅ subset_rfl).via_out ν
end Out

/-- Draws in place of the reads of masks. -/
abbrev noMask (X : Ctx) := drawn (Cell.law (X := X)) Cell.IsMask
theorem draws_maskT (x : Name) (P : Part) :
    Draws ((maskT x P).via (noMask X)) (severalP (X.Γ.σ.count P) (unif Fp) 0) := by
  rw [maskT, via_readMany, severalP_eq]
  refine Draws.readMany (l := fun _ => unif Fp) (fun j => ?_) 0
  rw [via_call, noMask, drawn, if_pos (show Cell.IsMask (X := X) (.mask x P j) from trivial)]
  exact Draws.sample _
/-- The distribution of `uniformSlots`. -/
def slotsP (σ : Slots) (sel : Part → Prop) : PMF (PerSlot Fp) :=
  (severalP σ.low.slots (unif Fp) 0).bind fun l => (severalP σ.kept.slots (unif Fp) 0).bind fun k =>
    (severalP σ.fresh.slots (unif Fp) 0).bind fun f =>
      .pure fun P => if sel P then (match P with | .low => l | .kept => k | .fresh => f) else 0
theorem draws_uniformSlots {Q : Type} {R : Q → Type} (σ : Slots) (sel : Part → Prop) :
    Draws (uniformSlots σ sel : Prog Q R _) (slotsP σ sel) :=
  (draws_several _ _ _).bind fun _ => (draws_several _ _ _).bind fun _ => (draws_several _ _ _).bind fun _ => Draws.pure _
theorem draws_masksT (b : ℕ) (r : BatchReq X.Γ.N) :
    Draws ((masksT b r).via (noMask X)) (LowerBounds.Exact.law (masks X.Γ.σ r)) := by
  let sel (i : ℕ) : Part → Prop := fun | .low => i < r.attempts.length | .kept => i < r.kept | .fresh => i < r.fresh
  have e : LowerBounds.Exact.law (masks X.Γ.σ r) =
      (each (max r.attempts.length (max r.kept r.fresh)) fun i => slotsP X.Γ.σ (sel i)).map (pad 0) :=
    (Draws.readMany (p := fun i => uniformSlots X.Γ.σ (sel i)) (fun i => draws_uniformSlots _ _) 0).law
  rw [e, masksT, via_readMany]
  refine Draws.readMany (l := fun i => slotsP X.Γ.σ (sel i)) (fun i => ?_) 0
  simp only [via_bind, via_pure]
  refine (draws_maskT _ .low).bind fun l => (draws_maskT _ .kept).bind fun k => (draws_maskT _ .fresh).bind fun f => ?_
  refine (Draws.pure _).of_eq (congrArg _ (funext fun P => ?_))
  cases P <;> simp only [sel]
/-- Uniform masks plus offsets are uniform values on the slots of the side. -/
theorem draws_side (L : Ledger X) (a : Name) (side : Bool) (o : PerSlot Fp) :
    Draws ((sideT L a side).via (noMask X) >>= fun ζ => pure (onSlots X.Γ.σ side fun P j => ζ P j + o P j))
      (slotsP X.Γ.σ (OnSide side)) := by
  cases side with
  | false =>
    simp only [sideT, via_map, bind_map_left]
    refine ((draws_maskT a .low).bind fun l => Draws.pure _).of_eq ?_
    rw [slotsP]
    conv_rhs => rw [← several_shift _ (o .low), PMF.bind_map]
    refine congrArg _ (funext fun l => ?_)
    simp only [Function.comp, OnSide, iff_true]
    have e (k f : ℕ → Fp) (l' : ℕ → Fp) : (fun P : Part => if P = .low then (match P with | .low => l' | .kept => k | .fresh => f)
        else 0) = fun P => if P = .low then l' else 0 := funext fun P => by cases P <;> simp
    simp only [e, PMF.bind_const]
    refine congrArg _ (funext fun P => funext fun j => ?_)
    cases P <;> simp [onSlots, OnSide, Slots.count]
  | true =>
    simp only [sideT, via_bind, via_pure, bind_assoc, pure_bind]
    refine ((draws_maskT _ .kept).bind fun k => (draws_maskT _ .fresh).bind fun f => Draws.pure _).of_eq ?_
    have e (l k f : ℕ → Fp) : (fun P : Part => if OnSide true P then (match P with | .low => l | .kept => k | .fresh => f)
        else 0) = fun | .low => 0 | .kept => k | .fresh => f := funext fun P => by cases P <;> simp [OnSide]
    simp only [slotsP, e, PMF.bind_const]
    conv_rhs => rw [← several_shift _ (o .kept), PMF.bind_map]
    refine congrArg _ (funext fun k => ?_)
    rw [Function.comp]
    conv_rhs => rw [← several_shift _ (o .fresh), PMF.bind_map]
    refine congrArg _ (funext fun f => congrArg _ (funext fun P => funext fun j => ?_))
    cases P <;> simp [onSlots, OnSide, Slots.count]

/-- The answers with no cells for masks. -/
def flat : (x : VCall X) → Ledger X → Nonces → Taped X (x.Ans × Nonces)
  | .spoil b r, L, y => (L.batch b).elim (pure (none, y)) fun e => do
      let made ← madeT b r y
      let ω ← cell (.coins b e.2.1 made)
      pure (some (made, ← sample (LowerBounds.Exact.law (masks X.Γ.σ r)), ω), y)
  | .shift _ side _ _, _, y => (·, y) <$> sample (slotsP X.Γ.σ (OnSide side))
  | x, L, y => lazily x L y
theorem twin_flat (x : VCall X) (L : Ledger X) (y : Nonces) :
    Twin Cell.law ((lazily x L y).via (noMask X)) (flat x L y) := by
  have out (t : Takes Cell.IsMask (lazily x L y) ∅) : Twin Cell.law ((lazily x L y).via (noMask X)) (lazily x L y) := by
    rw [t.via_out]; exact Twin.refl _
  cases x with
  | go b r z named => exact out ((mask_noncesT L y b r).map _)
  | settle a msg => exact Twin.refl _
  | mark a side w' c v => exact Twin.refl _
  | release a c => exact Twin.refl _
  | low a g w' c P =>
    refine out ((Takes.each_out fun k => ?_).map _)
    split_ifs
    · exact Takes.call_out id _
    · exact Takes.pure _ _
  | spoil b r =>
    simp only [lazily, flat]
    cases L.batch b with
    | none => exact Twin.refl _
    | some e =>
      simp only [Option.elim, via_bind, via_pure, (mask_madeT y b r).via_out]
      refine (Twin.refl _).bind fun m => ?_
      rw [(Takes.call_out (K := Cell.IsMask) (z := .coins b e.2.1 m) id ∅).via_out]
      exact (Twin.refl _).bind fun ω => Twin.of_same (Prog.Same.left (draws_masksT b r) _)
  | shift a side c δ =>
    simp only [lazily, flat, via_bind, via_pure, (mask_allPlacesT L y a).via_out]
    refine ((Twin.refl _).bind fun p => Twin.of_same ?_).trans (Twin.skip _ _)
    have := Prog.Same.map (draws_side L a side (X.offsets (y a) c δ p)) (·, y)
    simpa only [map_bind, map_pure] using this
/-- A batch need not fill its cells ahead. -/
theorem twin_ahead (x : VCall X) (L : Ledger X) (y : Nonces) : Twin Cell.law (ahead x L y) (lazily x L y) := by
  cases x with
  | go b r z named =>
    simp only [ahead]
    refine (Twin.skip _ _).trans ((Twin.skip _ _).trans ((Twin.skip _ _).trans ?_))
    conv_rhs => rw [← bind_pure (lazily (.go b r z named) L y)]
    refine (Twin.refl _).bind fun out => ?_
    exact ((Twin.refl _).bind fun m => (Twin.skip _ _).trans (Twin.skip _ _)).trans (Twin.skip _ _)
  | _ => exact Twin.refl _
end ExactSeeds.Proof.Reduce
