import GyreHelped.Links.Proof.Places.Twin
/-! # What a party computes on its own table does not change when its streams are cut -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField}

theorem twin_link {k : ℕ} (x : Links.Proc p L k) : Twin (.inr ()) x.table x.core (cutLink x).table (cutLink x).core := by
  refine ⟨rfl, rfl, rfl, rfl, fun j a b i hi => ?_⟩
  show _ = (if b = x.core.party ∧ a.Bad then (x.core.takeNamed.map (cutNamed p)).getD j (fun _ _ => 0) a
    else if a = x.core.party ∧ b.Bad then (x.core.dealNamed.map (cutNamed p)).getD j (fun _ _ => 0) b
    else (cutLink x).table.streams x.core.run (.inr ()) j a b) i
  unfold Engine.Proc.stream
  split_ifs
  · exact (getD_cut _ j a hi).symm
  · exact (getD_cut _ j b hi).symm
  · unfold Table.streams
    split
    · show (if a = x.core.party then (x.core.dealNamed.getD j 0) b i else if b = x.core.party then (x.core.takeNamed.getD j 0) a i else 0) =
        if a = x.core.party then ((x.core.dealNamed.map (cutNamed p)).getD j 0) b i
        else if b = x.core.party then ((x.core.takeNamed.map (cutNamed p)).getD j 0) a i else 0
      split_ifs
      exacts [(getD_cut _ j b hi).symm, (getD_cut _ j a hi).symm, rfl]
    · rfl
variable (E : Rho → Mat) (sl : Key.Slots L)
theorem dealt_link {k : ℕ} (x : Links.Proc p L k) :
    dealtValues sl x.table x.core.run = dealtValues sl (cutLink x).table (cutLink x).core.run := rfl
theorem signAt_cut (x : Links.Proc p L p.κ) (V) : (cutLink x).signAt E V = x.signAt E V := by
  unfold Links.Proc.signAt
  show (match x.core.party with
    | .inl j => (signOn (pubAt j) x.core.task (E x.core.pk.1) ((cutLink x).held V 0).1 ((cutLink x).held V 1).1).run V
    | .inr _ => .stop) = _
  cases x.core.party with
  | inl j => exact congrArg (Plan.run · V) ((twin_link x).signOn _ _ _ V).symm
  | inr => rfl
theorem keyProc_cut (s : State p L) (a r) : (cutParties s).keyProc a r = (s.keyProc a r).map cutLink := by
  unfold State.keyProc cutParties
  rw [List.find?_map]
  rfl
theorem keyOf_cut (s : State p L) (r) : (cutParties s).keyOf E r = s.keyOf E r := by
  have e (j : Fin p.M) : (((cutParties s).keyProc (.inl j) r).bind fun x =>
      (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join) = (s.keyProc (.inl j) r).bind fun x =>
        (lastOut (fun W => (keyBatch1 x.table x.core j W).run (W.drop 2)) x.core.view).join := by
    rw [keyProc_cut, Option.bind_map]
    exact Option.bind_congr fun x _ => by simp only [Function.comp, ← (twin_link x).keyBatch1]; rfl
  unfold State.keyOf
  simp only [e]
theorem firstPass_pair {α β : Type} (g : α → β) (kid : Option Digest) {f f' : List (Input 1) → Plan 1 Fq α} (V : List (Input 1))
    (e : ∀ W, (f W).map id g = (f' W).map id g) : (kid.bind fun k => (firstPass f' V).map (k, ·)).map (Prod.map id g) =
      (kid.bind fun k => (firstPass f V).map (k, ·)).map (Prod.map id g) := by
  have h : (firstPass f' V).map g = (firstPass f V).map g := by simp only [firstPass_map, e]
  cases kid with
  | none => rfl
  | some k =>
    generalize firstPass f' V = o' at h ⊢
    generalize firstPass f V = o at h ⊢
    cases o <;> cases o' <;> simp_all
variable (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem keyAt_cut (x : Links.Proc p L 1) (V) : (x.keyAt E sl V).map id trim = ((cutLink x).keyAt E sl V).map id trim :=
  (twin_link x).keyAt sl hp hs (dealt_link sl x) E V
theorem helperKey_cut (s : State p L) (j r) :
    ((cutParties s).helperKey E sl j r).map (Prod.map id trim) = (s.helperKey E sl j r).map (Prod.map id trim) := by
  unfold State.helperKey
  rw [keyProc_cut]
  cases s.keyProc (.inl j) r with
  | none => rfl
  | some x =>
    rw [Option.map_some, Option.bind_some, Option.bind_some]
    exact firstPass_pair trim x.kid x.core.view (keyAt_cut E sl hp hs x)
/-- A reading of a helper's key that ignores the high levels. -/
theorem helperKey_read {β : Type} (s : State p L) (j r) (f : Digest × KeyOut p L sl → β) (hf : ∀ y, f (y.1, trim y.2) = f y) :
    ((cutParties s).helperKey E sl j r).map f = (s.helperKey E sl j r).map f := by
  have : ∀ u : Option (Digest × KeyOut p L sl), u.map f = (u.map (Prod.map id trim)).map f := fun u => by
    cases u with
    | none => rfl
    | some y => exact congrArg some (hf y).symm
  rw [this, helperKey_cut E sl hp hs, ← this]
theorem holderKey_cut (s : State p L) (i r) : (cutParties s).holderKey E sl i r = s.holderKey E sl i r := by
  unfold State.holderKey
  split_ifs
  · exact helperKey_read E sl hp hs s _ r _ fun _ => rfl
  · rfl
  · rfl
end GyreHelped.Links.Places
