import GyreHelped.Engine.Proof.Carry.Link
import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Shape
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.Key.Counts
/-! # What the helpers keep of a key, on any table

Key generation commutes with linear maps of held values. Read through the map to no values, every helper's plan on every table is
one plan (`keySkel`), so the kind of node at which a helper stands after a view, and the public part `(ρ, t)` of what it keeps, do
not depend on the table. A holder stores a key only after every honest helper has made the last echo of key generation. So once a
label of a run is taken, every honest helper keeps its part of that run's key on any table, and what the helpers hold of each
holder's key stays as the state grows (`heldKey_stable`, `namedK_stable`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField}

/-! ## The plan with no values -/

section Skeleton
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- A helper's plan of key generation with no values. -/
def keySkel (p : Setup) : Plan 1 PUnit (Key.Held PUnit p.N L.ℓ sl.d) :=
  .deal 0 0 <| Key.plan sl p.N p.M p.h p.levels expandA 0 ⟨0, 0, 0, 0⟩ 0 0 0 0
/-- Each helper's plan of key generation, on any table, read through the map to no values, is the plan with no values. -/
theorem keyAt_skel (ω : Table p L) {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j) (V : List (Input 1)) :
    (x.keyAt expandA sl ω V).map (0 : Fq →ₗ[Fq] PUnit) (Key.Held.map (0 : Fq →ₗ[Fq] PUnit)) = (keySkel expandA sl p).run V := by
  rw [Proc.keyAt, ← Plan.run_map]
  refine congrArg (fun c => Plan.run c V) ?_
  unfold Proc.keyPlan keySkel
  rw [hx]
  dsimp only
  rw [Plan.map, Key.natural.2.2 Check.natural, LinearMap.zero_comp]
  rfl

theorem thru_bind {κ : ℕ} {S α β : Type} {T : Plan κ S β → Prop} (c : Plan κ S α) {k : α → Plan κ S β}
    (hk : ∀ a, Shape.Thru T (k a)) : Shape.Thru T (c.bind k) := by
  induction c with
  | deal r n k' ih => exact .deal ih
  | «show» v k' ih => exact .shows ih
  | echo k' ih => exact .echo ih
  | take k' ih => exact .take ih
  | list v k' ih => exact .list ih
  | coin t k' ih => exact .coin ih
  | sealed v k' ih =>
    exact .step id fun e => by
      cases e <;> simp only [Plan.bind, Plan.after] <;> first | exact .stop | (split_ifs; exacts [ih _, .stop])
  | pass a => exact hk a
  | stop => exact .stop
theorem thru_sealed {κ : ℕ} {S α : Type} {T : Plan κ S α → Prop} {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α}
    (h : ∀ ps, Shape.Thru T (k ps)) : Shape.Thru T (.sealed v k) :=
  .step id fun e => by cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
/-- Key generation passes only through its last echo. -/
theorem thru_keySkel (p : Setup) : Shape.Thru (fun c => ∃ o, c = .echo (.pass o)) (keySkel expandA sl p) := by
  unfold keySkel Key.plan
  refine .deal <| .take <| thru_bind _ fun o => ?_
  cases o with
  | none => exact .stop
  | some o =>
    unfold Key.rest Key.formPlan
    refine .list fun _ => .coin fun δ => .echo <| .list fun ps => ?_
    split_ifs
    · refine thru_sealed fun pr => ?_
      split_ifs
      · exact thru_sealed fun pt => thru_bind _ fun _ => .here ⟨_, rfl⟩
      · exact .stop
    · exact .stop
theorem keySkel_pass {W : List (Input 1)} {a : Key.Held PUnit p.N L.ℓ sl.d} (h : (keySkel expandA sl p).run W = .pass a) :
    ∃ W₀ o, W = W₀ ++ [.echoed] ∧ (keySkel expandA sl p).run W₀ = .echo (.pass o) := by
  obtain ⟨V₁, V₂, rfl, o, ho⟩ := (thru_keySkel expandA sl p).split h
  rw [Shape.run_append, ho] at h
  refine ⟨V₁, o, ?_, ho⟩
  cases V₂ with
  | nil => cases h
  | cons e V₃ =>
    cases e with
    | echoed => rw [(Shape.run_pass (a := o) h).1]
    | _ => exact absurd ((Shape.run_stop V₃).symm.trans h) (by simp)
/-- A helper at the last echo of the plan with no values is at its own last echo, on any table. -/
theorem keyAt_last (ω : Table p L) {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j) {W : List (Input 1)}
    {o : Key.Held PUnit p.N L.ℓ sl.d} (h : (keySkel expandA sl p).run W = .echo (.pass o)) :
    ∃ o', x.keyAt expandA sl ω W = .echo (.pass o') := by
  obtain ⟨k₀, e, hk⟩ := Plan.map_eq_echo ((keyAt_skel expandA sl ω hx W).trans h)
  obtain ⟨o', rfl, -⟩ := Plan.map_eq_pass hk.symm
  exact ⟨o', e⟩

/-- The public part of what a helper keeps of a key, once it has passed, is the same on every table. -/
theorem helperKey_pub (ω ω' : Table p L) (s : State p L) (j : Fin p.M) (r : Run p) :
    (helperKey expandA sl ω s j r).map (fun o => (o.rho, o.t)) = (helperKey expandA sl ω' s j r).map (fun o => (o.rho, o.t)) := by
  have key : ∀ ω : Table p L, (helperKey expandA sl ω s j r).map (fun o => (o.rho, o.t)) =
      (s.keyProc (.inl j) r).bind fun x => x.view.inits.findSome? fun W =>
        match (keySkel expandA sl p).run W with | .pass o => some (o.rho, o.t) | _ => none := by
    intro ω
    unfold helperKey
    rw [Option.map_bind]
    refine Option.bind_congr fun x hx => ?_
    simp only [Function.comp, firstPass, List.map_findSome?]
    refine findSome_congr fun W _ => ?_
    rw [← keyAt_skel expandA sl ω (keyProc_mem hx).2.1 W]
    dsimp only [Function.comp]
    cases x.keyAt expandA sl ω W <;> rfl
  rw [key, key]
end Skeleton

/-! ## Once a label is taken -/

section Taken
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω₁ : Table p L} {s s' : State p L}
theorem lastOut_isSome {κ : ℕ} {α : Type} {f : List (Input κ) → Plan κ Fq α} {W V : List (Input κ)} {o : α} (hW : W <+: V)
    (h : f W = .echo (.pass o)) : (lastOut f V).isSome := by
  unfold lastOut
  rw [List.findSome?_isSome_iff]
  exact ⟨W, (List.mem_inits _ _).2 hW, by rw [h]; rfl⟩
/-- Once a holder keeps a key of a run, every honest helper has made the last echo of that run's key generation, so it keeps its
part of the key on any table. -/
theorem helperHeld_of_holderKey (hr : Reached H expandA sl ω₁ s) {i : Fin p.N} {r : Run p}
    (hk : (holderKey expandA sl ω₁ s i r).isSome) (ω : Table p L) {b : Fin p.M} (hb : b ∉ p.Ch) :
    (helperHeld expandA sl ω s b r).isSome := by
  have basic := hr.basic
  have fin : ∀ (W : List (Input 1)) (o : Key.Held PUnit p.N L.ℓ sl.d), (keySkel expandA sl p).run W = .echo (.pass o) →
      (∃ y ∈ s.keyProc (.inl b) r, W <+: y.view) → (helperHeld expandA sl ω s b r).isSome := by
    rintro W o ho ⟨y, hy, hW⟩
    obtain ⟨o', e⟩ := keyAt_last expandA sl ω (keyProc_mem hy).2.1 ho
    unfold helperHeld
    rw [Option.mem_def.1 hy]
    exact lastOut_isSome hW e
  unfold holderKey at hk
  dsimp only at hk
  split_ifs at hk with hA hi
  · rw [Option.isSome_map] at hk
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨W, hW, ho⟩ := List.exists_of_findSome?_eq_some ho
    have hp : x.keyAt expandA sl ω₁ W = .pass o := by
      revert ho
      cases x.keyAt expandA sl ω₁ W <;> simp
    have e := keyAt_skel expandA sl ω₁ (keyProc_mem hx).2.1 W
    rw [hp] at e
    obtain ⟨W₀, o₀, rfl, h₀⟩ := keySkel_pass expandA sl e.symm
    obtain ⟨y, hy, hWy, -⟩ := (basic.said _ _ (basic.keyEchoed r _ x W₀ hx ((List.mem_inits _ _).1 hW) b hb)).2
    exact fin W₀ o₀ h₀ ⟨y, hy, hWy⟩
  · simp at hk
  · cases hy : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) with
    | none => rw [hy] at hk; simp at hk
    | some y =>
      obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
      obtain ⟨z, hz, hW, o, ho⟩ := (basic.said _ _ (basic.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) b hb)).2
      have e := keyAt_skel expandA sl ω₁ (keyProc_mem hz).2.1 y.2.2.view
      rw [ho] at e
      exact fin _ _ e.symm ⟨z, hz, hW⟩
/-- Once a label of a run is taken, what each honest helper keeps of the run's key, on any table, stays as the state grows. -/
theorem helperHeld_taken (hr : Reached H expandA sl ω₁ s) (e : Extends s s') {r : Run p} (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r)
    (ω : Table p L) {b : Fin p.M} (hb : b ∉ p.Ch) : helperHeld expandA sl ω s' b r = helperHeld expandA sl ω s b r := by
  obtain ⟨y, hy, rfl⟩ := ht
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
    (helperHeld_of_holderKey hr (hr.core.takes y.1 y.2.1 y.2.2 hy).2.2 ω hb)
  rw [ho, helperHeld_stable expandA sl ω e (fun x hx => (hr.core.key x hx).counted) ho]
/-- Once a label of a run is taken, what the helpers hold of each holder's key in that run, on any table, stays. -/
theorem heldKey_stable (hr : Reached H expandA sl ω₁ s) (e : Extends s s') {r : Run p} (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r)
    (ω : Table p L) : heldKey expandA sl ω s' r = heldKey expandA sl ω s r := by
  funext l i pt
  unfold heldKey through
  exact sum_congr rfl fun b hb => by dsimp only; rw [helperHeld_taken hr e ht ω (mem_J_honest hb)]
/-- Once a label of a run is taken, the keys that the simulator names in that run stay as the state grows. -/
theorem namedK_stable {n : ℕ} (x : Draws p L n) (hr : Reached H expandA sl ω₁ s) (e : Extends s s') {r : Run p}
    (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r) : namedK expandA sl x s' r = namedK expandA sl x s r := by
  unfold namedK
  rw [heldKey_stable hr e ht]
end Taken
end GyreHelped.Engine
