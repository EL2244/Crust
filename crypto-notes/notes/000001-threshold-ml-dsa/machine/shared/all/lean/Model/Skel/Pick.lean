import Model.Skel.ROM
namespace Skel
open Dist Prog

variable {X Y : Type} [DecidableEq X]

/-- Step 3 of Pick (specs/moulin-signing.md, section 6): hash each candidate in turn, return the first value that passes. -/
def pickProg (pass : Y → Bool) : List X → Prog X Y (Option Y)
  | [] => .ret none
  | x :: xs => .ask x (fun y => if pass y then .ret (some y) else pickProg pass xs)

omit [DecidableEq X] in
theorem pickProg_asks (pass : Y → Bool) (pts : List X) :
    Asks (fun x => x ∈ pts) (pickProg pass pts) := by
  induction pts with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simp, fun y => ?_⟩
    show Asks _ (if pass y then _ else _)
    split
    · trivial
    · exact ih.mono (fun z hz => by simp [hz])

omit [DecidableEq X] in
theorem pickProg_budget (pass : Y → Bool) (pts : List X) :
    Budget (fun _ => 1) (pickProg pass pts) pts.length := by
  induction pts with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by simp, fun y => ?_⟩
    show Budget _ (if pass y then _ else _) _
    split
    · trivial
    · simpa using ih

/-- The law of a hash value conditioned on passing the filter. -/
def condPass (uY : List Y) (pass : Y → Bool) : Dist Y := unif (uY.filter pass)

/-- The simulator's Pick, with the challenge `cs` fixed in advance.  A candidate that repeats an
earlier one is skipped.  For a new candidate a uniform value is drawn: if it fails the filter
it is the programmed value (so it is uniform on failing values), and if it passes, the
candidate is programmed to `cs` and the search ends.  Output: found or not, programmed entries. -/
def pickSim (uY : List Y) (pass : Y → Bool) (cs : Y) :
    List X → Table X Y → Dist (Bool × Table X Y)
  | [], loc => Dist.pure (false, loc)
  | x :: xs, loc =>
    match look loc x with
    | some _ => pickSim uY pass cs xs loc
    | none => (unif uY).bind (fun y =>
        if pass y then Dist.pure (true, (x, cs) :: loc) else pickSim uY pass cs xs ((x, y) :: loc))

theorem lsum_filter {ι : Type} (u : List ι) (p : ι → Bool) (f : ι → Rat) :
    lsum (u.filter p) f = lsum u (fun x => if p x then f x else 0) := by
  induction u with
  | nil => rfl
  | cons x u ih => cases h : p x <;> simp [h, ih]

theorem resample (uY : List Y) (pass : Y → Bool) (G H : Y → Rat) :
    (unif uY).E (fun y => if pass y then G y else H y)
      = (unif uY).E (fun y => if pass y then (condPass uY pass).E G else H y) := by
  have split2 : ∀ G : Y → Rat, (unif uY).E (fun y => if pass y then G y else H y)
      = (uY.length : Rat)⁻¹ * lsum (uY.filter pass) G
        + (unif uY).E (fun y => if pass y then 0 else H y) := by
    intro G
    rw [lsum_filter, ← E_unif, ← E_add]
    exact E_congr _ (fun y => by cases pass y <;> simp)
  rw [split2 G, split2 (fun _ => (condPass uY pass).E G), lsum_const, lsum_eq_length_mul_unif]; rfl

theorem pick_law (uY : List Y) (pass : Y → Bool) (hne : uY.filter pass ≠ []) (pts : List X)
    (loc : Table X Y) (hloc : ∀ x y, look loc x = some y → pass y = false)
    (g : Option Y × Table X Y → Rat) :
    ((pickProg pass pts).run (lazy uY) loc).E g
      = (condPass uY pass).E (fun cs => (pickSim uY pass cs pts loc).E
          (fun r => g (if r.1 then some cs else none, r.2))) := by
  induction pts generalizing loc with
  | nil =>
    simp only [pickProg, run, pickSim, E_pure, Bool.false_eq_true, if_false]
    rw [E_const, condPass, mass_unif hne]; simp
  | cons x xs ih =>
    simp only [pickProg, run, E_bind, pickSim]
    cases hx : look loc x with
    | some y =>
      rw [E_lazy_some hx]
      simp only [hloc x y hx]
      exact ih loc hloc
    | none =>
      rw [E_lazy_none hx]
      simp only [E_bind]
      rw [E_comm]
      have l : (unif uY).E (fun y => ((if pass y then Prog.ret (some y) else pickProg pass xs).run
            (lazy uY) ((x, y) :: loc)).E g)
          = (unif uY).E (fun y => if pass y then g (some y, (x, y) :: loc) else
              (condPass uY pass).E (fun cs => (pickSim uY pass cs xs ((x, y) :: loc)).E
                (fun r => g (if r.1 then some cs else none, r.2)))) := by
        apply E_congr; intro y
        cases hy : pass y with
        | true => simp [run]
        | false =>
          simp only [Bool.false_eq_true, if_false]
          apply ih
          intro z y' hz
          by_cases e : x = z
          · simp only [look, e, if_true, Option.some.injEq] at hz; rw [← hz]; exact hy
          · simp only [look, e, if_false] at hz; exact hloc z y' hz
      rw [l, resample]
      apply E_congr; intro y
      cases pass y <;> simp

theorem pickSim_keys (uY : List Y) (pass : Y → Bool) (cs : Y) (P : X → Prop) (pts : List X)
    (hp : ∀ x ∈ pts, P x) (loc : Table X Y) (hl : ∀ e ∈ loc, P e.1) {r : Bool × Table X Y}
    (h : (pickSim uY pass cs pts loc).Supp r) : ∀ e ∈ r.2, P e.1 := by
  induction pts generalizing loc with
  | nil => rw [supp_pure h]; exact hl
  | cons x xs ih =>
    have hx := hp x (by simp)
    have hxs : ∀ z ∈ xs, P z := fun z hz => hp z (by simp [hz])
    have hl' : ∀ y, ∀ e ∈ (x, y) :: loc, P e.1 := fun y e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hx
      · exact hl e he
    simp only [pickSim] at h
    split at h
    · exact ih hxs loc hl h
    · obtain ⟨y, _, h⟩ := supp_bind h
      split at h
      · rw [supp_pure h]; exact hl' cs
      · exact ih hxs _ (hl' y) h

end Skel
