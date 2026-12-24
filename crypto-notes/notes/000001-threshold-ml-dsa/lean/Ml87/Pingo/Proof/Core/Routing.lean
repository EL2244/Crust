import Ml87.Pingo.Proof.Core.Hosts
import Ml87.Glaze.Common.Tools.Law
-- A copy of `Ml87.Glaze.JointTest.Proof.Routing` with the bits of a cell free.
/-! # The game's dispatch of calls is a router over units -/
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Ml87.Pingo.Test _root_.JointTest.Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} (N : Counts)
/-- The state of the game, read as the states of the units. -/
def units {σ : Type} (s : (ℕ → Option σ) × ℕ) : ℕ × (Fin N.a → Option σ) := (s.2, fun i => s.1 i)
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (abs : σ → τ) (Inv : σ → Prop) (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    rw [lawWith, lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (keep x s hs r hr)
section Route
variable {σ τ Q : Type} {R : Q → Type} {F : Type → Type} {seen : σ → T.Seen} {new : T.Team → σ} {no : (x : T.Act) → F x.Reply}
  {run : (x : T.Act) → σ → Prog Q R (F x.Reply × σ)} {h : (y : Q) → τ → PMF (R y × τ)} {a : ℕ} {x : T.Act}
  {s : (ℕ → Option σ) × ℕ} {t : τ}
variable {N}
theorem route_some {z : σ} (e : s.1 a = some z) : T.route N seen new no run a x s =
    if (seen z).Allows x ∧ (x.isRelease → s.2 < N.s) then
      (fun r => (r.1, update s.1 a (some r.2), s.2 + x.isRelease.toNat)) <$> run x z else pure (no _, s) := by
  unfold route; rw [e]
theorem route_none (e : s.1 a = none) : T.route N seen new no run a x s =
    pure (no _, if a < N.a then update s.1 a (match x with | .start A => some (new A) | _ => none) else s.1, s.2) := by
  have u : update s.1 a none = s.1 := by rw [← e, update_eq_self]
  unfold route; rw [e]; cases x <;> simp only [u, ite_self]
/-- What one call does to the slots. -/
theorem mem_route {r} (hr : r ∈ (lawWith h (T.route N seen new no run a x s) t).support) :
    (r.1.2.1 = s.1 ∧ r.2 = t) ∨ (a < N.a ∧ s.1 a = none ∧ r.2 = t ∧ ∃ A, r.1.2.1 = update s.1 a (some (new A))) ∨
    ∃ z, s.1 a = some z ∧ (seen z).Allows x ∧ ∃ r' ∈ (lawWith h (run x z) t).support,
      r.1.2.1 = update s.1 a (some r'.1.2) ∧ r.2 = r'.2 := by
  cases e : s.1 a with
  | none =>
    have u : update s.1 a none = s.1 := by rw [← e, update_eq_self]
    rw [route_none e, mem_lawWith_pure] at hr
    subst hr
    by_cases l : a < N.a
    · cases x
      case start A => exact .inr (.inl ⟨l, rfl, rfl, A, if_pos l⟩)
      all_goals exact .inl ⟨(if_pos l).trans u, rfl⟩
    · exact .inl ⟨if_neg l, rfl⟩
  | some z =>
    rw [route_some e] at hr
    split_ifs at hr with c
    · obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hr
      exact .inr (.inr ⟨z, rfl, c.1, r', hr', rfl, rfl⟩)
    · rw [mem_lawWith_pure.1 hr]; exact .inl ⟨rfl, rfl⟩
theorem update_units (l : a < N.a) (f : ℕ → Option σ) (v : Option σ) :
    (fun i : Fin N.a => update f a v i) = @update _ _ (fun _ _ => propDecidable _) (fun i : Fin N.a => f i) ⟨a, l⟩ v := by
  funext i
  by_cases e : i = ⟨a, l⟩
  · subst e; simp
  · simp [update, e, show i.val ≠ a from fun c => e (Fin.ext c)]
theorem not_released (x : T.Act) : ¬ x.Released x.noShow := by cases x <;> simp [Act.Released, Act.noShow, Act.refuse]
theorem route_eq (p : Public) (out : F x.Reply → τ → x.Shows) {H : (x : T.Act) → σ → PMF (x.Shows × σ)}
    (low : N.a ≤ a → s.1 a = none) (refuse : out (no x) t = x.noShow)
    (step : ∀ z, s.1 a = some z → (seen z).Allows x → (lawWith h (run x z) t).map (fun r => (out r.1.1 r.2, r.1.2)) = H x z)
    (rel : ∀ z, ∀ r ∈ (H x z).support, x.isRelease → x.Released r.1) :
    (lawWith h (T.route N seen new no run a x s) t).map (fun r => (out r.1.1 r.2, units N r.1.2)) =
      routed (σ := fun _ => Option σ) (V := fun _ => Act.Shows) (T.router N p) (fun _ => T.unit seen new Act.noShow H)
        (.inr (a, x)) (units N s) := by
  have rel' (r) : x.Released r → x.isRelease := by cases x <;> simp [Act.Released, Act.isRelease]
  rw [routed, router]
  split_ifs with c
  · rw [Common.lawWith_map, Common.lawWith_call, PMF.map_comp, Ladder.joint, PMF.monad_map_eq_map, PMF.map_comp]
    cases e : s.1 a with
    | none =>
      rw [route_none e, if_pos c.1, Common.lawWith_pure, PMF.pure_map]
      simp only [units, e, unit, update_units c.1]
      refine Eq.trans ?_ (PMF.pure_map ..).symm
      simp only [comp, refuse, if_neg (not_released x)]
      cases x <;> rfl
    | some z =>
      rw [route_some e]
      simp only [units, e, unit]
      by_cases ok : (seen z).Allows x
      · rw [if_pos ⟨ok, c.2⟩, if_pos ok, Common.lawWith_map, PMF.map_comp, PMF.map_comp, ← step z e ok, PMF.map_comp]
        refine bind_congr_support _ fun r hr => ?_
        have := rel z _ (step z e ok ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
        simp only [comp, update_units c.1]
        by_cases i : x.isRelease
        · simp only [i, this i, if_true, Bool.toNat_true]
        · simp only [i, if_neg (mt (rel' _) i), Bool.toNat_false, add_zero]
      · rw [if_neg fun c => ok c.1, if_neg ok, Common.lawWith_pure, PMF.pure_map]
        refine Eq.trans ?_ (PMF.pure_map ..).symm
        simp only [comp, refuse, if_neg (not_released x), ← e]
        exact congrArg (fun f => PMF.pure (x.noShow, s.2, f)) 
          (@update_eq_self _ _ (fun _ _ => propDecidable _) (⟨a, c.1⟩ : Fin N.a) fun i => s.1 i).symm
  · rw [Common.lawWith_pure, PMF.pure_map]
    cases e : s.1 a with
    | none =>
      rw [route_none e, Common.lawWith_pure, PMF.pure_map, refuse]
      split_ifs with l
      · have : x.isRelease := by by_contra i; exact c ⟨l, fun j => absurd j i⟩
        cases x <;> simp only [Act.isRelease, Bool.false_eq_true] at this
        rw [← e, update_eq_self]
      · rfl
    | some z =>
      have l : a < N.a := by by_contra l; rw [low (not_lt.1 l)] at e; cases e
      rw [route_some e, if_neg fun d => c ⟨l, d.2⟩, Common.lawWith_pure, PMF.pure_map, refuse]
end Route
theorem unit_map {σ : Type} {F F' : T.Act → Type} (seen : σ → T.Seen) (new : T.Team → σ) (no : (x : T.Act) → F x)
    (run : (x : T.Act) → σ → PMF (F x × σ)) (f : (x : T.Act) → F x → F' x) (x : T.Act) (s : Option σ) :
    (T.unit seen new no run x s).map (fun r => (f x r.1, r.2)) =
      T.unit seen new (fun x => f x (no x)) (fun x z => (run x z).map fun r => (f x r.1, r.2)) x s := by
  cases s with
  | none => exact PMF.pure_map ..
  | some z =>
    simp only [unit]
    split_ifs
    · rw [PMF.map_comp, PMF.map_comp]; rfl
    · exact PMF.pure_map ..
/-- The router forwards at most `N.s` releases. -/
theorem router_charges {α : Type} (p : Public) (D : Prog T.Call (fun x => T.Reply x × Writes) α) (m : ℕ) :
    Charges (fun (y : Σ _ : Fin N.a, T.Act) (r : y.2.Full) => y.2.Released r.1)
      (D.serve (fun x r => (T.router N p x r).via fun y => Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, T.Act => y.2.Full) y) m)
      (N.s - m) := by
  induction D generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b m
  | ask x k ih =>
    rcases x with x | ⟨a, x⟩
    · exact ih _ m
    · rw [Prog.serve, router]
      split_ifs with c
      · intro r
        have h := ih r.1 (if x.Released r.1 then m + 1 else m)
        by_cases e : x.Released r.1
        · have : x.isRelease := by cases x <;> simp_all [Act.Released, Act.isRelease]
          have := c.2 this
          rw [if_pos e]
          exact ⟨by omega, cast (congrArg _ (by rw [if_pos e, Nat.sub_sub])) h⟩
        · rw [if_neg e]
          exact cast (congrArg _ (by rw [if_neg e])) h
      · exact ih _ m
end Ml87.Pingo.Proof
