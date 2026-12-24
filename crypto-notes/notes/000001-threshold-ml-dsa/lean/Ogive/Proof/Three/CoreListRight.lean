import Ogive.Proof.Three.CoreListVerdict
/-! # The opening of a list in the core, with the shifts drawn first -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} (g : Table Γ) (A : Mat) (x : Pair) (β : Books Γ) (mu : Bytes)

abbrev Shift := Option (Vec 5 ℤ)
/-- The pick for the sum v and the shift u. -/
def pickAt (t v : Vec 6 Fq) (u : Shift) : Option Pick := u.bind fun u => eval (gB g) (Γ.ρ.steer .three (call : Bytes → P Out) A t mu v u)
theorem steer_eq (w : Written Γ) (t v u) : eval (seenPub g w) (Γ.ρ.steer .three fips A t mu v u) = eval (gB g) (Γ.ρ.steer .three (call : Bytes → P Out) A t mu v u) := by
  simp only [Row.steer, Row.pickOn, eval_bind, eval_each, eval_map, eval_fips, eval_call, eval_pure]; rfl
/-- The stage after a place. -/
def nextStage (y : Fin 3 → Pair) : Option Pick → Bool → Core.Stage | some p, true => .passed ((∑ c, y c).1 + scale p.c x.1) | _, _ => .done
def placeWith (u : Shift) (n : ℕ) (σ : CoreState Γ) : PMF ((Shift × Bool) × CoreState Γ) := match σ.key, σ.attempts[n]? with
  | some r, some (k, kn, .complete y v) => if mu.length = 64 then
      let p := pickAt g A mu (Core.vector (M := model Γ) A x r) v u
      (p.elim (pure false) fun p => (sampled Γ).verdict A r x k kn p.c y).map fun b =>
        ((u, b), { σ with attempts := σ.attempts.set n (k, kn, nextStage x y p b), placed := mu :: σ.placed })
    else PMF.pure ((none, false), σ)
  | _, _ => PMF.pure ((none, false), σ)
theorem rsem_place (n : ℕ) (σ : CoreState Γ) : rsem g A x ((·.elim (none, false) fun y => (y.1, y.2.2)) <$> core (.place n mu)) σ =
    Γ.D.shift.bind fun u => placeWith g A x mu u n σ := by
  rw [rsem_map, rsem_core]
  unfold placeWith Core.answer
  split
  · rename_i r k kn y v hk ha
    simp only [hk, ha]
    split_ifs
    · rw [fixed_bind, fixed_sample, PMF.map_bind]
      refine congrArg _ (funext fun u => ?_)
      have : fixed (gB g) (u.elim (pure none) (Γ.ρ.steer (model Γ).f call A (Core.vector A x r) mu v)) = .pure (pickAt g A mu (Core.vector A x r) v u) := by
        cases u
        exacts [rfl, fixed_eval _ (noDraw_steer (fun _ => noDraw_call _) ..)]
      rw [fixed_bind, this, PMF.pure_bind, fixed_bind, fixed_sample, PMF.map_bind]
      refine congrArg _ (funext fun b => (PMF.pure_map ..).trans ?_)
      cases pickAt g A mu (Core.vector A x r) v u <;> cases b <;> rfl
    · exact (PMF.pure_map ..).trans (PMF.bind_const ..).symm
  · rename_i n'
    rw [PMF.bind_const]
    dsimp only
    split
    · rename_i r k kn y v hk ha; exact (n' r k kn y v hk ha).elim
    · exact PMF.pure_map ..
theorem each_zero_bind {α γ : Type} (f : Fin 0 → PMF α) (k : (Fin 0 → α) → PMF γ) : (each 0 f).bind k = k Fin.elim0 := PMF.pure_bind ..
theorem each_succ_bind {α γ : Type} (μ : PMF α) (n : ℕ) (k : (Fin (n + 1) → α) → PMF γ) :
    (each (n + 1) fun _ => μ).bind k = μ.bind fun u => (each n fun _ => μ).bind fun v => k (Fin.cons u v) := by
  show (μ.bind fun u => (each n fun _ => μ).bind fun v => PMF.pure (Fin.cons u v)).bind k = _
  simp only [PMF.bind_bind, PMF.pure_bind]
def number (z : Attempt) : ℕ := β.base z.pid + z.j
def loopWith : (l : List Attempt) → (Fin l.length → Shift) → Bool → CoreState Γ → PMF (List (Shift × Bool) × CoreState Γ)
  | [], _, _, σ => PMF.pure ([], σ)
  | z :: l, us, live, σ => (if live then placeWith g A x mu (us 0) (number β z) σ else PMF.pure ((us 0, false), σ)).bind fun y =>
      (loopWith l (Fin.tail us) (live && !y.1.2) y.2).map fun v => (y.1 :: v.1, v.2)
theorem rsem_loop (l : List Attempt) (live : Bool) (σ : CoreState Γ) :
    rsem g A x (place β mu l live) σ = (each l.length fun _ => Γ.D.shift).bind fun us => loopWith g A x β mu l us live σ := by
  induction l generalizing live σ with
  | nil => exact (each_zero_bind _ fun us => loopWith g A x β mu [] us live σ).symm
  | cons z l ih =>
    have first : rsem g A x (if live then (·.elim (none, false) fun y => (y.1, y.2.2)) <$> core (.place (β.base z.pid + z.j) mu) else (·, false) <$> sample Γ.D.shift) σ =
        Γ.D.shift.bind fun u => if live then placeWith g A x mu u (number β z) σ else PMF.pure ((u, false), σ) := by
      cases live
      · simp only [Bool.false_eq_true, if_false, rsem_map, rsem_sample, PMF.map_comp]; rfl
      · exact rsem_place ..
    have e : place β mu (z :: l) live = (if live then (·.elim (none, false) fun y => (y.1, y.2.2)) <$> core (.place (β.base z.pid + z.j) mu)
        else (·, false) <$> sample Γ.D.shift) >>= fun y => (y :: ·) <$> place β mu l (live && !y.2) := by cases live <;> rfl
    rw [e, rsem_bind, first, PMF.bind_bind]
    refine Eq.trans ?_ (each_succ_bind Γ.D.shift l.length fun us => loopWith g A x β mu (z :: l) us live σ).symm
    refine congrArg _ (funext fun u => ?_)
    simp only [rsem_map, ih, PMF.map_bind, loopWith, Fin.cons_zero, Fin.tail_cons]
    exact PMF.bind_comm ..
end Ogive.Three.Proof.CoreTie
