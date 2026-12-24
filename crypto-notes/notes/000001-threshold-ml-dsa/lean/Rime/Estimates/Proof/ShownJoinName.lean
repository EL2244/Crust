import Rime.Estimates.Proof.ShownJoinRun
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
section
variable {Z α ι : Type} {V : Z → Type} {f : ι → Prog Z V α}
theorem noDraw_mapM (h : ∀ i, NoDraw (f i)) (l : List ι) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem eval_mapM (g : (z : Z) → V z) (l : List ι) : Hop.eval g (l.mapM f) = l.map fun i => Hop.eval g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
end
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : Table ρ W}
  {kept : Fin ρ.n → Option (Loaded ρ W)}
theorem slots_starred (x : Pair) (i E kap) :
    (if i ∈ C'.1 then slots E kap else update (slots E kap) (.part C') x) = slots (starred C' x i E) kap := by
  unfold starred
  split_ifs
  · rfl
  funext z
  cases z with
  | part C =>
    by_cases e : C = C'
    · subst e; simp only [slots, update_self]
    · exact (update_of_ne (fun q => e (by cases q; rfl)) ..).trans (update_of_ne e ..).symm
  | centre S => exact update_of_ne (fun q => by cases q) ..
def placed (C' : PieceSet (Gs ρ W)) (x : Pair) (h : Fin ρ.n → Fin ρ.n → Pair) (i : Fin ρ.n) (a : Loaded ρ W) :
    (Rest.Slot (Gs ρ W) → Pair) × (Fin ρ.n → Key) := (slots (starred C' x i a.1) fun S => ρ.guess i S.1 (h i), a.2)
theorem run_loads {x : List Pair × Pair} {img A h} (d : ∀ i, ∀ a ∈ kept i, i ∉ W.C ∧
      (∀ C ∈ held (G := Gs ρ W) i, Common.image A (starred C' x.2 i a.1 C) = img C) ∧ ∀ S : SignerSet (Gs ρ W), i ∈ S.1 →
        keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf (starred C' x.2 i a.1) i S - ρ.guess i S.1 (h i)))
    (l : List (Fin ρ.n)) (nd : l.Nodup) (t : Lower ρ W) (a : t.star = some (some x)) (b : t.img = some img) (b' : t.A = A)
    (c : ∀ i ∈ l, t.shares i = none) : run C' g (loads kept h l) t =
      .pure ((), { t with shares := fun i => if i ∈ l then (kept i).map (placed C' x.2 h i) else t.shares i }) := by
  induction l generalizing t with
  | nil => simp only [List.not_mem_nil, if_false]; rfl
  | cons i l ih =>
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    have c' (j) (hj : j ∈ l) := c j (List.mem_cons_of_mem _ hj)
    rw [loads]
    rcases e : kept i with _ | p
    · refine (ih nd t a b b' c').trans (congrArg (fun f => PMF.pure ((), { t with shares := f })) (funext fun j => ?_))
      by_cases q : j = i
      · subst q; simp [n, e, c j (List.mem_cons_self ..)]
      · simp [q]
    obtain ⟨d₁, d₂, d₃⟩ := d i p e
    have k : fixed (bottom g) (Rest.Dealt.answer C' (.load i (slots p.1 fun S => ρ.guess i S.1 (h i)) p.2) t) =
        .pure (true, { t with shares := update t.shares i (some (placed C' x.2 h i p)) }) := by
      simp only [Rest.Dealt.answer, a, b, slots_starred]
      rw [if_pos ⟨d₁, c i (List.mem_cons_self ..)⟩, if_pos ⟨b' ▸ d₂, d₃⟩]; rfl
    refine (run_bind ..).trans ((congrArg (PMF.bind · _) ((run_below _).trans k)).trans ((PMF.pure_bind ..).trans
      ((ih nd { t with shares := update t.shares i (some (placed C' x.2 h i p)) } a b b' fun j hj => (update_of_ne (fun q => n (by cases q; exact hj)) ..).trans (c' j hj)).trans
        (congrArg (fun f => PMF.pure ((), { t with shares := f })) (funext fun j => ?_)))))
    by_cases q : j = i
    · subst q; simp [n, e]
    · simp [q]
def named (gid : Dig) (vs : Fin ρ.n → Option W.identity.VK) (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) (img : PieceSet (Gs ρ W) → Vec 6 Fq) :
    Group (Gs ρ W) := ⟨gid, rho, A, img, fun j => if Honest (G := Gs ρ W) j ∧ ¬ (Gs ρ W).pairs then some (W.identity.gen (ks j)).1 else vs j⟩
def closing (gid : Dig) (vs : Fin ρ.n → Option W.identity.VK) (u : Above ρ W) (h : Fin ρ.n → Fin ρ.n → Pair) : U ρ W (Unit × Above ρ W) := do
  loads u.kept h (parties (Gs ρ W)); below (.name gid vs); pure ((), { u with hints := some h })
end Rime.Estimates.Shown
