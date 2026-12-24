import GyreHelped.Links.Proof.Tools
import Common.Tools.Prog
/-! # Random oracles read through other random oracles

Three general facts on tables drawn as they are read. A cell may be read at another place through a map that carries the law,
if the places are distinct (`lazy_relabel`). Cells may be parts of larger blocks, if each part of a block may be drawn anew
(`Split.lazy_eq`). One cell may be drawn at the start (`lazy_eager`). -/
noncomputable section
namespace GyreHelped.Links
open Classical Function Common
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem lazy_ask_some {ν : (z : Z) → PMF (V z)} {z : Z} {k : V z → Prog Z V α} {T : Tab V} {v : V z} (h : T z = some v) :
    lazy ν (.ask z k) T = lazy ν (k v) T := by simp only [lazy, h]
theorem lazy_ask_none {ν : (z : Z) → PMF (V z)} {z : Z} {k : V z → Prog Z V α} {T : Tab V} (h : T z = none) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by simp only [lazy, h]
theorem upd_ne {a x : Z} (e : a ≠ x) (U : Tab V) (v : Option (V x)) : update U x v a = U a := update_of_ne e _ _
theorem upd_self (x : Z) (U : Tab V) (v : Option (V x)) : update U x v x = v := update_self _ _ _
theorem via_ask_map (g : (z : Z) → Prog Z' V' (V z)) (z : Z) (k : V z → Prog Z V α) {w : Z'} {f : V' w → V z}
    (h : g z = f <$> call w) : (Prog.ask z k).via g = .ask w fun v => (k (f v)).via g := by
  show (g z).bind _ = _
  rw [h]; rfl
theorem via_ask_pure (g : (z : Z) → Prog Z' V' (V z)) (z : Z) (k : V z → Prog Z V α) {v : V z} (h : g z = pure v) :
    (Prog.ask z k).via g = (k v).via g := by
  show (g z).bind _ = _
  rw [h]; rfl
/-- The value at a point that the table lacks may be drawn before the run. -/
theorem lazy_early (ν : (z : Z) → PMF (V z)) (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h₀ : T z₀ = none) :
    lazy ν p T = (ν z₀).bind fun v => lazy ν p (update T z₀ (some v)) :=
  ext_mean fun φ => by
    simp only [lazy_eq_lawWith, mean_bind, mean_map]
    exact ro_early ν z₀ p T h₀ (φ := fun r => φ r.1) fun _ _ _ => rfl

/-- **Relabelling.** Each cell is read at a place of its own, through a map that carries the law. -/
theorem lazy_relabel {ν : (z : Z) → PMF (V z)} {ν' : (w : Z') → PMF (V' w)} (b : Z → Z') (π : (z : Z) → V' (b z) → V z)
    (hb : Injective b) (law : ∀ z, (ν' (b z)).map (π z) = ν z) (c : Prog Z V α) (T' : Tab V') :
    lazy ν c (fun z => (T' (b z)).map (π z)) = lazy ν' (c.via fun z => π z <$> call (b z)) T' := by
  induction c generalizing T' with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun a => ih a T')
  | ask z k ih =>
    rw [via_ask_map _ z k rfl]
    cases h : T' (b z) with
    | some v => rw [lazy_ask_some h, lazy_ask_some (v := π z v) (by simp [h]), ih]
    | none =>
      rw [lazy_ask_none h, lazy_ask_none (by simp [h]), ← law, PMF.bind_map]
      refine congrArg _ (funext fun v => ?_)
      rw [comp, ← ih]
      congr 1; funext y
      by_cases e : y = z
      · subst e; simp
      · rw [update_of_ne e, update_of_ne (hb.ne e)]

/-- Cells as parts of blocks: the block of a cell, its part of the block's value, and how to set that part. -/
structure Split (ν : (z : Z) → PMF (V z)) (ν' : (w : Z') → PMF (V' w)) where
  b : Z → Z'
  π : (z : Z) → V' (b z) → V z
  put : (z : Z) → V' (b z) → V z → V' (b z)
  get_put : ∀ z v a, π z (put z v a) = a
  other : ∀ z y (h : b y = b z) v a, y ≠ z → π y (cast (congrArg V' h.symm) (put z v a)) = π y (cast (congrArg V' h.symm) v)
  law : ∀ z (g : V' (b z) → ℝ≥0∞), mean (ν' (b z)) g = mean (ν z) fun a => mean (ν' (b z)) fun v => g (put z v a)
namespace Split
variable {ν : (z : Z) → PMF (V z)} {ν' : (w : Z') → PMF (V' w)} (S : Split ν ν')
/-- A cell is read from the table `T`, or else as a part of its block. -/
def part (T : Tab V) (z : Z) : Prog Z' V' (V z) := (T z).elim (S.π z <$> call (S.b z)) pure
theorem update_at {T' : Tab V'} {w w' : Z'} (h : w' = w) (x : V' w) :
    update T' w (some x) w' = some (cast (congrArg V' h.symm) x) := by subst h; simp
theorem moved (c : Prog Z V α) (T : Tab V) (z : Z) (hz : T z = none) (v : V' (S.b z)) (a : V z) (T' : Tab V') :
    lazy ν' (c.via (S.part T)) (update T' (S.b z) (some (S.put z v a))) =
      lazy ν' (c.via (S.part (update T z (some a)))) (update T' (S.b z) (some v)) := by
  induction c generalizing T' with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext fun x => ih x T')
  | ask y k ih =>
    by_cases e : y = z
    · subst e
      rw [via_ask_map _ y k (f := S.π y) (w := S.b y) (by simp [part, hz]), via_ask_pure _ y k (v := a) (by simp [part]),
        lazy_ask_some (v := S.put y v a) (by simp), S.get_put, ih]
    cases hy : T y with
    | some u =>
      rw [via_ask_pure _ y k (v := u) (by simp [part, hy]), via_ask_pure _ y k (v := u) (by simp [part, hy, update_of_ne e]), ih]
    | none =>
      rw [via_ask_map _ y k (f := S.π y) (w := S.b y) (by simp [part, hy]),
        via_ask_map _ y k (f := S.π y) (w := S.b y) (by simp [part, hy, update_of_ne e])]
      by_cases hb : S.b y = S.b z
      · rw [lazy_ask_some (update_at hb _), lazy_ask_some (update_at hb _), S.other z y hb v a e, ih]
      · cases hw : T' (S.b y) with
        | some u =>
          rw [lazy_ask_some (v := u) (by rw [update_of_ne hb, hw]), lazy_ask_some (v := u) (by rw [update_of_ne hb, hw]), ih]
        | none =>
          rw [lazy_ask_none (by rw [update_of_ne hb, hw]), lazy_ask_none (by rw [update_of_ne hb, hw])]
          refine congrArg _ (funext fun u => ?_)
          rw [update_comm (Ne.symm hb), update_comm (Ne.symm hb), ih]
theorem lazy_over (c : Prog Z V α) (T : Tab V) : lazy ν c T = lazy ν' (c.via (S.part T)) fun _ => none := by
  induction c generalizing T with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext fun x => ih x T)
  | ask z k ih =>
    cases hz : T z with
    | some u => rw [lazy_ask_some hz, via_ask_pure _ z k (v := u) (by simp [part, hz]), ih]
    | none =>
      rw [lazy_ask_none hz, via_ask_map _ z k (f := S.π z) (w := S.b z) (by simp [part, hz]), lazy_ask_none rfl]
      refine ext_mean fun φ => ?_
      rw [mean_bind, mean_bind, S.law]
      refine congrArg _ (funext fun a => ?_)
      rw [ih, lazy_early ν' (S.b z) _ _ rfl, mean_bind]
      refine congrArg _ (funext fun v => ?_)
      rw [S.get_put, S.moved _ T z hz]
/-- **Blocks.** Parts drawn as they are read are blocks drawn as they are read. -/
theorem lazy_eq (c : Prog Z V α) :
    lazy ν c (fun _ => none) = lazy ν' (c.via fun z => S.π z <$> call (S.b z)) fun _ => none := S.lazy_over c _
end Split

/-- A part of a uniform value that obeys the laws of a lens may be drawn anew. -/
theorem mean_lens {Ω U : Type} [Fintype Ω] [Nonempty Ω] [Fintype U] [Nonempty U] (π : Ω → U) (put : Ω → U → Ω)
    (h1 : ∀ v a, π (put v a) = a) (h2 : ∀ v, put v (π v) = v) (h3 : ∀ v a a', put (put v a) a' = put v a') (g : Ω → ℝ≥0∞) :
    mean (unif Ω) g = mean (unif U) fun a => mean (unif Ω) fun v => g (put v a) := by
  let e : U × Ω ≃ U × Ω := Function.Involutive.toPerm (fun x => (π x.2, put x.2 x.1)) fun x => by simp [h1, h2, h3]
  have := mean_unif_equiv e fun x => g x.2
  rw [mean_unif_prod (fun x : U × Ω => g x.2), mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

/-- **One cell at the start.** -/
theorem lazy_eager {Ω : Type} (ν : (z : Unit ⊕ Z) → PMF (Two (fun _ => Ω) V z)) (c : Prog (Unit ⊕ Z) (Two (fun _ => Ω) V) α) :
    lazy ν c (fun _ => none) = (ν (.inl ())).bind fun ω =>
      lazy (fun z => ν (.inr z)) (c.via fun | .inl _ => pure ω | .inr z => call z) fun _ => none := by
  have key (ω : Ω) (T : Tab (Two (fun _ => Ω) V)) (h : T (.inl ()) = some ω) :
      lazy ν c T = lazy (fun z => ν (.inr z)) (c.via fun | .inl _ => pure ω | .inr z => call z) fun z => T (.inr z) := by
    induction c generalizing T with
    | ret x => rfl
    | draw l k ih => exact congrArg l.bind (funext fun x => ih x T h)
    | ask x k ih =>
      rcases x with _ | z
      · rw [lazy_ask_some h, via_ask_pure _ _ k (v := ω) rfl, ih _ T h]
      · rw [via_ask_map _ _ k (w := z) (f := id) rfl]
        cases hz : T (.inr z) with
        | some u => rw [lazy_ask_some hz, lazy_ask_some (T := fun z => T (.inr z)) (v := u) hz, ih _ T h]; rfl
        | none =>
          rw [lazy_ask_none hz, lazy_ask_none (T := fun z => T (.inr z)) hz]
          refine congrArg _ (funext fun u => ?_)
          rw [ih _ _ (by rw [upd_ne (by simp)]; exact h)]
          congr 1; funext y
          by_cases e : y = z
          · subst e; rw [upd_self, upd_self]
          · rw [upd_ne e, upd_ne (by simpa using e)]
  rw [lazy_early ν (.inl ()) c _ rfl]
  refine congrArg _ (funext fun ω => ?_)
  rw [key ω _ (upd_self ..)]
  congr 1
  funext z
  exact upd_ne (by simp) _ _
end GyreHelped.Links
