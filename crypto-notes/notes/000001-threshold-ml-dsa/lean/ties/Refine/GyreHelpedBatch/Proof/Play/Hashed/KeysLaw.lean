import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysTame
import Common.OracleGames.Proof.WholeTop
import Refine.GyreHelped.Proof.OracleKeys
/-! # Tables drawn as they are read, under other names -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Guess
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
theorem lead_any (N n : ℕ) (g : (Fin N → Fq) → ℝ≥0∞) : mean (unif (Fin N → Fq)) g =
    mean (unif (Fin N → Fq)) fun s => mean (unif (Fin n → Fq)) fun v => g fun i => if h : i.val < n then v ⟨i, h⟩ else s i := by
  have := Layer.map_unif_onto (AddMonoidHom.mk' (fun (x : (Fin N → Fq) × (Fin n → Fq)) (i : Fin N) => if h : i.val < n then x.2 ⟨i, h⟩ else x.1 i)
    fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl) fun s => ⟨(s, fun i => if h : i.val < N then s ⟨i, h⟩ else 0), by
    funext i; simp only [AddMonoidHom.mk'_apply]; split_ifs <;> first | rfl | exact absurd i.2 (by assumption)⟩
  refine (congrArg (mean · g) this.symm).trans ?_
  rw [mean_map, mean_unif_prod]; rfl
theorem lead_law {c : Scene} (z : Inp) (g : Stream → ℝ≥0∞) : mean (Point.law (.val z)) g =
    mean (Spot.law (c := c) (.back z)) fun s => mean (Spot.law (c := c) (.front z)) fun v => g (lead v s) := lead_any _ _ g
theorem unif_eq {β : Type} (i j : Fintype β) (n m : Nonempty β) : @unif β i n = @unif β j m := by rw [Subsingleton.elim i j]
attribute [local instance 10000] Classical.propDecidable
section General
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem lazy_some {z k} {T : Common.Tab V} {v} (h : T z = some v) : lazy ν (.ask z k : Prog Z V α) T = lazy ν (k v) T := by simp only [lazy, h]
theorem lazy_none {z k} {T : Common.Tab V} (h : T z = none) (φ : α → ℝ≥0∞) :
    mean (lazy ν (.ask z k : Prog Z V α) T) φ = mean (ν z) fun v => mean (lazy ν (k v) (update T z (some v))) φ := by
  simp only [lazy, h, mean_bind]
theorem lazy_draw {β} (l : PMF β) (k) (T : Common.Tab V) (φ : α → ℝ≥0∞) :
    mean (lazy ν (.draw l k : Prog Z V α) T) φ = mean l fun b => mean (lazy ν (k b) T) φ := by simp only [lazy, mean_bind]
theorem resample {K W : Type} [DecidableEq K] [Fintype (K → W)] [Nonempty (K → W)] [Fintype W] [Nonempty W] (b : K) (g : (K → W) → ℝ≥0∞) :
    mean (unif (K → W)) g = mean (unif W) fun v => mean (unif (K → W)) fun κ => g (update κ b v) := by
  let e : W × (K → W) ≃ W × (K → W) := ⟨fun x => (x.2 b, update x.2 b x.1), fun x => (x.2 b, update x.2 b x.1),
    fun x => by simp, fun x => by simp⟩
  have := mean_unif_equiv e fun y => g y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (this.trans (mean_const (unif W) (mean (unif (K → W)) g))).symm
variable {img : Z → Z} (e : ∀ s, V (img s) ≃ V s) (ok : Z → Prop)
/-- A point out of place, or two points with one image. -/
def Meets (img : Z → Z) (ok : Z → Prop) (T : Common.Tab V) : Prop :=
  (∃ s, T s ≠ none ∧ ¬ ok s) ∨ ∃ s s', s ≠ s' ∧ T s ≠ none ∧ T s' ≠ none ∧ img s = img s'
theorem Meets.grow {ok : Z → Prop} {T : Common.Tab V} (h : Meets img ok T) (z v) : Meets img ok (update T z (some v)) := by
  have keep {s} (h : T s ≠ none) : update T z (some v) s ≠ none := by
    by_cases c : s = z
    · subst c; simp
    · rwa [update_of_ne c]
  exact h.imp (fun ⟨s, a, b⟩ => ⟨s, keep a, b⟩) fun ⟨s, s', n, a, b, c⟩ => ⟨s, s', n, keep a, keep b, c⟩
/-- Points read under their images have the law of the points themselves, until two meet. -/
theorem renamed_le (law : ∀ s, (ν (img s)).map (e s) = ν s) {A : (s : Z) → Prog Z V (V s)} (hA : ∀ s, ok s → A s = e s <$> call (img s))
    {φ : α → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1) (p : Prog Z V α) {U T : Common.Tab V}
    (i1 : ∀ s v, T s = some v → U (img s) = some ((e s).symm v)) (i2 : ∀ y, U y ≠ none → ∃ s, T s ≠ none ∧ img s = y) :
    mean (lazy ν (p.via A) U) φ ≤ mean (lawWith (ro ν) p T) fun r => if Meets img ok r.2 then 1 else φ r.1 := by
  have lost (q : Prog Z V α) (T : Common.Tab V) (b : Meets img ok T) (x : PMF α) :
      mean x φ ≤ mean (lawWith (ro ν) q T) fun r => if Meets img ok r.2 then 1 else φ r.1 :=
    (mean_le_one _ h1).trans (le_mean _ fun r hr => by
      rw [if_pos (lawWith_inv (h := ro ν) (fun z T b r hr => (mem_ro ν hr).1 ▸ b.grow z _) q b r hr)])
  induction p generalizing U T with
  | ret a =>
    by_cases b : Meets img ok T
    · exact lost _ _ b _
    · simp only [Prog.via, lazy, lawWith, mean_pure, if_neg b, le_refl]
  | draw l k ih => rw [Prog.via, lazy_draw, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i1 i2
  | ask s k ih =>
    rw [lawWith, mean_bind]
    have bad (h : ∀ v, Meets img ok (update T s (some v))) : mean (lazy ν ((Prog.ask s k).via A) U) φ ≤
        mean (ro ν s T) fun r => mean (lawWith (ro ν) (k r.1) r.2) fun r => if Meets img ok r.2 then 1 else φ r.1 :=
      le_mean _ fun r hr => lost _ _ ((mem_ro ν hr).1 ▸ h _) _
    by_cases hs : ok s
    swap
    · exact bad fun v => .inl ⟨s, by simp, hs⟩
    have step : (Prog.ask s k).via A = .ask (img s) fun w => (k (e s w)).via A := by rw [Prog.via, hA s hs]; rfl
    rcases hT : T s with _ | v
    · rcases hU : U (img s) with _ | w
      · rw [step, lazy_none ν hU, ro_none ν hT, mean_map, ← law s, mean_map]
        refine mean_mono _ fun w _ => ?_
        by_cases b : Meets img ok (update T s (some (e s w)))
        · exact lost _ _ b _
        refine ih _ (T := update T s (some (e s w))) (fun s' v' h => ?_) fun y h => ?_
        · by_cases c : s' = s
          · subst c; rw [update_self] at h ⊢; cases h; simp
          · rw [update_of_ne c] at h
            rw [update_of_ne fun t => b (.inr ⟨s', s, c, by rw [update_of_ne c, h]; simp, by simp, t⟩)]
            exact i1 _ _ h
        · by_cases c : y = img s
          · exact ⟨s, by simp, c.symm⟩
          · rw [update_of_ne c] at h
            obtain ⟨s', a, rfl⟩ := i2 y h
            exact ⟨s', by rwa [update_of_ne fun t => c (by rw [t])], rfl⟩
      · obtain ⟨s', a, b⟩ := i2 _ (hU ▸ Option.some_ne_none w)
        have ne : s' ≠ s := fun t => a (t ▸ hT)
        exact bad fun v => .inr ⟨s', s, ne, by rwa [update_of_ne ne], by simp, b⟩
    · rw [step, lazy_some ν (i1 _ _ hT), Equiv.apply_symm_apply, ro_some ν hT, mean_pure]
      exact ih v i1 i2
theorem fixed_via {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) {A : (s : Z) → Prog Z' V' (V s)} {w : (s : Z) → V s}
    (h : ∀ s, Common.fixed g (A s) = .pure (w s)) (p : Prog Z V α) : Common.fixed g (p.via A) = Common.fixed w p := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, Common.fixed, ih]
  | ask s k ih => rw [Prog.via, fixed_bind', h, PMF.pure_bind, ih]; rfl
end General

variable {c : Scene} {α : Type}
theorem Blind.fixed {p : Reads c α} (h : Blind p) {w w' : (x : Use c) → x.V} (e : ∀ x, mask x.1 (w x) = mask x.1 (w' x)) :
    Common.fixed w p = Common.fixed w' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (h b))
  | ask x k ih => rw [Common.fixed, Common.fixed, h.1 (w x), e, ← h.1 (w' x)]; exact ih _ (h.2 _)

/-! ## The hidden keys drawn first -/
abbrev Slot (c : Scene) := Run c.p × Fin (c.M + c.N + 1) × Fin (c.M + c.N + 1)
abbrev Key32 := Fin 32 → Fin 256
def seat : Point ⊕ Slot c → Seat c | .inl z => .inl z | .inr b => .inr (b.1, b.2.1, b.2.2)
abbrev Both (c : Scene) : Point ⊕ Slot c → Type := Two Point.V fun _ => Key32
def toSeat : (x : Point ⊕ Slot c) → Prog (Seat c) Seat.V (Both c x)
  | .inl z => call (R := Seat.V) (.inl z)
  | .inr b => call (R := Seat.V) (.inr (b.1, b.2.1, b.2.2))
def withKeys (κ : Slot c → Key32) : (x : Point ⊕ Slot c) → Prog Point Point.V (Both c x)
  | .inl z => call z
  | .inr b => pure (κ b)
def fill (T : Common.Tab (Seat.V (c := c))) (κ : Slot c → Key32) : Slot c → Key32 := fun b => (T (.inr (b.1, b.2.1, b.2.2))).getD (κ b)
theorem seat_law (z : Point) : Seat.law (c := c) (.inl z) = z.law := by cases z <;> rfl
theorem keys_first (q : Prog (Point ⊕ Slot c) (Both c) α) (T : Common.Tab (Seat.V (c := c))) (φ : α → ℝ≥0∞) :
    mean (lazy Seat.law (q.via toSeat) T) φ =
      mean (unif (Slot c → Key32)) fun κ => mean (lazy Point.law (q.via (withKeys (fill T κ))) fun z => T (.inl z)) φ := by
  induction q generalizing T with
  | ret a => simp only [Prog.via, lazy, mean_const]
  | draw l k ih => simp only [Prog.via, lazy_draw, ih]; exact mean_comm ..
  | ask x k ih =>
    rcases x with z | b
    · have e1 : (Prog.ask (.inl z) k).via toSeat = .ask (.inl z) fun r => (k r).via toSeat := rfl
      have e2 (κ) : (Prog.ask (.inl z) k).via (withKeys (c := c) κ) = .ask z fun r => (k r).via (withKeys κ) := rfl
      simp only [e1, e2]
      rcases h : T (.inl z) with _ | v
      · rw [lazy_none _ h, seat_law]
        simp only [lazy_none Point.law (T := fun z => T (.inl z)) h, ih]
        rw [mean_comm]
        congr 1; funext κ; congr 1; funext v
        have f : fill (update T (.inl z) (some v)) κ = fill T κ := funext fun b => by simp only [fill, update_of_ne Sum.inr_ne_inl]
        rw [f]
        congr 2
        funext y
        by_cases t : y = z
        · subst t; simp
        · rw [update_of_ne t, update_of_ne (by simpa using t)]
      · rw [lazy_some _ h, ih]
        simp only [lazy_some Point.law (T := fun z => T (.inl z)) h]
    · have e1 : (Prog.ask (.inr b) k).via toSeat = .ask (.inr (b.1, b.2.1, b.2.2)) fun r => (k r).via toSeat := rfl
      have e2 (κ) : (Prog.ask (.inr b) k).via (withKeys (c := c) κ) = (k (κ b)).via (withKeys κ) := rfl
      simp only [e1, e2]
      rcases h : T (.inr (b.1, b.2.1, b.2.2)) with _ | v
      · rw [lazy_none _ h]
        refine Eq.trans ?_ (resample b _).symm
        rw [show Seat.law (c := c) (.inr (b.1, b.2.1, b.2.2)) = unif Key32 from unif_eq (β := Key32) _ _ inferInstance inferInstance]
        refine congrArg (mean _) (funext fun v => ?_)
        rw [ih]
        refine congrArg (mean _) (funext fun κ => ?_)
        have f : fill (update T (.inr (b.1, b.2.1, b.2.2)) (some v)) κ = fill T (update κ b v) := by
          funext y
          by_cases t : y = b
          · subst t; simp [fill, h]
          · have : (Sum.inr (y.1, y.2.1.val, y.2.2.val) : Seat c) ≠ .inr (b.1, b.2.1.val, b.2.2.val) := fun u => t (by
              simp only [Sum.inr.injEq, Prod.mk.injEq] at u
              exact Prod.ext u.1 (Prod.ext (Fin.ext u.2.1) (Fin.ext u.2.2)))
            simp only [fill, update_of_ne this, update_of_ne t]
        have f' : fill T (update κ b v) b = v := by simp [fill, h]
        rw [f, f']
        simp only [update_of_ne (Sum.inl_ne_inr)]
      · rw [lazy_some _ h, ih]
        simp only [fill, h, Option.getD_some]

/-! ## A stream in two parts -/
def split : (z : Point) → Prog (Spot c) Spot.V z.V
  | .dig z => call (R := Spot.V) (.dig z)
  | .mac z => call (R := Spot.V) (.mac z)
  | .val z => .ask (.back z) fun s => .ask (.front z) fun v => .ret (lead v s)
theorem split_law (q : Prog Point Point.V α) {T : Common.Tab Point.V} {U : Common.Tab (Spot.V (c := c))} (φ : α → ℝ≥0∞)
    (h : ∀ z, T (.dig z) = U (.dig z) ∧ T (.mac z) = U (.mac z) ∧ ((T (.val z) = none ∧ U (.back z) = none ∧ U (.front z) = none) ∨
      ∃ s v, U (.back z) = some s ∧ U (.front z) = some v ∧ T (.val z) = some (lead v s))) :
    mean (lazy Point.law q T) φ = mean (lazy Spot.law (q.via split) U) φ := by
  induction q generalizing T U with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, lazy_draw, fun b => ih b h]
  | ask x k ih =>
    rcases x with z | z | z
    · have e1 : (Prog.ask (.dig z) k).via (split (c := c)) = .ask (.dig z) fun r => (k r).via split := rfl
      rcases hT : T (.dig z) with _ | v
      · rw [e1, lazy_none _ hT, lazy_none _ ((h z).1 ▸ hT)]
        refine congrArg (mean _) (funext fun v => ih v fun y => ?_)
        by_cases t : y = z
        · subst t; simpa using (h y).2
        · simpa [update_of_ne, t] using h y
      · rw [e1, lazy_some _ hT, lazy_some _ ((h z).1 ▸ hT)]; exact ih v h
    · have e1 : (Prog.ask (.mac z) k).via (split (c := c)) = .ask (.mac z) fun r => (k r).via split := rfl
      rcases hT : T (.mac z) with _ | v
      · rw [e1, lazy_none _ hT, lazy_none _ ((h z).2.1 ▸ hT)]
        refine congrArg (mean _) (funext fun v => ih v fun y => ?_)
        by_cases t : y = z
        · subst t; exact ⟨by simpa using (h y).1, by simp, by simpa using (h y).2.2⟩
        · simpa [update_of_ne, t] using h y
      · rw [e1, lazy_some _ hT, lazy_some _ ((h z).2.1 ▸ hT)]; exact ih v h
    · have e1 : (Prog.ask (.val z) k).via (split (c := c)) = .ask (.back z) fun s => .ask (.front z) fun v => (k (lead v s)).via split := rfl
      rcases (h z).2.2 with ⟨h1, h2, h3⟩ | ⟨s, v, h1, h2, h3⟩
      · rw [e1, lazy_none _ h1, lazy_none _ h2]
        refine (lead_law (c := c) z _).trans (congrArg (mean _) (funext fun s => ?_))
        rw [lazy_none _ (by simpa using h3)]
        refine congrArg (mean _) (funext fun v => ih _ fun y => ?_)
        by_cases t : y = z
        · subst t; exact ⟨by simpa using (h y).1, by simpa using (h y).2.1, .inr ⟨s, v, by simp, by simp, by simp⟩⟩
        · simpa [update_of_ne, t] using h y
      · rw [e1, lazy_some _ h3, lazy_some _ h1, lazy_some _ h2]; exact ih _ h
end Refine.GyreHelpedBatch.Play.Hashed.Guess
