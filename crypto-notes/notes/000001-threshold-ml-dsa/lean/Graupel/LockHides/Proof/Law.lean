import Graupel.Statement.LockHides
import Graupel.LockHides.Proof.Defer
/-! # Games at a fixed table of answers -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q Q' Z α β σ E : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem pmf_map (f : α → β) (p : PMF α) : f <$> p = p.map f := rfl
theorem pmf_bind (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem unif_same (i i' : Fintype α) [Nonempty α] : @unif α i _ = @unif α i' _ := by rw [Subsingleton.elim i i']
def told (a : (x : Q) → PMF (R x)) : Prog Q R α → PMF α
  | .ret b => .pure b
  | .draw p k => p.bind fun b => told a (k b)
  | .ask x k => (a x).bind fun r => told a (k r)
variable (a : (x : Q) → PMF (R x))
theorem told_bind (p : Prog Q R α) (f : α → Prog Q R β) : told a (p >>= f) = (told a p).bind fun b => told a (f b) := by
  show told a (p.bind f) = _
  induction p with
  | ret b => exact (PMF.pure_bind b fun b => told a (f b)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (a x).bind (funext ih)).trans (PMF.bind_bind ..).symm
theorem told_map (f : α → β) (p : Prog Q R α) : told a (f <$> p) = (told a p).map f := told_bind a p _
theorem told_pure (b : α) : told a (pure b) = PMF.pure b := rfl
theorem told_sample (p : PMF α) : told a (sample p) = p := PMF.bind_pure p
theorem told_call (x : Q) : told a (call x) = a x := PMF.bind_pure _
theorem told_each {n : ℕ} (f : Fin n → Prog Q R α) : told a (each n f) = each n fun i => told a (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, told_bind, told_pure, ih]; rfl
theorem told_via (r : (z : Z) → Prog Q R (V z)) (p : Prog Z V α) : told a (p.via r) = told (fun z => told a (r z)) p := by
  induction p with
  | ret b => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (told_bind a (r z) _).trans (congrArg _ (funext ih))
theorem fixed_told (g : (z : Z) → V z) (p : Prog Z V α) : fixed g p = told (fun z => .pure (g z)) p := by
  induction p with
  | ret b => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (ih _).trans (PMF.pure_bind (g z) fun r => told _ (k r)).symm
theorem told_serve {h : (z : Z) → σ → Prog Q R (V z × σ)} {s : σ} {b : (z : Z) → PMF (V z)}
    (keep : ∀ z, told a (h z s) = (b z).map (·, s)) (p : Prog Z V α) : told a (p.serve h s) = (told b p).map (·, s) := by
  induction p with
  | ret c => exact (PMF.pure_map (·, s) c).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    refine (told_bind a (h z s) _).trans ?_
    rw [keep, PMF.bind_map]
    exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
variable {S : Setting}
def Rules.told (C : Rules S (Prog Q R) σ E) : Rules S PMF σ E :=
  ⟨fun s z => Lock.told a (C.read s z), fun τ s => Lock.told a (C.opens τ s), fun x w => Lock.told a (C.select x w),
    fun k b s => Lock.told a (C.picked k b s), fun k b e q s => Lock.told a (C.answer k b e q s)⟩
theorem told_code (C : Rules S (Prog Q R) σ E) (x : Call S) (s : Attempts S E × σ) :
    told a (C.serve x s) = (C.told a).serve x s := by
  obtain ⟨t, s⟩ := s
  cases x with
  | oracle z => exact told_map ..
  | challenge τ x =>
    simp only [Rules.serve]
    split
    · split_ifs
      · refine (told_bind ..).trans (congrArg _ (funext fun w => (told_bind ..).trans (congrArg _ (funext fun b => ?_))))
        cases b
        · rfl
        · exact told_map ..
      · rfl
    · rfl
  | lock τ q =>
    simp only [Rules.serve]
    split
    · exact told_map ..
    · rfl
variable (S)
abbrev Low := S.Other ⊕ Label S
abbrev Low.Ans : Low S → Type := Two S.Ans fun _ => Family
def Low.law : (z : Low S) → PMF (Low.Ans S z) := laws S.law fun _ => unif Family
abbrev Table := (z : Low S) → Low.Ans S z
variable {S}
def Has (c : ℝ) (f : Table S → ℝ≥0∞) : Prop := ∃ p : Prog (Low S) (Low.Ans S) Bool,
  c = (lazy (Low.law S) p (fun _ => none) true).toReal ∧ ∀ G, fixed G p true = f G
theorem Has.unique (fits : S.Fits) {c c' : ℝ} {f f' : Table S → ℝ≥0∞} (h : Has c f) (h' : Has c' f') (e : ∀ G, f G = f' G) :
    c = c' := by
  have : ∀ z, Countable (Low.Ans S z) := fun | .inl z => fits.countable z | .inr _ => inferInstanceAs (Countable Family)
  obtain ⟨p, rfl, h⟩ := h
  obtain ⟨p', rfl, h'⟩ := h'
  have le (p p' : Prog (Low S) (Low.Ans S) Bool) (e : ∀ G, fixed G p true = fixed G p' true) :
      lazy (Low.law S) p (fun _ => none) true ≤ lazy (Low.law S) p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le (Low.law S) p p' (pure false) 1 0 fun G => by rw [e, one_mul, add_zero]; exact le_self_add
  rw [le_antisymm (le p p' fun G => by rw [h, h', e]) (le p' p fun G => by rw [h, h', e])]
def worth (start : PMF σ) (h : (x : Call S) → σ → PMF (x.Reply × σ)) (B : Caller (Call.Reply S)) : ℝ≥0∞ :=
  avg start fun s => Hop.val h (fun b _ => indB b) (B ()) s
theorem pure_true (b : Bool) : PMF.pure b true = indB b := by cases b <;> simp [indB]
theorem fixed_play (g : (z : Z) → V z) {I : Type} (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) : fixed g (play f h l A) true = avg (fixed g f) fun y =>
      val (fun x s => fixed g (h x s)) (fun b s => fixed g (l b s) true) (A y.1) y.2 := by
  rw [Hop.play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
variable (G : Table S)
def look (T : Written S) : (z : Oracle S) → z.Ans S
  | .inl z => G (.inl z)
  | .inr c => (T c.1).getD (G (.inr c.1)) c.2
def armed (x : S.Data) (w : Fin 16 → S.Value) : PMF (Option Picked) := told (fun z => .pure (G (.inl z))) (S.select x w)
theorem told_curried (z : Oracle S) : told (fun z => .pure (G z)) (curried (W := fun _ => LockTag) (U := fun _ _ => LockMatrix) z) =
    .pure (look G (fun _ => none) z) := by cases z <;> exact PMF.pure_bind ..
theorem has_cells (T : Tables) (p : GameCode S Bool) : Has (lazy (Oracle.law S) p (fun _ => none) true).toReal
    fun G => told (fun z => .pure (look G (fun _ => none) z)) p true := by
  refine ⟨p.via (curried (W := fun _ => LockTag) (U := fun _ _ => LockMatrix)), ?_, fun G => ?_⟩
  · have := T.2.1 S.Other (Label S) Bool S.Ans S.law (fun _ => LockTag) (fun _ _ => LockMatrix) p
    refine congrArg (fun q : PMF Bool => (q true).toReal) (this.symm.trans ?_)
    exact congrArg (fun u : PMF Family => lazy (laws S.law fun _ => u) _ _) (unif_same ..)
  · rw [fixed_told, told_via]; simp only [told_curried]
end Graupel.Lock
