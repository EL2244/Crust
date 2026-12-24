import Graupel.LockHides.Proof.Early
import Graupel.LockHides.Proof.Layered
/-! # A reduction at a fixed table -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} (G : Table S) (real : Bool) (m : Fin 5)
def sided : (z : Oracle S ⊕ Empty) → Two (Oracle.Ans S) Nothing z
  | .inl z => look G (fun _ => none) z
  | .inr e => e.elim
theorem has_sided (T : Tables) (ν) (p : Prog (Oracle S ⊕ Empty) (Two (Oracle.Ans S) Nothing) Bool) :
    Has (lazy (laws (Oracle.law S) ν) p (fun _ => none) true).toReal fun G => fixed (sided G) p true := by
  let r : (z : Oracle S ⊕ Empty) → GameCode S (Two (Oracle.Ans S) Nothing z) := fun | .inl z => call z | .inr e => e.elim
  have back : (p.via r).via (fun z => id <$> call (Sum.inl z)) = p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask z k ih =>
      rcases z with z | e
      · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
      · exact e.elim
  have := T.1 _ _ _ _ (Two (Oracle.Ans S) Nothing) (Oracle.law S) (laws (Oracle.law S) ν) Sum.inl (fun _ => id) (p.via r)
    Sum.inl_injective fun _ => PMF.map_id _
  rw [back] at this
  rw [this]
  refine (has_cells T _).congr fun G => ?_
  rw [told_via, fixed_told]
  refine congrArg (told · p true) (funext fun z => ?_)
  rcases z with z | e
  · exact told_call ..
  · exact e.elim
def replies (D : LockSecret) : (y : Unit ⊕ Oracle S) → PMF (Two (fun _ => GridSample S.N) (Oracle.Ans S) y)
  | .inl _ => gridSample S.N real D
  | .inr z => .pure (look G (fun _ => none) z)
abbrev Solving (S : Setting) := (Attempts S (Family × (LockTag → Fin 64 → GridSample S.N)) × (Fin 5 → LockSecret) × Written S) × LockSecret
def solverLaw (x : Call S) (s : Solving S) : PMF (x.Reply × Solving S) :=
  (((planting S m).told (replies G real s.2)).serve x s.1).map fun r => (r.1, r.2, s.2)
variable {D : LockSecret}
theorem solving_read (s z) : ((planting S m).told (replies G real D)).read s z = .pure (look G s.2 z) := by
  rcases z with z | c
  · exact told_call (replies G real D) (Sum.inr (Sum.inl z))
  · simp only [Rules.told, planting, readCell, look]
    cases s.2 c.1
    · exact told_call (replies G real D) (Sum.inr (Sum.inr c))
    · rfl
theorem solving_opens (τ s) : ((planting S m).told (replies G real D)).opens τ s = (values S).bind fun w =>
    (unif (Fin 16 → Family)).map fun o => (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o) := rfl
theorem solving_arm : ((planting S m).told (replies G real D)).select = armed G := by
  funext x w
  simp only [Rules.told, planting, told_via, told_call]; rfl
theorem solving_answer (k a e q s) : ((planting S m).told (replies G real D)).answer k a e q s = planted S m a e.1 e.2 q s.1 :=
  told_sample ..
theorem solving_picked (k a s) : ((planting S m).told (replies G real D)).picked k a s = (unif Family).bind fun F =>
    (hidden S.N real m).map fun y => ((F, kept real m D y a F), s.1, update s.2 k (some F)) := by
  let out (z : Family × (Fin (plantCount m) → LockMatrix)) := (hidden S.N real m).map fun y =>
    ((z.1, extend (plantTag m a.v) (fun e r => joined real (z.2 e r) D (y e r)) (blank S.N)), s.1, update s.2 k (some z.1))
  have law := congrArg (PMF.bind · out) (plant_law m a.v)
  simp only [PMF.bind_bind, PMF.bind_map, comp_def] at law
  refine Eq.trans ?_ law
  simp only [Rules.told, planting, told_bind, told_each, told_call, told_sample, told_pure, replies, rows_eq, PMF.bind_bind,
    PMF.bind_map, comp_def]
  refine Eq.trans (congrArg _ (funext fun A => PMF.bind_comm ..)) (PMF.bind_comm ..)
def seen (s : Mid S × (S.Attempt → Hidden S.N m)) : Solving S :=
  ((s.1.1.dress fun τ _ a F => (F, kept real m (s.1.2.1 m) (s.2 τ) a F), update s.1.2.1 m 0, s.1.2.2), s.1.2.1 m)
theorem solverLaw_eq (x : Call S) (s) :
    solverLaw G real m x (seen real m s) = (early G real m x s).map fun r => (r.1, seen real m r.2) := by
  obtain ⟨⟨t, D, T⟩, g⟩ := s
  unfold solverLaw seen
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [early, serve_ora, solving_read, middle, pmf_map, PMF.pure_map]
  · by_cases h : t.Opens τ
    swap; · simp only [early, if_neg h, serve_late _ (mt dress_opens.1 h), pmf_pure, PMF.pure_map]
    have off (y) (τ') (e : τ' ≠ τ) : (fun _ a F => (F, kept real m (D m) (update g τ y τ') a F)) =
        fun (_ : Common.Seed) a F => (F, kept real m (D m) (g τ') a F) := by rw [update_of_ne e]
    rw [early, if_pos h, serve_opens _ h, serve_opens _ (dress_opens.2 h)]
    simp only [solving_opens, solving_arm, middle, pmf_bind, PMF.bind_bind, PMF.map_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => congrArg _ (funext fun b => ?_)))
    cases b with
    | none =>
      simp only [Rules.after, pmf_pure, PMF.pure_map, PMF.pure_bind, PMF.map_comp, comp_def, dress_mark (off _)]
      exact (PMF.bind_const ..).symm
    | some a =>
      simp only [Rules.after, solving_picked, pmf_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, dress_mark (off _), Stage.dress,
        update_self]
  · by_cases h : t.Waits τ
    swap; · simp only [early, serve_idle _ h, serve_idle _ (mt dress_waits.1 h), pmf_pure, PMF.pure_map]
    obtain ⟨c, a, e, h⟩ := h
    rw [early, serve_ready _ h, serve_ready _ (dress_ready h)]
    simp only [solving_answer, middle, given, pmf_map, PMF.map_comp, comp_def, dress_close]
end Graupel.Lock
