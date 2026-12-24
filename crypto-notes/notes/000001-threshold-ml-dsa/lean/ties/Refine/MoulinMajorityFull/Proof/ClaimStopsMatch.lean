import Refine.MoulinMajorityFull.Proof.ClaimStopsCouple
import Refine.MoulinMajorityFull.Proof.ClaimStopsFits
import Refine.MoulinMajorityFull.Proof.ClaimStopsZero
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def looksOf (d : Drawn) (reads : List Point) : Looks := (reads.map fun z => (⟨z, d z⟩ : (x : Point) × x.Ans)).reverse
def hostF (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (x : Frame (Move G) α)
    (s : Option P.σ × Side Nothing × Looks) :
    PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ × Side Nothing × Looks) :=
  (lawWith (hostS d) (Common.down (toSearch k P w).ν ((toSearch k P w).answer x s.1) s.2.1) s.2.2).map
    fun (r : ((Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ) × Side Nothing) × Looks) =>
      (r.1.1.1, (r.1.1.2, r.1.2, r.2))

theorem answer_ora (k : Kit G) (P : ProgFed G α) (s : Party G → Dig) {y : Move G} {t : P.σ} (hy : y.isOra = true) :
    ((toSearch k P s).answer (.call y) (some t) : Prog SCall SReply (y.Reply × Option P.σ)) =
      (fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t) := by
  show (if y.isOra = true then (fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t)
      else Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u => (fun r => (r.1, some r.2)) <$> readAs true (P.step y u t) :
        Prog SCall SReply (y.Reply × Option P.σ)) = _
  rw [if_pos hy]

theorem hostF_start (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (T : Side Nothing) (l : Looks) :
    hostF d k P w .start (none, T, l) = (tracedAt d (P.first w)).map fun r => (fun j => (k.K.gen (w j)).1, (some r.1, T, l)) := by
  simp only [hostF]
  show PMF.map _ (lawWith (hostS d) (Common.down (fun e => e.elim)
    ((fun t => (fun j => (k.K.gen (w j)).1, some t)) <$> readAs false (P.first w)) T) l) = _
  rw [down_map, distWith_map, traced_ask, PMF.map_comp, PMF.map_comp]
  rfl
theorem hostF_finish (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (a : α)
    (s : Option P.σ × Side Nothing × Looks) : hostF d k P w (.finish a) s = PMF.pure (false, s) := by
  simp only [hostF]
  exact PMF.pure_map _ _
theorem hostF_ora (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) {y : Move G} (hy : y.isOra = true) (t : P.σ)
    (T : Side Nothing) (l : Looks) :
    hostF d k P w (.call y) (some t, T, l) = (tracedAt d (P.step y 0 t)).map fun r => (r.1.1, (some r.1.2, T, l)) := by
  simp only [hostF]
  rw [show (toSearch k P w).answer (.call y) (some t) = (fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t) from
    answer_ora k P w hy]
  show PMF.map _ (lawWith (hostS d) (Common.down (fun e => e.elim) ((fun r => (r.1, some r.2)) <$> readAs false (P.step y 0 t)) T) l) = _
  rw [down_map, distWith_map, traced_ask, PMF.map_comp, PMF.map_comp]
  rfl
theorem hostF_msg (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) {y : Move G} (hy : y.isOra = false) (t : P.σ)
    (T : Side Nothing) (l : Looks) :
    hostF d k P w (.call y) (some t, T, l) = (PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u =>
      (tracedAt d (P.step y u t)).map fun r => (r.1.1, (some r.1.2, T, looksOf d r.2 ++ l)) := by
  simp only [hostF]
  rw [show (toSearch k P w).answer (.call y) (some t) = Prog.draw (PMF.uniformOfFintype (Fin 3 → Sixty)) fun u =>
    (fun r => (r.1, some r.2)) <$> readAs true (P.step y u t) from answer_msg k P w hy]
  show PMF.map _ ((PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u => lawWith (hostS d) (Common.down (fun e => e.elim)
    ((fun r => (r.1, some r.2)) <$> readAs true (P.step y u t)) T) l) = _
  rw [PMF.map_bind]
  congr 1
  funext u
  rw [down_map, distWith_map, traced_look, PMF.map_comp, PMF.map_comp]
  rfl

def served (A' : Prog (Move G) Move.Reply α) : Prog (Frame (Move G) α) (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes)) Bool :=
  (A'.serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (Frame.finish a.1) .ret
def TR (d : Drawn) (R : (x : Point) → Set x.Ans) (x : Move G) (_ : Fin 3 → Sixty) (_ l : List Point) : Prop :=
  x.isOra = false ∧ ∃ z ∈ l, d z ∈ R z
theorem anyRare_looks (d : Drawn) (R : (x : Point) → Set x.Ans) (reads : List Point) (l : Looks) :
    anyRare R (looksOf d reads ++ l) = (decide (∃ z ∈ reads, d z ∈ R z) || anyRare R l) := by
  simp only [anyRare, looksOf, List.any_append, List.any_reverse, List.any_map, Function.comp_def]
  congr 1
  by_cases h : ∃ z ∈ reads, d z ∈ R z
  · rw [decide_eq_true h]; exact List.any_eq_true.2 (by obtain ⟨z, hz, hr⟩ := h; exact ⟨z, hz, by simpa using hr⟩)
  · rw [decide_eq_false h]; exact Bool.eq_false_iff.2 fun e => h (by
      obtain ⟨z, hz, hr⟩ := List.any_eq_true.1 e; exact ⟨z, hz, by simpa using hr⟩)

theorem tsum_map_mul {X Y : Type} (p : PMF X) (φ : X → Y) (F : Y → ℝ≥0∞) :
    ∑' y, (p.map φ) y * F y = ∑' x, p x * F (φ x) := by
  rw [← PMF.bind_pure_comp]
  simp only [PMF.bind_apply, Function.comp_apply, PMF.pure_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [tsum_eq_single (φ x) fun y hy => if_neg hy]
  simp
theorem marked_ask (B : Fed G α) (g : Tables) (T : Move G → (Fin 3 → Sixty) → List Point → List Point → Prop) (y : Move G)
    (f : y.Reply → Prog (Move G) Move.Reply α) (t : B.σ) (b : Bool) (hist : List Point) :
    B.marked g T (.ask y f) t b hist = ∑' u, PMF.uniformOfFintype (Fin 3 → Sixty) u *
      ∑' r, B.step g y u t r * B.marked g T (f r.1) r.2.1 (b || decide (T y u hist r.2.2)) (y.keep hist r.2.2) := by
  simp only [Fed.marked, distOn, Fed.hostBy, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply, Function.comp_def]
theorem tsum_bind_mul {X Y : Type} (p : PMF X) (q : X → PMF Y) (F : Y → ℝ≥0∞) :
    ∑' y, (p.bind q) y * F y = ∑' x, p x * ∑' y, q x y * F y := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem marked_ask_prog (P : ProgFed G α) (g : Tables) (T : Move G → (Fin 3 → Sixty) → List Point → List Point → Prop)
    (y : Move G) (f : y.Reply → Prog (Move G) Move.Reply α) (t : P.σ) (b : Bool) (hist : List Point) :
    P.toFed.marked g T (.ask y f) t b hist = ∑' u, PMF.uniformOfFintype (Fin 3 → Sixty) u *
      ∑' x, tracedAt g.pt (P.step y u t) x * P.toFed.marked g T (f x.1.1) x.1.2 (b || decide (T y u hist x.2))
        (y.keep hist x.2) :=
  (marked_ask P.toFed g T y f t b hist).trans (tsum_congr fun u =>
    congrArg (PMF.uniformOfFintype (Fin 3 → Sixty) u * ·) (tsum_map_mul _ _ _))

theorem served_match (d : Drawn) (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (w : Party G → Dig) (g : Tables)
    (hg : g.pt = d) (R : (x : Point) → Set x.Ans) :
    ∀ (A' : Prog (Move G) Move.Reply α) (t : P.σ) (T : Side Nothing) (l : Looks) (hist : List Point),
      (lawWith (hostF d k P w) (served A') (some t, T, l)).toOuterMeasure {r | anyRare R r.2.2.2 = true} =
        P.toFed.marked g (TR d R) A' t (anyRare R l) hist := by
  intro A'
  induction A' with
  | ret a =>
    intro t T l hist
    simp only [served, Prog.serve, Prog.bind, lawWith, hostF_finish, PMF.pure_bind, Fed.marked, distOn,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
  | draw q f ih =>
    intro t T l hist
    simp only [served, Prog.serve, Prog.bind, lawWith, Fed.marked, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact tsum_congr fun b => congrArg _ (ih b t T l hist)
  | ask y f ih =>
    intro t T l hist
    refine Eq.trans ?_ (marked_ask_prog P g (TR d R) y f t (anyRare R l) hist).symm
    simp only [hg]
    simp only [served, Prog.serve, Prog.bind, lawWith, PMF.toOuterMeasure_bind_apply] at ih ⊢
    cases hy : y.isOra with
    | true =>
      rw [hostF_ora d k P w hy, tsum_map_mul]
      obtain ⟨f0, -, e⟩ := hP.ora y t hy
      have e' : ∀ u, P.step y u t = P.step y 0 t := fun u => by rw [e u, e 0]
      simp only [e']
      have tf : ∀ u (x : List Point), decide (TR d R y u hist x) = false := fun u x => by simp [TR, hy]
      simp only [tf, Bool.or_false]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact tsum_congr fun x => congrArg _ (ih x.1.1 x.1.2 T l _)
    | false =>
      rw [hostF_msg d k P w hy, tsum_bind_mul]
      refine tsum_congr fun u => congrArg _ ?_
      rw [tsum_map_mul]
      refine tsum_congr fun x => congrArg _ ?_
      rw [ih x.1.1 x.1.2 T (looksOf d x.2 ++ l) (y.keep hist x.2), anyRare_looks]
      have e : decide (TR d R y u hist x.2) = decide (∃ z ∈ x.2, d z ∈ R z) := by simp [TR, hy]
      rw [e, Bool.or_comm]
end Refine.MoulinMajorityFull
