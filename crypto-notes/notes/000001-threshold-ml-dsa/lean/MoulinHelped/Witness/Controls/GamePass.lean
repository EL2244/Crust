import MoulinHelped.Witness.Controls.GameDraw
import MoulinHelped.Witness.Controls.GameFlow
import MoulinHelped.Witness.Controls.GameWorld
open Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem G4_seeded : t4.seeded true i4 = [⟨1, by decide⟩, ⟨2, by decide⟩] := by
  have hs : t4.dealtTo true = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
    show (t4.parties.sort (· ≤ ·)) = _
    rw [t4_old, Fin.sort_univ]; decide
  have hd : t4.dealers = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
    show (t4.parties.sort (· ≤ ·)).take (2 * 1 + 1) = _
    rw [t4_old, Fin.sort_univ]; decide
  simp only [Task.seeded, hs, hd]
  decide

theorem seeded4 (b : Bool) : t4.seeded b i4 = [⟨1, by decide⟩, ⟨2, by decide⟩] := by
  cases b
  · have hd : t4.dealers = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
      show (t4.parties.sort (· ≤ ·)).take (2 * 1 + 1) = _
      rw [t4_old, Fin.sort_univ]; decide
    have hs : t4.dealtTo false = t4.dealers := rfl
    simp only [Task.seeded, hs, hd]
    decide
  · exact G4_seeded
theorem keys4 (T : Table G4) (j : Party G4) (hj : j ≠ i4) : (o4 T).streams j = 0 := by
  simp [o4, corrupt_of_ne j hj]
theorem nth0 {n : ℕ} : nth (0 : Fin n → Twin) = 0 := funext fun i => by unfold nth; split_ifs <;> rfl
theorem through_zero {ι : Type} (x : ι → ℕ) (s : Finset ι) (v : ι → Vals) (hv : ∀ a ∈ s, v a = 0) (e : ℕ) :
    through x s v e = 0 := Finset.sum_eq_zero fun a ha => by rw [hv a ha, smul_zero]
theorem points_zero (T : Table G4) (b : Bool) : P0.points t4 i4 (o4 T) b = 0 := by
  have hc : (o4 T).curve t4 i4 b (G4.point i4) = 0 := by
    refine through_zero _ _ _ (fun a ha => ?_) _
    have ha' : a ≠ i4 := by rw [seeded4] at ha; revert a; decide
    simp [keys4 T a ha', nth0]
  have hg : (fun j => if j = i4 then (o4 T).curve t4 i4 b (G4.point i4) else if t4.Unseeded b j i4 then
      (o4 T).received b j - nth (((o4 T).streams j).2 (.deal b)) else nth (((o4 T).streams j).2 (.point b))) = 0 := by
    funext j
    by_cases hj : j = i4
    · simp [hj, hc]
    · simp [hj, o4, corrupt_of_ne j hj, nth0]
  unfold Plan.points
  split_ifs
  · rw [hg]; funext n; simp [Plan.outputs, cut]
  · rfl
theorem points_zero' (T : Table G4) (b : Bool) :
    P0.points t4 i4 ⟨fun j => if j ∈ G4.corrupt then 0 else (T i4 j, T j i4), 0, 0⟩ b = 0 := points_zero T b
theorem avg_pmf_pure {α : Type} (x : α) (φ : α → ℝ≥0∞) : avg (PMF.pure x) φ = φ x := avg_pure_m x φ
theorem U4_enter (e : Entry G4) (s : (U4 G4).σ) : (U4 G4).enter e s =
    PMF.pure (.quiet, ((if s.1.isNone ∧ e.transcript.task.receivers = ∅ then some (e.out .keyMask 0).1 else s.1 : Option Fp), s.2)) := rfl

def st (x : Option Fp) (b : Bool) : (U4 G4).σ := (x, b)
theorem U4_enter' (e : Entry G4) (s : (U4 G4).σ) : (U4 G4).enter e s =
    PMF.pure (.quiet, st (if s.1.isNone ∧ e.transcript.task.receivers = ∅ then some (e.out .keyMask 0).1 else s.1) s.2) := rfl
theorem pay4_st (g : Fp) (x : Option Fp) (b : Bool) : pay4 G4 g (st x b) = if b = false ∧ x = some g then 1 else 0 := rfl

theorem pass_right {T : Table G4} {w : World G4} {m : Outgoing G4 (PartyState G4)}
    {k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} {a : PrepRun G4} (h : Inv 9 T w m k a)
    (hsp : m.spread = false) (r : Broadcast G4) (hls : m.lists → r.list i4 = (m.body (o4 T)).entry i4) {κ : PrepResult G4}
    (hk : k r r.list = .done κ) (hκ : ∀ o, κ.out i4 o .keyMask 0 = ((P0.points t4 i4 o true 0).1, 0)) (σ : (U4 G4).σ)
    (h1 : σ.1 = none) (h2 : σ.2 = false) :
    avg (step ρ0 (μ4 false (·.redraw ρ0) 0) (.reply 0 r p0) (w, σ)) (fun y => pay4 G4 0 y.2.2) = 1 := by
  have ht := take_ok a w.tags (fun j => 9 = 2 ∧ w.KeysDiffer a j) r h.seat h.wait h.log hsp hls
  have hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G4).sid = some rid4 := by
    have hne : a.transcript.past ≠ [] := fun he => by have := h.length; rw [he] at this; simp at this
    simp [Transcript.sid, List.getLast?_cons, h.task, h.first, rid4]
  have hl : List.lookup rid4 w.tables = some T := by rw [h.tables]; simp [List.lookup]
  have htr : a.transcript.task.attempts = 0 := by rw [h.task]; rfl
  simp only [step, answer, h.runs, List.getElem?_cons_zero, ht, h.length, OfNat.ofNat_ne_zero, false_and, if_false, hr,
    hl, Option.isSome_some, if_true, htr, ne_eq, not_true_eq_false, and_false, pure_bind]
  simp only [hk, World.settle, World.commit, h.own, own0, p0, hands_zero, ite_self, hr, Option.elim, h.passed, List.lookup,
    Option.isSome_none, Bool.false_eq_true, if_false, μ4, mode', false_and, not_lt_zero, and_false, exists_false,
    List.nil_append, U4_enter,
    World.own, Option.bind, hl, h.seat]
  simp only [map_pure, pure_bind, StateT.run_map, StateT.run, pmf_pure', PMF.pure_map, Functor.map,
    StateT.map, bind, StateT.bind, PMF.pure_bind, Option.isNone_none, t4_new, h.task, true_and, if_true,
    List.lookup, beq_self_eq_true, Option.getD_some, Option.getD_none, hl]
  simp only [pure, StateT.pure, PMF.pure_bind, PMF.pure_map, avg_pure_m, h.tables, List.lookup, beq_self_eq_true,
    Option.getD_some, Pi.add_apply, hκ, hands_zero, points_zero', Pi.zero_apply, Prod.fst_add, Prod.fst_zero, add_zero]
  simp only [U4_enter, PMF.pure_bind, PMF.pure_map, avg_pmf_pure]
  simp [pay4, h1, h2, hκ, points_zero', Pi.single_apply, t4_new]
  erw [PMF.pure_bind, PMF.pure_map, avg_pmf_pure]
  simp
theorem two_ne : (2 : Fp) ≠ 0 := by decide
theorem Z4_ne : (vanishing (G := G4) 0 i4).1 ≠ 0 := by
  have hs : G4.members 0 ∩ G4.corrupt = {⟨1, by decide⟩, ⟨2, by decide⟩} := by rw [G4_on_zero, univ_inter]; rfl
  rw [vanishing, hs, Prod.fst_prod, Finset.prod_pair (by decide)]
  have hp : ∀ n : ℕ, ((n : Twin)).1 = (n : Fp) := fun n => rfl
  simp only [Prod.fst_sub, Prod.fst_mul, Prod.fst_one, Prod.fst_inv]
  have h1 : (G4.point i4 : Fp) = 1 := by show ((0 + 1 : ℕ) : Fp) = 1; simp
  have h2 : (G4.point ⟨1, by decide⟩ : Fp) = 2 := by show ((1 + 1 : ℕ) : Fp) = 2; norm_num
  have h3 : (G4.point ⟨2, by decide⟩ : Fp) = 3 := by show ((2 + 1 : ℕ) : Fp) = 3; norm_num
  rw [hp, hp, hp, h1, h2, h3, one_mul, one_mul]
  have h3' : (3 : Fp) ≠ 0 := by decide
  refine mul_ne_zero ?_ ?_
  · intro h; have := sub_eq_zero.1 h; rw [eq_comm, inv_eq_one] at this; exact one_ne_zero (by linear_combination this)
  · intro h; have := sub_eq_zero.1 h; rw [eq_comm, inv_eq_one] at this
    have : (2 : Fp) = 0 := by linear_combination this
    exact two_ne this
theorem added_m (W : World G4) (A : PrepRun G4) (ha : A.transcript.task = t4) (κ : PrepResult G4) (b : OutputShares) (π : Table G4) :
    (W.added A κ b π i4 .keyMask 0).1 = (vanishing (G := G4) 0 i4).1 * ((b .keyMask 0).1 - (W.secrets A κ .keyMask 0).1) := by
  simp only [World.added, ha, Pi.add_apply, shiftTo, t4, Task.committee]
  simp [Pi.single_apply]
theorem inner_eq (W : World G4) (A : PrepRun G4) (ha : A.transcript.task = t4) (κ : PrepResult G4) (u : Fp) (b : OutputShares) :
    avg (unif (Table G4)) (fun π => if some (u + (W.added A κ b π i4 .keyMask 0).1) = some 0 then (1 : ℝ≥0∞) else 0) =
      if (vanishing (G := G4) 0 i4).1 * (b .keyMask 0).1 + (u - (vanishing (G := G4) 0 i4).1 * (W.secrets A κ .keyMask 0).1) = 0 then 1 else 0 := by
  have hp : (u + (vanishing (G := G4) 0 i4).1 * ((b .keyMask 0).1 - (W.secrets A κ .keyMask 0).1) = 0) ↔
      ((vanishing (G := G4) 0 i4).1 * (b .keyMask 0).1 + (u - (vanishing (G := G4) 0 i4).1 * (W.secrets A κ .keyMask 0).1) = 0) := by
    constructor <;> intro h <;> linear_combination h
  simp only [added_m W A ha, Option.some.injEq, hp]
  exact Tool.Hyb.avg_const _ _
theorem U4_lose (s : (U4 G4).σ) : (U4 G4).lose s = st s.1 true := rfl
theorem st_fst (x : Option Fp) (b : Bool) : (st x b).1 = x := rfl
theorem st_snd (x : Option Fp) (b : Bool) : (st x b).2 = b := rfl

theorem pass_wrong {T : Table G4} {w : World G4} {m : Outgoing G4 (PartyState G4)}
    {k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} {a : PrepRun G4} (h : Inv 9 T w m k a)
    (hsp : m.spread = false) (r : Broadcast G4) (hls : m.lists → r.list i4 = (m.body (o4 T)).entry i4) {κ : PrepResult G4}
    (hk : k r r.list = .done κ) (σ : (U4 G4).σ) (h1 : σ.1 = none) (h2 : σ.2 = false) :
    avg (step ρ0 (μ4 true (·.redraw ρ0) 1) (.reply 0 r p0) (w, σ)) (fun y => pay4 G4 0 y.2.2) ≤
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have ht := take_ok a w.tags (fun j => 9 = 2 ∧ w.KeysDiffer a j) r h.seat h.wait h.log hsp hls
  have hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G4).sid = some rid4 := by
    have hne : a.transcript.past ≠ [] := fun he => by have := h.length; rw [he] at this; simp at this
    simp [Transcript.sid, List.getLast?_cons, h.task, h.first, rid4]
  have hl : List.lookup rid4 w.tables = some T := by rw [h.tables]; simp [List.lookup]
  have htr : a.transcript.task.attempts = 0 := by rw [h.task]; rfl
  simp only [step, answer, h.runs, List.getElem?_cons_zero, ht, h.length, OfNat.ofNat_ne_zero, false_and, if_false, hr,
    hl, Option.isSome_some, if_true, htr, ne_eq, not_true_eq_false, and_false, pure_bind]
  simp only [hk, World.settle, World.commit, h.own, own0, p0, hands_zero, ite_self, hr, Option.elim, h.passed, List.lookup,
    Option.isSome_none, Bool.false_eq_true, if_false, μ4, mode', true_and, World.own, Option.bind, hl, h.seat]
  split_ifs with hS hI
  · simp only [Functor.map, StateT.map, bind, StateT.bind, StateT.run, Above.pick, pure, StateT.pure, U4_enter',
      PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.bind_pure_comp]
    simp only [Tool.Hyb.avg_bind', Tool.Hyb.avg_map, avg_pmf_pure, PMF.pure_bind, PMF.pure_map, h1, h2,
      Option.isNone_none, h.task, t4_new, true_and, if_true, List.lookup, beq_self_eq_true, Option.getD_some,
      Option.getD_none, hl, List.nil_append, Pi.add_apply, Prod.fst_add, pay4_st]
    simp only [Transcript.afterCommit, if_pos (show t4.slots = 0 from rfl), t4_new, eq_self_iff_true, if_true]
    simp (disch := rfl) only [inner_eq]
    exact redraw_hit _ _ κ rfl (by show 3 ≤ (r :: a.transcript.past).length; simp [h.length]) _ _ 0 Z4_ne
  · exact absurd ⟨0, by simp [World.index, hr, h.tables], by decide⟩ hI
  · simp only [Functor.map, StateT.map, bind, StateT.bind, StateT.run, pure, StateT.pure, U4_lose, U4_enter',
      PMF.pure_bind, st_fst, st_snd]
    simp only [Tool.Hyb.avg_map, avg_pmf_pure, PMF.pure_bind, pay4_st, Bool.true_eq_false, false_and, if_false]
    simp
end MoulinHelped.Ablation.Game
