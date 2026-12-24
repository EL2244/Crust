import Adaptive.LosesSide
import Moulin.LosesAligned
/-! Controls: the statements on last calls under adaptive corruption bound the static games, with the same budgets. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Control Classical
open E2E (Y tab encRespPt partPt)

variable {α β τ : Type} {W : Num → Com} {code : Entry → Lang.Proc} {z : Size} {ν : Nat} {γ : Rat}
/-- The named processes that exist. -/
def extant (w : World Store) (h : α → Nat) (l : List α) : List α := l.filter fun x => w.procs[h x]?.isSome
theorem stand_owned {w : World Store} {t : τ} (o : Owned W w) (h : α → Nat) (l : List α) : State.stand (W, w, t) h l = extant w h (l.take 128) :=
  List.filter_congr fun x _ => by
    dsimp only
    cases e : w.procs[h x]? with
    | none => rfl
    | some P => exact decide_eq_true (o.2 P (List.mem_of_getElem? e))
theorem answers_extant (m : Machine XQ Store) (w : World Store) : ∀ l, answers m w (extant w (·.1) l) = answers m w l
  | [] => rfl
  | x :: l => by
    have := answers_extant m w l
    simp only [extant] at this ⊢
    cases e : w.procs[x.1]? <;> simp only [List.filter_cons, e, answers, this, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false]
theorem tries_extant (m : Machine XQ Store) (w : World Store) (a pts) : ∀ l, tries m w a pts (extant w (·.1) l) = tries m w a pts l
  | [] => rfl
  | x :: l => by
    have := tries_extant m w a pts l
    simp only [extant] at this ⊢
    cases e : w.procs[x.1]? <;> simp only [List.filter_cons, e, tries, this, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false]
theorem end_mono (T : Orc α) (U : α → Orc β) {p p' : α → β → Bool} (h : ∀ a b, p a b = true → p' a b = true) :
    ((T.bind fun a => (U a).map (p a)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ ((T.bind fun a => (U a).map (p' a)).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  unfold Pr
  simp only [Prog.E_run_bind, Prog.E_run_map]
  refine E_mono _ fun r => E_mono _ fun s => ?_
  cases c : p r.1 s.1
  · rw [ind_false]; exact ind_nonneg _
  · rw [h _ _ c]
theorem extant_nodup {w : World Store} {h : α → Nat} {l : List α} (n : (l.map h).Nodup) : ((extant w h l).map h).Nodup :=
  n.sublist (List.filter_sublist.map h)
/-- **The games on last calls with adaptive corruption hold the static ones.** -/
theorem alignedA_static {red} (h : AlignedA code red) {A} (s : Static W A z ν γ) :
    Below (astrayWith (fun _ _ => True) code W A) (checks z ν) (red W (raised A) z) z 128 γ := by
  have k := h W _ z ν γ s.within
  rw [chance, stepA, raised_case (even0 _) _ (fin' := fun r => (answers (codeMachine code) r.2.1 (r.1.take 128)).map fun l =>
    decide (astray W r.2.1 (extant r.2.1 (·.1) (r.1.take 128)) l)) (fun a s o => by dsimp only; rw [stand_owned o, answers_extant]) A _ _ owned_start,
    via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  unfold astrayWith
  exact end_mono _ _ fun a b y => decide_eq_true ((@of_decide_eq_true _ (_) y).2.imp_right (Or.imp_right fun x => ⟨x.1, extant_nodup x.2.1, x.2.2⟩))
theorem lockedA_static {red} (h : LockedA code red) {A} (s : Static W A z ν γ) :
    Below (lockedWith (fun _ _ => True) code W A) (checks z ν) (red W (raised A) z) z 128 γ := by
  have k := h W _ z ν γ s.within
  rw [chance, stepA, raised_case (even0 _) _ (fin' := fun r => (tries (codeMachine code) r.2.1 .free (fun g x => tab 61 (encRespPt g x)) (r.1.take 128)).map fun l =>
    decide (unlocked (W, r.2) l)) (fun a s o => by dsimp only; rw [stand_owned o, tries_extant]) A _ _ owned_start, via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  unfold lockedWith triedWith
  exact end_mono _ _ fun a b y => decide_eq_true ((@of_decide_eq_true _ (_) y).2)
theorem partedA_static {red} (h : PartedA code red) {A} (s : Static W A z ν γ) :
    Below (partedWith (fun _ _ => True) code W A) (checks z ν + (z.all 128 : Rat) ^ 2 / 2 ^ 512) (red W (raised A) z) z 128 γ := by
  have k := h W _ z ν γ s.within
  rw [chance, stepA, raised_case (even0 _) _ (fin' := fun r => (tries (codeMachine code) r.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (r.1.take 128)).map
    fun l => decide (unparted (W, r.2) ((extant r.2.1 (·.1) (r.1.take 128)).map (·.1)) l)) (fun a s o => by dsimp only; rw [stand_owned o, tries_extant])
    A _ _ owned_start, via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  unfold partedWith triedWith
  exact end_mono _ _ fun a b y => decide_eq_true ((@of_decide_eq_true _ (_) y).2.imp_right (Or.imp_right fun x => ⟨x.1, extant_nodup x.2.1, x.2.2⟩))
/-- The plays of the controls meet these premises. -/
theorem rally_static {M : Meet} {L pts} {f : List Y → Nat × Nat → α} (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hγ : Spread γ)
    (hl : L.length ≤ 128) (hp : pts.length ≤ 128) : let N := (W M.d).N
    Static W (rally M W L pts f) ⟨pts.length, 2 * N + 3 * L.length, N, L.length, L.length, L.length⟩ ν γ := by
  have l : (W M.d).N ≤ 128 := (hW _).1.2.2.2.1
  obtain ⟨b1, b2, b3, b4, b5⟩ := rally_budget (W := W) (M := M) (L := L) (pts := pts) (f := f)
  exact ⟨hW, hγ, by dsimp only; omega, by dsimp only; omega, b1, b2, b3, b4, b5, (keys_budget (a := 0) (b := 0) (fun _ => rfl) (fun _ _ => rfl)
    (gather_budget (x := 0) (y := 0) (z := 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (peer_budget (x := 0) (fun _ => rfl) pts _) L 0) _).mono (by dsimp only; omega)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.alignedA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.alignedA_static
/-- info: 'Threshold.Moulin.Toy.lockedA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.lockedA_static
/-- info: 'Threshold.Moulin.Toy.partedA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.partedA_static
/-- info: 'Threshold.Moulin.Toy.rally_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.rally_static
