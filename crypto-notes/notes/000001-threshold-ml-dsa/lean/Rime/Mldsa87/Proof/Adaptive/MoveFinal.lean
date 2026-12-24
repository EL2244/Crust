import Rime.Mldsa87.Proof.Adaptive.Event
import Rime.Mldsa87.Proof.Adaptive.MoveAgree
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem under_log (l : Log ρ W) (gid : Dig) :
    under (G := setting ρ (recast W cs)) (mvLog cs l) gid = (under (G := setting ρ W) l gid).map fun y => (y.1, mvNote cs y.2) := by
  simp only [under, mvLog, List.filter_map, List.map_map]; rfl
theorem note_inj : Injective (mvNote (W := W) cs) := fun a b e => by
  cases a <;> cases b <;> simp_all [mvNote]
theorem mem_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j} {y : Note (setting ρ W)} :
    (j, mvNote cs y) ∈ l.map (fun y => (y.1, mvNote cs y.2)) ↔ (j, y) ∈ l :=
  List.mem_map_of_injective (f := Prod.map id (mvNote cs)) (a := (j, y)) (injective_id.prodMap (note_inj cs))
theorem contents_mv (l : List (Fin ρ.n × Note (setting ρ W))) :
    sessionIds (G := setting ρ (recast W cs)) (l.map fun y => (y.1, mvNote cs y.2)) = sessionIds (G := setting ρ W) l := by
  unfold sessionIds
  rw [List.filterMap_map]
  exact congrArg (fun g => (List.filterMap g _).toFinset) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
theorem runs_mv (s : Model.State ρ W) (j : Fin ρ.n) : (mvState cs s).runs.countP (·.1 = j) = s.runs.countP (·.1 = j) := by
  simp only [mvState, List.countP_map, comp_def]
theorem within_iff (k : Counts) (least : Prop) (D : Finset (Fin ρ.n)) (s : Model.State ρ W) :
    Within k least D (mvState cs s) ↔ s.runs.length ≤ k.qRun ∧ (∃ j ∉ D, (least ∨ j = cs.2) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
      s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid, (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧
        #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS := by
  unfold Within
  simp only [runs_mv]
  refine and_congr (by simp only [mvState, List.length_map]) (and_congr Iff.rfl
    (and_congr (iff_of_eq (congrArg (· ≤ k.qOff) ?_)) (forall_congr' fun gid => ?_)))
  · simp only [mvState, mvLog, List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, _, n⟩ => by cases n <;> rfl)
  · rw [show (mvState cs s).log = mvLog cs s.log from rfl, under_log]
    refine and_congr (iff_of_eq (congrArg (· ≤ k.qC) ?_)) (iff_of_eq (congrArg (fun l => #l ≤ k.qS) (contents_mv cs _)))
    rw [List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
theorem within_mv (hh : cs.2 = W.h) (k : Counts) (least : Prop) (D : Finset (Fin ρ.n)) (s : Model.State ρ W) :
    Within k least D (mvState cs s) ↔ Within k least D s := by
  rw [within_iff, hh]; rfl
theorem bind_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j : Fin ρ.n} {S : SignerSet (setting ρ (recast W cs))} {c m} :
    (j, Note.bind S c m) ∈ l.map (fun y => (y.1, mvNote cs y.2)) ↔ (j, Note.bind (G := setting ρ W) S c m) ∈ l :=
  mem_mv (W := W) cs (y := .bind S c m)
theorem give_mv {l : List (Fin ρ.n × Note (setting ρ W))} {j : Fin ρ.n} {c m} :
    (j, Note.answer c m) ∈ l.map (fun y => (y.1, mvNote cs y.2)) ↔ (j, Note.answer (G := setting ρ W) c m) ∈ l :=
  mem_mv (W := W) cs (y := .answer c m)
theorem spent_mv (s : State ρ W) (gid : Dig) (msg : Bytes) : spent (mvAState cs s) gid msg = spent s gid msg := by
  unfold spent
  rw [show (mvAState cs s).1.log = mvLog cs s.1.log from rfl, under_log]
  exact congrArg (s.2.bad ∪ ·) (filter_congr fun j _ => exists_congr fun S => exists_congr fun con => bind_mv cs)
theorem released_mv (B : Finset (Fin ρ.n)) (l : List (Fin ρ.n × Note (setting ρ W))) (y : Bytes) :
    Released (W := recast W cs) B (l.map fun y => (y.1, mvNote cs y.2)) y ↔ Released B l y := by
  unfold Released
  exact exists_congr fun S => exists_congr fun con => exists_congr fun k => and_congr
    (exists_congr fun j => exists_congr fun m => bind_mv cs)
    (forall_congr' fun j => imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun pts => and_congr (give_mv cs) Iff.rfl)))
theorem under_honest (s : State ρ W) (gid : Dig) :
    under (G := setting ρ (recast W cs)) ((mvAState cs s).1.log.filter (·.2.1 ∉ (mvAState cs s).2.bad)) gid =
    (under (G := setting ρ W) (s.1.log.filter (·.2.1 ∉ s.2.bad)) gid).map fun y => (y.1, mvNote cs y.2) := by
  simp only [mvAState, mvState, mvLog, under, List.filter_map, List.map_map]; rfl
theorem wins_iff (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (s : State ρ W) (gid : Dig) (msg y : Bytes) :
    Wins c k least weak (mvAState cs s) gid msg y ↔
      if weak then #(spent s gid msg) < c ∧ Within k least (spent s gid msg) (mvState cs s.1)
      else #s.2.bad < c ∧ ¬ Released s.2.bad (under (G := setting ρ W) (s.1.log.filter (·.2.1 ∉ s.2.bad)) gid) y ∧
        Within k least s.2.bad (mvState cs s.1) := by
  unfold Wins
  rw [spent_mv, under_honest, released_mv]
  rfl
theorem wins_mv (hh : cs.2 = W.h) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (s : State ρ W) (gid : Dig) (msg y : Bytes) :
    Wins c k least weak (mvAState cs s) gid msg y ↔ Wins c k least weak s gid msg y := by
  rw [wins_iff]
  simp only [within_mv cs hh]
  rfl
theorem fits_iff (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) (s : State ρ W) (gid : Dig) (msg : Bytes) :
    Fits k least weak C (mvAState cs s) gid msg ↔
      if weak then spent s gid msg ⊆ C ∧ ∃ j ∉ C, (least ∨ j = cs.2) ∧ s.1.runs.countP (·.1 = j) ≤ k.qG else s.2.bad = C := by
  unfold Fits
  rw [spent_mv]
  simp only [show (mvAState cs s).1 = mvState cs s.1 from rfl, runs_mv]
  rfl
theorem fits_mv (hh : cs.2 = W.h) (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) (s : State ρ W) (gid : Dig)
    (msg : Bytes) : Fits k least weak C (mvAState cs s) gid msg ↔ Fits k least weak C s gid msg := by
  rw [fits_iff, hh]; rfl
theorem fits_party (c : ℕ) (k : Counts) (weak : Bool) (C : Finset (Fin ρ.n)) (s : State ρ W) (gid : Dig) (msg y : Bytes)
    (hw : Wins c k True weak s gid msg y) (hf : Fits k True weak C s gid msg) :
    ∃ h ∉ C, Wins c k False weak (mvAState (C, h) s) gid msg y ∧ Fits k False weak C (mvAState (C, h) s) gid msg := by
  cases weak with
  | true =>
    simp only [Wins, Fits, if_true] at hw hf
    obtain ⟨sub, h, hC, -, hR⟩ := hf
    obtain ⟨few, a, -, b⟩ := hw
    refine ⟨h, hC, (wins_iff ..).2 ?_, (fits_iff ..).2 ?_⟩
    · rw [if_pos rfl]
      exact ⟨few, (within_iff ..).2 ⟨a, ⟨h, fun e => hC (sub e), .inr rfl, hR⟩, b⟩⟩
    · rw [if_pos rfl]
      exact ⟨sub, h, hC, .inr rfl, hR⟩
  | false =>
    simp only [Wins, Fits, Bool.false_eq_true, if_false] at hw hf
    obtain ⟨few, no, a, ⟨h, hB, -, hR⟩, b⟩ := hw
    refine ⟨h, hf ▸ hB, (wins_iff ..).2 ?_, (fits_iff ..).2 ?_⟩
    · rw [if_neg Bool.false_ne_true]
      exact ⟨few, no, (within_iff ..).2 ⟨a, ⟨h, hB, .inr rfl, hR⟩, b⟩⟩
    · rw [if_neg Bool.false_ne_true]
      exact hf
theorem judge_up (E : Dig → Bytes → Bytes → Prop) (f : Output ρ W) (s : Model.State ρ W) :
    judge E (mvOut cs f) (mvState cs s) = (judge E f s).via (ren cs) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases params with
  | none => rfl
  | some p =>
    simp only [judge, mvOut, mvState, Option.map_some, Option.elim_some, check_up, run_up, Hop.via_bind, bind_map_left]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => rfl
    | some k' =>
      simp only [Option.map_some, Option.elim_some, Hop.via_bind, Hop.via_pure, via_pointOf]
      rfl
theorem via_call_self {Q : Type} {R : Q → Type} (p : Prog Q R α) : p.via (fun x => call x) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
