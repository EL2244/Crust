import MoulinMajority.Adaptive.Counted.Proof.Code.GameLists
import MoulinMajority.Adaptive.Counted.Proof.Code.SimLast
import MoulinMajority.Adaptive.Counted.Proof.EndingCaps
import MoulinMajority.Adaptive.Counted.Proof.Plan
/-! # The last step -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code.Last
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Simulator
variable {G : Setup}

theorem hints_made : Made (2 ^ 11) fun c => ∀ E b (σ : Sig) w, sized b σ w → Ev E w (KeyOnly.weight σ.h ≤ 55) (sized 2) c (2 ^ 21) := by
  apply Exists.intro; refine ⟨fun E b σ w h => ?_, ?_⟩
  · have H : Ev E w σ.h (table (sized 2)) _ _ := (Box.loadSig_made.spec E b σ w h).comp fun u g => (ev_snd'' g.2).comp fun _ g => ev_snd'' g.2
    exact (Ev.once (f := fun x : Vec 6 Bool => #{i | x i} ≤ 55) H fun _ => Ev.want).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem trim_made (all : Bool) : Made (2 ^ 16) fun c => ∀ E β (o : Win) w, 2 ^ 20 ≤ β → sized β o w → Ev E w (trim all o) (sized β) c (2 ^ 22) := by
  have s : (code (Win.key 0 (fun _ => 16, 0))).size ≤ 2 ^ 15 := by decide +kernel
  have : Sized (quote (code (Win.key 0 (fun _ => 16, 0)))) (2 ^ 15) := ⟨(size_quote _).trans_le s⟩
  have : Sized (Cost.Code.num all.toNat) 2 := ⟨by cases all <;> decide⟩
  refine ⟨.ite (.ite .fst (.num all.toNat) (.comp hints_made.code (.comp .snd (.comp .snd .snd)))) .id (quote (code (Win.key 0 (fun _ => 16, 0)))),
    fun E β o w l h => ?_, Sized.out.trans (by decide +kernel)⟩
  have P : Ev E w (o.Stock all) (sized 2) (.ite .fst (.num all.toNat) (.comp hints_made.code (.comp .snd (.comp .snd .snd)))) (2 ^ 21 + 10) := by
    obtain ⟨rfl, h⟩ := h
    have A (u : Val) : Ev E u (all = true) (sized 2) (.num all.toNat) 2 := by cases all; exacts [(ev_false (by simp)).le one_le_two, ev_true rfl]
    refine ((ev_fst' (r := fun _ u => u = (code o).fst) (x := ()) rfl).branch (p := (code o).fst ≠ num 0) (m' := 2) (m'' := 2 ^ 21 + 6)
      (fun _ e => by simp [e]) (fun e => ?_) fun e => ?_).le (by norm_num)
    · cases o; exacts [absurd rfl e, A _, A _, A _]
    · cases o with
      | forged n x σ =>
        exact (Ev.comp (e := σ) (r := sized β) ⟨_, 5, rfl, ⟨rfl, by simp only [code, Val.snd, Val.size] at h ⊢; omega⟩, le_rfl⟩
          (hints_made.spec E β σ)).le (by omega)
      | _ => cases not_not.1 e
  exact (P.branch (m' := 1) (m'' := 2 ^ 15) (fun _ => test_zero) (fun e => by rw [trim, if_pos e]; exact ev_id h)
    fun e => by rw [trim, if_neg e]; exact ⟨_, _, run_quote .., ⟨rfl, by omega⟩, s⟩).le (by norm_num)

/-- The last step, on the stored share that the output names. -/
def closing (o : Win) (z : Stand G) (y : Option (Party G × KeyInfo × Vals)) : OverIdeal Box.Output := letI := Bad.of z.fallen
  y.elim (pure ⟨none, []⟩) fun y => if z.Capped ∧ ¬ y.1 ∈ z.fallen then lastAt o (y, vanishing y.2.1.committee y.1) else pure ⟨none, []⟩
theorem ending_eq (o : Win) (z : Stand G) : Stored.ending o z = Stored.up (closing o z z.s.stored[o.place]?) := by
  rw [Stored.ending, @last_eq G (Bad.of z.fallen), closing, Stand.Counts]
  cases z.s.stored[o.place]? <;> simp
theorem closing_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (o : Win) wo wz, n < 2 ^ 299 →
    sized β o wo → stand β n z wz → Cost.Ex E δ (boxPort β φ) (pair wo wz) (closing o z z.s.stored[o.place]?) (output β) c
      (2 ^ 37 + 2 ^ 13 * π + φ.ora + (z.w.runs.length + z.opened.length) * (2 ^ 21 + 3 * π)) := by
  apply Exists.intro; refine ⟨fun E β π l δ φ n z o wo wz hn ho hz => ?_, ?_⟩
  · letI := Bad.of z.fallen
    have := l.large.2.1
    have N : sized β o.place (place 1 wo) := by
      obtain ⟨rfl, ho⟩ := ho
      cases o <;> exact ⟨rfl, by simp only [code, place, Val.fst, Val.snd, Val.size] at ho ⊢; omega⟩
    have S : Ev E (pair wo wz) z.s.stored recorded _ _ := have := stand_state (ev_snd (E := E) (v := wo) hz); inferInstance
    have Y := use2 S ((ev_fst' (v := pair wo wz) ho).place 1 fun _ u => (u.1.trans ho.1.symm ▸ N : sized β o.place _))
      fun _ _ p p' => (recAt_made G).spec E β z.s.stored o.place _ _ p p' (by have := hz.2.1.1.2; omega)
    have none (v : Val) : Cost.Ex E δ (boxPort β φ) v (pure ⟨none, []⟩) (output β) (.pair (.num 0) (.num 0)) 3 :=
      Ex.pure (h := ⟨_, _, rfl, ⟨rfl, many_nil.2 rfl⟩, le_rfl⟩)
    have some (y : Held stored) : Cost.Ex E δ _ _ (if z.Capped ∧ ¬ y.a.1 ∈ z.fallen then _ else _) (output β) _ _ :=
      have Z : Ev E (pair (pair wo wz) y.w) z (stand β n) _ _ := Ev.soFar hz
      have C := Z.comp fun _ => (capped_made G).spec k E β π n z _ hn
      have F := stand_flags Z
      Ex.ite (b := 2) (h := Ev.want) (h'' := none _) (h' := exUse2
        (p := lastAt o (y.a, vanishing y.a.2.1.committee y.a.1)) (ev_fst' (v := pair wo wz) ho).inRound
        (use2 (world_flags (stand_world Z)) (ev_snd y.ok) fun _ u p p' => zOf_made.spec G k E β π ⟨y.a, u, p'⟩ _ p)
        fun _ u p p' => lastAt_made.spec G k E β π δ φ o _ ⟨_, u, p'⟩ p)
    exact (Ex.caseOption (closing o z) Y (none _) some).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Last
theorem ends {G : Setup} (k : Kit G) : Ending k := fun all =>
  ⟨_, fun E β π l δ φ n z o wo wz hn ho hz => Last.ending_eq (trim all o) z ▸ ex_up ((exUse2
    ((ev_fst' ho).comp fun _ => (Last.trim_made all).spec E β o _ l.large.1) (ev_snd hz)
    fun _ _ => (Last.closing_made k).spec E β π δ φ n z _ _ _ hn).mono (fun _ _ => id) (by
      have := Nat.mul_le_mul_left (z.w.runs.length + z.opened.length) (show 2 ^ 21 + 3 * π ≤ lastFee π by unfold lastFee; omega)
      omega)), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
