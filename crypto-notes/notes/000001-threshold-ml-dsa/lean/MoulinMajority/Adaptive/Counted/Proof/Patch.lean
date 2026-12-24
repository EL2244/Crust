import MoulinMajority.Adaptive.Counted.Proof.PatchMend
import Moulin.Counted.PhiState
/-! # The patch of one session -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)
open Cost.Chain (Ex.next Ex.some Ex.gain Ex.done)

/-- The patch, once the run a and the scope w are found. -/
theorem mend_made (hM : Mended k) (hH : HandOver k) : Made (2 ^ 27 + 2 ^ 21) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) j no I a w wz wI wn,
    n < 2 ^ 299 → Scope β z.fallen j (z.w.sessionView Task.plan a.transcript) a.transcript w → stand β n z wz → lowRid I wI → cnt no wn →
    I.1 = a.transcript.task → (z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome) = some a →
    Cost.Ex E δ (notePort β φ) (pair (pair w wz) (pair wI wn)) (Stored.patch j z (no, I)) (stand β n) c
      (2 ^ 62 + 2 ^ 59 + 2 ^ 42 + (2 ^ 24 + 2 ^ 11) * π + 3 * φ.sec + visits z j (no, I) * handFee π) := by
  obtain ⟨c, hM, sz⟩ := hM
  have : Sized c (2 ^ 27 + 2 ^ 20) := ⟨sz⟩
  apply Exists.intro; refine ⟨fun E β π _ δ φ n z j no ⟨t, N, sid⟩ a w wz wI wn lt hw hz hI hn et e => ?_, ?_⟩
  · obtain rfl : t = a.transcript.task := et
    obtain ⟨h, heir⟩ := heir_some hw.ok hw.home.2.2.2
    letI := Bad.of z.fallen
    unfold Stored.patch; dsimp only; rw [e]; dsimp only
    refine' (Ex.next (Safe.asked (s := 306) (f := φ.sec) ((evTag 7).two (fetch hn)) ?ga) fun o₁ u₁ p₁ => Ex.some (ev_snd p₁) (fun x => ?gb) fun y wy x hy => ?gc).mono
      (fun _ _ => id) ?gd
    case ga => rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨⟨_, rfl, p⟩, by have := p.2; simp only [Val.size, sizes']; omega, le_rfl⟩
    case gb => rw [x]; exact Ex.done (fetch hz)
    case gc =>
      rw [x]; dsimp only
      refine' Ex.next (Safe.asked (s := 2 ^ 30 + 8) (f := φ.sec) ((evTag 4).two (fetch hI.1)) ?ge) fun o₂ u₂ p₂ => Ex.some (ev_snd p₂) (fun x => ?gf) fun ω wω x hω => ?gg
      case ge => rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨⟨_, rfl, p⟩, by have := p.2.1.2; simp only [Val.size, sizes]; omega, le_rfl⟩
      case gf => rw [x]; exact Ex.done (fetch hz)
      case gg =>
        rw [x]; dsimp only
        have tab (v c m) (g : Ev E v z (stand β n) c m) (c' m') (g' : Ev E v _ lowRid c' m') := Ev.caseOption (fun o : Option (Table G) => o.getD 0)
          (r' := streams a.transcript.task) (ev_drawn ((stand_world g).place 2 fun _ u => u.2.2.2.1) (g'.as (e := (a.transcript.task, N, sid)) fun _ u => u.1))
          (evEnd.as fun _ e => e ▸ fun _ _ => (get_zero _).symm ▸ fun _ _ => (get_zero _).symm ▸ arc_zero) fun T => ev_snd T.ok
        refine' Ex.gain (use2 (part_of w) (ev_both (fetch hy) (ev_both (fetch hω) (tab _ _ _ (fetch hz) _ _ (fetch hI))))
          fun _ _ b q => (show _ = w from b) ▸ hM E β π _ j _ _ w _ _ hw q trivial) fun wm hm => Ex.next (Safe.asked (s := 2 ^ 40) (f := φ.sec)
            ((evTag 5).two (ev_three (fetch hI.1) ((ev_snd hm).place 1 fun _ u => u.2.1) ((ev_snd hm).place 2 fun _ u => u.2.2))) ?gh) fun _ u₃ _ => Ex.done ?gi
        case gh =>
          rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, p, p', p''⟩
          exact ⟨⟨_, _, _, rfl, p, p', p''⟩, by have := p.2.1.2; have := p'.2; have := p''.2; simp only [tuple3, Val.size, sizes', Nat.size_zero]; omega, le_rfl⟩
        case gi =>
          rw [show (fun i => if i ∈ z.fallen then ω.dith i else _) = _ from funext fun i => ite_eq_right_iff.2 fun m => (passed_fallen hw.home.2.2.1 m y ω _).symm]
          exact ev_stand (use2 ((stand_world (fetch hz)).two (fetch hI)) (((fetch hm).place 0 fun _ u => u.1).two ((fetch hm).place 1 fun _ u => u.2.1)) (by
              rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (replace_made k).spec E β π n _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃))
            (use2 ((part_of w).two ((fetch hy).two (fetch hω))) ((stand_state (fetch hz)).two (fetch hn)) (by
              rintro _ _ ⟨_, _, rfl, rfl, _, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
              exact (hand_made k hH).spec E β π n _ _ j _ _ _ h y ω no _ _ _ _ (by omega) hw heir p₀ p₁ p₂ p₃))
            ((fetch hz).place 2 fun _ u => u.2.2.1) ((fetch hz).place 3 fun _ u => u.2.2.2)
    case gd => simp only [sizes, sizes', visits]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem patches_of (hM : Mended k) (hH : HandOver k) : Patches k :=
  ⟨_, fun E β π _ δ φ n z j ⟨no, I⟩ wz wx lt tidy may hz hx due => by
    letI := Bad.of z.fallen
    obtain ⟨y, hy, e₀⟩ := List.mem_map.1 due
    obtain ⟨mem, home⟩ := List.mem_filter.1 hy
    rw [show y.1.1 = I from congrArg Prod.snd e₀, decide_eq_true_eq] at home
    have fine {a} (m : a ∈ z.w.runs) : ∃ c, z.w.FineF Task.plan c a := let ⟨c, e⟩ := List.getElem?_of_mem m; ⟨c, tidy.tidy.runs c a e⟩
    have low : lowRid I wx.snd := ⟨hx.2, fun i c e => by
      obtain ⟨b, m, s, -⟩ := (tidy.tidy.passed.2 I).1 (List.mem_map.2 ⟨y.1, List.fst_mem_of_mem_zipIdx mem, congrArg Prod.snd e₀⟩)
      obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 s
      have := (((fine m).choose_spec.nonce r g).2 i c (by simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e; exact e.2)).trans_le hz.1.1.2.1
      omega⟩
    have f₀ : Ev E (tuple [code j, wz, wx]) z (stand β n) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hz, le_rfl⟩
    have f₁ : Ev E (tuple [code j, wz, wx]) I lowRid (.comp .snd (placeCode 2)) 7 := ⟨_, _, rfl, low, le_rfl⟩
    have f₂ : Ev E (tuple [code j, wz, wx]) no cnt (.comp .fst (placeCode 2)) 7 := ⟨_, _, rfl, hx.1, le_rfl⟩
    refine' (Ex.some (use2 (stand_world f₀) f₁ fun _ _ p q => (find_made k).spec E β π n z.w I _ _ _ (by omega) p q fun _ => decide_eq_true_iff)
      (fun e => ?ga) fun a wa e ha => ?gb).mono (fun _ _ => id) ?gc
    case ga => unfold Stored.patch; dsimp only; rw [e]; exact Ex.done f₀
    case gb =>
      obtain ⟨s, done⟩ : a.transcript.sid = some I ∧ a.result.isSome := by simpa using List.find?_some e
      obtain ⟨κ, done⟩ := Option.isSome_iff_exists.1 done
      obtain ⟨c, f⟩ := fine (List.mem_of_find?_eq_some e)
      have et := rid_task s
      have : Has _ a wa := ⟨ha⟩
      have f₃ : Ev E (pair (tuple [code j, wz, wx]) wa) a.transcript (digest β) _ _ := ev a.transcript
      refine Ex.gain (ev_five (x := ()) (s := fun _ => Scope β z.fallen j (z.w.sessionView Task.plan a.transcript) a.transcript) (stand_flags f₀).inRound
        (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (tuple [code j, wz, wx]) wa) () (same (code j)) (.comp .fst .fst) 3)
        (use2 (stand_world f₀).inRound f₃ ((view_made k).spec E β π n z.w _)) f₃ evEnd fun _ _ _ _ _ p₀ p₁ p₂ p₃ _ =>
          ⟨p₀, p₁, p₂, p₃, ⟨et ▸ home.1.symm, et ▸ home.2, may⟩, a.party, κ, by simpa [← et, home.2] using f.task.2, (f.kept κ).1 done⟩) fun w hw =>
        exUse2 ((ev_snd (r := same w) (x := ()) rfl).two f₀.inRound.inRound) (f₁.two f₂).inRound.inRound (by
          rintro _ _ ⟨_, _, rfl, rfl, p₀⟩ ⟨_, _, rfl, p₁, p₂⟩; exact (mend_made k hM hH).spec E β π δ φ n z j no I a _ _ _ _ lt hw p₀ p₁ p₂ et e)
    case gc => unfold patchFee; omega, Sized.out.trans (by decide +kernel)⟩
theorem patches (H₀ : DeltaPlain k) (H₁ : DeltaPacked k) (H₂ : Shift k) (H₃ : Repadded k) (H₄ : Passed k) (H₅ : Rerounded k) (H₆ : Relate k)
    (H₇ : HandOver k) : Patches k := patches_of k (mended H₀ H₁ H₂ H₃ H₄ H₅ H₆) H₇
end MoulinMajority.Adaptive.Code
