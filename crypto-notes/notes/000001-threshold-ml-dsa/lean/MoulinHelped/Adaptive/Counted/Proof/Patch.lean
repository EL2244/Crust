import MoulinHelped.Adaptive.Counted.Proof.PatchMend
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
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)
open Cost.Chain (Ex.next Ex.some Ex.gain Ex.done)

theorem raised_made (G : Setup) : Made (2 ^ 12) fun c => ∀ E (y : Moved G) x wy wx, moved y wy → keep x wx → Quiet x →
    Ev E (pair wy wx) { y with total := y.total + x } moved c (2 ^ 39) :=
  ⟨_, fun E y x wy wx hy hx q => by
    have f : Ev E (pair wy wx) y moved _ _ := fetch hy
    refine (ev_five (call2 (f := (· + ·)) (addK.spec E) (f.place (r' := keep) 0 fun _ u => u.1) (ev_snd hx)) (f.place (r' := keep) 1 fun _ u => u.2.1)
      (f.place (r' := vals) 2 fun _ u => u.2.2.1) (f.place (r' := keep) 3 fun _ u => u.2.2.2.2.2) evEnd fun _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ =>
        ⟨p₀, p₁, p₂, ?_, fun τ e => ?_, p₃⟩).le (by decide +kernel)
    · have := p₀.1; have := p₁.1; have := p₂.1.2; have := p₃.1; rw [size_tuple, p₄]; simp [Val.size]; omega
    · simp [hy.2.2.2.2.1 τ e, q τ e], Sized.out.trans (by decide +kernel)⟩
theorem streams_zero (t : Task G) : streams t 0 (num 0) := fun _ _ => (get_zero _).symm ▸ fun _ _ => (get_zero _).symm ▸ arc_zero
/-- The move of the pads for the deposit. -/
theorem move_made (H : Redeposit k) : Made (2 ^ 25 + 2 ^ 19) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) D j S d h κ no y x e T w ws wn wy wx we wT,
    n < 2 ^ 299 → Scope β D j S d w → Heir D j d h → (∃ i, (d.task.plan.party d.task i).after d.gots = .done κ) → state β n s ws → cnt no wn →
    moved y wy → keep x wx → dithsAt d.task e we → streams d.task T wT →
    Ev E (pair (pair w (pair ws wn)) (pair (pair wy wx) (pair we wT)))
      ((s.runs.findSome? fun b => if b.own.1 = no ∧ G.committee b.party = G.committee j then b.result.join else none).elim 0 fun p =>
        Stored.redeposit D j S d h κ (fun i => (s.share d.task.afterCommit i).getD 0) y x p e T) (streams d.task) c
      (2 ^ 53 + 2 ^ 21 * π + s.runs.countP (fun b => b.own.1 = no ∧ G.committee b.party = G.committee j) * (2 ^ 39 + π)) := by
  obtain ⟨c, H, sz⟩ := H
  have : Sized c (2 ^ 25) := ⟨sz⟩
  apply Exists.intro; refine ⟨fun E β π _ _ n s D j S d h κ no y x e T w ws wn wy wx we wT lt hw heir done hs hn hy hx he hT => ?_, ?_⟩
  · have f₀ : Ev E (pair (pair w (pair ws wn)) (pair (pair wy wx) (pair we wT))) () (same w) _ _ := part_of w
    have f₁ : Ev E (pair (pair w (pair ws wn)) (pair (pair wy wx) (pair we wT))) s (state β n) _ _ := fetch hs
    have fd := f₀.comp fun _ q => (show _ = w from q) ▸ hw.readSaid.out E
    have f₂ := ev_laidAt (s := 0) (f := fun i => (s.share d.task.afterCommit i).getD 0) (ev (seats d.task)) fun i =>
      Ev.caseOption (·.getD 0) (use3 f₁.inRound (ev (r := task) d.task.afterCommit).inRound (ev_snd i.ok.1) fun _ _ _ p p' p'' =>
        p''.1 ▸ (recShare_made k).spec E β π n s _ i.a _ _ p p') ev_vals0 fun z => ev_snd z.ok
    refine (Ev.caseOption (·.elim 0 _) (use2 ((ev s.runs).two (fetch hn)) (f₀.comp fun _ q => (show _ = w from q) ▸ hw.readParty.out E) (by
      rintro _ _ ⟨_, _, rfl, p, p'⟩ ⟨rfl, -⟩; exact (pool_made k).spec E β π s.runs j no _ _ p p' (by have := hs.1.1; omega)))
      (evEnd.as fun _ e => e ▸ streams_zero _) fun p => use2 f₀.inRound
        ((f₀.comp fun _ q => (show _ = w from q) ▸ (heir_made k).spec E β π D j S d w h hw heir).inRound.two (f₂.inRound.two ((fetch hy).two
          ((fetch hx).two ((ev_snd p.ok).two ((fetch he).two ((fetch hT).two evEnd))))))) (by
        rintro _ _ (rfl : _ = w) ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, rfl⟩
        exact H E β π D j S d _ h κ _ y x p.a e T _ _ _ _ _ _ hw heir done p₀.1 p₁ p₂ p₃ p₄ p₅)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The patch, once the run a and the scope w are found. -/
theorem mend_made (hT : Tables (G := G)) (hM : Mended k) (hH : HandOver k) (hR : Redeposit k) : Made (2 ^ 27 + 2 ^ 26) fun c =>
    ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) j extra no I a κ w wz wI wn wx,
    n < 2 ^ 299 → Scope β z.fallen j (z.w.sessionView Task.plan a.transcript) a.transcript w → stand β n z wz → lowRid I wI → cnt no wn →
    keep (extra no) wx → Quiet (extra no) → I.1 = a.transcript.task →
    (z.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome) = some a → a.result = some κ →
    (∃ i, (a.transcript.task.plan.party a.transcript.task i).after a.transcript.gots = .done κ) →
    Cost.Ex E δ (notePort β φ) (pair (pair w wz) (pair (pair wI wn) wx)) (Stored.patch j extra z (no, I)) (stand β n) c
      (102 * 2 ^ 55 + 7 * 2 ^ 51 + 78 * 2 ^ 17 * π + 3 * φ.sec + visits z j (no, I) * handFee π) := by
  obtain ⟨c, hM, sz⟩ := hM; obtain ⟨c', hT, sz'⟩ := hT.1
  have : Sized c (2 ^ 27 + 2 ^ 20) := ⟨sz⟩; have : Sized c' (2 ^ 14) := ⟨sz'⟩
  apply Exists.intro; refine ⟨fun E β π _ δ φ n z j extra no ⟨t, N, sid⟩ a κ w wz wI wn wx lt hw hz hI hn hx quiet et e eκ done => ?_, ?_⟩
  · obtain rfl : t = a.transcript.task := et
    obtain ⟨h, heir⟩ := heir_some hw.ok hw.home.2.2.2
    letI := Bad.of z.fallen
    have ht : Ev E (pair (pair w wz) (pair (pair wI wn) wx)) a.transcript.task task _ _ := (fetch hI.1).place 0 fun _ u => u.2.2
    have hS := (ev (E := E) (r := many seat 256) (v := pair (pair w wz) (pair (pair wI wn) wx)) (seats a.transcript.task)).fewer hw.few
    unfold Stored.patch; dsimp only; rw [e]; dsimp only; rw [eκ]; dsimp only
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
        rw [x, heir]; dsimp only [Option.elim_some]
        refine' Ex.gain (Ev.caseOption (fun o : Option (Table G) => o.getD 0) (r' := streams a.transcript.task)
            (ev_drawn ((stand_world (fetch hz)).place 2 fun _ u => u.2.2.2.1) (fetch hI.1)) (evEnd.as fun _ e => e ▸ streams_zero _) fun T => ev_snd T.ok) fun wT hT' =>
          Ex.gain (use2 (part_of w) (ev_pair (use2 (fetch hy) (fetch hx) fun _ _ p q => (raised_made G).spec E y _ _ _ p q quiet) (ev_pair (fetch hω) (fetch hT')))
            fun _ _ b q => (show _ = w from b) ▸ hM E β π _ j _ _ w _ _ hw q trivial) fun wm hm =>
          Ex.gain (use2 ((part_of w).two ((stand_state (fetch hz)).two (fetch hn)))
            (((fetch hy).two (fetch hx)).two (((fetch hω).place (r' := dithsAt _) 0 fun _ u => u.1).two (fetch hT'))) ?gj) fun wv hv =>
          Ex.next (Safe.asked (s := 2 ^ 40) (f := φ.sec)
            ((evTag 5).two (ev_three (fetch hI.1) ((fetch hm).place 1 fun _ u => u.2.1) ((fetch hm).place 2 fun _ u => u.2.2))) ?gh) fun _ u₃ _ => Ex.done ?gi
        case gj =>
          rintro _ _ ⟨_, _, rfl, rfl, _, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, ⟨_, _, rfl, p₂, p₃⟩, _, _, rfl, p₄, p₅⟩
          exact (move_made k hR).spec E β π n z.s _ j _ _ h κ no y _ _ _ _ _ _ _ _ _ _ lt hw heir done p₀ p₁ p₂ p₃ p₄ p₅
        case gh =>
          rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, p, p', p''⟩
          exact ⟨⟨_, _, _, rfl, p, p', p''⟩, by have := p.2.1.2; have := p'.2; have := p''.2; simp only [tuple3, Val.size, sizes', Nat.size_zero]; omega, le_rfl⟩
        case gi =>
          rw [show (fun i => if i ∈ z.fallen then ω.dith i else _) = _ from funext fun i => ite_eq_right_iff.2 fun m => (passed_fallen hw.home.2.2.1 m _ ω _).symm]
          exact ev_stand (use2 ((stand_world (fetch hz)).two (fetch hI)) ((use3 (hS.inRound.inRound.inRound.inRound.inRound.inRound.inRound.inRound)
              ((fetch hm).place 0 fun _ u => u.1) (fetch hv) (hT E _ _ _)).two ((fetch hm).place 1 fun _ u => u.2.1)) (by
              rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (replace_made k).spec E β π n _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃))
            (use2 (((stand_state (fetch hz)).two (fetch hn)).two ((part_of w).comp fun _ q => (show _ = w from q) ▸ hw.readParty.out E))
              (((part_of w).two ((part_of wy).two (part_of wω))).two ((part_of wx).two (part_of wv))) (by
              rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, rfl, -⟩ ⟨_, _, rfl, ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩, _, _, rfl, rfl, rfl⟩
              exact (hand_made k (patchedPoints_made k hH).code).spec E β π n _ j no _ _ _ _ _ (by omega) p₀ p₁ fun i o wo ho =>
                (patchedPoints_made k hH).spec E β π _ j _ _ _ y ω _ _ i o _ _ _ _ _ hw hy hω hx hv ho))
            ((fetch hz).place 2 fun _ u => u.2.2.1) ((fetch hz).place 3 fun _ u => u.2.2.2.1) ((fetch hz).place 4 fun _ u => u.2.2.2.2)
    case gd =>
      have := Nat.mul_le_mul_left (visits z j (no, a.transcript.task, N, sid))
        (show 2 ^ 39 + π + (2 ^ 43 + 3100 * π + 2 ^ 40 + 2 * π) ≤ handFee π by unfold handFee; omega)
      rw [Nat.mul_add] at this; simp only [sizes, sizes', visits] at this ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
theorem patches_of (hT : Tables (G := G)) (hM : Mended k) (hH : HandOver k) (hR : Redeposit k) : Patches k :=
  ⟨_, fun E β π _ δ φ n z j ⟨no, I⟩ extra wz wx we lt tidy may hz he quiet hx due => by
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
    have f₀ : Ev E (tuple [code j, wz, wx, we]) z (stand β n) (placeCode 1) 3 := ⟨_, _, run_place 1 _, hz, le_rfl⟩
    have f₁ : Ev E (tuple [code j, wz, wx, we]) I lowRid (.comp .snd (placeCode 2)) 7 := ⟨_, _, rfl, low, le_rfl⟩
    have f₂ : Ev E (tuple [code j, wz, wx, we]) no cnt (.comp .fst (placeCode 2)) 7 := ⟨_, _, rfl, hx.1, le_rfl⟩
    have f₄ := table.get (⟨_, _, run_place 3 _, he, le_rfl⟩ : Ev E (tuple [code j, wz, wx, we]) extra (table keep) (placeCode 3) 7) f₂
    refine' (Ex.some (use2 (stand_world f₀) f₁ fun _ _ p q => (find_made k).spec E β π n z.w I _ _ _ (by omega) p q fun _ => decide_eq_true_iff)
      (fun e => ?ga) fun a wa e ha => ?gb).mono (fun _ _ => id) ?gc
    case ga => unfold Stored.patch; dsimp only; rw [e]; exact Ex.done f₀
    case gb =>
      obtain ⟨s, done⟩ : a.transcript.sid = some I ∧ a.result.isSome := by simpa using List.find?_some e
      obtain ⟨κ, done⟩ := Option.isSome_iff_exists.1 done
      obtain ⟨c, f⟩ := fine (List.mem_of_find?_eq_some e)
      have et := rid_task s
      have : Has _ a wa := ⟨ha⟩
      have f₃ : Ev E (pair (tuple [code j, wz, wx, we]) wa) a.transcript (digest β) _ _ := ev a.transcript
      refine Ex.gain (ev_five (x := ()) (s := fun _ => Scope β z.fallen j (z.w.sessionView Task.plan a.transcript) a.transcript) (stand_flags f₀).inRound
        (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair (tuple [code j, wz, wx, we]) wa) () (same (code j)) (.comp .fst .fst) 3)
        (use2 (stand_world f₀).inRound f₃ ((view_made k).spec E β π n z.w _)) f₃ evEnd fun _ _ _ _ _ p₀ p₁ p₂ p₃ _ =>
          ⟨p₀, p₁, p₂, p₃, ⟨et ▸ home.1.symm, et ▸ home.2, may⟩, a.party, κ, by simpa [← et, home.2] using f.task.2, (f.kept κ).1 done⟩) fun w hw =>
        exUse2 ((ev_snd (r := same w) (x := ()) rfl).two f₀.inRound.inRound) ((f₁.two f₂).two f₄).inRound.inRound (by
          rintro _ _ ⟨_, _, rfl, rfl, p₀⟩ ⟨_, _, rfl, ⟨_, _, rfl, p₁, p₂⟩, p₃⟩
          exact (mend_made k hT hM hH hR).spec E β π δ φ n z j extra no I a κ _ _ _ _ _ lt hw p₀ p₁ p₂ p₃ (quiet no) et e done ⟨_, (f.kept κ).1 done⟩)
    case gc => unfold patchFee; omega, Sized.out.trans (by decide +kernel)⟩
theorem patches (hT : Tables (G := G)) (H₀ : DeltaPlain k) (H₁ : DeltaPacked k) (H₂ : Shift k) (H₃ : Repadded k) (H₄ : Passed k) (H₅ : Rerounded k)
    (H₆ : Relate k) (H₇ : HandOver k) (H₈ : Redeposit k) : Patches k := patches_of k hT (mended H₀ H₁ H₂ H₃ H₄ H₅ H₆) H₇ H₈
end MoulinHelped.Adaptive.Code
