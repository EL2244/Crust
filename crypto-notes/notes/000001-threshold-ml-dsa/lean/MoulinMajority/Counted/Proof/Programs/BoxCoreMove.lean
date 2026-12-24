import Moulin.Counted.PhiState
import MoulinMajority.Counted.Proof.Programs.BoxRun
open Cost Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}
variable {π : ℕ} {C : Caps} {k : KeyState} {ω : Omega} {r u w : Val}

def holdParts (k : KeyState) := (k.cls, k.runs, k.shown)
abbrev hold : _root_.Cost.Rep KeyState := via' holdParts (_root_.Cost.both (sized 2) (_root_.Cost.both runs (maybe any)))
theorem ev_runs (h : Ev E v k hold c m) : Ev E v k.runs runs (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, g.2.1, le_rfl⟩
theorem ev_setRuns {l} (h : Ev E v k hold c m) (h' : Ev E v l runs c' m') : Ev E v ({ k with runs := l } : KeyState) hold
    (.comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd (.comp .snd .fst)))) (.pair c c')) (m + m' + 1 + 11 + 1) :=
  by refine Ev.via (k := 11) h h' fun _ _ g g' => ?_; exact ⟨_, _, rfl, ⟨g.1, g', g.2.2⟩, le_rfl⟩
theorem ev_both {x : α} {y : β} {s : _root_.Cost.Rep α} {s' : _root_.Cost.Rep β} (h : Ev E v x s c m) (h' : Ev E v y s' c' m') :
    Ev E v (some (x, y)) (maybe (_root_.Cost.both s s')) (.pair (.num 1) (.pair c c')) (m + m' + 1 + 3) :=
  have : Ev E v (x, y) (_root_.Cost.both s s') _ _ := (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩; inferInstance
theorem refused {s : _root_.Cost.Rep α} : _root_.Cost.Ex E δ J v (pure none) (maybe s) (.num 0) 1 := Chain.Ex.done evNone
theorem exAs' {p p' : Prog Q R α} {s : _root_.Cost.Rep α} (e : p = p') (h : _root_.Cost.Ex E δ J v p s c n) : _root_.Cost.Ex E δ J v p' s c n := e ▸ h
theorem put_one {x y : Box.Run} (e : k.runs = [(0, x)]) : k.put 0 y = { k with runs := [(0, y)] } := by
  simp [KeyState.put, e]
theorem omega_eq {x : Box.Run} (e : k.runs = [(0, x)]) : (keygenFree C (some ω) (.seed 0) k : Prog Q R _) =
    if x.ω = none then pure (some (ω, { k with runs := [(0, ⟨x.rid, x.D, some ω, x.Xi⟩)] })) else pure none := by
  have e' : k.runs.lookup 0 = some x := by simp [e]
  obtain ⟨_, _, _ | _, _⟩ := x <;> simp only [keygenFree, e', ← put_one e] <;> rfl
theorem move2_eq {x : Box.Run} {o} (e : k.runs = [(0, x)]) : (keygenFree C o (.sums 0) k : Prog Q R _) =
    if ¬ x.ω = none ∧ x.Xi = none then sample (each 21 fun _ => gauss sW) >>= fun Xi =>
      pure (some (Xi, { k with runs := [(0, ⟨x.rid, x.D, x.ω, some Xi⟩)] })) else pure none := by
  have e' : k.runs.lookup 0 = some x := by simp [e]
  obtain ⟨_, _, _ | _, _ | _⟩ := x <;> simp only [keygenFree, e', ← put_one e] <;> rfl

theorem move1_made : Made (2 ^ 8) fun c => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) C o rid k r u w,
    dig' rid r → hold k w → _root_.Cost.Ex E δ J (pair (pair r u) w) (keygenFree C o (.mask 0 rid) k) (maybe (_root_.Cost.both (table (sized 70)) hold)) c
      (1280 * π + 2 ^ 19) := by
  apply Exists.intro
  refine ⟨fun E δ π _ Q R J C o rid k r u w p p' => ?_, ?_⟩
  · have : Has _ rid r := ⟨p⟩
    have K : Ev E (pair (pair r u) w) k hold .snd 1 := ev_snd p'
    have L := ev_runs K
    have N : k.runs.lookup 0 = none → k.runs = [] := runs_nil p'.2.1
    have T : Ev E (pair (pair r u) w) (k.runs.lookup 0 = none) (sized 2) _ _ := inferInstance
    have h := Chain.Ex.if (δ := δ) (J := J) (d := inferInstance) (r' := maybe (_root_.Cost.both (table (sized 70)) hold))
      (p := (fun D => some (D, { k with runs := k.runs ++ [(0, ⟨rid, D, none, none⟩)] })) <$> sample (each (5 * 256) fun _ => gauss sW))
      (T.test (p' := k.runs.lookup 0 = none ∧ k.runs.length ≤ C.resharings ∧ ((0 : ℕ) = 0 ∨ k.live.isSome))
        ⟨fun e => ⟨e, by simp [N e], .inl rfl⟩, fun e => e.1⟩)
      (fun e => Chain.Ex.next exWides5 fun D z g => have : Has _ D z := ⟨g⟩
        Chain.Ex.done (ev_both (Ev.into' inferInstance) ((ev_setRuns K.inRound (ev_oneRun (x := ⟨rid, D, none, none⟩) inferInstance)).as
          fun _ g => by rw [N e.1]; exact g))) fun _ => refused
    exact h.mono (fun _ _ => id) (by clear h; norm_num only; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem omega1_made : Made (2 ^ 8) fun c => ∀ (E : Library) δ (Q : Type) (R : Q → Type) (J : Port Q R) C ω k r u w,
    table fp ω u → hold k w → _root_.Cost.Ex E δ J (pair (pair r u) w) (keygenFree C (some ω) (.seed 0) k) (maybe (_root_.Cost.both (table fp) hold)) c (2 ^ 8) := by
  apply Exists.intro
  refine ⟨fun E δ Q R J C ω k r u w p p' => ?_, ?_⟩
  · have : Has _ ω u := ⟨p⟩
    have K : Ev E (pair (pair r u) w) k hold .snd 1 := ev_snd p'
    have L := ev_runs K
    have h := Chain.Ex.some (δ := δ) (J := J) (p := keygenFree C (some ω) (.seed 0) k) (r' := maybe (_root_.Cost.both (table fp) hold))
      (inferInstance : Ev E (pair (pair r u) w) (k.runs.lookup 0) (maybe aRun) _ _)
      (fun e => by simp only [keygenFree, e]; exact refused) fun x z e g => have : Has _ x z := ⟨g⟩
        exAs' (omega_eq (runs_one p'.2.1 e)).symm (Chain.Ex.if
          (inferInstance : Ev E (pair (pair (pair r u) w) z) (x.ω = none) (sized 2) _ _)
          (fun _ => Chain.Ex.done (ev_both inferInstance (ev_setRuns K.inRound (ev_oneRun inferInstance)))) fun _ => refused)
    exact h.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem move2_made : Made (2 ^ 8) fun c => ∀ (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) C o k r u w,
    hold k w → _root_.Cost.Ex E δ J (pair (pair r u) w) (keygenFree C o (.sums 0) k) (maybe (_root_.Cost.both (table (sized 70)) hold)) c (21 * π + 2 ^ 13) := by
  apply Exists.intro
  refine ⟨fun E δ π _ Q R J C o k r u w p' => ?_, ?_⟩
  · have K : Ev E (pair (pair r u) w) k hold .snd 1 := ev_snd p'
    have L := ev_runs K
    have h := Chain.Ex.some (δ := δ) (J := J) (p := keygenFree C o (.sums 0) k) (r' := maybe (_root_.Cost.both (table (sized 70)) hold))
      (inferInstance : Ev E (pair (pair r u) w) (k.runs.lookup 0) (maybe aRun) _ _)
      (fun e => by simp only [keygenFree, e]; exact refused) fun x z e g => have : Has _ x z := ⟨g⟩
        exAs' (move2_eq (runs_one p'.2.1 e)).symm (Chain.Ex.if
          (inferInstance : Ev E (pair (pair (pair r u) w) z) (¬ x.ω = none ∧ x.Xi = none) (sized 2) _ _)
          (fun _ => Chain.Ex.next exWides21 fun D t g' => have : Has _ D t := ⟨g'⟩
            Chain.Ex.done (ev_both (Ev.into' inferInstance) (ev_setRuns K.inRound.inRound (ev_oneRun inferInstance)))) fun _ => refused)
    exact h.mono (fun _ _ => id) (by clear h; norm_num only; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Box
