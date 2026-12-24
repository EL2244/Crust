import Moulin.Counted.IntTest
import MoulinMajority.Counted.Proof.Programs.BoxBase
open Cost Moulin Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {α β : Type} {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

def isMade : Stage → Bool | .made => true | _ => false
def openedOf : Stage → Option (Bytes × Vec 6 Fq × Option Pick) | .opened mu w p => some (mu, w, p) | _ => none
def gatedOf : Stage → Option ((Bytes × Vec 6 Fq × Option Pick) × Shared.Gauss.Chal × Fp)
  | .gated mu w p k gv => some ((mu, w, p), k, gv) | _ => none
def stageParts (x : Stage) := (isMade x, openedOf x, gatedOf x)
abbrev picked : _root_.Cost.Rep (Bytes × Vec 6 Fq × Option Pick) := _root_.Cost.both any (_root_.Cost.both any (maybe pick))
abbrev stage : _root_.Cost.Rep Stage := via' stageParts (_root_.Cost.both (sized 2) (_root_.Cost.both (maybe picked) (maybe (_root_.Cost.both picked (_root_.Cost.both ball' fp)))))
section
variable {x : Stage} {ρ}
instance evStage [h : Ev E v x (via' stageParts ρ) c m] : Ev E v (stageParts x) ρ c m := h.as fun _ => id
instance evIsMade {r} [h : Ev E v (stageParts x).1 r c m] : Ev E v (isMade x) r c m := h
instance evOpenedOf {r} [h : Ev E v (stageParts x).2.1 r c m] : Ev E v (openedOf x) r c m := h
instance evGatedOf {r} [h : Ev E v (stageParts x).2.2 r c m] : Ev E v (gatedOf x) r c m := h
instance evMade : Ev E v Stage.made stage (.pair (.num 1) (.num 0)) 4 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, rfl⟩, le_rfl⟩
instance evDone : Ev E v Stage.done stage (.num 0) 1 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, rfl⟩, le_rfl⟩
instance evOpened {mu w p r} [h : Ev E v p r c m] [s : _root_.Cost.Sub r (maybe pick)] : Ev E v (Stage.opened mu w p) stage
    (.pair (.num 0) (.pair (.pair (.num 1) (.pair (.num 0) (.pair (.num 0) c))) (.num 0))) (m + 11) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out
  refine ⟨pair (num 0) (pair (pair (num 1) (pair (num 0) (pair (num 0) u))) (num 0)), _, by simp only [run, h1]; rfl,
    ⟨⟨rfl, (by decide : (num 0).size ≤ 2)⟩, ⟨rfl, trivial, trivial, s.out p u h2⟩, rfl⟩, ?_⟩
  simp only [Nat.size_zero, Nat.size_one]; omega
instance evGated {mu w p k gv r} [h : Ev E v (p, k, gv) r c m] [s : _root_.Cost.Sub r (_root_.Cost.both (maybe pick) (_root_.Cost.both ball' fp))] :
    Ev E v (Stage.gated mu w p k gv) stage (.comp (.pair (.num 0) (.pair (.num 0) (.pair (.num 1)
      (.pair (.pair (.num 0) (.pair (.num 0) .fst)) .snd)))) c) (m + 14 + 1) :=
  h.comp fun u g => ⟨_, _, rfl, ⟨⟨rfl, (by decide : (num 0).size ≤ 2)⟩, rfl, rfl, ⟨trivial, trivial, (s.out _ _ g).1⟩, (s.out _ _ g).2⟩, le_rfl⟩
end

abbrev offset : _root_.Cost.Rep (Both Fp) := _root_.Cost.both (table fp) (table fp)
def tryParts (x : Attempt) := (x.x, x.gn, x.gr, x.a, x.e, x.y, x.stage)
abbrev tryShape : _root_.Cost.Rep (Pair × ℕ × Fp × Both Fp × Pair × Pair × Stage) :=
  _root_.Cost.both (pairOf' 96) (_root_.Cost.both (sized 64) (_root_.Cost.both fp (_root_.Cost.both offset (_root_.Cost.both (pairs 50) (_root_.Cost.both (pairOf' 96) stage)))))
abbrev aTry : _root_.Cost.Rep Attempt := via' tryParts tryShape
section
variable {x : Attempt} {ρ}
instance evTry [h : Ev E v x (via' tryParts ρ) c m] : Ev E v (tryParts x) ρ c m := h.as fun _ => id
instance evTryMk {x₁ x₂ x₃ x₄ x₅ x₆ x₇ r} [h : Ev E v (x₁, x₂, x₃, x₄, x₅, x₆, x₇) r c m] [s : _root_.Cost.Sub r tryShape] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ : Attempt) aTry c m := h.as fun _ g => s.out _ _ g
instance evTryX {r} [h : Ev E v (tryParts x).1 r c m] : Ev E v x.x r c m := h
instance evTryGn {r} [h : Ev E v (tryParts x).2.1 r c m] : Ev E v x.gn r c m := h
instance evTryGr {r} [h : Ev E v (tryParts x).2.2.1 r c m] : Ev E v x.gr r c m := h
instance evTryA {r} [h : Ev E v (tryParts x).2.2.2.1 r c m] : Ev E v x.a r c m := h
instance evTryE {r} [h : Ev E v (tryParts x).2.2.2.2.1 r c m] : Ev E v x.e r c m := h
instance evTryY {r} [h : Ev E v (tryParts x).2.2.2.2.2.1 r c m] : Ev E v x.y r c m := h
instance evTryStage {r} [h : Ev E v (tryParts x).2.2.2.2.2.2 r c m] : Ev E v x.stage r c m := h
end

def triesParts (t : Attempts) := (t.blocks.length, fun no : ℕ => t.blocks.lookup no, t.mus.length, t.mus)
abbrev tally : _root_.Cost.Rep ℕ := upto (2 ^ 260)
abbrev triesShape : _root_.Cost.Rep (ℕ × (ℕ → Option (Fin 4 → Attempt)) × ℕ × List Bytes) :=
  _root_.Cost.both tally (_root_.Cost.both (table (maybe (table aTry))) (_root_.Cost.both tally asSet))
abbrev tries : _root_.Cost.Rep Attempts := via' triesParts triesShape
theorem lookup_append {l : List (ℕ × β)} {no : ℕ} {τ : β} (h : l.lookup no = none) :
    (fun i => (l ++ [(no, τ)]).lookup i) = Function.update (fun i => l.lookup i) no (some τ) := by
  funext i
  rw [List.lookup_append, Function.update_apply]
  split_ifs with e
  · subst e; simp [h]
  · simp [List.lookup_cons, show (i == no) = false by simpa using e]
theorem lookup_map (g : β → β) (no : ℕ) : ∀ l : List (ℕ × β),
    (fun i => (l.map fun b => if b.1 = no then (no, g b.2) else b).lookup i) =
      Function.update (fun i => l.lookup i) no ((l.lookup no).map g) := fun l => by
  funext i
  rw [Function.update_apply]
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨k, x⟩ := b
    by_cases e : k = no <;> by_cases e' : i = no <;> by_cases e'' : i = k <;>
      simp_all [List.lookup_cons, beq_eq_decide]
section
variable {t : Attempts} {ρ} {no : ℕ} {i : Fin 4}
instance evTries [h : Ev E v t (via' triesParts ρ) c m] : Ev E v (triesParts t) ρ c m := h.as fun _ => id
instance (priority := 1100) evBlocks {r} [h : Ev E v (triesParts t).1 r c m] : Ev E v t.blocks.length r c m := h
instance (priority := 1100) evMusLength {r} [h : Ev E v (triesParts t).2.2.1 r c m] : Ev E v t.mus.length r c m := h
instance evMus {r} [h : Ev E v (triesParts t).2.2.2 r c m] : Ev E v t.mus r c m := h
instance evLookup {r} [h : Ev E v ((triesParts t).2.1 no) r c m] : Ev E v (t.blocks.lookup no) r c m := h
instance evGet {r} [h : Ev E v ((t.blocks.lookup no).map (· i)) r c m] : Ev E v (t.get no i) r c m := h
instance evNoTries : Ev E v (⟨[], []⟩ : Attempts) tries (.num 0) 1 :=
  ⟨_, _, rfl, ⟨⟨rfl, by simp [triesParts]⟩, fun _ => get_zero _, ⟨rfl, by simp [triesParts]⟩, asSet_zero (by simp [triesParts])⟩, le_rfl⟩
end
theorem tally_succ {k N : ℕ} (h : Ev E v k tally c m) (e : k < N) (e' : N ≤ 2 ^ 260) :
    Ev E v (k + 1) tally (ap .add c (.num 1)) (m + 270) := by
  obtain ⟨_, j, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  have : k.size ≤ 260 := Nat.size_le.2 (by omega)
  exact ⟨_, _, by simp only [run, h1]; rfl, ⟨rfl, by omega⟩, by simp only [Op.run, Val.fst, Val.snd, Val.nat, Nat.size_one]; omega⟩
theorem addBlock_made : Made 60 fun c => ∀ E (x : Attempts × ℕ × (Fin 4 → Attempt)) w, x.1.blocks.lookup x.2.1 = none →
    x.1.blocks.length < 2 ^ 260 → _root_.Cost.both tries (_root_.Cost.both (sized 320) (table aTry)) x w →
    Ev E w ({ x.1 with blocks := x.1.blocks ++ [x.2] } : Attempts) tries c (2 ^ 10) := by
  apply Exists.intro
  refine ⟨fun E x w h1 h2 p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have l := tally_succ (inferInstance : Ev E w (triesParts x.1).1 _ _ _) h2 le_rfl
    have u : Ev E w (Function.update (triesParts x.1).2.1 x.2.1 (some x.2.2), (triesParts x.1).2.2)
      (_root_.Cost.both (table (maybe (table aTry))) _) _ _ := inferInstance
    refine ((l.two u).as fun _ ⟨_, _, e, g, g'⟩ => ?_).le (by decide +kernel)
    subst e
    change triesShape (_, _, _) _
    rw [show x.2 = (x.2.1, x.2.2) from rfl, lookup_append h1, List.length_append]
    exact ⟨g, g'⟩
  · exact Sized.out.trans (by decide +kernel)
theorem put_made : Made 120 fun c => ∀ E (x : Attempts × ℕ × Fin 4 × Attempt) w,
    _root_.Cost.both tries (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) aTry)) x w → Ev E w (x.1.put x.2.1 x.2.2.1 x.2.2.2) tries c (2 ^ 11) := by
  apply Exists.intro
  refine ⟨fun E x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have u : Ev E w ((triesParts x.1).1, Function.update (triesParts x.1).2.1 x.2.1
      (((triesParts x.1).2.1 x.2.1).map fun b => Function.update b x.2.2.1 x.2.2.2), (triesParts x.1).2.2) triesShape _ _ :=
      Ev.into' inferInstance
    refine (u.as fun _ g => ?_).le (by decide +kernel)
    change triesShape (_, _, _) _
    simp only [Attempts.put, List.length_map]
    rw [lookup_map (fun b : Fin 4 → Attempt => Function.update b x.2.2.1 x.2.2.2) x.2.1 x.1.blocks]
    exact g
  · exact Sized.out.trans (by decide +kernel)
instance evPut {t : Attempts} {no i τ r} [h : Ev E v (t, no, i, τ) r c m] [s : _root_.Cost.Sub r (_root_.Cost.both tries (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) aTry)))] :
    Ev E v (t.put no i τ) tries (.comp put_made.code c) (m + 2 ^ 11 + 1) := h.useAs' s (put_made.spec E (t, no, i, τ))
theorem addMu_made : Made 60 fun c => ∀ E (x : Attempts × Bytes) w, x.1.mus.length < 2 ^ 260 →
    _root_.Cost.both tries (sized 520) x w → Ev E w ({ x.1 with mus := x.2 :: x.1.mus } : Attempts) tries c (2 ^ 11) := by
  apply Exists.intro
  refine ⟨fun E x w h2 p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have l := tally_succ (inferInstance : Ev E w (triesParts x.1).2.2.1 _ _ _) h2 le_rfl
    have u : Ev E w (x.2 :: (triesParts x.1).2.2.2) asSet _ _ := Ev.want
    have u₁ : Ev E w (triesParts x.1).1 _ _ _ := inferInstance
    have u₂ : Ev E w (triesParts x.1).2.1 _ _ _ := inferInstance
    refine ((u₁.two (u₂.two (l.two u))).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, g₃, g₄⟩
    exact ⟨g₁, g₂, g₃, g₄⟩
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Box
