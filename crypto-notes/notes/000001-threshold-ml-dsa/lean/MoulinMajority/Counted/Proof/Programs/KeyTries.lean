import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.BoxTries
open Cost Moulin Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage)
variable {E : Library} {v : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

abbrev keyParts : _root_.Cost.Rep (Pair × ℕ × Fp × Both Fp × Pair × Pair × Stage) :=
  _root_.Cost.both (pairOf' 36) (_root_.Cost.both any (_root_.Cost.both any (_root_.Cost.both offset (_root_.Cost.both (pairs 50) (_root_.Cost.both (pairOf' 64) stage)))))
abbrev keyTry : _root_.Cost.Rep Attempt := via' tryParts keyParts
instance (priority := 1100) evTryKey {x₁ x₂ x₃ x₄ x₅ x₆ x₇ r} [h : Ev E v (x₁, x₄, x₅, x₆, x₇) r c m]
    [s : _root_.Cost.Sub r (_root_.Cost.both (pairOf' 36) (_root_.Cost.both offset (_root_.Cost.both (pairs 50) (_root_.Cost.both (pairOf' 64) stage))))] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ : Attempt) keyTry (.comp (.pair .fst (.pair (.num 0) (.pair (.num 0) .snd))) c) (m + 7 + 1) :=
  h.comp fun u g => ⟨_, _, rfl, ⟨(s.out _ _ g).1, trivial, trivial, (s.out _ _ g).2⟩, le_rfl⟩
abbrev keyShape : _root_.Cost.Rep (ℕ × (ℕ → Option (Fin 4 → Attempt)) × ℕ × List Bytes) :=
  _root_.Cost.both tally (_root_.Cost.both (table (maybe (table keyTry))) (_root_.Cost.both tally asSet))
abbrev keyTries : _root_.Cost.Rep Attempts := via' triesParts keyShape
theorem noTries : keyTries ⟨[], []⟩ (num 0) :=
  ⟨⟨rfl, by simp [triesParts]⟩, fun _ => get_zero _, ⟨rfl, by simp [triesParts]⟩, asSet_zero (by simp [triesParts])⟩
theorem addBlock_key : Made 60 fun c => ∀ E (x : Attempts × ℕ × (Fin 4 → Attempt)) w, x.1.blocks.lookup x.2.1 = none →
    x.1.blocks.length < 2 ^ 260 → _root_.Cost.both keyTries (_root_.Cost.both (sized 320) (table keyTry)) x w →
    Ev E w ({ x.1 with blocks := x.1.blocks ++ [x.2] } : Attempts) keyTries c (2 ^ 10) := by
  apply Exists.intro
  refine ⟨fun E x w h1 h2 p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have l := tally_succ (inferInstance : Ev E w (triesParts x.1).1 _ _ _) h2 le_rfl
    have u : Ev E w (Function.update (triesParts x.1).2.1 x.2.1 (some x.2.2), (triesParts x.1).2.2)
      (_root_.Cost.both (table (maybe (table keyTry))) _) _ _ := inferInstance
    refine ((l.two u).as fun _ ⟨_, _, e, g, g'⟩ => ?_).le (by decide +kernel)
    subst e
    change keyShape (_, _, _) _
    rw [show x.2 = (x.2.1, x.2.2) from rfl, lookup_append h1, List.length_append]
    exact ⟨g, g'⟩
  · exact Sized.out.trans (by decide +kernel)
theorem put_key : Made 120 fun c => ∀ E (x : Attempts × ℕ × Fin 4 × Attempt) w,
    _root_.Cost.both keyTries (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) keyTry)) x w → Ev E w (x.1.put x.2.1 x.2.2.1 x.2.2.2) keyTries c (2 ^ 11) := by
  apply Exists.intro
  refine ⟨fun E x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have u : Ev E w ((triesParts x.1).1, Function.update (triesParts x.1).2.1 x.2.1
      (((triesParts x.1).2.1 x.2.1).map fun b => Function.update b x.2.2.1 x.2.2.2), (triesParts x.1).2.2) keyShape _ _ :=
      Ev.into' inferInstance
    refine (u.as fun _ g => ?_).le (by decide +kernel)
    change keyShape (_, _, _) _
    simp only [Attempts.put, List.length_map]
    rw [lookup_map (fun b : Fin 4 → Attempt => Function.update b x.2.2.1 x.2.2.2) x.2.1 x.1.blocks]
    exact g
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) evPutKey {t : Attempts} {no i τ r} [h : Ev E v (t, no, i, τ) r c m] [s : _root_.Cost.Sub r (_root_.Cost.both keyTries (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) keyTry)))] :
    Ev E v (t.put no i τ) keyTries (.comp put_key.code c) (m + 2 ^ 11 + 1) := h.useAs' s (put_key.spec E (t, no, i, τ))
theorem addMu_key : Made 60 fun c => ∀ E (x : Attempts × Bytes) w, x.1.mus.length < 2 ^ 260 →
    _root_.Cost.both keyTries (sized 520) x w → Ev E w ({ x.1 with mus := x.2 :: x.1.mus } : Attempts) keyTries c (2 ^ 11) := by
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
def cap (n : ℕ) : ℕ := n
def capCode (n : ℕ) : Code := if n ≤ 2 ^ 260 then .num n else .num 0
theorem cap_size (h : n ≤ 2 ^ 260) : n.size + 1 ≤ 262 := by have := Nat.size_le_size h; rw [Nat.size_pow] at this; omega
instance : Sized (capCode n) 262 := ⟨by unfold capCode; split_ifs with h; exacts [cap_size h, by decide]⟩
instance evCap [h : Fact (n ≤ 2 ^ 260)] : Ev E v (cap n) (sized 262) (capCode n) 262 := by
  rw [capCode, if_pos h.out]; exact ev_num n 262 (cap_size h.out)
end MoulinMajority.Counted.Programs.Key
