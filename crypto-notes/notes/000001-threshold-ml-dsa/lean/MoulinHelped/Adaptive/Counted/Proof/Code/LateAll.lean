-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateAll`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateKeyMore
import MoulinHelped.Adaptive.Counted.Proof.Code.LateLoad
import MoulinHelped.Adaptive.Counted.Proof.Code.LateWave
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {γ : Type}

namespace Late
variable {E : Library} {v w : Val} {c : Code} {j m n β : ℕ} {t : Task G} {o : OutputShares}
abbrev Kind (k : Kit G) (P : Start → Prop) : Prop := Made (2 ^ 21) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G)
  (o : OutputShares) (s : Start), i ∈ seats t → P s → ∀ w, Cost.both seen (Cost.both keep (Cost.both task (Cost.both (start β t) (Cost.both seat any)))) (see t i, o, t, s, i, ()) w →
  PlaysLate β E t o w (s.flow t i) (maybe pool) c (1415 * 2 ^ 38 + 2 ^ 10 + 2048 * π)
theorem ended {p : PostCommit G Unit} (h : PlaysLate β E t o v p any c n) : PlaysLate β E t o v ((fun _ => none) <$> p) (maybe pool)
    (.comp (Plays.after (Plays.stay 0 (.num 0))) (.pair .fst c)) (n + 1 + 29) := Plays.map h fun _ => evNone
theorem small {x : ℕ} (h : x < 2 ^ 300) : cnt x (num x) := ⟨rfl, size_le_of_lt h⟩
variable (k : Kit G)
theorem kind0 : Kind k (· matches .keying ..) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o s hi e w h => ?_, ?_⟩
  · obtain ⟨rid, no, of⟩ | _ | _ | _ | _ := s <;> try cases e
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    obtain ⟨g, g1, g2⟩ : place 3 w = _ ∧ _ := h.2.2.2.1
    have := inner 3 1 (r := sized 520) (x := rid) (u' := code rid) g ⟨rfl, (Small.out rid).trans (by decide)⟩
    have := inner 3 2 g (small g1); have := inner 3 3 g (small g2)
    exact (ended (playOn ((keying_made k).spec E β π t i o rid no of h.2.2.1.2.1))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem kind1 : Kind k (· matches .loading ..) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o s hi e w h => ?_, ?_⟩
  · obtain _ | ⟨key, word, told⟩ | _ | _ | _ := s <;> try cases e
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    obtain ⟨_, _, _, g, g1, g2, g3, g4⟩ : ∃ a b c, place 3 w = _ ∧ _ := h.2.2.2.1
    have := inner 3 1 g g1; have := inner 3 2 g g2; have := inner 3 3 g g3
    exact (Plays.map (playOn ((loading_made k).spec E β π t i o key word told h.2.2.1.2.1 g4)) fun z => evSome z.ok).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem kind2 : Kind k (· matches .signing ..) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o s hi e w h => ?_, ?_⟩
  · obtain _ | _ | ⟨p, ts, y⟩ | _ | _ := s <;> try cases e
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    obtain ⟨_, _, _, g, g1, g2, g3⟩ : ∃ a b c, place 3 w = _ ∧ _ := h.2.2.2.1
    have := inner 3 1 g g1; have := inner 3 2 g (tried_of g2.1 g2.2); have := inner 3 3 g g3
    exact (ended (playOn ((signing_made k).spec E β π t i o p ts y h.2.2.1.2.1))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem kind3 : Kind k (· matches .handing ..) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o s hi e w h => ?_, ?_⟩
  · obtain _ | _ | _ | ⟨key, ρ, no⟩ | _ := s <;> try cases e
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    obtain ⟨g, g1, S, rfl⟩ : place 3 w = _ ∧ _ := h.2.2.2.1
    have g2 := (task_hand h.2.2.1).2
    have := inner 3 1 g (small g1); have := inner 2 2 (w := w) (r := record) (x := key) rfl g2.2.1
    have : Var w ρ (sized 257) (.comp (.comp .snd (.comp .snd .snd)) (placeCode 2)) 11 := ⟨fun _ => ⟨_, _, rfl, g2.2.2, le_rfl⟩⟩
    exact (ended (playOn ((handing_made k).spec E β π S i o key ρ no h.2.2.1.2.1))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem kind4 : Kind k (· matches .short ..) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o s hi e w h => ?_, ?_⟩
  · obtain _ | _ | _ | _ | ⟨p, ts, y⟩ := s <;> try cases e
    obtain ⟨a, b, d, g, g1, g2, g3⟩ : ∃ a b c, place 3 w = _ ∧ _ := h.2.2.2.1
    have g4 : place 4 w = code i := h.2.2.2.2.1.1
    have h1 : Ev E w () (fun _ u => u = tuple [place 2 w, code i, place 1 w, tuple [a, b, d]])
        (.pair (placeCode 2) (.pair (placeCode 4) (.pair (placeCode 1) (.pair (.comp .snd (placeCode 3)) (.num 0))))) 31 :=
      ⟨tuple [place 2 w, place 4 w, place 1 w, (place 3 w).snd], _, rfl, by rw [g, g4]; rfl, le_rfl⟩
    exact (ended (Plays.on h1 fun _ e => e ▸ (short_made k).spec E β π t i o p ts y _ _ _ _ _ h.2.2.1 hi h.2.1 g1 g2 g3)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
theorem playPick {p : PostCommit G γ} {r : Cost.Rep γ} {cs : List Code} (h : (place 3 v).fst = num j) (hj : j < 5) (hc : cs[j]? = some c)
    (H : PlaysLate β E t o v p r c n) : PlaysLate β E t o v p r (Cost.pick (.comp .fst (.comp (placeCode 3) .fst)) cs 0) (n + 130) :=
  ⟨fun l w e => (Ev.pick (m := 11) (h ▸ rfl) hc (H.out l w e)).le (by
    have : j.size ≤ 3 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show j + 1 ≤ 5 by omega) (show 11 + 3 * j.size + 6 ≤ 26 by omega); omega)⟩
theorem all_made (k : Kit G) : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (s : Start) (wt wo ws : Val), task t wt → i ∈ seats t → keep o wo → start β t s ws →
    PlaysLate β E t o (tuple [wt, code i, wo, ws]) (s.flow t i) (maybe pool) c (1416 * 2 ^ 38 + 2976 * π) := by
  refine ⟨.comp (Cost.pick (.comp .fst (.comp (placeCode 3) .fst)) [(kind0 k).code, (kind1 k).code, (kind2 k).code, (kind3 k).code, (kind4 k).code] 0)
    (.pair (.comp (.pair (.comp (see_made k).code (.pair .fst (placeCode 1))) (.pair (placeCode 2) (.pair .fst (.pair (placeCode 3) (.pair (placeCode 1) (.num 0)))))) .fst) .snd),
    fun E β π _ t i o s wt wo ws ht hi ho hs => ?_, Sized.out.trans (by decide +kernel)⟩
  have h1 : Ev E (tuple [wt, code i, wo, ws]) (see t i) seen (.comp (see_made k).code (.pair .fst (placeCode 1))) _ :=
    Ev.comp (e := ()) (r := fun _ u => u = pair wt (code i)) ⟨_, 5, rfl, rfl, le_rfl⟩ fun _ e => e ▸ (see_made k).spec E β π t i wt ht
  have h2 : Ev E (tuple [wt, code i, wo, ws]) () (fun _ u => u = tuple [wo, wt, ws, code i])
      (.pair (placeCode 2) (.pair .fst (.pair (placeCode 3) (.pair (placeCode 1) (.num 0))))) 21 :=
    ⟨_, _, rfl, rfl, le_rfl⟩
  refine (Plays.on (n := 1415 * 2 ^ 38 + 2 ^ 10 + 2048 * π + 130) (h1.two h2) ?_).le (by omega)
  rintro _ ⟨u, _, rfl, g, rfl⟩
  have h : Cost.both seen (Cost.both keep (Cost.both task (Cost.both (start β t) (Cost.both seat any)))) (see t i, o, t, s, i, ()) (pair u (tuple [wo, wt, ws, code i])) :=
    ⟨g, ho, ht, hs, ⟨rfl, seat_size i⟩, trivial⟩
  cases s
  · exact playPick (j := 0) (congrArg Val.fst hs.1) (by decide) rfl ((kind0 k).spec E β π t i o _ hi rfl _ h)
  · exact let ⟨_, _, _, e, _⟩ := hs; playPick (j := 1) (congrArg Val.fst e) (by decide) rfl ((kind1 k).spec E β π t i o _ hi rfl _ h)
  · exact let ⟨_, _, _, e, _⟩ := hs; playPick (j := 2) (congrArg Val.fst e) (by decide) rfl ((kind2 k).spec E β π t i o _ hi rfl _ h)
  · exact playPick (j := 3) (congrArg Val.fst hs.1) (by decide) rfl ((kind3 k).spec E β π t i o _ hi rfl _ h)
  · exact let ⟨_, _, _, e, _⟩ := hs; playPick (j := 4) (congrArg Val.fst e) (by decide) rfl ((kind4 k).spec E β π t i o _ hi rfl _ h)
end Late

theorem late_made (k : Kit G) : Made (2 ^ 24) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (s : Start) (wt wo ws : Val), task t wt → i ∈ seats t → keep o wo → start β t s ws →
    PlaysLate β E t o (tuple [wt, code i, wo, ws]) (s.flow t i) (maybe pool) c (1416 * 2 ^ 38 + 2976 * π) := Late.all_made k
end MoulinHelped.Adaptive.Code
