import MoulinMajority.Adaptive.Counted.Proof.DeltaPlainCoin
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyRound
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShow
/-! # The opened relations of a run, at given dealt values -/
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Plain
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n β : ℕ}

abbrev valued (V : Bool → Vals) (z : Affine) : Fp := z fun b n => (V b n).1
structure Walk (G : Setup) where (p : Program Affine (Outputs Affine)) (cur : Bool → ℕ) (seen : List OpenedRelation) (γ : List (Got G))
abbrev Goal (G : Setup) := Outputs Affine × List OpenedRelation × List (Got G)
variable (V : Bool → Vals) (Q : Program Fp (Outputs Fp)) (y : Goal G)
/-- The walk s is in round j of the program Q on values, ends within d rounds, and ends in y. -/
structure Stands (d : ℕ) (s : Walk G) (R : ℕ → ℕ → Fp × Fp) (j : ℕ) : Prop where
  few : j + d ≤ 13
  maps : s.p.Maps (valued V) (fun o o' => Outputs.map (valued V) o = o') (reach R j 0 Q)
  deep : Deep d s.p
  within : ∃ top last sl cl pr, (∀ b, top b ≤ 2 ^ 22) ∧ s.p.Within top last s.cur sl cl pr ∧ s.seen.length + cl ≤ 2 ^ 22
  goal : Adaptive.reach s.p s.cur s.seen s.γ = some (.inl y)
def walking (β : ℕ) (wa : Val) (d : ℕ) (w : Val) : Prop := ∃ (s : Walk G), ∃ R j wV wR wc ws wγ, w = seven wV wa wR (num j) wc ws wγ ∧ sides vals V wV ∧
  replies R wR ∧ _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) (s.cur false, s.cur true) wc ∧
  many shownAs (2 ^ 22) (s.seen.map (evalShown (valued V))) ws ∧ many (got β) 44 s.γ wγ ∧ Stands V Q y d s R j
variable {V Q y} {l : List (Relation Affine)} {p : Bool → ℕ}
theorem laid_seen (z : List Fp) : ((laidOf (valued V) l p).zip z).map (fun z => (z.1.2, z.2)) = ((claimsOf l p).zip z).map (evalShown (valued V)) := by
  refine List.ext_getElem? fun i => ?_
  simp only [laidOf, claimsOf, List.zip, List.getElem?_map, List.getElem?_zipWith]
  cases l[i]? <;> cases (assign l p).1[i]? <;> cases z[i]? <;> simp [evalShown]
theorem laid_results (z : List Fp) : ((laidOf (valued V) l p).zip z).map (fun z => (z.2, z.1.1 + z.2)) =
    (results l p z).map fun z => (z.1, valued V z.2) := by
  refine List.ext_getElem? fun i => ?_
  have : l[i]? = none ↔ (assign l p).1[i]? = none := by simp [st_assign_length]
  simp only [laidOf, results, List.zip, List.getElem?_map, List.getElem?_zipWith]
  revert this
  cases l[i]? <;> cases (assign l p).1[i]? <;> cases z[i]? <;> simp [valued]
  exact (mul_one _).symm
theorem Stands.next {d R j k seen g γ} (h : Stands V Q y (d + 1) ⟨.step l k, p, seen, g :: γ⟩ R j) :
    let z := (List.range l.length).map fun j => (g.1.sum j).1
    Stands V Q y d ⟨k (results l p z), (assign l p).2, seen ++ (claimsOf l p).zip z, γ⟩
      (Function.update R j fun i => ((results l p z).map fun z => (z.1, valued V z.2)).getD i 0) (j + 1) := by
  intro z
  obtain ⟨h2, h3, h4, ⟨top, last, sl, cl, pr, h5, h6, h7⟩, h8⟩ := h
  have e' : z.length = l.length := by simp [z]
  refine ⟨by omega, ?_, h4 _, ⟨top, last, _, _, _, h5, h6.2.2.2.2.2.2 z e', ?_⟩, h8⟩
  · rw [reach_succ, reach_congr (R' := R) j 0 Q fun i _ g => Function.update_of_ne (by omega) ..]
    generalize reach R j 0 Q = q at h3
    obtain _ | _ | ⟨l', k'⟩ := q
    · exact h3.elim
    · exact h3.elim
    have := h3.2 (results l p z)
    rw [reach, reach_zero, Nat.zero_add, Function.update_self]
    convert this using 2
    have hl : ((results l p z).map fun z => (z.1, valued V z.2)).length = l'.length := by
      simp [results, st_assign_length, e', h3.1]
    refine List.ext_getElem (by simp [hl]) fun i g g' => ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ g']
  · have := h6.2.1; simp [claimsOf_length, e'] at h7 ⊢; omega
theorem step_made : Made 8000 fun c => ∀ (G : Setup) E β V Q (y : Goal G) d l k p seen g γ R (j : ℕ) wV wa wR wc ws wγ u, sides vals V wV → replies R wR →
    _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) (p false, p true) wc → many shownAs (2 ^ 22) (seen.map (evalShown (valued V))) ws →
    many (got β) 44 (g :: γ) wγ → Stands V Q y (d + 1) ⟨.step l k, p, seen, g :: γ⟩ R j → many claim (2 ^ 19) (l.map (Relation.map (valued V))) u.snd →
    Ev E (pair (seven wV wa wR (num j) wc ws wγ) u) () (fun _ => walking V Q y β wa d) c (2 ^ 33 - 20) := by
  apply Exists.intro; refine ⟨fun G E β V Q y d l k p seen g γ R j wV wa wR wc ws wγ u hV hR hc hs hγ h q => ?_, ?_⟩
  · have hj : j ≤ 13 := by have := h.few; omega
    obtain ⟨wg, wγ', rfl, hg, hγ'⟩ := hγ.split
    have a1 := use3 (v := pair (seven wV wa wR (num j) wc ws (pair wg wγ')) u) (E := E)
      (ev_at' (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 hV)
      (ev_at' (.comp .snd (.comp .fst (.comp .fst .fst))) 7 hc) (ev_at' (.comp .snd .snd) 3 q) fun _ _ _ => lay_made.spec E _ _ _ _ _ _
    rw [lay_assign, List.append_nil, List.reverse_reverse] at a1
    have nx := h.next
    obtain ⟨top, last, sl, cl, pr, w1, w2, w3⟩ := h.within
    obtain ⟨_, _, _, _, _, -, -, w5⟩ := nx.within
    refine Ev.le (a1.keep fun wL hL => (call2 (f := beside) (beside_made.spec E) (ev_at' (.comp .fst .snd) 3 hL.1)
      ((ev_at' (.comp .fst (.comp .fst (.comp .snd (.comp .fst .fst)))) 9 hg.1).place (y := g.1.sum) (r' := vals) 0
        fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.1)).keep fun wZ hZ =>
      (after_made.spec E R j _ _ wV wa wR wc ws _ u wL wZ ⟨hR⟩ ⟨hs⟩ ⟨hZ⟩ (by omega)).keep fun wN hN =>
        ((ev_nextCode.comp (c' := .comp .fst .snd) (m' := 3) (e' := ()) (r' := fun _ t => t = pair (pair (pair (pair (pair wV wa) wN.fst) wN.snd.fst) wL.snd) wN.snd.snd)
          (by rintro _ rfl; exact ⟨_, 3, rfl, rfl, le_rfl⟩)).two
          (ev_at' (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 hγ')).as ?_) (by decide +kernel)
    rintro _ ⟨_, w', rfl, rfl, g'⟩
    simp only [beside, laidOf_length, laid_seen, laid_results] at hN
    refine ⟨_, _, j + 1, wV, wN.fst, wL.snd, wN.snd.snd, w', by rw [← hN.2.1.1], hV, hN.1,
      ⟨upto_of hL.2.1 ((w2.2.2.2.2.1 false).trans (w1 _)), upto_of hL.2.2 ((w2.2.2.2.2.1 true).trans (w1 _))⟩, ?_, g', nx⟩
    rw [List.map_append]; exact hN.2.2.le (by rw [← List.map_append, List.length_map]; exact le_of_add_le_left w5)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_round {wa d s R j wV wR wc ws wγ u} (g₁ : sides vals V wV) (g₂ : replies R wR)
    (g₃ : _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) (s.cur false, s.cur true) wc)
    (g₄ : many shownAs (2 ^ 22) (s.seen.map (evalShown (valued V))) ws) (g₅ : many (got β) 44 s.γ wγ) (g₆ : Stands V Q y (d + 1) s R j)
    (q : ahead outs (reach R j 0 Q) u) : Ev E (pair (seven wV wa wR (num j) wc ws wγ) u) () (fun _ => walking V Q y β wa d)
      (.ite (.comp .fst .snd) step_made.code .fst) (3 + max (2 ^ 33 - 20) 1 + 1) := by
  obtain ⟨P, p, seen, γ⟩ := s
  refine Ev.branch (p := u.fst ≠ num 0) (ev_at' (y := ()) (p := fun _ t => t = u.fst) _ 3 rfl) (fun _ e => by simp [e]) (fun e => ?_) fun e => ?_
  all_goals rcases g₆.maps.cases with ⟨b, b', rfl, e', -⟩ | ⟨rfl, -⟩ | ⟨l, k', k'', rfl, e', -⟩
  · rw [e'] at q; exact absurd q.1 e
  · cases g₆.goal
  · rw [e'] at q
    obtain _ | ⟨g, γ⟩ := γ
    · cases g₆.goal
    · exact step_made.spec G E β V Q y d l k' p seen g γ R j _ _ _ _ _ _ u g₁ g₂ g₃ g₄ g₅ g₆ q.2
  · exact ev_at' _ 1 ⟨_, R, j, _, _, _, _, _, rfl, g₁, g₂, g₃, g₄, g₅, by have := g₆.few; omega, g₆.maps, .done b, g₆.within, g₆.goal⟩
  · cases g₆.goal
  · rw [e'] at q; exact (e (by simp [q.1])).elim
theorem walks {wa k} (H : ∀ R n wR, replies R wR → n ≤ 64 → Ev E (pair wa (pair wR (num n))) (reach R n 0 Q) (ahead outs) c k)
    (h : walking V Q y β wa 13 v) : Ev E v (y.2.1.map (evalShown (valued V)), y.2.2) (_root_.Cost.both (many shownAs (2 ^ 22)) (many (got β) 44))
      (.comp (.pair (.comp .snd .fst) .snd) (upToBy (.num 13) .id (.comp (.comp (.ite (.comp .fst .snd) step_made.code .fst)
        (.pair .id (.comp c askCode))) .snd))) (13 * (k + 2 ^ 33 + 100) + 100) := by
  refine (Ev.comp (m' := 5) (e := ()) (r := fun _ => walking V Q y β wa 0) (Ev.upToBy (m := k + 2 ^ 33 + 40) (fun i => walking V Q y β wa (13 - i))
    (ev_upto (N := 13) (by decide)) (ev_id (x := ()) (r := fun _ => walking V Q y β wa 13) h) (fun _ => id) (fun i hi s g => ?_) fun _ => id) ?_).le
    (by rw [show Nat.size 13 = 4 from rfl]; omega)
  · rw [show 13 - i = 13 - (i + 1) + 1 by omega] at g
    refine ((ev_snd (x := ()) (r := fun _ => walking V Q y β wa _) g).comp (m' := k + 2 ^ 33 + 30) ?_).le (by omega)
    rintro _ ⟨s, R, j, wV, wR, wc, ws, wγ, rfl, g₁, g₂, g₃, g₄, g₅, g₆⟩
    exact (((ev_at' (y := ()) (p := fun _ t => t = pair wa (pair wR (num j))) askCode 29 rfl).comp fun _ e =>
      e ▸ H R j wR g₂ (by have := g₆.few; omega)).keep fun u => ev_round g₁ g₂ g₃ g₄ g₅ g₆).le (by omega)
  · rintro _ ⟨⟨b | _ | _, p, seen, γ⟩, R, j, wV, wR, wc, ws, wγ, rfl, -, -, -, g₄, g₅, g₆⟩
    · obtain rfl : (b, seen, γ) = y := by simpa [Adaptive.reach] using g₆.goal
      exact ⟨_, _, rfl, ⟨g₄, g₅⟩, le_rfl⟩
    · cases g₆.goal
    · exact g₆.deep.elim
end MoulinMajority.Adaptive.Code.Plain
