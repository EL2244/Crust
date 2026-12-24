import MoulinMajority.Counted.Proof.Coordinator.LastBase
import MoulinMajority.Counted.Proof.Coordinator.Plan
import MoulinMajority.Counted.Proof.Programs.WireCut
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}
variable {α γ : Type} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}
open MoulinMajority.Counted.Programs.Wire (Stored)
open MoulinMajority.ByteMove (Matches)

abbrev entry : _root_.Cost.Rep (Stored G) := _root_.Cost.both seat (_root_.Cost.both (sized 520) (_root_.Cost.both record (table cnt)))
theorem same_iff {δ : Type} [BEq γ] [LawfulBEq γ] (f : α → γ) (g : α → δ) : ∀ l : List α,
    (∀ x ∈ l, (l.map fun y => (f y, g y)).lookup (f x) = some (g x)) ↔ ∀ x ∈ l, ∀ y ∈ l, f x = f y → g x = g y := fun l => by
  refine ⟨fun h x m y m' e => Option.some.inj (by rw [← h x m, ← h y m', e]), fun h x m => ?_⟩
  cases e : (l.map fun y => (f y, g y)).lookup (f x) with
  | none => simpa using List.lookup_eq_none_iff.1 e _ (List.mem_map.2 ⟨x, m, rfl⟩)
  | some z =>
    obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨y, m', e''⟩ := List.mem_map.1 (e' ▸ List.mem_append_right l₁ List.mem_cons_self : (f x, z) ∈ l.map fun y => (f y, g y))
    rw [← (Prod.mk.inj e'').2, h y m' x m (Prod.mk.inj e'').1]
def Neat (L : List (Stored G)) : Prop := (L.map (·.1)).Nodup ∧ (∀ x ∈ L, G.committee x.1 = x.2.2.1.committee) ∧
  (∀ x ∈ L, (L.map fun y => (y.2.1, y.2.2.1)).lookup x.2.1 = some x.2.2.1) ∧
  ∀ x ∈ L, (L.map fun y => (y.2.2.1.runNo, y.2.1)).lookup x.2.2.1.runNo = some x.2.1
theorem tidy_iff (s : Wires G) (l : List (Party G × KeyInfo)) : Tidy s l ↔
    l.length = s.stored.length ∧ (s.stored.map fun x => (x.1, x.2.2.1)).reverse = l.reverse ∧ Neat s.stored := by
  unfold Neat; rw [same_iff, same_iff, List.reverse_inj]
  constructor
  · rintro ⟨⟨rfl, h⟩, n, u⟩
    exact ⟨by simp, rfl, by rwa [List.map_map] at n, fun x m => by simpa [Setup.members] using u _ (List.mem_map.2 ⟨x, m, rfl⟩),
      fun x m y m' => (h x m y m').1.1, fun x m y m' => (h x m y m').2.2⟩
  · rintro ⟨-, rfl, n, u, h, h'⟩
    exact ⟨⟨rfl, fun x m y m' => ⟨⟨h x m y m', fun e => h' x m y m' (by rw [e])⟩, fun e => by rw [h x m y m' e], h' x m y m'⟩⟩,
      by rwa [List.map_map], fun y m => by obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; simpa [Setup.members] using u x m'⟩
theorem elim_eq (o : Option α) (x : α) : o.elim False (· = x) ↔ o = some x := by cases o <;> simp
theorem evFst {x : α} {r : _root_.Cost.Rep α} (h : r x v) : Ev E (pair v w) x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem neat_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] n (L : List (Stored G)) w, n < 2 ^ 300 → many entry n L w →
    Ev E w (Neat L) (sized 2) g (n * (2 ^ 19 + π) + 2 ^ 9) :=
  ⟨_, fun E β π _ n L w e h => by
    have : Has (many entry n) L w := ⟨h⟩
    have g₀ := nodupOf (d := 2 ^ 11) (mapOf (E := E) (v := w) (f := (·.1)) (s := seat) (d := 2 ^ 10) (ev L) (fun z => ev z.a.1) e (by omega)) e (by omega)
    have g₁ := allOf (E := E) (v := w) (p := fun x => G.committee x.1 = x.2.2.1.committee) (d := 2 ^ 17 + π) (ev L) (fun z => ev _) e (by omega)
    have g₂ := (lookupOf (d := 2 ^ 11) (mapOf (E := E) (v := w) (f := fun y => (y.2.1, y.2.2.1)) (s := _root_.Cost.both (sized 520) record) (d := 2 ^ 10) (ev L)
        (fun z => ev_pair (ev z.a.2.1) (ev z.a.2.2.1)) e (by omega)) e (by omega)).keep fun t ht =>
      allOf (p := fun x => (L.map fun y => (y.2.1, y.2.2.1)).lookup x.2.1 = some x.2.2.1) (d := 2 ^ 18) (ev L) (fun z =>
        (Ev.caseOption (fun o : Option KeyInfo => o.elim False (· = z.a.2.2.1)) (table.get (ev_snd ht).inRound (ev z.a.2.1)) (ev False)
          fun y => ev (y.a = z.a.2.2.1)).test (elim_eq ..)) e (by omega)
    have g₃ := (lookupOf (d := 2 ^ 11) (mapOf (E := E) (v := w) (f := fun y => (y.2.2.1.runNo, y.2.1)) (s := _root_.Cost.both cnt (sized 520)) (d := 2 ^ 10) (ev L)
        (fun z => ev_pair (ev z.a.2.2.1.runNo) (ev z.a.2.1)) e (by omega)) e (by omega)).keep fun t ht =>
      allOf (p := fun x => (L.map fun y => (y.2.2.1.runNo, y.2.1)).lookup x.2.2.1.runNo = some x.2.1) (d := 2 ^ 12) (ev L) (fun z =>
        (Ev.caseOption (fun o : Option Bytes => o.elim False (· = z.a.2.1)) (table.get (ev_snd ht).inRound (ev z.a.2.2.1.runNo)) (ev False)
          fun y => ev (y.a = z.a.2.1)).test (elim_eq ..)) e (by omega)
    exact (g₀.andThen fun _ => g₁.andThen fun _ => g₂.andThen fun _ => g₃).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem tidy_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] n (s : Wires G) y u w, n < 2 ^ 300 →
    many entry n s.stored u → looked y w → Ev E (pair u w) (Tidy s y.2) (sized 2) g (n * (2 ^ 20 + π) + 2 ^ 11) :=
  ⟨_, fun E β π _ n s y u _ e h h' => by
    obtain ⟨a, b, c, d, t, rfl, _, _, h₂, _, h₄⟩ := h'
    have := size_300 e
    let v := pair u (tuple [a, b, c, d, t])
    have f : Ev E v s.stored (many entry n) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have f₂ : Ev E v y.2.length cnt (.comp (placeCode 2) .snd) 7 := ⟨_, _, rfl, h₂, le_rfl⟩
    have f₄ : Ev E v () (same t) (.comp (placeCode 4) .snd) 11 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₀ : Ev E v (y.2.length = s.stored.length) (sized 2) _ _ :=
      have := (ev (E := E) (v := v) s.stored.length (r := upto n)).cnt e; inferInstance
    have g := g₀.andThen fun q =>
      have g₁ := mapOf (f := id) (s := sized (301 + 2 ^ 16 + 1)) (d := 2 ^ 10)
        (use2 (f₂.upto (N := n) (q ▸ h.1)) f₄ fun a b p p' => listing_made.spec _ E _ n y.2.reverse a b e (by simpa using p) (p' ▸ h₄))
        (c' := .pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))) (m' := 9)
        (fun z => ⟨pair z.w.fst z.w.snd.fst, _, rfl, ⟨by rw [z.ok.1.1, z.ok.2.1.1]; rfl, by
          have := z.ok.1.2; have := z.ok.2.1.2; simp only [Val.size]; omega⟩, le_rfl⟩)
        e (by omega)
      have g₂ := f.revMap (f := fun x => (x.1, x.2.2.1)) fun z => codePair (h := ev z.a.1) (h' := (ev z.a.2.2.1 (r := record)).as fun _ g => g.1)
      have g₃ : Ev E v ((s.stored.map fun x => (x.1, x.2.2.1)).reverse = y.2.reverse.map id) (sized 2) _ _ :=
        have := g₁.coded; have := g₂.coded; inferInstance
      g₃.andThen fun _ => f.comp fun _ => (neat_made k).spec E β π n s.stored _ e
    have b₁ := Nat.mul_le_mul_left n this
    exact (g.test (by rw [List.map_id, tidy_iff])).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩

def namesakes (L : List (Stored G)) (y : Bytes) : List (Stored G) := L.filter (·.2.1 = y)
def matesOf (L : List (Stored G)) (x : Stored G) : List (Stored G × Stored G) := ((namesakes L x.2.1).filter (ByteMove.SameKey x ·)).map (x, ·)
theorem pairs_eq (L : List (Stored G)) : (L ×ˢ L).filter (fun p => ByteMove.SameKey p.1 p.2) = L.flatMap (matesOf L) := by
  change (L.flatMap fun x => L.map (x, ·)).filter _ = _
  rw [List.filter_flatMap]; congr 1; funext x
  rw [List.filter_map, matesOf, namesakes, List.filter_filter]; congr 2; funext y
  exact Bool.eq_iff_iff.2 (by simp only [comp, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨fun h => ⟨h, h.2.2.2.symm⟩, And.left⟩)
theorem namesakes_le [Fair G] {L : List (Stored G)} (h : Neat L) (y : Bytes) : (namesakes L y).length ≤ 128 := by
  obtain ⟨n, u, h, -⟩ := h
  rw [same_iff] at h
  cases e : namesakes L y with
  | nil => simp
  | cons x l =>
    have m (z) (m : z ∈ x :: l) : z ∈ L ∧ z.2.1 = y := by simpa [namesakes] using (e ▸ m : z ∈ namesakes L y)
    have : ((x :: l).map (·.1)).Nodup := e ▸ n.sublist (List.filter_sublist.map _)
    rw [← List.length_map (·.1), ← List.toFinset_card_of_nodup this]
    refine (card_le_card fun j q => ?_).trans (card_on x.2.2.1.committee)
    obtain ⟨z, q', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 q)
    have := m x List.mem_cons_self
    simp [Setup.members, u z (m z q').1, h z (m z q').1 x this.1 ((m z q').2.trans this.2.symm)]
theorem namesakes_made (G : Setup) : Made (2 ^ 8) fun g => ∀ E n (L : List (Stored G)) w, n < 2 ^ 300 → many entry n L w →
    (∀ y, (namesakes L y).length ≤ 128) → Ev E w (namesakes L) (table (many entry 128)) g (n * 2 ^ 12 + 2 ^ 6) :=
  ⟨_, fun E n L w e h few => by
    have := size_300 e
    have : Has (many entry n) L w := ⟨h⟩
    refine (Ev.walk (x := ()) (s₀ := fun _ t => t = num 0) (m'' := 2 ^ 11 + 2 ^ 7) (fun p t => table (many entry 128) (namesakes p.reverse) t)
      (ev L.reverse) (c' := .num 0) (m' := 1) (c'' := ap .put (.comp .snd .fst) (.pair (.comp .fst (.comp .snd .snd))
        (.pair .snd (ap .get (.comp .snd .fst) (.comp .fst (.comp .snd .snd))))))
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u x => by rw [u, get_zero]; exact many_nil.2 rfl)
      (fun p y l q u t g g' => ?_) fun _ u => by simpa using u).le ?_
    · have f : Ev E (pair (pair w t) u) y.2.1 (sized 520) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, g.2.1, le_rfl⟩
      have b : (y :: namesakes p.reverse y.2.1).length ≤ 128 := by
        have := few y.2.1
        rw [← L.reverse_reverse, q] at this
        simp [namesakes] at this ⊢; omega
      have q' := table.put (f' := namesakes (p ++ [y]).reverse) (y := y :: namesakes p.reverse y.2.1) (Ev.soFar g') f
        (((ev_snd g).two (table.get (Ev.soFar g') f)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ (many.cons p p').le b) (by simp [namesakes])
        fun z g => by simp [namesakes, g.symm]
      exact (q'.le (by omega)).as fun _ => id
    · have := Nat.mul_le_mul_left n (show (5 + n.size + 23) + (2 ^ 11 + 2 ^ 7 + n.size + 23) ≤ 2 ^ 12 by omega)
      rw [Nat.mul_add] at this; omega, Sized.out.trans (by decide +kernel)⟩
theorem matesOf_made (k : Kit G) : Made (2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (L : List (Stored G)) x u w,
    table (many entry 128) (namesakes L) u → entry x w → Ev E (pair u w) (matesOf L x) (many (_root_.Cost.both entry entry) 128) g (2 ^ 19 + 2 ^ 8 * π) :=
  ⟨_, fun E β π _ L x u w h h' => by
    have : Has entry x w := ⟨h'⟩
    have f := table.get (E := E) (v := pair u w) (evFst h) (ev x.2.1)
    have g : Ev E (pair u w) ((namesakes L x.2.1).filter fun y => decide (¬ x.1 ∈ G.corrupt ∧ ¬ y.1 ∈ G.corrupt ∧ ¬ x.1 = y.1 ∧ x.2.1 = y.2.1))
      (many entry 128) _ _ := inferInstance
    refine ((mapOf (f := (x, ·)) (d := 2 ^ 10) g (fun z => ev_pair (ev x) (ev z.a)) (by norm_num) (by omega)).as fun _ p => ?_).le ?_
    · unfold matesOf ByteMove.SameKey; convert p
    · simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem pairs_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] n (L : List (Stored G)) w, n < 2 ^ 290 → many entry n L w →
    Neat L → Ev E w (L.flatMap (matesOf L)) (many (_root_.Cost.both entry entry) (n * 128)) g (n * (2 ^ 20 + 2 ^ 8 * π) + 2 ^ 8) :=
  ⟨_, fun E β π _ n L w e h q => by
    have := size_300 (show n < 2 ^ 300 by omega); have := size_300 (show n * 128 < 2 ^ 300 by omega)
    have : Has (many entry n) L w := ⟨h⟩
    have g := (namesakes_made G).spec E n L w (by omega) h (namesakes_le q) |>.keep fun t ht =>
      Ev.walk (x := ()) (s₀ := fun _ t => t = num 0) (e := (L.flatMap (matesOf L)).reverse) (s₁ := many (_root_.Cost.both entry entry) (n * 128))
        (m'' := 2 ^ 19 + 2 ^ 13 + 2 ^ 8 * π) (fun p t => many (_root_.Cost.both entry entry) (p.length * 128) (p.flatMap (matesOf L)).reverse t)
        (ev L) (c' := .num 0) (m' := 1) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u => many_nil.2 u) (fun p y l _ u s g g' =>
          (((use2 (c := .comp .snd (.comp .fst .fst)) (m := 5) ⟨_, _, rfl, ht, le_rfl⟩ (ev_snd g) ((matesOf_made k).spec E β π L y)).revAppend
            (Ev.soFar g')).le (by simp only [sizes]; omega)).as fun _ p => by simpa [Nat.add_mul, Nat.add_comm] using p)
        fun _ u => u.le (u.1.trans (Nat.mul_le_mul_right _ h.1))
    have g' : Ev E w (L.flatMap (matesOf L)).reverse.reverse _ _ _ := inferInstance
    rw [List.reverse_reverse] at g'
    refine g'.le ?_
    have := Nat.mul_le_mul_left n (show 2 ^ 12 + (2 ^ 19 + 2 ^ 13 + 2 ^ 8 * π + n.size + 23) + 128 * (5 + (n * 128).size + 23) ≤
      2 ^ 20 + 2 ^ 8 * π by omega)
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at this; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters
