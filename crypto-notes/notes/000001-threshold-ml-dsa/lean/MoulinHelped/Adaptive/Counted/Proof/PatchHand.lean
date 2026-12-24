import MoulinHelped.Adaptive.Counted.Proof.PatchFind
import MoulinHelped.Adaptive.Counted.Proof.TablesDrop
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyStub
/-! # The runs of a session after its commit point, at a patch -/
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

theorem heir_made : Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] D j S d w (h : Party G), Scope β D j S d w → Heir D j d h →
    Ev E w h seat c (2 ^ 29 + 2 ^ 8 * π) :=
  ⟨_, fun E β π _ D j S d w h hw e => by
    have := hw.readFallen.out E; have := hw.readParty.out E; have := hw.readSaid.out E
    have g : Ev (α := Option (Party G)) E w ((d.task.holders \ D).erase j).min (maybe seat) _ _ := inferInstance
    rw [← sdiff_insert, show _ = _ from e] at g
    exact (g.comp (c' := .snd) (m' := 1) fun _ q => ⟨_, _, rfl, q.2, le_rfl⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem padsAmong_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (t : Task G) T (i : Party G) wt wT, task t wt → streams t T wT →
    Ev E (pair (pair wt wT) (code i)) (padAmong T t.holders i) vals c (2 ^ 40 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t T i wt wT ht hT => by
    have gt : Ev E (pair (pair wt wT) (code i)) t task _ _ := fetch ht
    have gT : Ev E (pair (pair wt wT) (code i)) T (streams t) _ _ := fetch hT
    have gi : Ev E (pair (pair wt wT) (code i)) i seat _ _ := ev_snd ⟨rfl, seat_size i⟩
    have sub (a) (e : a ∈ t.holders) : a ∈ seats t := mem_seats.2 (mem_union_left _ (holders_sub t e))
    refine (Ev.branch (e := padAmong T t.holders i) (r := vals) (Ev.wantCode (e := i ∈ t.holders)) (fun _ => test_zero) (fun e => use2 gi ((ev t.holders).two
      ((ev_laidAt (s := 0) (f := fun a => (T i a, T a i)) (ev (seats t)) fun a => ev_arcs
        (atSeats.get (atSeats.get gT gi (sub i e)).inRound (ev_snd a.ok.1) a.ok.2)
        (atSeats.get (atSeats.get gT.inRound (ev_snd a.ok.1) a.ok.2) gi.inRound (sub i e))).two ((evTag 4).two evEnd))) (by
        rintro _ _ ⟨rfl, -⟩ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, rfl, rfl⟩
        exact (padOverAt_made G).spec E t i _ _ .online _ _ p sub p'.1))
      fun e => ev_vals0.as fun _ p => by rwa [padAmong, padOver, if_neg e]).le (by simp only [sizes]; omega), Sized.out.trans (by decide +kernel)⟩
/-- The points o of party i after the patch, where x is what rounds of four have added and T is the move of the pads. -/
def patchedPoints (D : Finset (Party G)) (j : Party G) (t : Task G) (y : Moved G) (ω : Coins G) (x : OutputShares) (T : Table G) (i : Party G)
    (o : OutputShares) : OutputShares := Patch.handOver D j t y ω i o + (zeroOn D t.committee i - zeroOn (insert j D) t.committee i) • x +
  (Pi.single .pad (padAmong T t.holders i) : OutputShares)
theorem patchedPoints_made (H : HandOver k) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] D j S d w y ω x T (i : Party G) o wy wω wx wT wo,
    Scope β D j S d w → moved y wy → coinsAt d.task ω wω → keep x wx → streams d.task T wT → keep o wo →
    Ev E (pair (pair (pair w (pair wy wω)) (pair wx wT)) (pair (code i) wo)) (patchedPoints D j d.task y ω x T i o) keep c (2 ^ 43 + 3100 * π) := by
  obtain ⟨c, H, sz⟩ := H
  have : Sized c (2 ^ 16) := ⟨sz⟩
  apply Exists.intro; refine ⟨fun E β π _ D j S d w y ω x T i o wy wω wx wT wo hw hy hω hx hT ho => ?_, ?_⟩
  · have f₀ : Ev E (pair (pair (pair w (pair wy wω)) (pair wx wT)) (pair (code i) wo)) () (same w) _ _ := part_of w
    have fi : Ev E (pair (pair (pair w (pair wy wω)) (pair wx wT)) (pair (code i) wo)) i seat _ _ := fetch ⟨rfl, seat_size i⟩
    have fd := f₀.comp fun _ q => (show _ = w from q) ▸ hw.readSaid.out E
    have z₀ := ev_zeroOn (ev d.task.committee) fi (f₀.comp fun _ q => (show _ = w from q) ▸ hw.readFallen.out E)
    have z₁ := ev_zeroOn (ev d.task.committee) fi (f₀.comp fun _ q => (show _ = w from q) ▸ hw.readMore E)
    have g₀ := use2 f₀ (ev_pair (fetch hy) (ev_pair (fetch hω) (ev_pair fi (fetch ho)))) fun _ _ a q => (show _ = w from a) ▸ H E β π D j S d w _ _ hw q trivial
    have g₁ := use2 ((ev d.task).two (fetch hT)) fi (by
      rintro _ _ ⟨_, _, rfl, p, p'⟩ ⟨rfl, -⟩; exact (padsAmong_made k).spec E β π d.task T i _ _ p p')
    exact (call2 (f := (· + ·)) (addK.spec E) (call2 (f := (· + ·)) (addK.spec E) g₀ (call2 (f := (· • ·)) (smulK.spec E)
      (call2 (f := (· - ·)) (subT_made.spec E) z₀ z₁) (fetch hx))) (call2 (f := fun x y => (Pi.single x y : OutputShares)) (singleK.spec E)
        (ev (r := titled) Output.pad) g₁)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
/-- The places of the runs of session number no in the committee of j. -/
theorem inside_made : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (j : Party G) no wl wn, lates β l wl → cnt no wn →
    Ev E (pair (pair wl wn) (code j)) (numbers (homeOf · = (no, G.committee j)) l)
      (many cnt (l.countP fun b => b.own.1 = no ∧ G.committee b.party = G.committee j)) c (2 ^ 11 + π) :=
  ⟨_, fun E β π _ l j no wl wn hl hn => by
    have fj : Ev E (pair (pair wl wn) (code j)) j seat _ _ := ev_snd ⟨rfl, seat_size j⟩
    exact ((ev_latesAt (fetch hl) (codePair (h := fetch hn) (h' := ev (r := sized 257) (G.committee j)))).fewer (by
      rw [numbers_length (i := fun _ => propDecidable _)]; simp [homeOf])).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem findSome_idx {α γ : Type} (f : α → Option γ) : ∀ l : List α, l.findSome? f = l[l.findIdx fun x => (f x).isSome]?.bind f
  | [] => rfl
  | x :: l => by rw [List.findSome?_cons, List.findIdx_cons]; cases e : f x <;> simp [e, findSome_idx f l]
theorem ev_join {E β v c m} {b : OnlineRun G} (h : Ev E v b (lateRun β) c m) :
    Ev E v b.result.join (maybe pool) (onSome (.comp (placeCode 5) c) (.num 0) .snd) (m + 24) :=
  (Ev.caseOption (·.join) (h.place (y := b.result) (r' := maybe (maybe pool)) 5 fun _ u => u.2.2.2.2.2.2.1) evNone fun y => ev_snd y.ok).le (by omega)
/-- The first ready batch among these runs. -/
theorem pool_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (j : Party G) no wl wn, lates β l wl → cnt no wn →
    l.length < 2 ^ 300 → Ev E (pair (pair wl wn) (code j))
      (l.findSome? fun b => if b.own.1 = no ∧ G.committee b.party = G.committee j then b.result.join else none) (maybe pool) c
      (2 ^ 39 + 2 * π + l.countP (fun b => b.own.1 = no ∧ G.committee b.party = G.committee j) * (2 ^ 39 + π)) :=
  ⟨_, fun E β π _ l j no wl wn hl hn lt => by
    have f := (inside_made k).spec E β π l j no wl wn hl hn
    generalize eV : l.countP _ = V at f ⊢
    have low : V.size ≤ 300 := Nat.size_le.2 ((eV ▸ List.countP_le_length).trans_lt lt)
    let p (b : OnlineRun G) := (if b.own.1 = no ∧ G.committee b.party = G.committee j then b.result.join else none).isSome
    have g := ev_findIdx (p := p) (a := 45 * 2 ^ 33 + 2 ^ 13 + π) f ((ev_lates (fetch hl) le_rfl).cnt lt)
      (fun i hi u q => (evCase (use2 (fetch hl) (ev_snd q) ((lateAt_made k).spec E β π _ l i)) (fun x => ev_false (by simp [x])) fun b wb x y =>
        evCase (ev_join (ev_snd y)) (fun z => ev_false (by simp [x, p, z])) fun _ _ z _ => ev_true (by
          simpa [mem_numbers, x, p, z, homeOf] using hi)).le (by omega))
      fun i b x y => mem_numbers.2 ⟨b, x, by simp only [p] at y; split_ifs at y with e; exacts [Prod.ext e.1 e.2, absurd y (by simp)]⟩
    rw [findSome_idx]
    refine (evCase (use2 (fetch hl) g ((lateAt_made k).spec E β π _ l _)) (fun x => evNone.as fun _ u => by rwa [x]) fun b wb x y =>
      (ev_join (ev_snd y)).as fun _ u => ?_).le ?_
    · have : p b := List.find?_some (List.find?_eq_getElem?_findIdx.trans x)
      simp only [p] at this; split_ifs at this with e; exacts [by rwa [x, Option.bind_some, if_pos e], absurd this (by simp)]
    · have := Nat.mul_le_mul_left V (show 45 * 2 ^ 33 + 2 ^ 13 + π + V.size + 650 ≤ 2 ^ 39 + π by omega); omega,
  Sized.out.trans (by decide +kernel)⟩
/-- A run after the patch of session number no. -/
def handed (j : Party G) (no : ℕ) (f : Party G → OutputShares → OutputShares) (b : OnlineRun G) : OnlineRun G :=
  if b.own.1 = no ∧ G.committee b.party = G.committee j then { b with own := (no, f b.party b.own.2) } else b
theorem hand_made (c : Code) {m : ℕ} [Sized c m] : Made (2 ^ 18 + m) fun g => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (j : Party G) no f v ws wn a, n < 2 ^ 300 →
    state β n s ws → cnt no wn → (∀ i o wo, keep o wo → Ev E (pair v (pair (code i) wo)) (f i o) keep c a) →
    Ev E (pair (pair (pair ws wn) (code j)) v) { s with runs := s.runs.map (handed j no f) } (state β n) g
      (2 ^ 12 + π + s.runs.countP (fun b => b.own.1 = no ∧ G.committee b.party = G.committee j) * (a + 2 ^ 40 + 2 * π)) := by
  apply Exists.intro; refine ⟨fun E β π _ _ n s j no f v ws wn a lt hs hn H => ?_, ?_⟩
  · have f₁ : Ev E (pair (pair (pair ws wn) (code j)) v) s (state β n) _ _ := fetch hs
    have f₂ := use2 (E := E) (v := pair (pair (pair ws wn) (code j)) v) ((ev s.runs).two (fetch hn)) (fetch (r := seat) (x := j) ⟨rfl, seat_size j⟩) (by
      rintro _ _ ⟨_, _, rfl, p, p'⟩ ⟨rfl, -⟩; exact (inside_made k).spec E β π s.runs j no _ _ p p')
    generalize eV : s.runs.countP _ = V at f₂ ⊢
    have low : V.size ≤ 300 := Nat.size_le.2 ((eV ▸ List.countP_le_length.trans hs.1.1).trans_lt lt)
    have same (b) : placeOf (handed j no f b) = placeOf b ∧ waitView (handed j no f b) = waitView b := by
      unfold handed; split_ifs with x; exacts [⟨Prod.ext rfl x.1.symm, rfl⟩, ⟨rfl, rfl⟩]
    have f₃ := ev_mapAt (f := handed j no f) (a := a + 45 * 2 ^ 33 + 2 ^ 13 + π) (fun x y => placeOf x = placeOf y) f₂ (ev s.runs)
      (fun i hi u q => (evCase (use2 (ev s.runs).inRound (ev_snd q) ((lateAt_made k).spec E β π _ s.runs i)) (fun x => evNone.as fun _ p => by rw [x]; exact p)
        fun b wb x p => by
          have : Has _ b wb := ⟨p⟩
          have o : Ev E (pair (pair (pair (pair (pair ws wn) (code j)) v) u) wb) b.own (Cost.both cnt keep) _ _ := inferInstance
          have i₀ : b.own.1 = no ∧ G.committee b.party = G.committee j := by simpa [mem_numbers, x, homeOf] using hi
          exact (use2 (ev_snd p) (use2 (part_of v) ((ev b.party).two (ev b.own.2)) (by
            rintro _ _ (rfl : _ = v) ⟨_, _, rfl, ⟨rfl, -⟩, p'⟩; exact H _ _ _ p')) ((reown_made G).spec E β b _)).some.as fun _ p => by
              rw [x, Option.map_some, handed, if_pos i₀, ← i₀.1]; exact p).le (by omega))
      ((lateSet_made k).spec E β π) (fun b => ⟨(same b).1, rfl⟩) fun i b x hi => if_neg fun e => hi (mem_numbers.2 ⟨b, x, Prod.ext e.1 e.2⟩)
    refine (ev_state (s := { s with runs := s.runs.map (handed j no f) }) (by simpa using hs.1.1) hs.1.2 f₃ (ev s.tags) (ev s.stored)
      (ev s.reports) (ev s.sessions) (state_flags f₁) ((ev s.fast).as fun _ u => u.of fun i _ => by simp [same, comp_def])).le ?_
    have := Nat.mul_le_mul_left V (show a + 45 * 2 ^ 33 + 2 ^ 13 + π + (46 * 2 ^ 33 + 2 ^ 13 + π) + V.size + 60 ≤ a + 2 ^ 40 + 2 * π by omega)
    omega
  · exact Sized.out.trans (by simp only [sizes]; omega)
end MoulinHelped.Adaptive.Code
