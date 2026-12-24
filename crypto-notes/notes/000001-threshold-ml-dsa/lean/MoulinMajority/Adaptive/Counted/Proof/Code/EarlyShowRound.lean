-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowRound`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowLive
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowPad
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowStep
import MoulinMajority.Adaptive.Counted.Proof.Code.PlayMore
import MoulinMajority.Adaptive.Counted.Proof.Code.RunNatBase
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {β : ℕ}

section
variable {y : Message G} [h : Ev E v y body c m]
theorem ev_told : Ev E v y.toCoordinator vals (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.1
theorem ev_entry : Ev E v y.entry (mostly vals) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
theorem ev_deal : Ev E v y.deal (sides entries) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
theorem ev_seeds : Ev E v y.seeds (fits (2 ^ 26) (table (maybe (pairs 70)))) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2.1
theorem ev_shown : Ev E v y.covered vals (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2.2
end
abbrev cursors : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (sized 25) (sized 25)
theorem message_made : Made 12000 fun g => ∀ (G : Setup) E (x : Ctx G) (s : Stage G) l (j : ℕ) (p : ℕ × ℕ) wx wa wR wc ws wb u wL,
    Has ctx x wx → Has body (s.b x.o) wb → Has (_root_.Cost.both (many laidAs (2 ^ 19)) cursors) (laidOf x.at l s.cur, p) wL → s.n = j + 4 → j ≤ 14 →
    Ev E (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) (s.message x l x.o) body g (33 * 2 ^ 33) := by
  apply Exists.intro; refine ⟨fun _ E x s l j p wx wa wR wc ws wb u wL _ _ hL e hj => ?_, ?_⟩
  · have : Has (upto 14) j (num j) := ⟨rfl, hj⟩
    have h0 : Ev E (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) (laidOf x.at l s.cur) (many laidAs (2 ^ 19)) (.comp .fst .snd) 3 :=
      ⟨_, _, rfl, hL.out.1, le_rfl⟩
    have h1 := (call1 (f := fun z : List Laid => fun i => (z.map fun y => (y.2.1.map fun e => e.1 * e.2).sum + y.2.2).getD i 0)
      (shown_made.spec E) h0).as (e' := fun j => (claimsOf l s.cur)[j]?.elim 0 (onPoints x.at)) (r' := lower (claimsOf l s.cur).length fp)
      fun _ u i _ => by have := u i; beta_reduce at this ⊢; rwa [laid_shown] at this
    have h2 := ((seek E _ (j + 4)).upto (N := 63) (by omega)).as (e' := s.n) (r' := upto 63)
      (v := pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) fun _ u => e ▸ u
    have h3 : Ev E (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) (laidOf x.at l s.cur).length (upto (2 ^ 19)) _ _ := Ev.want
    have h4 := h3.as (e' := (claimsOf l s.cur).length) (r' := upto (2 ^ 19)) fun _ u => by
      rw [claimsOf_length, ← laidOf_length (f := x.at) (p := s.cur)]; exact u
    have hb := seek E (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) (s.b x.o)
    exact Ev.le (ev_fields (x := s.message x l x.o) (ev_paddedTo Ev.want h2 h4 h1) (ev_told (y := s.b x.o) (h := hb)) (ev_entry (y := s.b x.o) (h := hb)) (ev_deal (y := s.b x.o) (h := hb))
      (ev_seeds (y := s.b x.o) (h := hb)) (ev_shown (y := s.b x.o) (h := hb))) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem after_made : Made 2000 fun g => ∀ E (R : ℕ → ℕ → Fp × Fp) (j : ℕ) (S : List ((List (Fp × Fp) × Fp) × Fp)) (Z : List (Laid × Fp))
    wx wa wR wc ws wb u wL wZ, Has replies R wR → Has (many shownAs (2 ^ 22)) S ws → Has (many (_root_.Cost.both laidAs fp) (2 ^ 19)) Z wZ → j ≤ 14 →
    Ev E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ)
      (Function.update R j (fun i => (Z.map fun z => (z.2, z.1.1 + z.2)).getD i 0), j + 1, S ++ Z.map fun z => (z.1.2, z.2))
      (_root_.Cost.both replies (_root_.Cost.both (upto 15) (many shownAs (2 ^ 22 + 2 ^ 19)))) g (7 * 2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E R j S Z wx wa wR wc ws wb u wL wZ _ _ _ hj => ?_, ?_⟩
  · have : Has (upto 14) j (num j) := ⟨rfl, hj⟩
    have h1 := ev_load (x := 0) (seekAs E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ) (Z.map fun z => (z.2, z.1.1 + z.2))
      (many (_root_.Cost.both fp fp) (2 ^ 19)))
    have h2 := seek E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ)
      (Function.update R j fun i => (Z.map fun z => (z.2, z.1.1 + z.2)).getD i 0)
    have h3 := (seek E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ) (j + 1)).upto (N := 15) (by omega)
    have h4 := seek E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ) (S ++ Z.map fun z => (z.1.2, z.2))
    exact Ev.le (ev_pair h2 (ev_pair h3 h4)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem upto_of {y : ℕ} (h : sized b y w) (e : y ≤ n) : upto n y w := ⟨h.1, e⟩
abbrev nextCode : Code := .pair (.num 1) (.pair (.pair (.pair (.pair (.pair
  (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))))))
  (.comp .fst .snd)) (.comp .fst (.comp .snd .snd))) (.comp .snd (.comp .snd (.comp .fst .fst)))) (.comp .snd (.comp .snd .snd))) blankBody)
abbrev blankVal : Val := tuple [num 0, num 0, pair (num 0) (num 0), pair (num 0) (num 0), num 0, num 0]
theorem ev_nextCode {wx wa wR wj wc ws wb u wL wz wN : Val} : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) ()
    (fun _ t => t = pair (num 1) (seven wx wa wN.fst wN.snd.fst wL.snd wN.snd.snd blankVal)) nextCode 72 := by
  have h1 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = pair wx wa)
    (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))) 17 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h2 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = wN.fst) (.comp .fst .snd) 3 :=
    ⟨_, _, rfl, rfl, le_rfl⟩
  have h3 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = wN.snd.fst)
    (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h4 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = wL.snd)
    (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h5 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = wN.snd.snd)
    (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h6 : Ev E (pair (pair (pair (pair (seven wx wa wR wj wc ws wb) u) wL) wz) wN) () (fun _ t => t = blankVal) blankBody 18 :=
    ⟨_, _, rfl, rfl, by decide⟩
  refine (((evTag 1).two (((((h1.two h2).two h3).two h4).two h5).two h6)).as ?_).le (by decide)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
theorem next_made : Made 5000 fun g => ∀ (G : Setup) E β (x : Ctx G) Q (s : Stage G) d R (j : ℕ) l k wx wa wR wc ws wb u wL
    (z : Held (_root_.Cost.both (common β) (sparse 0 vals) : _root_.Cost.Rep (Broadcast G × (Party G → Vals)))), replies R wR → ctx x wx →
    many shownAs (2 ^ 22) (s.seen.map (evalShown x.at)) ws → Stands x Q (d + 1) s R j → s.p = .step l k →
    _root_.Cost.both (many laidAs (2 ^ 19)) cursors (laidOf x.at l s.cur, (assign l s.cur).2 false, (assign l s.cur).2 true) wL →
    let y := (List.range (claimsOf l s.cur).length).map fun j => (z.a.1.sum j).1
    Ev E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) z.w) (Sum.inr ⟨k (results l s.cur y), (assign l s.cur).2,
      s.seen ++ (claimsOf l s.cur).zip y, s.n + 1, fun _ => {}⟩ : Ended ⊕ Stage G) (either (shownAt x) (stage x Q wa d)) g (2 ^ 31) := by
  apply Exists.intro; refine ⟨fun G E β x Q s d R j l k wx wa wR wc ws wb u wL z hR hx hs h e hL => ?_, ?_⟩
  · have hj : j ≤ 13 := by have := h.few; omega
    obtain ⟨top, last, sl, cl, pr, w1, w2, w3, w4⟩ := h.within
    rw [e] at w2
    have b1 : Ev E (pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) z.w) (laidOf x.at l s.cur) (many laidAs (2 ^ 19))
      (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, hL.1, le_rfl⟩
    have b2 := call2 (f := beside) (beside_made.spec E) b1 (seek E _ z.a.1.sum)
    have b3 := (b2.keep fun wZ hZ => Ev.comp (e := ()) (r := fun _ t => t = pair (pair (pair (seven wx wa wR (num j) wc ws wb) u) wL) wZ)
      (c := .pair (.comp .fst .fst) .snd) (m := 5) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by
        subst e; exact after_made.spec E R j _ _ wx wa wR wc ws wb u wL wZ ⟨hR⟩ ⟨hs⟩ ⟨hZ⟩ (by omega))
    refine Ev.le (b3.keep fun wN hN => ev_nextCode.as fun _ e₀ => e₀ ▸ ⟨rfl, ?_⟩) (by decide +kernel)
    have e' : ((List.range (claimsOf l s.cur).length).map fun j => (z.a.1.sum j).1).length = l.length := by simp [claimsOf_length]
    have nx := h.next e e'
    simp only [beside, laidOf_length, ← claimsOf_length (p := s.cur), laid_seen, laid_results] at hN
    obtain ⟨_, _, _, _, _, -, -, w5, -⟩ := nx.within
    refine ⟨wx, _, wN.fst, j + 1, wL.snd, wN.snd.snd, _, by rw [← hN.2.1.1]; rfl, hx, hN.1,
      ⟨upto_of hL.2.1 ((w2.2.2.2.2.1 false).trans (w1 _)), upto_of hL.2.2 ((w2.2.2.2.2.1 true).trans (w1 _))⟩, ?_, ?_, nx⟩
    · rw [List.map_append]; exact hN.2.2.le (by rw [← List.map_append, List.length_map]; exact le_of_add_le_left w5)
    · exact ⟨_, _, _, _, _, _, rfl, vals_zero, vals_zero, mostly_all vals_zero, ⟨entries_zero, entries_zero, rfl⟩,
        ⟨fun _ => get_zero _, by decide⟩, vals_zero⟩
  · exact Sized.out.trans (by decide +kernel)
theorem round_made : Made 20000 fun g => ∀ (G : Setup) E β (x : Ctx G) Q (s : Stage G) d R (j : ℕ) wx wa wR wc ws wb u,
    ctx x wx → replies R wR → _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) (s.cur false, s.cur true) wc →
    many shownAs (2 ^ 22) (s.seen.map (evalShown x.at)) ws → body (s.b x.o) wb → Stands x Q (d + 1) s R j → ahead outs (reach R j 0 Q) u →
    PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x) (either (shownAt x) (stage x Q wa d)) g
      (67 * 2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E β x Q s d R j wx wa wR wc ws wb u hx hR hc hs hb h hu => ?_, ?_⟩
  · have hj : j ≤ 13 := by have := h.few; omega
    have : Has (upto 14) j (num j) := ⟨rfl, by omega⟩
    have t1 : Ev E (pair (seven wx wa wR (num j) wc ws wb) u) () (fun _ z => z = u.fst) (.comp .fst .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have t2 : Ev E (pair (seven wx wa wR (num j) wc ws wb) u) () (fun _ z => z = num (u.fst.nat - 1)) (ap .sub (.comp .fst .snd) (.num 1))
        (3 + 2 + 1 + (u.fst.nat.size + 2) + 1) := ⟨_, _, rfl, rfl, by simp [Val.nat, Val.fst, Val.snd]⟩
    have hn := (seek E (pair (seven wx wa wR (num j) wc ws wb) u) (j + 4)).upto (N := 30) (by omega)
    have cases := h.maps.cases
    obtain ⟨top, last, sl, cl, pr, w1, w2, w3, w4⟩ := h.within
    have hd : ∀ y y', s.p = .done y → Outputs.map x.at y = y' → outs y' u.snd → PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u)
        (s.round x) (either (shownAt x) (stage x Q wa d)) _ _ := fun y y' e e' q => by
      rw [Stage.round, e]
      refine Plays.done (((evTag 0).two ((show Ev E (pair (seven wx wa wR (num j) wc ws wb) u) () (fun _ z => z = u.snd) (.comp .snd .snd) 3 from
        ⟨_, _, rfl, rfl, le_rfl⟩).two ((show Ev E (pair (seven wx wa wR (num j) wc ws wb) u) () (fun _ z => z = ws)
          (.comp .snd (.comp .fst .fst)) 5 from ⟨_, _, rfl, rfl, le_rfl⟩).two hn))).as ?_)
      rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, q'⟩
      exact ⟨rfl, e' ▸ q, ⟨hs, le_of_add_le_left w4⟩, h.n ▸ q'⟩
    have hl : ∀ l k, s.p = .step l k → many claim (2 ^ 19) (l.map (Relation.map x.at)) u.snd → PlaysEarly β E x.t x.o
        (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x) (either (shownAt x) (stage x Q wa d)) _ _ := fun l k e q => by
      rw [Stage.round, e]
      have a1 := use3 (v := pair (seven wx wa wR (num j) wc ws wb) u) (E := E)
        (x := ()) (r₁ := fun _ z => sides vals (x.t.plan.points x.t x.i x.o) z) (y := ()) (r₂ := fun _ z => z = wc) (z := ())
        (r₃ := fun _ z => z = u.snd) ((by have : Has ctx x wx := ⟨hx⟩; exact seek E _ (x.t.plan.points x.t x.i x.o) :
          Ev E _ _ (sides vals) _ _).as fun _ => id) (c₂ := .comp .snd (.comp .fst (.comp .fst .fst))) (m₂ := 7) ⟨_, _, rfl, rfl, le_rfl⟩
        (c₃ := .comp .snd .snd) (m₃ := 3) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ _ _ p₁ p₂ p₃ => by
          subst p₂; subst p₃; exact lay_made.spec E _ _ _ _ _ _ p₁ hc q
      have la : (l.map (Relation.map x.at)).foldl (lay (x.t.plan.points x.t x.i x.o)) ([], s.cur false, s.cur true) =
          ((laidOf x.at l s.cur).reverse ++ [], (assign l s.cur).2 false, (assign l s.cur).2 true) := lay_assign _ l s.cur []
      rw [la, List.append_nil, List.reverse_reverse] at a1
      exact Plays.once a1 fun wL hL => Plays.fly (ev_plain (message_made.spec G E x s l j _ _ _ _ _ _ _ _ _ ⟨hx⟩ ⟨hb⟩ ⟨hL⟩ h.n (by omega)))
        fun z => Plays.done (next_made.spec G E β x Q s d R j l k wx wa wR wc ws wb u wL z hR hx hs h e hL)
    have tag : u.fst = num 0 ∨ u.fst = num 1 ∨ u.fst = num 2 := by
      rcases cases with ⟨y, y', e, e', q⟩ | ⟨e, e'⟩ | ⟨l, k, k', e, e', -⟩ <;> rw [e'] at hu
      exacts [.inl hu.1, .inr (.inl hu), .inr (.inr hu.1)]
    have hf : s.p = .fail → PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x)
        (either (shownAt x) (stage x Q wa d)) _ _ := fun e => by rw [Stage.round, e]; exact Plays.fail
    have g1 : u.fst ≠ num 0 → u.fst ≠ num 1 →
        PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x) (either (shownAt x) (stage x Q wa d)) _ _ := fun g g' => by
      rcases cases with ⟨y, y', e, e', q⟩ | ⟨e, e'⟩ | ⟨l, k, k', e, e', -⟩ <;> rw [e'] at hu
      exacts [(g hu.1).elim, (g' hu).elim, hl l k e hu.2]
    have g2 : u.fst ≠ num 0 → ¬ u.fst ≠ num 1 →
        PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x) (either (shownAt x) (stage x Q wa d)) _ _ := fun g g' => by
      rcases cases with ⟨y, y', e, e', q⟩ | ⟨e, e'⟩ | ⟨l, k, k', e, e', -⟩ <;> rw [e'] at hu
      exacts [(g hu.1).elim, hf e, (g' (by simp [hu.1])).elim]
    have g3 : ¬ u.fst ≠ num 0 →
        PlaysEarly β E x.t x.o (pair (seven wx wa wR (num j) wc ws wb) u) (s.round x) (either (shownAt x) (stage x Q wa d)) _ _ := fun g => by
      rcases cases with ⟨y, y', e, e', q⟩ | ⟨e, e'⟩ | ⟨l, k, k', e, e', -⟩ <;> rw [e'] at hu
      exacts [hd y y' e q hu.2, (g (by simp [show u.fst = _ from hu])).elim, (g (by simp [hu.1])).elim]
    exact Plays.le (Plays.branch (P := u.fst ≠ num 0) t1 (fun _ e => by simp [e]) (fun g => Plays.branch (m := 20) (P := u.fst ≠ num 1)
      (t2.le (by rcases tag with e | e | e <;> rw [e] <;> decide)) (fun _ e => by rw [e]; rcases tag with e' | e' | e' <;> rw [e'] at g ⊢ <;> simp [Val.nat] at g ⊢)
      (g1 g) (g2 g)) g3) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
