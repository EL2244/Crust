-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateHand`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateSpreadMore
import MoulinHelped.Adaptive.Counted.Proof.Code.LateTag
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

scoped instance {P : Prop} {e : PLift (Decidable P)} {x y : Vals} {r} [h : Ev E v (@ite _ P e.down (x j) (y j)) r c m] :
    Ev E v ((@ite _ P e.down x y) j) r c m := by rw [ite_apply]; exact h
theorem record_of {x : KeyInfo} (h : Slim x) (e : x.committee < 2 ^ 256) : record x (code x) := by
  refine ⟨⟨rfl, ?_⟩, h⟩
  have h1 := size_le_of_lt h.1; have h2 := size_le_of_lt h.2; have h3 := size_le_of_lt e
  have h4 : (code x.rho).size ≤ 258 := (Small.out _).trans (by decide +kernel)
  have h5 : (code x.t).size ≤ 40000 := (Small.out _).trans (by decide +kernel)
  change (code x.runNo).size + ((code x.keyNo).size + ((code x.committee).size + ((code x.rho).size + (code x.t).size + 1) + 1) + 1) + 1 ≤ _
  omega
theorem handed_made : Made (2 ^ 14) fun c => ∀ E (P : Prop) [Decidable P] (s s' : Twin) (o : OutputShares) w,
    _root_.Cost.both (sized 2) (_root_.Cost.both twin (_root_.Cost.both twin (_root_.Cost.both keep any))) (P, s, s', o, ()) w →
    Ev E w (if P then cut (5912, 2608) (s • o .key + o .pad) else
      cat (5912, 2608) 0 (cut (16, 32) (s' • triples o + o .pad))) vals c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E P _ s s' o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · apply (Ev.want (e := triples o) (r := short 32)).keep; intro u p
      generalize triples o = y at p
      have : Has _ y u := ⟨p⟩
      exact ev_valsTo 5944 (fun _ => ev_cell) fun _ l => by
        split_ifs
        · exact cut_zero (le_trans (by decide) l) (le_trans (by decide) l)
        · simp only [cat, cut]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem taken_made : Made (2 ^ 12) fun c => ∀ E (o : OutputShares) (x : Vals) w,
    _root_.Cost.both keep (_root_.Cost.both vals any) (o, x, ()) w →
    Ev E w (cut (5912, 2608) (o .keyMask + x)) vals c (2 ^ 26) := by
  apply Exists.intro
  refine ⟨fun E o x w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact ev_valsTo 5912 (fun _ => ev_cell) fun _ l => cut_zero l (le_trans (by decide) l)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem masks_made : Made (2 ^ 12) fun c => ∀ E (o : OutputShares) w,
    _root_.Cost.both keep any (o, ()) w →
    Ev E w (cat (5912, 2608) (o .keyMask) (o .tagTest)) cellsT c (2 ^ 32) := by
  apply Exists.intro
  refine ⟨fun E o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem taken_eq (r : Vals) : (fun o : OutputShares => cut (5912, 2608) (o .keyMask + r)) = recordOn true (cut (5912, 2608) r) := by
  funext o j; simp only [recordOn, if_true, cut, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ext <;> simp only <;> split_ifs <;> rfl
theorem renamed_made : Made (2 ^ 6) fun c => ∀ E (key : KeyInfo) (no ρ : ℕ) w, _root_.Cost.both record (_root_.Cost.both cnt (_root_.Cost.both (sized 257) any)) (key, no, ρ, ()) w →
    Ev E w ({ key with runNo := no, committee := ρ } : KeyInfo) record c (2 ^ 6) :=
  ⟨.pair (placeCode 1) (.pair (.comp (placeCode 1) .fst) (.pair (placeCode 2) (.comp .snd (.comp .snd (.comp .snd .fst))))),
    fun E key no ρ w h => ⟨_, _, rfl, by
      have e := record_of (x := { key with runNo := no, committee := ρ }) ⟨lt_of_size (h.2.1.1 ▸ h.2.1.2), h.1.2.2⟩ (lt_of_size (h.2.2.1.1 ▸ h.2.2.1.2))
      rw [h.1.1.1, h.2.1.1, h.2.2.1.1]; exact e, by decide⟩, by decide +kernel⟩
theorem ev_key {key : KeyInfo} (h : Ev E v key record c m) : Ev E v key.keyNo cnt (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ u => u.1.1 ▸ ⟨rfl, size_le_of_lt u.2.2⟩
theorem ev_ends (a b : ℕ) (h : a ≤ most ∧ b ≤ most := by decide) : Ev E v (a, b) counts (.pair (.num a) (.num b)) 40 := by
  have s (x : ℕ) (l : x ≤ most) : x.size ≤ 16 := Nat.size_le.2 (l.trans_lt (by decide))
  have := s a h.1; have := s b h.2
  exact ⟨_, _, rfl, ⟨⟨rfl, h.1⟩, rfl, h.2⟩, by omega⟩
theorem handing_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (S : Finset (Party G)) (i : Party G) (o : OutputShares)
    (key : KeyInfo) (ρ no : ℕ), (Task.reshare S key ρ).Ok → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both record (_root_.Cost.both (sized 257) (_root_.Cost.both cnt any)))) (see (.reshare S key ρ) i, o, key, ρ, no, ()) w →
    PlaysLate β E (.reshare S key ρ) o w (resharing (.reshare S key ρ) i key ρ no) any c (805 * 2 ^ 38 + 1024 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ S i o key ρ no ht w h => ?_, ?_⟩
  · have e : weightIn ((((Task.reshare S key ρ).receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset) i = weightIn (firsts (.reshare S key ρ)) i := rfl
    unfold resharing
    simp only [e]
    generalize Task.reshare S key ρ = t at ht h
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Plays.le
    · apply playFlight (ev_plain (ev_summed (calls (handed_made.spec E (i ∈ t.parties) (weightIn t.parties i) (weightIn (firsts t) i) o)) ev_vals0)); intro d
      apply playGuard Ev.wantCode; intro _
      apply playOnce (calls (taken_made.spec E o d.a.1.sum)); intro _ _
      apply playThen
      · apply playHave (ev_ends 5912 2608); intro _
        apply playOnce (calls (skip_made.spec E (5912, 2608) d.a.1.sum)); intro _ _
        apply playHave (step_tag true (of := key.keyNo) (s := skip (5912, 2608) d.a.1.sum) (taken_eq d.a.1.sum) (ev_key Ev.want) (ev_slim 5912 2608) (ev_slim 16 32)); intro _
        apply playHave (calls (masks_made.spec E o)); intro _
        apply playHave (ev_bool true); intro _
        apply playHave (ev_num 7 20); intro _
        exact playOn ((tagTest_made k).spec E β π t i o key.keyNo 7 _ _ _ true (cat (5912, 2608) (o .keyMask) (o .tagTest)) ht fun _ => rfl)
      intro _
      apply playHave (calls (renamed_made.spec E key no ρ)); intro _
      exact playOn (storing_made.spec G E β t o _ _ _ new_seats)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
