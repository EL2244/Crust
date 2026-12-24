-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateHand`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateSpreadMore
import MoulinMajority.Counted.Proof.Programs.AlgAll
open Cost MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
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
def holding (P : Prop) [Decidable P] (o : OutputShares) : Vals := if P then cat (2944, 1280) (o .key) (o .blind) else o .keyMask
theorem wide_iff (x y : Vals) : ResharingField.wide x = ResharingField.wide y ↔ (∀ j < 16, (x j).1 = (y j).1) ∧ ∀ j < 32, (x j).2 = (y j).2 := by
  simp only [ResharingField.wide, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact and_congr ⟨fun h j l => h ⟨j, l⟩, fun h j => h j j.isLt⟩ ⟨fun h j l => h ⟨j, l⟩, fun h j => h j j.isLt⟩
theorem fitSum_cut (r : KP × ResharingField.Kq) (x : Vals) : ResharingField.fitSum (2944, 1280) r x = ResharingField.fitSum (2944, 1280) r (cut (2960, 1312) x) := by
  have e1 : ResharingField.wide (skip (2944, 1280) x) = ResharingField.wide (skip (2944, 1280) (cut (2960, 1312) x)) := (wide_iff ..).2
    ⟨fun j l => by simp only [skip, cut]; rw [if_pos (by omega)], fun j l => by simp only [skip, cut]; rw [if_pos (by omega)]⟩
  have e2 : ∀ j ∈ range 2944, (x j).1 • r.1 ^ (j + 1) = (cut (2960, 1312) x j).1 • r.1 ^ (j + 1) := fun j l => by
    simp only [cut]; rw [if_pos (by have := mem_range.1 l; omega)]
  have e3 : ∀ j ∈ range 1280, (x j).2 • r.2 ^ (j + 1) = (cut (2960, 1312) x j).2 • r.2 ^ (j + 1) := fun j l => by
    simp only [cut]; rw [if_pos (by have := mem_range.1 l; omega)]
  simp only [ResharingField.fitSum]
  rw [e1, sum_congr rfl e2, sum_congr rfl e3]
theorem holding_made : Made (2 ^ 12) fun c => ∀ E (P : Prop) [Decidable P] (o : OutputShares) w,
    _root_.Cost.both (sized 2) (_root_.Cost.both keep any) (P, o, ()) w →
    Ev E w (cut (2960, 1312) (holding P o)) vals c (2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E P _ o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · unfold holding
      exact ev_valsTo 2960 (fun _ => ev_cell) fun _ l => cut_zero l (le_trans (by decide) l)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem handed_made : Made (2 ^ 12) fun c => ∀ E (P : Prop) [Decidable P] (s : Twin) (o : OutputShares) w,
    _root_.Cost.both (sized 2) (_root_.Cost.both twin (_root_.Cost.both keep any)) (P, s, o, ()) w →
    Ev E w (if P then cut (2960, 1312) (s • holding P o + o .pad) else 0) vals c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E P _ s o  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold holding
      exact ev_valsTo 2960 (fun _ => ev_cell) fun _ l => by
        split_ifs; exacts [cut_zero l (le_trans (by decide) l), rfl]
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem agree_made : Made (2 ^ 12) fun c => ∀ E (x y z : Vals) w,
    _root_.Cost.both vals (_root_.Cost.both vals (_root_.Cost.both vals any)) (x, y, z, ()) w →
    Ev E w (ResharingField.wide (x - y) = ResharingField.wide z) (sized 2) c (2 ^ 20) := by
  apply Exists.intro
  refine ⟨fun E x y z  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · exact Ev.test Ev.wantCode (wide_iff _ _).symm
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem taken_made : Made (2 ^ 12) fun c => ∀ E (o : OutputShares) (x : Vals) w,
    _root_.Cost.both keep (_root_.Cost.both vals any) (o, x, ()) w →
    Ev E w (cut (2944, 1280) (o .keyMask + x)) vals c (2 ^ 26) := by
  apply Exists.intro
  refine ⟨fun E o x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact ev_valsTo 2944 (fun _ => ev_cell) fun _ l => cut_zero l (le_trans (by decide) l)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem renamed_made : Made (2 ^ 6) fun c => ∀ E (key : KeyInfo) (no ρ : ℕ) w, _root_.Cost.both record (_root_.Cost.both cnt (_root_.Cost.both (sized 257) any)) (key, no, ρ, ()) w →
    Ev E w ({ key with runNo := no, committee := ρ } : KeyInfo) record c (2 ^ 6) :=
  ⟨.pair (placeCode 1) (.pair (.comp (placeCode 1) .fst) (.pair (placeCode 2) (.comp .snd (.comp .snd (.comp .snd .fst))))),
    fun E key no ρ w h => ⟨_, _, rfl, by
      have e := record_of (x := { key with runNo := no, committee := ρ }) ⟨lt_of_size (h.2.1.1 ▸ h.2.1.2), h.1.2.2⟩ (lt_of_size (h.2.2.1.1 ▸ h.2.2.1.2))
      rw [h.1.1.1, h.2.1.1, h.2.2.1.1]; exact e, by decide⟩, by decide +kernel⟩
theorem ev_wide {x : Vals} [h : Want E v x vals c m] : Ev E v (ResharingField.wide x) broader (.comp wide_made.code c) (m + 2 ^ 16 + 1) :=
  call1 (f := ResharingField.wide) (wide_made.spec E) h.out
theorem ev_fitSum {r : KP × ResharingField.Kq} {x : Vals} [h : Want E v (r, x) (_root_.Cost.both broader vals) c m] :
    Ev E v (ResharingField.fitSum (2944, 1280) r x) vals (.comp fitSum_made.code c) (m + 2 ^ 36 + 1) :=
  h.out.comp fun u g => fitSum_made.spec E ⟨(r, x), u, g⟩
theorem handing_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (key : KeyInfo) (ρ no : ℕ), t.Ok → t.receivers = G.members ρ → (G.members ρ).Nonempty → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both record (_root_.Cost.both (sized 257) (_root_.Cost.both cnt any)))) (see t i, o, key, ρ, no, ()) w →
    PlaysLate β E t o w (resharing t i key ρ no) any c (604 * 2 ^ 38 + 770 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o key ρ no ht e1 e2 w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    have : Manned G ρ := ⟨e2⟩
    apply Plays.le
    · apply playFlight (ev_plain (ev_summed (calls (handed_made.spec E (i ∈ t.parties) (weightIn t.parties i) o)) ev_vals0)); intro d
      apply playThen (Plays.listing Ev.wantCode (fun _ => Ev.want) Ev.want old_seats ev_other); intro l
      apply playThen (Plays.fitted (ev_fit ht.1 (f_old ht))); intro z
      have g1 : Ev E (pair (pair (pair w d.w) l.w) z.w) (z.a 0) vals _ _ := ev_low
      apply playOnce (x := ResharingField.wide (z.a 0)) ev_wide; intro r _
      apply playThen
      · have g2 : Ev E (pair (pair (pair (pair w d.w) l.w) z.w) r) _ _ _ _ := calls (holding_made.spec E (i ∈ t.parties) o)
        have g3 : Ev E (pair (pair (pair (pair w d.w) l.w) z.w) r)
          (ResharingField.fitSum (2944, 1280) (ResharingField.wide (z.a 0)) (cut (2960, 1312) (holding (i ∈ t.parties) o))) vals _ _ := ev_fitSum
        rw [← fitSum_cut] at g3
        exact Plays.listing Ev.wantCode (fun _ => g3) Ev.want all_seats ev_other
      intro l'
      apply playGuard Ev.wantCode; intro _
      apply playThen (Plays.fitted (ev_fit ht.1 (f_old ht))); intro x
      apply playThen (Plays.fitted (ev_fit e1.le (e1 ▸ f_on e2))); intro y
      apply playGuard
      · apply evHave (ev_low (x := x.a)); intro _
        apply evHave (ev_low (x := y.a)); intro _
        apply evHave (ev_fitSum (r := ResharingField.wide (z.a 0)) (x := d.a.1.sum)); intro _
        exact calls (agree_made.spec E _ _ _)
      intro _
      apply playHave (calls (renamed_made.spec E key no ρ)); intro _
      apply playHave (calls (taken_made.spec E o d.a.1.sum)); intro _
      exact playOn (storing_made.spec G E β t o _ _ _ new_seats)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
