import SeedEngine.Proof.Game.ErrorsRows
import SeedEngine.Proof.Game.ErrorsTree
import SeedEngine.Proof.Game.ErrorsDealer
import SeedEngine.Proof.Game.ErrorsBatch
import SeedEngine.Proof.Game.ErrorsTie
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.CheckRing
import SeedEngine.Proof.LinkJoin
/-! Lemma 3, and the part of Lemma 4 that holds on each view. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track} {t : G.Table} {v : G.View}
  {sums : G.Replies}

namespace Errors

/-- The rows of an honest dealer are zero. -/
theorem honest_rows (ok : G.Ok) (hP : P.Shape X) (h : Whole P N W x T t v sums) {j : G.H} (hj : j ∉ G.corrupt) (c : G.Rg) :
    (∀ i, (P.row c none W v.seen (.layer j i)).value = 0) ∧ (P.row c none W v.seen (.leaves j)).value = 0 := by
  by_cases hd : j ∉ P.dealers ∨ c ≠ .two
  · exact link_rows_empty hd
  · rw [not_or, not_not, not_not] at hd
    obtain ⟨hd, rfl⟩ := hd
    have := ok.char
    refine (accepts_iff ok hP hd).1 (TreeAt.accepts_of_honest ?_ fun i hi => honest_parts hP h hd hj hi)
    refine ((leaves_iff ok hP h.spread.values hd).2 ?_).symm
    simp [honest_eps ok hP h hd hj]

/-- The simulator knows the value of each row. -/
theorem row_value (ok : G.Ok) (hP : P.Good N X) (h : Whole P N W x T t v sums) (c : G.Rg) (l : G.Line) :
    (P.row c none W v.seen l).value = T.rowValue P t v c l := by
  cases l with
  | place p => exact row_place hP.shape h c p
  | claim n => exact row_claim ok hP h c n
  | coin b => exact row_coin h c b
  | layer j i =>
    simp only [Track.rowValue, Option.map_some, Option.getD_some]
    split_ifs with hj
    · rw [layer_inside h.spread hj]
    · exact (honest_rows ok hP.shape h (honest_of_not_plus ok hj) c).1 i
  | leaves j =>
    simp only [Track.rowValue, Option.map_some, Option.getD_some]
    split_ifs with hj
    · rw [leaves_row_inside hP.shape h.spread hj]
    · exact (honest_rows ok hP.shape h (honest_of_not_plus ok hj) c).2

theorem span_option {Λ I : Type} [CommRing Λ] (g : Option I → Λ) :
    Ideal.span (Set.range g) = Ideal.span {g none} ⊔ Ideal.span (Set.range fun i => g (some i)) := by
  rw [Option.range_eq, Ideal.span_insert]
  rfl

theorem formed_recorded (hP : P.Shape X) {p : G.Place} (hp : P.Formed p) : P.Recorded (.prog p) ∧ ¬ P.IsLoose (.prog p) := by
  have hf := (hP.places p).1
  unfold Program.Formed at hp
  unfold Program.Fitted at hf
  cases e : P.role p with
  | input j a =>
    rw [e] at hp hf
    refine ⟨⟨?_, ?_, ?_, fun l hl => ?_, nofun⟩, ?_⟩
    · simp only [Program.when, e]; omega
    · rintro ⟨p', S, a', w, c, b, e', e''⟩
      cases e'
      rw [e] at e''
      cases e''
    · rintro ⟨p', e', ⟨l, a', e''⟩ | ⟨l, a', e'', hl⟩⟩ <;> cases e' <;> rw [e] at e'' <;> cases e''
      exact hp hl
    · simp only [Program.owner, e, Option.some.injEq] at hl
      exact hl ▸ hp
    · rintro ⟨p', e', S, φ, w, e''⟩
      cases e'
      rw [e] at e''
      cases e''
  | kept S φ => exact recorded_checked hP (.inl ⟨S, φ, e⟩)
  | opened S φ how => exact recorded_checked hP (.inr ⟨how, S, φ, e⟩)
  | _ => rw [e] at hp; exact hp.elim

/-- If rows, levels and opened values are true, the record holds the replies. -/
theorem record_true (ok : G.Ok) (hP : P.Shape X) (h : Whole P N W x T t v sums)
    (hr : ∀ c l, (P.row c none W v.seen l).value = 0)
    (hl : ∀ c i m, P.when (.level c i m) ≠ 0 → P.reply v.seen (.level c i m) = P.term none W v.seen (.level c i m))
    (ho : ∀ c s, P.Folds c → P.reply v.seen (.opened c s) = P.term none W v.seen (.opened c s))
    (y : G.Spot) (hy : P.Recorded y) (hn : ¬ P.IsLoose y) : T.value y = P.reply v.seen y := by
  rw [h.record y hy hn]
  have own (j : G.H) (e : P.owner y = some j) : actual P W x v.seen (coinsOf P v.seen y) y = P.reply v.seen y :=
    (h.stands y j hy.1 e (honest_of_not_plus ok (hy.2.2.2.1 j e)) fun p a e' e'' => hy.2.2.1 ⟨p, e', .inl ⟨j, a, e''⟩⟩).symm
  cases y with
  | prog p =>
    have checked (hp : P.Checked p) (hf : P.Formed p) :
        actual P W x v.seen (coinsOf P v.seen (.prog p)) (.prog p) = P.reply v.seen (.prog p) := by
      rw [actual_prog (.inr hf)]
      exact (place_true hP h.spread.values hp fun c => hr c _).symm
    cases e : P.role p with
    | idle => exact absurd (by simp only [Program.when, e]) hy.1
    | input j a => exact own j (by simp only [Program.owner, e])
    | note j a => exact own j (by simp only [Program.owner, e])
    | kept S φ => exact checked (.inl ⟨S, φ, e⟩) (by simp only [Program.Formed, e])
    | opened S φ how => exact checked (.inr ⟨how, S, φ, e⟩) (by simp only [Program.Formed, e])
    | loose S φ w => exact absurd ⟨p, rfl, S, φ, w, e⟩ hn
    | sum S a w c b => exact absurd ⟨p, S, a, w, c, b, rfl, e⟩ hy.2.1
  | nbit j k i => exact own j rfl
  | note j k => exact own j rfl
  | kbit j k i => exact own j rfl
  | part j i => exact own j rfl
  | coin b =>
    have : P.Linked := by_contra fun c => hy.1 (by simp only [Program.when, if_neg c])
    exact (coin_true this (hr _ _)).symm
  | level c i m => exact (hl c i m hy.1).symm
  | opened c s =>
    have : P.Folds c := by_contra fun c => hy.1 (by simp only [Program.when, if_neg c])
    exact (ho c s this).symm
  | bundle b => exact absurd ⟨b, rfl⟩ hy.2.2.2.2

end Errors
open Errors

theorem generators_span (ok : G.Ok) (hP : P.Good N X) (h : Whole P N W x T t v sums) (c : G.Rg) :
    Ideal.span (Set.range (T.generators N P t v sums c)) =
      Ideal.span (Set.range fun i => ∑ s, P.tested c none W v.seen i s) := by
  rw [span_option, span_option fun i => ∑ s, P.tested c none W v.seen i s, generator_tie ok hP.shape h, check_span hP.shape h (row_value ok hP h c)]

theorem tested_zero (ok : G.Ok) (hP : P.Good N X) (h : Whole P N W x T t v sums) (hs : T.Sound N P t v sums) (c : G.Rg)
    (i : G.Tested) : ∑ s, P.tested c none W v.seen i s = 0 := by
  have h0 : Ideal.span (Set.range (T.generators N P t v sums c)) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨_ | i, rfl⟩
    · cases c with
      | two => rfl
      | more r => rfl
      | odd =>
        simp only [Track.generators]
        split_ifs with hl
        · simp [(hs.2.2.2 hl).2]
        · rfl
    · exact check_zero hP.shape hs c i
  rw [generators_span ok hP h, Ideal.span_eq_bot] at h0
  exact h0 _ ⟨i, rfl⟩

/-- A sound view has true replies, claims and ties. -/
theorem sound_true (ok : G.Ok) (hP : P.Good N X) (h : Whole P N W x T t v sums) (hs : T.Sound N P t v sums) :
    (∀ p, P.Formed p → P.replies v.seen p = P.truth W.toHand x (P.replies v.seen) p) ∧
    (∀ c, P.Holds W.toHand (P.replies v.seen) c) ∧ (P.Linked → P.gap W.toHand (P.replies v.seen) = 0) := by
  refine ⟨fun p hp => ?_, fun n => claim_holds hP.shape h.spread.values fun c => ?_, fun hl => ?_⟩
  · obtain ⟨h1, h2⟩ := formed_recorded hP.shape hp
    rw [← actual_prog (.inr hp) x v.seen (coinsOf P v.seen (.prog p)), ← h.record _ h1 h2]
    exact (hs.2.1 _ h1 h2).symm
  · rw [row_value ok hP h, hs.2.2.1]
  · rw [← h.gaps hl, (hs.2.2.2 hl).1]

theorem lucky_of_zero (ok : G.Ok) (hX : X.rowed ⊆ X.used) (hP : P.Good N X) (h : Whole P N W x T t v sums)
    (hs : ¬ T.Sound N P t v sums) (hz : ∀ c ∈ X.rings P, ∀ i, ∑ s, P.tested c none W v.seen i s = 0) :
    (∃ c ∈ X.rowed, Slipped P W v.seen c) ∨ (∃ j, Forged P W v.seen j) ∨
      ∃ b, P.Linked ∧ P.reply v.seen (.coin b) = P.term none W v.seen (.coin b) ∧
        Lucky P W (v.seen.take (P.when (.coin b) - 1)) (v.seen.step (P.when (.coin b))).opened b := by
  by_cases h1 : ∃ c ∈ X.rowed, Slipped P W v.seen c
  · exact .inl h1
  by_cases h2 : ∃ j, Forged P W v.seen j
  · exact .inr (.inl h2)
  refine .inr (.inr ?_)
  have sh := hP.shape
  have ns (c : G.Rg) (hc : c ∈ X.rowed ∧ P.Tests c) := fun a => h1 ⟨c, hc.1, a, fun i => hz c (sh.mem_rings hX hc.2) (some i)⟩
  have hr (c : G.Rg) (l : G.Line) : (P.row c none W v.seen l).value = 0 := by
    by_cases hc : c ∈ X.rowed ∧ P.Tests c
    · exact by_contra fun a => ns c hc (.inl ⟨l, a⟩)
    · exact row_unrowed sh hc l
  have hrec := record_true ok sh h hr
    (fun c i m hw => by_contra fun a => by
      have hf : P.Folds c := fun e => hw (by simp [Program.when, e])
      exact ns c ⟨(sh.blocks c).2.2 hf, .inr (.inl hf)⟩ (.inr (.inl ⟨i, m, hw, a⟩)))
    (fun c s hf => by_contra fun a => ns c ⟨(sh.blocks c).2.2 hf, .inr (.inl hf)⟩ (.inr (.inr ⟨s, hf, a⟩)))
  have hdoom : ¬ T.doomed := fun hd =>
    let ⟨p, hp, hne⟩ := h.doom hd
    hne (place_true sh h.spread.values hp fun c => hr c _)
  have hl : P.Linked := by_contra fun hl => hs ⟨hdoom, hrec, fun c l => by rw [← row_value ok hP h, hr], fun a => absurd a hl⟩
  have hdelta : T.delta N P t v sums = 0 := by
    funext ⟨m, k⟩
    rcases (P.dealing m).eq_empty_or_nonempty with hm | hm
    · exact (delta_eq ok sh h hl _).trans (delta_unused sh hl hm)
    have := hz (.odd m) (sh.mem_rings hX (.inr (.inr ⟨hl, .inr ⟨m, rfl, hm⟩⟩))) none
    rw [← generator_tie ok sh h] at this
    simp only [Track.generators, if_pos hl] at this
    exact congrFun (ok.free m _ this) k
  have hgap : P.gap W.toHand (P.replies v.seen) ≠ 0 := fun a =>
    hs ⟨hdoom, hrec, fun c l => by rw [← row_value ok hP h, hr], fun _ => ⟨(h.gaps hl).trans a, hdelta⟩⟩
  by_cases he : (P.dealers.filter fun j => eps P W v.seen j ≠ 0).Nonempty
  · refine ⟨true, hl, coin_true hl (hr _ _), ?_⟩
    have hw : P.when (.coin true) = P.tied + 3 := by simp [Program.when, hl]
    obtain ⟨hd, hne⟩ := mem_filter.1 (min'_mem _ he)
    rw [hw]
    refine ⟨_, hd, ?_, fun l hl' hlt => ?_, ?_⟩
    · rwa [eps_take (by omega)]
    · rw [eps_take (by omega)]
      exact by_contra fun a => absurd (min'_le _ l (mem_filter.2 ⟨hl', a⟩)) (not_le.2 hlt)
    · rw [eps_take (by omega)]
      refine (leaves_iff ok sh h.spread.values hd).1 (by_contra fun a => h2 ⟨_, hd, a, ?_⟩)
      exact (accepts_iff ok sh hd).2 ⟨fun i => hr _ _, hr _ _⟩
  · refine ⟨false, hl, coin_true hl (hr _ _), ?_⟩
    have hw : P.when (.coin false) = P.tied + 1 := by simp [Program.when, hl]
    have h0 (j : G.H) (hj : j ∈ P.dealers) : eps P W v.seen j = 0 := by_contra fun a => he ⟨j, mem_filter.2 ⟨hj, a⟩⟩
    have h1 := (sh.link hl).1
    rw [hw]
    refine ⟨by rwa [gap_take (by omega)], fun k => ?_⟩
    have := congrFun hdelta k
    rw [delta_eq ok sh h hl, delta_error sh, sum_eq_zero (s := P.dealing k.1) (f := fun j => (eps P W v.seen j k : G.Res k.1))
      (fun j hj => by simp [h0 j (Program.mem_dealing.1 hj).1]), sub_zero] at this
    rw [gap_take (by omega)]
    simp only [numN_take (show 1 ≤ P.tied + 1 - 1 by omega)]
    exact this

end SeedEngine.Proof.Game
