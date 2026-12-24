import Stateless.Steps.Proof.Realizes.Lock.Adds
import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: after both verdicts, the halves and the opened values are true

An honest party's messages follow the steps by its record. The messages of `J` follow them by soundness: both verifiers used one view
and one list of coins, so the table holds a full chain on the statement of that view, and a false statement fails the test. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B64 FinalPair)
open Nunatak.Engine.Check.Field (test)
open Stateless.Sessions (label)
open Honest (at_add openerRel₂_congr)

variable {P : Setup} {X : Fix P} {Memo τ : Type} {G : Game P Memo τ} {σ : St P} {s : Sess} {mu : Bytes} {views : ℕ → B64}
  {slots : ℕ → Slots} {x y : Place} {n : ℕ} {z z' zD : Run P Memo} {msg msg' msgD : Msgs P}
variable (X G σ s mu views slots) in
/-- The honest party in place `x` gave reply `n` on the views and slots of one history. -/
structure Placed (x : Place) (n : ℕ) (z : Run P Memo) (msg : Msgs P) : Prop where
  honest : s.party x ≠ X.J
  seen : ∀ m ≤ n, z.views m = views m
  stA : x ≠ 2 → z.stA = upTo (s.C.E + 1) (X.strm σ.2.S s.S.E₂ views)
  stB : x ≠ 1 → z.stB = upTo (s.C.E + 1) (X.strm σ.2.S s.S.E₁ views)
  took : ∀ m < n, ∀ x', s.Due m x' x → X.Car σ s views slots m x' x (msg m x' x)
  gave : ∀ m < n, ∀ x', s.Due m x x' → X.Car σ s views slots m x x' (msg m x x')
  own : X.Own G σ s mu x n z msg
theorem Base.placed {slots' : ℕ → Slots} {h : Half P Memo} (b : X.Base σ s mu x n slots' h) (o : X.Own G σ s mu x n h.z h.msg)
    (hx : s.party x ≠ X.J) (hn : s.C.E + 1 ≤ n) (ev : ∀ m ≤ n, h.z.views m = views m) (es : ∀ m < n, slots' m = slots m) :
    X.Placed G σ s mu views slots x n h.z h.msg where
  honest := hx
  seen := ev
  stA k := by rw [(b.drew.stA k).2, min_eq_right hn, upTo_strm_congr fun m hm => ev m (hm.trans hn)]
  stB k := by rw [(b.drew.stB k).2, min_eq_right hn, upTo_strm_congr fun m hm => ev m (hm.trans hn)]
  took m hm x' d := (b.took m hm x' d).congr (ev m hm.le) (by rw [es m hm])
  gave m hm x' d := (b.gave m hm x' d).congr (ev m hm.le) (by rw [es m hm])
  own := o

theorem strm_held {S : B64 → Option Planes} {j : Party} (h : j ≠ X.J) : X.strm S j views = fun m => X.held (.adder j (views m)) :=
  funext fun _ => if_neg h
theorem due_dealt {m : ℕ} (hm : m ≤ s.C.E) : s.Due m 0 2 := (Sess.due_low hm).2 (.inl ⟨rfl, rfl⟩)
theorem due_shares {m : ℕ} (hy : y ≠ 0) (hm : m ∈ Icc 1 (s.C.E + 1)) : s.Due m y (across y) ∧ s.Due m (across y) y := by
  rcases (mem_Icc.1 hm).2.eq_or_lt with rfl | h
  · exact ⟨Sess.due_one.2 (across_ne y).symm, Sess.due_one.2 (across_ne y)⟩
  · exact ⟨(Sess.due_low (by omega)).2 (.inr ⟨(mem_Icc.1 hm).1, hy, rfl⟩),
      (Sess.due_low (by omega)).2 (.inr ⟨(mem_Icc.1 hm).1, across_ne_zero y, (across_across hy).symm⟩)⟩
theorem sum_Icc_last (f : ℕ → Planes) (E : ℕ) : ∑ m ∈ Icc 1 (E + 1), f m = ∑ m ∈ Icc 1 E, f m + f (E + 1) :=
  sum_Icc_succ_top (by omega) f

/-! ## Honest parties -/
section Honest
/-- The dealer forms the halves of the steps. -/
theorem Placed.halfD (D : X.Placed G σ s mu views slots 0 n zD msgD) (x : Place) :
    halfD G.F X.A s (label mu) zD x = X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) x := by
  rw [Ops.halfD, canon, D.stA (by decide), D.stB (by decide)]
theorem Placed.half_one (me : X.Placed G σ s mu views slots 1 n z msg) :
    halfE G.F X.A s (label mu) 1 z = X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) 1 := by
  rw [halfE, canon, me.stA (by decide), if_pos rfl, if_pos rfl]
/-- The halves that an honest dealer sent give the halves of the steps. -/
theorem Placed.dealt (D : X.Placed G σ s mu views slots 0 (s.C.E + 2) zD msgD) {k i} (hu : s.Uses k i) :
    half₂ G.F X.A s (label mu) (upTo (s.C.E + 1) (X.strm σ.2.S s.S.E₁ views)) (∑ m ∈ range (s.C.E + 1), (msgD m 0 2).1) k i =
      X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) 2 k i := by
  rw [sum_congr rfl fun m hm => D.own.dealt rfl m (by have := mem_range.1 hm; omega), D.halfD, canon, if_neg (by decide)]
  exact half₂_dealt hu ..
theorem Placed.got (me : X.Placed G σ s mu views slots 2 (s.C.E + 2) z msg) : z.got = ∑ m ∈ range (s.C.E + 1), (msg m 0 2).1 := by
  rw [me.own.got rfl, min_eq_right (by omega)]
theorem Placed.mine (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0) :
    z.mine = ∑ m ∈ Icc 1 (s.C.E + 1), (msg m y (across y)).1 := by rw [me.own.mine hy, min_eq_right (by omega)]
theorem Placed.theirs (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0) :
    z.theirs = ∑ m ∈ Icc 1 (s.C.E + 1), (msg m (across y) y).1 := by rw [me.own.theirs hy, min_self]; rfl
/-- Under an honest dealer, an honest evaluator holds the halves of the steps. -/
theorem Placed.half (j : Inj σ.T) (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0)
    (D : X.Placed G σ s mu views slots 0 (s.C.E + 2) zD msgD) {k i} (hu : s.Uses k i) :
    halfE G.F X.A s (label mu) y z k i = X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) y k i := by
  rcases place_cases hy with rfl | rfl
  · rw [me.half_one]
  · rw [halfE, if_neg (by decide), me.stB (by decide), me.got, ← D.dealt hu, sum_congr rfl fun m hm => ?_]
    have hm := mem_range.1 hm
    rw [(me.took m (by omega) 0 (due_dealt (by omega))).unique j (D.gave m (by omega) 2 (due_dealt (by omega))) rfl rfl]
/-- An honest evaluator's shares are those of its halves. -/
theorem Placed.share (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0) {k i} (hu : s.Uses k i) {j o}
    (e : s.C.opens[j]? = some o) : z.mine.at k i j = s.C.share (Ops.one y) (halfE G.F X.A s (label mu) y z k i)
      (X.r G.F s (label mu) k i) ((z.mine + z.theirs).at k i) o := by
  rw [← sum_sharesAt hu y _ _ _ e, ← sum_congr rfl fun m hm => me.own.shares hy m (by rwa [min_eq_right (by omega)]), ← me.mine hy]
/-- Two honest evaluators hold the same shares. -/
theorem Placed.cross (j : Inj σ.T) (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0)
    (ot : X.Placed G σ s mu views slots (across y) (s.C.E + 2) z' msg') : z'.mine = z.theirs ∧ z'.theirs = z.mine := by
  rw [ot.mine (across_ne_zero y), ot.theirs (across_ne_zero y), me.mine hy, me.theirs hy, across_across hy]
  have lt {m} (hm : m ∈ Icc 1 (s.C.E + 1)) : m < s.C.E + 2 := Nat.lt_succ_of_le (mem_Icc.1 hm).2
  exact ⟨sum_congr rfl fun m hm => by
      rw [(ot.gave m (lt hm) y (due_shares hy hm).2).unique j (me.took m (lt hm) _ (due_shares hy hm).2) rfl rfl],
    sum_congr rfl fun m hm => by
      rw [(ot.took m (lt hm) y (due_shares hy hm).1).unique j (me.gave m (lt hm) _ (due_shares hy hm).1) rfl rfl]⟩
end Honest

/-! ## Soundness -/
/-- A proof of `J` that passes on the statement of its view has true relations. -/
theorem Live.sound (i : X.Live σ) {k₁ k₂ V₀ VP c ms T₁ T₂} {p p' : FinalPair P.F}
    (st : X.stated σ.T VP ⟨T₁, T₂, X.held (.proofOne k₁ VP), X.held (.proofTwo k₂ VP)⟩) (one : X.Firsted σ.T k₁ VP c T₁ p)
    (two : X.Seconded σ.T k₂ V₀ VP ms T₂ p' c) (t : test P.F p p') : Ops.Holds T₁ T₂ := by
  obtain ⟨w, e, rfl⟩ := one
  obtain ⟨hs, w', ch, e', rfl⟩ := two
  obtain rfl : w = w' := Option.some.inj (e.symm.trans (e' ▸ ch.2.1))
  by_contra k
  refine i.safe VP _ _ hs w ms c.2 5 le_rfl st ch k ?_
  have := ((reads P X).fine _ _ _ st).1
  dsimp only at this
  rw [this] at t
  exact t

variable (hF : X.OffJ G.F) (lv : X.Live σ) (hv : s.Valid) (bl : s.blank = s) (H : Hist σ.T s (label mu) views slots (s.C.E + 1))
include hF lv hv bl H
/-- The halves that a corrupt dealer sent are those of the steps. -/
theorem dealer_sound (hD : s.S.D = X.J) (one : X.Placed G σ s mu views slots 1 (s.C.E + 2) z msg)
    (two : X.Placed G σ s mu views slots 2 (s.C.E + 2) z' msg') (eh : z.hashD = z'.hashD) (t : test P.F z.pairD z'.pairD) {k i}
    (hu : s.Uses k i) : halfE G.F X.A s (label mu) 2 z' k i = X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) 2 k i := by
  obtain ⟨VD, c, e₁, u₁, f₁⟩ := one.own.checkD (by decide) le_rfl
  obtain ⟨VD', c', e₂, u₂, f₂⟩ := two.own.checkD (by decide) le_rfl
  rw [one.seen _ (by omega)] at e₁
  rw [two.seen _ (by omega)] at e₂
  obtain rfl : VD = VD' := Option.some.inj (e₁.symm.trans e₂)
  obtain rfl : c = c' := Call.used.inj (Pt.pub.inj (lv.inj _ _ _ _ _ u₁ u₂ rfl (congrArg some eh.symm)))
  have f₁ := f₁ hD; have f₂ := f₂ hD
  rw [if_pos rfl] at f₁; rw [if_neg (by decide)] at f₂
  have h := lv.sound ⟨s, label mu, views, slots, msg', hv, bl, H, .inl ⟨hD, e₁, fun m hm =>
    (two.took m (by omega) 0 (due_dealt hm)).wired (holds_iff.2 (.inl hD)), ?_⟩⟩ f₁ f₂ t
  · have := (hv.tables_holds (fun _ _ => s.shape_dealer _ _) fun _ _ => s.shape_dealer _ _).1 h k i hu
    rw [one.half_one, canon, if_pos rfl, halfE, if_neg (by decide), two.stB (by decide)] at this
    rw [canon, if_neg (by decide), halfE, if_neg (by decide), two.stB (by decide)]
    exact (s.order.dealerFixed ..).1 this
  · rw [halfE, if_pos rfl, halfE, if_neg (by decide), one.stA (by decide), two.stB (by decide), two.got, hF.half₁ two.honest,
      hF.half₂ one.honest, strm_held (j := s.S.E₂) two.honest, strm_held (j := s.S.E₁) one.honest]
/-- The shares that a corrupt evaluator sent are those of the steps. -/
theorem opener_sound (hy : y ≠ 0) (hO : s.party (across y) = X.J) (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg)
    (D : X.Placed G σ s mu views slots 0 (s.C.E + 2) zD msgD) (eh : (msgD (s.C.E + 2) 0 y).2.2.2.1 = z.hashO)
    (t : test P.F (msgD (s.C.E + 2) 0 y).2.2.2.2.1 z.pairO) {k i} (hu : s.Uses k i) {j o} (e : s.C.opens[j]? = some o) :
    z.theirs.at k i j = s.C.share (Ops.one (across y)) (X.canon G.F σ.2.S s (label mu) views (s.C.E + 1) (across y) k i)
      (X.r G.F s (label mu) k i) ((z.mine + z.theirs).at k i) o := by
  have ho := across_ne_zero y
  obtain ⟨VP, c, e₂, f₂⟩ := me.own.checkO hy le_rfl
  obtain ⟨h, p, e₁, em, f₁⟩ := D.own.verdicts rfl rfl (across y) ho
  rw [across_across hy] at em f₁
  rw [em] at eh t
  obtain ⟨v, f₂⟩ := f₂ hO
  have f₁ := f₁ hO
  obtain ⟨a, b⟩ := Call.verdict.inj (Pt.pub.inj (lv.inj _ _ _ _ _ e₁ e₂ rfl (congrArg some eh.symm)))
  rw [a, b, D.halfD] at f₁
  have hJ : s.S.E₁ = X.J ∨ s.S.E₂ = X.J := by rcases place_cases hy with rfl | rfl; exacts [.inr hO, .inl hO]
  have hk : (pairKey s).HeldBy X.J := by simpa [pairKey, KeyName.HeldBy, eq_comm] using hJ
  rw [Viewed, if_pos hk, me.seen _ (by omega), me.seen _ (by omega)] at v
  have up {m} (hm : m ∈ Icc 1 s.C.E) : m ∈ Icc 1 (s.C.E + 1) := Icc_subset_Icc_right (Nat.le_succ _) hm
  have lt {m} (hm : m ∈ Icc 1 (s.C.E + 1)) : m < s.C.E + 2 := Nat.lt_succ_of_le (mem_Icc.1 hm).2
  have w₁ {m} (hm : m ∈ Icc 1 (s.C.E + 1)) := me.gave m (lt hm) _ (due_shares hy hm).1
  have w₂ {m} (hm : m ∈ Icc 1 (s.C.E + 1)) := me.took m (lt hm) _ (due_shares hy hm).2
  have last : s.C.E + 1 ∈ Icc 1 (s.C.E + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have h := lv.sound (k₁ := .seed (s.party y)) ⟨s, label mu, views, slots, fun m x x' => if x = 0 then msgD m x x' else msg m x x', hv, bl,
    H, .inr ⟨across y, _, ho, hO, v, fun m hm => ?_, fun c m hm => ?_, ?_⟩⟩ f₁ f₂ t
  · exact (Circuit.hold_opener ..).1 ((hv.tables_holds (fun _ _ => s.shape_opener₁ ho _)
      fun _ _ => s.shape_opener₂ ho _ _ _ _).1 h k i hu) j o e
  · have a := (w₁ (up hm)).wired (holds_iff.2 (.inr hO))
    have b := (w₂ (up hm)).wired (holds_iff.2 (.inl hO))
    rcases place_cases hy with rfl | rfl
    exacts [⟨a, b⟩, ⟨b, a⟩]
  · exact (D.gave m (by omega) 2 (due_dealt hm)).wired (holds_iff.2 (.inr (c ▸ hO)))
  · rw [across_across hy]
    congr 1
    · refine hv.tables_congr fun k i hu => congrArg _ ?_
      rcases place_cases hy with rfl | rfl
      · rw [← strm_held (S := σ.2.S) (j := s.S.E₁) me.honest, ← hF.half₂ me.honest]
        exact (D.dealt hu).symm
      · rw [← strm_held (S := σ.2.S) (j := s.S.E₂) me.honest, ← hF.half₁ me.honest]
        rfl
    · simp only [if_neg ho, show ¬ (1 : Place) = 0 by decide, show ¬ (2 : Place) = 0 by decide, if_false]
      rw [← sum_Icc_last (fun m => (msg m (across y) y).1), ← me.theirs hy, hF.r hJ]
      refine hv.tables_congr fun k i hu => openerRel₂_congr s.order _ _ _ fun j o e hr => ?_
      have a := shape_at_opening (k := k) (i := i) (y := across y) hy (by omega) (msg (s.C.E + 1) y (across y)) e
        (show o.round ≠ s.C.E + 1 by omega)
      have b := shape_at_opening (k := k) (i := i) (y := y) ho (by omega) (msg (s.C.E + 1) (across y) y) e
        (show o.round ≠ s.C.E + 1 by omega)
      rw [(w₁ last).shaped] at a; rw [(w₂ last).shaped] at b
      rw [me.mine hy, me.theirs hy, sum_Icc_last, sum_Icc_last, sum_add_distrib]
      simp only [at_add, a, b, add_zero]
      rcases place_cases hy with rfl | rfl
      exacts [rfl, add_comm _ _]

/-- **After both verdicts, the halves and the opened values are those of a run that follows the steps.** -/
theorem truth (hy : y ≠ 0) (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) {b d : Body P} (ok : Verdicts y b d z)
    (hD : s.S.D ≠ X.J → ∃ zD msgD, X.Placed G σ s mu views slots 0 (s.C.E + 2) zD msgD ∧ d = msgD (s.C.E + 2) 0 y)
    (hO : s.party (across y) ≠ X.J → ∃ z' msg', X.Placed G σ s mu views slots (across y) (s.C.E + 2) z' msg' ∧
      b = msg' (s.C.E + 2) (across y) y) {k i} (hu : s.Uses k i) :
    let h := X.canon G.F σ.2.S s (label mu) views (s.C.E + 1)
    halfE G.F X.A s (label mu) y z k i = h y k i ∧ ∀ j < s.C.opens.length,
      (z.mine + z.theirs).at k i j = s.C.opened (h 1 k i) (h 2 k i) (X.r G.F s (label mu) k i) (s.C.E + 1) j := by
  intro h
  have ho := across_ne_zero y
  have key : halfE G.F X.A s (label mu) y z k i = h y k i ∧ ∀ j o, s.C.opens[j]? = some o → z.theirs.at k i j =
      s.C.share (Ops.one (across y)) (h (across y) k i) (X.r G.F s (label mu) k i) ((z.mine + z.theirs).at k i) o := by
    by_cases c : s.party (across y) = X.J
    · obtain ⟨zD, msgD, D, rfl⟩ := hD fun e => ho (hv.party_inj (c.trans e.symm))
      exact ⟨me.half lv.inj hy D hu, fun j o e => opener_sound hF lv hv bl H hy c me D ok.1 ok.2.1 hu e⟩
    obtain ⟨z', msg', ot, rfl⟩ := hO c
    have halves : halfE G.F X.A s (label mu) y z k i = h y k i ∧ halfE G.F X.A s (label mu) (across y) z' k i = h (across y) k i := by
      by_cases c' : s.S.D = X.J
      · have told := ot.own.told ho rfl
        rw [across_across hy] at told
        have eh := ok.2.2.1; have t := ok.2.2.2
        rw [told] at eh t
        rcases place_cases hy with rfl | rfl
        · exact ⟨by rw [me.half_one], dealer_sound hF lv hv bl H c' me ot eh.symm t hu⟩
        · exact ⟨dealer_sound hF lv hv bl H c' ot me eh t hu, by rw [across_two, Placed.half_one ot]⟩
      · obtain ⟨zD, msgD, D, -⟩ := hD c'
        exact ⟨me.half lv.inj hy D hu, ot.half lv.inj ho D hu⟩
    refine ⟨halves.1, fun j o e => ?_⟩
    have := ot.share ho hu e
    rwa [(me.cross lv.inj hy ot).1, (me.cross lv.inj hy ot).2, halves.2, add_comm z.theirs] at this
  refine ⟨key.1, opened_of_shares s.order fun j o e => ?_⟩
  rw [at_add, key.2 j o e, me.share hy hu e, key.1]
  rcases place_cases hy with rfl | rfl
  exacts [rfl, add_comm _ _]
end Stateless.Steps.Ops.Fix
