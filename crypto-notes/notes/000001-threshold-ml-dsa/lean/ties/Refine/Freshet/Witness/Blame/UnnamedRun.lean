import Refine.Freshet.Witness.Blame.UnnamedStays
import Refine.Freshet.Witness.Blame.Later
/-! # The run with two cheaters, up to the hearing -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys.Honest (Curve length_flatMap)
open Refine.RangeKeys.Spec (Vals cut pack packedLen)
open Sharing
variable {R : Run} {out : Deal}

theorem read_nil {n : ℕ} (h : 0 < n) : (readVals [] n).toOption = none := by
  rw [readVals, Refine.RangeKeys.Spec.unpack, if_neg fun c => by have := c.1; simp only [List.length_nil, packedLen] at this; omega]; rfl
/-- The senders of true rows and of false rows, from the row of each party. -/
theorem near_of {g : Group} {ρ : Round} {T L : List ℕ} (hT : g.s.Rising T) (hL : g.s.Rising L) (many : 2 * g.s.f < T.length)
    (few : L.length ≤ g.s.f) (a : ∀ l ∈ T, ρ.row l = some (ρ.right l)) (b : ∀ l ∈ L, ∃ v, ρ.row l = some v ∧ v ≠ ρ.right l)
    (c : ∀ l ∈ g.s.parties, l ∉ T → l ∉ L → ρ.row l = none) : ρ.liars g = L ∧ ρ.Near g := by
  have e : ρ.liars g = L := filter_eq hL fun l hl => by
    rw [decide_eq_true_iff]
    refine ⟨fun ⟨v, hv, ne⟩ => by_contra fun n => ?_, b l⟩
    by_cases t : l ∈ T
    · exact ne (Option.some.inj ((Option.mem_def.1 hv).symm.trans (a l t)))
    · exact absurd ((c l hl t n).symm.trans hv) nofun
  refine ⟨e, many.trans_le (List.subperm_of_subset (rising_nodup hT) fun l hl => ?_).length_le, e ▸ few⟩
  exact List.mem_filter.2 ⟨rising_mem hT hl, decide_eq_true (a l hl)⟩

/-! ## Round 4 and the count -/

theorem kept_named : (kept R out).named = [] := by
  have : ∀ (L : List ℕ) (c : Checking), (L.foldl (fun c i => (c.take R.O R.g i (deals R out i).front (deals R out i).back).2) c).named =
      c.named := fun L => by
    induction L with
    | nil => exact fun _ => rfl
    | cons i L ih => exact fun c => (ih _).trans (by unfold Checking.take; dsimp only; split <;> rfl)
  exact this ..
theorem heard_eq (h : Seven R) : heard R out = (kept R out).judge R.O R.g 1 (holds R out 1).check.2 := by
  have same : ∀ l ∈ [2, 3, 4, 5], ∀ c : Checking, c.judge R.O R.g l (holds R out l).check.2 = c := fun l hl c => by
    have v : (holds R out l).check.2 = [0, 0, 0, 0, 0, 1, 1] := by
      rw [Dealt.check, holds_verdicts h, if_neg (by fin_cases hl <;> decide)]; rfl
    unfold Checking.judge
    dsimp only
    rw [v, h.parties, show List.filter _ _ = [] from rfl]
    split <;> rfl
  simp only [heard, List.foldl_cons, List.foldl_nil, same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide)]
theorem holds_parts (l : ℕ) : (holds R out l).session = R.session l ∧ (holds R out l).held = R.heldOn five l :=
  ⟨congrArg Prepare.Checked.session (holds_check l), congrArg Prepare.Checked.held (holds_check l)⟩
/-- The run, seen from the honest party l. -/
abbrev Seen (R : Run) (l : ℕ) : Stage → Prop := Reached R.O R.g (R.drawn l) (R.deal l) R.low
theorem seen_counted (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) :
    Seen R l (.counted (holds R out l) (ask R) (counted R out)) := by
  obtain ⟨-, p, -, n⟩ := h.honest hl
  refine .counts R.salt (.starts ((left_facts h F).1 l hl) fun m => n (List.mem_singleton.1 (((heard_facts h F).2.1 l p).1 m)))
    h.salt (Blame.count_eq h F) ⟨rfl, fun i hi => ⟨?_, fun _ => ?_⟩⟩
  · rw [(holds_parts l).1]; exact onCurve_iff.2 ((values h.toFair).curve i)
  · rw [(holds_parts l).2]; exact on_mem h.rises.1 (R.low · l) [] hi

/-! ## Round 6 -/

def replies (R : Run) : List Bytes := R.on (five ++ [6]) (answer R) []
theorem sends (h : Seven R) {l : ℕ} (hl : l ∈ five) : ∃ s, Sends R.O R.g (holds R out l) (ask R) (replies R) s ∧ s.earlier = echoed R l := by
  obtain ⟨s, columns, e⟩ := spares_eq h hl
  refine ⟨s, ⟨_, _, _, _, _, echo_eq h l, e, ?_⟩, ?_⟩
  · rw [(holds_parts l).1]; exact on_mem h.rises.2 _ _ (List.mem_append_left _ hl)
  · obtain ⟨-, -, e⟩ := Laying.bind_ok e
    obtain ⟨-, -, e⟩ := Laying.bind_ok e
    exact (congrArg (·.1.earlier) (Except.ok.inj e)).symm
theorem spare_row (h : Seven R) (F : Forged R out) (l : ℕ) : spareRow R.g R.low (counted R out) l = five.flatMap (Blame.opens R · l) := by
  unfold spareRow
  dsimp only
  rw [show (counted R out).dealt.shape = R.sh from (left_facts h F).2.1]
  exact List.flatMap_congr fun i hi => by rw [show (counted R out).sorted[i - 1]! = _ from lots_at h hi]; rfl
theorem false_sums (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) :
    falseSums R.O R.g (R.drawn l) (judging R out) = if l = 1 then [6] else [] := by
  have hk : five.idxOf l < 5 := List.idxOf_lt_length_of_mem hl
  refine (List.filter_congr (q := fun p => five.idxOf l = 0 ∧ p = 6) fun p hp => decide_eq_decide.2 ?_).trans ?_
  · have := (gave_iff h F hk hp).not.trans not_not
    rwa [at_idxOf hl] at this
  · fin_cases hl <;> rfl
theorem sifts (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) (seed : Bytes) :
    Sifts R.O R.g (R.drawn l) R.low (holds R out l) (ask R) (counted R out) (replies R) seed (judging R out) := by
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  have c := Curve.flatMap (L := five) (r := fun i l => Blame.opens R i l) fun i _ => opens_on h i
  have sh : (counted R out).dealt.shape = R.sh := (left_facts h F).2.1
  obtain ⟨a, b⟩ := near_of (g := R.g) (ρ := sixth R.O (counted R out) (replies R) seed (spareRow R.g R.low (counted R out))) (L := [])
    h.rises.2 ⟨List.Pairwise.nil, nofun⟩ (by rw [f2]; decide) (Nat.zero_le _) (fun p hp => by
      simp only [Round.row, sixth, sh, spare_row h F]
      rw [show (replies R)[p - 1]! = answer R p from on_mem h.rises.2 _ _ hp, answer,
        readVals_pack (by rw [List.length_append, c.1, given_length]; rfl)]
      exact congrArg some (List.take_left' (c.1 p))) nofun fun p hp n _ => by
      simp only [Round.row, sixth]
      rw [show (replies R)[p - 1]! = [] from (on_at _ _ hp).trans (if_neg n), 
        read_nil (Nat.add_pos_right _ (show 0 < 2 * (counted R out).dealers.length from Nat.succ_pos _))]
      rfl
  obtain ⟨s, e, -⟩ := sends (out := out) h hl
  refine ⟨.inr ⟨s, e⟩, b, fun p hp => ?_, fun _ => ?_⟩
  · rw [a] at hp; cases hp
  · rw [false_sums h F hl, f2]; split <;> decide
theorem seen_judging (h : Seven R) (F : Forged R out) {l : ℕ} (hl : l ∈ five) (seed : Bytes) : Seen R l
    (.judging (holds R out l) (ask R) (replies R) (judging R out) (judging R out) (results R.O R.g (judging R out))) :=
  .sifts _ seed (seen_counted h F hl) (opens_eq h F seed) (sifts h F hl seed)

/-! ## The hearing -/

theorem results_eq : results R.O R.g (judging R out) = Blame.results R out := rfl
theorem results_facts (h : Seven R) (F : Forged R out) : (Blame.results R out).filter (·.passes) = Blame.results R out ∧
    (Blame.results R out).filter (·.caught) = [] ∧ (Blame.results R out).map (·.dealer) = five := by
  have a0 := results_at h F (k := 0) (by omega); have a1 := results_at h F (k := 1) (by omega)
  have a2 := results_at h F (k := 2) (by omega); have a3 := results_at h F (k := 3) (by omega)
  have a4 := results_at h F (k := 4) (by omega)
  exact ⟨by simp [Blame.results, List.range_succ, a0, a1, a2, a3, a4], by simp [Blame.results, List.range_succ, a0, a1, a2, a3, a4], rfl⟩
theorem shown_six (h : Seven R) (F : Forged R out) :
    Shows R.O R.g (R.drawn 1) (R.deal 1) (holds R out 1) (ask R) (replies R) (judging R out) 6 [1] (Blame.shows R) := by
  obtain ⟨-, sh, sid, -⟩ := left_facts h F
  have V := values h.toFair
  refine ⟨by rw [← results_dealers (O := R.O) (g := R.g), results_eq, (results_facts h F).2.2]; decide, (if_neg (by decide : ¬ 6 = 1)).mpr fun part sub len v hv => ?_⟩
  rw [show (judging R out).counted.dealt.shape = R.sh from sh] at len hv
  obtain rfl : part = Blame.shows R := sub.sublist.eq_of_length (by rw [len, shows_length h])
  obtain ⟨m1, -⟩ := h.mem (l := 1) (by omega) (by omega)
  obtain ⟨m6, -⟩ := h.mem (l := 6) (by omega) (by omega)
  have root := ((Honest.checks h.toDeals (greets h.toFair) h.invites V).parts 1 m1).2.2 6 m6
  have s := shown_showing (O := R.O) (sort_ok (O := R.O) h.fits h.ok (dig R) 1) (V.highLen 1 6) (sieve R.O R.sid 1 6 (R.secret 1 6))
  rw [sieve_take (show R.sid.length = 64 from Greet.g_len ..), ← root] at s
  have lots : (judging R out).counted.sorted[me (R.drawn 1) - 1]! = _ := lots_at h (i := 1) (by decide)
  rw [show (judging R out).counted.dealt.sid = R.sid from sid, lots] at hv
  rw [lots]
  exact Option.some.inj (hv.symm.trans s)
theorem bare_six (h : Seven R) (F : Forged R out) : Bares R.O R.g (R.drawn 1) (R.deal 1) (holds R out 1) (ask R) (replies R) (judging R out) 0
    [[], [], [], [], [], Blame.shows R] := by
  refine ⟨(by decide : 0 < 5), .inl rfl, fun l hl n len => ?_⟩
  have sh : (judging R out).counted.dealt.shape = R.sh := (left_facts h F).2.1
  have pos : 0 < R.sh.showingLen R.g := by
    have := h.fits.sizes h.ok; have := h.fits.2.2.2; unfold Shape.showingLen Shape.lots Shape.keyLots; omega
  obtain rfl : l = 6 := by
    rw [h.parties] at hl
    rw [sh] at len
    fin_cases hl <;> first | rfl | exact absurd len pos.ne
  exact (if_neg (by decide : ¬ 6 = 1)).mp (shown_six h F).2 _ (List.infix_refl _) len
theorem exposed_six (h : Seven R) (F : Forged R out) : ∀ p ∈ R.g.s.parties, p ∈ (Stage.judging (holds R out 1) (ask R) (replies R) (judging R out)
    ((judging R out).expose R.O R.g 0 [[], [], [], [], [], Blame.shows R]) (results R.O R.g (judging R out))).names ↔ p ∈ [6, 7] := by
  intro p hp
  have sh : (judging R out).counted.dealt.shape = R.sh := (left_facts h F).2.1
  have pos : 0 < R.sh.showingLen R.g := by
    have := h.fits.sizes h.ok; have := h.fits.2.2.2; unfold Shape.showingLen Shape.lots Shape.keyLots; omega
  have came : (judging R out).came R.g [[], [], [], [], [], Blame.shows R] = [6] := by
    rw [Judging.came, sh, show (judging R out).senders = five ++ [6] from rfl]
    simp [List.filter_cons, shows_length h, pos.ne]
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  rw [Stage.names, Judging.named, results_eq, (results_facts h F).2.1, List.map_nil, List.foldl_nil, Caught.mem_expose, Caught.stood, came,
    show p ∈ (judging R out).counted.dealt.named ↔ _ from (heard_facts h F).2.1 p hp]
  have few : ¬ R.g.s.f < (List.filter (fun l => decide ((judging R out).Stands R.O R.g 0 l
      [[], [], [], [], [], Blame.shows R][l - 1]!)) [6]).length := by
    have := List.length_filter_le (fun l => decide ((judging R out).Stands R.O R.g 0 l [[], [], [], [], [], Blame.shows R][l - 1]!)) [6]
    simp only [List.length_singleton] at this
    omega
  refine ⟨fun m => m.elim (fun m => List.mem_cons_of_mem _ m) fun m => m.elim (fun m => List.mem_singleton.1 m.1 ▸ List.mem_cons_self)
    fun c => absurd c.2.1 few, fun m => ?_⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact .inr (.inl ⟨List.mem_cons_self, (results_at h F (k := 0) (by omega)).2.2.2.2 rfl⟩)
  · exact .inl m

end Refine.Freshet.Prepare.Unnamed
