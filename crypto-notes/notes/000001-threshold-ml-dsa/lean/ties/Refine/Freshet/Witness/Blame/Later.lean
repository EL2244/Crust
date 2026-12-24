import Refine.Freshet.Witness.Blame.Forged
/-! # From the count to the plan, beside a false sum -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys (range_map_get cut_length cut_get)
open Refine.RangeKeys.Honest (Curve cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut zeros pack)
open Refine.Nilas (byteList)
open Check (set_get)
open Sharing Greet
variable {R : Run} {out : Deal}

section
variable (R out)
def left : Checking := (heard R out).leaveOut 6
def ask : Bytes := R.salt ++ byteList five
def dig : Bytes := dealDig R.O R.sid (ask R) (five.flatMap R.digest)
def spare (i : ℕ) : List ℕ := (sort R.O R.g R.sh (dig R) i).spare
def counted : Counted := ⟨left R out, five, dig R, sortAll R.O R.g R.sh (dig R) five⟩
def echoed (l : ℕ) : DealEchoed := ⟨R.session l, R.heldOn five l, five, dig R⟩
def echoes (l : ℕ) : Bytes := (R.linksOn five l).echo R.O (dig R)
def tags (l : ℕ) : Bytes := (relay R.g (R.on five (echoes R) []))[l - 1]!
def opens (i l : ℕ) : Vals := seedsOf (R.low i l) (spare R i) ++
  seedsOf ((R.low i l).drop (R.sh.openingsAt R.g)) ((spare R i).take (R.sh.keys * R.sh.spareKeys))
def sums (i l : ℕ) : Vals := spotSums R.O R.g R.sh (dig R) i (gather R.g (R.high i l) (spare R i))
/-- The sums that a sender gives. Party 6 adds 1 to the first. -/
def given (l : ℕ) : Vals := let v := five.flatMap (sums R · l); if l = 6 then v.set 0 (v[0]! + 1) else v
def answer (l : ℕ) : Bytes := pack (five.flatMap (opens R · l) ++ given R l)
def judging : Judging := ⟨counted R out, five.flatMap (opens R · 0), five ++ [6], (five ++ [6]).map (given R)⟩
def results : List Examined := (List.range 5).map ((judging R out).examine R.O R.g)
def shows : Bytes := showing R.O R.g R.sh (sieve R.O R.sid 1 6 (R.secret 1 6)) (R.high 1 6) (spare R 1)
end

theorem Seven.rises (h : Seven R) : R.g.s.Rising five ∧ R.g.s.Rising (five ++ [6]) := by
  rw [h.n]; unfold Setting.Rising Refine.Nilas.Rising; decide
theorem Seven.fewer (h : Seven R) {T : List ℕ} (r : R.g.s.Rising T) (n : 5 ≤ T.length) : Run.Fair { R with S := T, count := 3 } :=
  have e : R.g.s.t = 5 ∧ R.g.s.f = 2 := by rw [h.n]; decide
  ⟨h.std, h.ok, r, e.1 ▸ n, h.fits, h.shifts, ⟨e.2 ▸ (by decide : 2 < 3), le_trans (by decide : 3 ≤ 5) n⟩, h.salt⟩
theorem left_facts (h : Seven R) (F : Forged R out) : (∀ l ∈ five, Facing R.O R.g (R.drawn l) (R.deal l) (left R out) (holds R out l)) ∧
    (left R out).shape = R.sh ∧ (left R out).sid = R.sid ∧ (left R out).Ok R.g ∧
    ∀ i ∈ R.g.s.parties, (left R out).fronts[i - 1]! = if i ∈ five then R.front i else [] := by
  obtain ⟨a, -, b⟩ := heard_facts h F
  have I := inv h.ok h.std.lengths (.drops 6 (a 1 (by decide)))
  refine ⟨fun l hl => .drops 6 (a l hl), I.seat.shape, I.seat.sid, I.ok, fun i hi => ?_⟩
  rw [left, out_front, b i hi]
  rw [h.parties] at hi
  fin_cases hi <;> rfl
theorem count_eq (h : Seven R) (F : Forged R out) : (left R out).count R.O R.g R.salt = .ok (counted R out, ask R) := by
  obtain ⟨-, sh, sid, -, fr⟩ := left_facts h F
  have front {i} (hi : i ∈ five) := front_facts h.toDeals h.invites (values h.toFair) (h.honest hi).1
  have P : (R.g.s.parties.filter fun i => decide ((left R out).fronts[i - 1]! ≠ [])) = five := filter_eq h.rises.1 fun i hi => by
    rw [decide_eq_true_iff, fr i hi]
    split
    · exact iff_of_true (front_ne (front ‹_›)) ‹_›
    · exact iff_of_false (· rfl) ‹_›
  unfold Checking.count
  dsimp only
  rw [P, if_neg (by rw [h.n]; decide), sh, sid,
    List.flatMap_congr (g := R.digest) fun i hi => by rw [fr i (h.honest hi).2.1, if_pos hi, (front hi).header]; rfl]
  rfl
theorem echo_eq (h : Seven R) (l : ℕ) : (holds R out l).check.1.echo R.O R.g (ask R) = .ok (echoed R l, echoes R l) := by
  have full : ¬ ∃ i ∈ five, (R.heldOn five l).low[i - 1]! = [] := fun ⟨i, hi, e⟩ => by
    have := ((values h.toFair).curve i).1 l
    rw [← on_mem h.rises.1 (R.low · l) [] hi, show (R.on five (R.low · l) [])[i - 1]! = [] from e, List.length_nil, Shape.low] at this
    omega
  rw [holds_check]
  unfold Prepare.Checked.echo
  dsimp only
  rw [show (R.session l).on R.g = .ok () from if_pos rfl]
  dsimp only [bind, Except.bind]
  rw [show Refine.RangeKeys.Spec.numbers ((ask R).drop 32) = five by rw [ask, List.drop_left' h.salt]; rfl,
    if_neg (by rw [ask, List.length_append, h.salt]; omega),
    if_neg (not_or.2 ⟨by rw [h.n]; decide, not_or.2 ⟨not_not.2 h.rises.1, full⟩⟩),
    List.flatMap_congr (f := fun i => (R.heldOn five l).headers[i - 1]!) (g := R.digest) fun i hi => on_mem h.rises.1 R.digest (zeros 64) hi]
  rfl
theorem hold_five (h : Seven R) {l : ℕ} (hl : l ∈ five) : (R.linksOn five l).hold R.O R.g (dig R) (tags R l) = .ok () := by
  let R' : Run := { R with S := five, count := 3 }
  have fair : R'.Fair := h.fewer h.rises.1 (by decide)
  have hn := h.rises.1.2 l hl
  let E := R.on five (echoes R) []
  have len : ∀ i ∈ List.range R.g.s.n, (if E[i]!.length = 32 * R.g.s.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32).length = 32 :=
    fun i _ => by
      split
      · rw [cut_length]; omega
      · exact zeros_len _
  have e : tags R l = (List.range R.g.s.n).flatMap fun i =>
      if E[i]!.length = 32 * R.g.s.n then cut E[i]! (32 * (l - 1)) 32 else zeros 32 := range_map_get _ (by omega)
  rw [Links.hold, if_neg (nne (by rw [e, length_flatMap len, List.length_range])), if_pos]
  have nd : ((R'.rest l).map (· - 1)).Nodup := (rising_nodup (rest_rising fair l)).map_on fun i hi j hj e => by
    have a := (rest_rising fair l).2 i hi
    have b := (rest_rising fair l).2 j hj
    omega
  have := (List.subperm_of_subset nd (l₂ := (List.range R.g.s.n).filter fun j => j + 1 ≠ (R.linksOn five l).me ∧
      (R.linksOn five l).heard[j]! = true ∧ cut (tags R l) (32 * j) 32 = echoTag R.O (R.linksOn five l).back[j]! (dig R)) fun j hj => by
    obtain ⟨i, hr, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hi, ne⟩ := Run.mem_rest.1 hr
    have hp := rising_mem h.rises.1 hi
    have := h.rises.1.2 i hi
    refine List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true ⟨?_, ?_, ?_⟩⟩
    · rw [Nat.sub_add_cancel this.1]; exact ne
    · exact (on_at _ _ hp).trans (if_pos hr)
    · have ei : E[i - 1]! = (R.links i).echo R.O (dig R) := on_mem h.rises.1 _ _ hi
      rw [e, cut_flatMap len (by rw [List.length_range]; omega), range_self (by omega), ei, if_pos (echo_facts i _).1,
        (echo_facts i _).2 l (rising_mem h.rises.1 hl) ne.symm]
      exact congrArg (echoTag R.O · _) ((on_at (fun i => link R.O R.sid i l (R.secret i l)) _ hp).trans (if_pos hr)).symm).length_le
  rw [List.length_map] at this
  have := fair.quorum
  have := rest_length fair hl
  change R.g.s.t ≤ R'.S.length at *
  omega
theorem lots_at (h : Seven R) {i : ℕ} (hi : i ∈ five) : (sortAll R.O R.g R.sh (dig R) five)[i - 1]! = sort R.O R.g R.sh (dig R) i :=
  Laying.sortAll_get _ (fun _ => rising_mem h.rises.1) hi
theorem spares_eq (h : Seven R) {l : ℕ} (hl : l ∈ five) : ∃ s columns, (echoed R l).spares R.O R.g (tags R l) = .ok (s, answer R l, columns) := by
  have e : ∀ i ∈ five, (R.heldOn five l).low[i - 1]! = R.low i l ∧ (R.heldOn five l).high[i - 1]! = R.high i l ∧ _ := fun i hi =>
    ⟨on_mem h.rises.1 _ _ hi, on_mem h.rises.1 _ _ hi, lots_at h hi⟩
  have on : (echoed R l).session.on R.g = .ok () := if_pos rfl
  have hold : (echoed R l).held.links.hold R.O R.g (echoed R l).deal (tags R l) = .ok () := hold_five h hl
  simp only [DealEchoed.spares, on, hold, bind, Except.bind, pure, Except.pure, answer, given, if_neg (h.honest hl).2.2.1]
  refine ⟨_, _, congrArg (fun v => Except.ok (_, pack v, _)) (congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => ?_)
    (List.flatMap_congr fun i hi => ?_))⟩ <;> simp only [echoed, Run.session, e i hi] <;> rfl
theorem opens_on (h : Seven R) (i : ℕ) : Curve R.g.s.f R.sh.opened (opens R i) := by
  have V := values h.toFair
  have ok := sort_ok (O := R.O) h.fits h.ok (dig R) i
  obtain ⟨r1, r2, r3, -⟩ := spare_room ok
  have a := Curve.flatMap (L := spare R i) (r := fun a l => cut (R.low i l) (17 * a) 17) fun a ha => (V.curve i).cut (r1 a ha)
  have b := Curve.flatMap (L := (spare R i).take (R.sh.keys * R.sh.spareKeys))
    (r := fun a l => cut (R.low i l) (R.sh.openingsAt R.g + 17 * a) 17) fun a ha => (V.curve i).cut (r2 a ha)
  have c := a.append b
  rw [spare, r3, ok.2.1, ← Nat.mul_add] at c
  have e : opens R i = _ := funext fun l => by simp only [opens, seedsOf, cut_drop]; rfl
  exact e ▸ c
theorem given_length (l : ℕ) : (given R l).length = 2 * 5 := by
  have : (five.flatMap (sums R · l)).length = 2 * 5 := length_flatMap fun _ _ => spot_len ..
  unfold given
  dsimp only
  split <;> simp only [List.length_set, this]
theorem opens_eq (h : Seven R) (F : Forged R out) (seed : Bytes) :
    (counted R out).spares R.O R.g (R.on (five ++ [6]) (answer R) []) seed = .ok (judging R out) := by
  let R' : Run := { R with S := five ++ [6], count := 3 }
  have fair : R'.Fair := h.fewer h.rises.2 (by decide)
  have c := Curve.flatMap (L := five) (r := fun i l => opens R i l) fun i _ => opens_on h i
  have v : vectors R.g (R.on (five ++ [6]) (answer R) []) (R.sh.opened * five.length + 2 * five.length) = _ :=
    vectors_all fair (fun l => five.flatMap (opens R · l) ++ given R l) _ (by simp) fun l => by
      rw [List.length_append, c.1, given_length]; rfl
  have r := robust_all fair _ _ (coins R.O seed (2 * (R.sh.opened * five.length))) c (valsG_length ..)
  simp only [Counted.spares, show (counted R out).dealt.shape = R.sh from (left_facts h F).2.1, show (counted R out).dealers = five from rfl, v,
    List.map_map, Function.comp_def, List.take_left' (c.1 _), List.drop_left' (c.1 _)]
  rw [show Refine.RangeKeys.Spec.robust R'.S (R'.S.map fun l => five.flatMap (opens R · l)) R.g.s.f _ = _ from r]
  rfl
theorem judging_ok (h : Seven R) (F : Forged R out) : (judging R out).Ok R.g := by
  obtain ⟨-, sh, -, ok, fr⟩ := left_facts h F
  refine ⟨⟨ok, h.rises.1, (h.fewer h.rises.1 (by decide)).quorum, fun i hi => ?_, by simp [judging, counted, sortAll, parties_length], fun i hi => ?_⟩,
    ?_, h.rises.2, List.length_map _, fun r hr => ?_⟩
  · exact ((fr i (h.honest hi).2.1).trans (if_pos hi)).trans_ne (front_ne (front_facts h.toDeals h.invites (values h.toFair) (h.honest hi).1))
  · rw [show (judging R out).counted.sorted[i - 1]! = _ from lots_at h hi, show (judging R out).counted.dealt.shape = _ from sh]
    exact sort_ok h.fits h.ok ..
  · rw [show (judging R out).counted.dealt.shape = _ from sh]
    exact length_flatMap fun i _ => (opens_on h i).1 0
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    exact given_length l
/-- Only the first sum of party 6 is false. -/
theorem gave_iff (h : Seven R) (F : Forged R out) {k l : ℕ} (hk : k < 5) (hl : l ∈ five ++ [6]) :
    Gave R.O R.g (judging R out) k l (R.high five[k]! l) ↔ ¬ (k = 0 ∧ l = 6) := by
  have at' : (judging R out).sums[(judging R out).senders.idxOf l]! = given R l :=
    (Refine.RangeKeys.Honest.map_at _ (List.idxOf_lt_length_of_mem hl)).trans (congrArg _ (at_idxOf hl))
  have tr := cut_flatMap (L := five) (f := (sums R · l)) (m := 2) (fun _ _ => spot_len ..) hk
  have : (five.flatMap (sums R · l)).length = 2 * 5 := length_flatMap fun _ _ => spot_len ..
  rw [Gave, at', show (judging R out).counted.dealt.shape = _ from (left_facts h F).2.1,
    show (judging R out).counted.sorted[(judging R out).counted.dealers[k]! - 1]! = _ from lots_at h (Laying.pick_mem hk)]
  show cut (given R l) (2 * k) 2 = sums R five[k]! l ↔ _
  rw [← tr, given]
  split
  · refine ⟨fun e c => ?_, fun c => cut_ext (by rw [List.length_set]; omega) (by omega) fun m hm => ?_⟩
    · have := congrArg (·[0]!) e
      simp only [c.1, cut_get _ _ _ _ Nat.two_pos, set_get _ _ _ (show 0 < (five.flatMap (sums R · l)).length by omega), if_true] at this
      exact one_ne_zero (α := Fq) (by linear_combination this)
    · rw [set_get _ _ _ (by omega), if_neg fun e => c ⟨by omega, ‹_›⟩]
  · exact iff_of_true rfl fun c => ‹¬ l = 6› c.2
theorem results_at (h : Seven R) (F : Forged R out) {k : ℕ} (hk : k < 5) : let e := (judging R out).examine R.O R.g k
    e.dealer = five[k]! ∧ e.caught = false ∧ e.passes = true ∧ e.misfits = (if k = 0 then [6] else []) ∧
      (k = 0 → ¬ (judging R out).Stands R.O R.g 0 6 (shows R)) := by
  have hi := Laying.pick_mem (l := five) hk
  obtain ⟨fc, sh, sid, -⟩ := left_facts h F
  have V := values h.toFair
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  obtain ⟨a, b, -, d⟩ := (checked h.ok h.std.lengths (judging_ok h F) (k := k) hk).clears _ _ _ _ _ _ (fc _ hi)
    ⟨R.salt, _, [], _, [], h.salt, count_eq h F, opens_eq h F [], rfl⟩ rfl (by
      unfold Decoded
      rw [show (judging R out).counted.dealt.shape = _ from sh, show (judging R out).counted.sorted[me (R.drawn five[k]!) - 1]! = _ from
        lots_at h hi, show (R.drawn five[k]!).dealing.low[0]! = _ from (V.zero _).symm]
      exact cut_flatMap (L := five) (f := (opens R · 0)) (fun i _ => (opens_on h i).1 0) hk)
  generalize hL : List.filter _ (judging R out).senders = liars at b d
  have e : liars = if k = 0 then [6] else [] := by
    refine hL.symm.trans ((List.filter_congr (q := fun l => k = 0 ∧ l = 6) fun l hl =>
      decide_eq_decide.2 ((gave_iff h F hk hl).not.trans not_not)).trans ?_)
    split <;> simp [judging, *]
  have few : liars.length ≤ 1 := by rw [e]; split <;> simp
  obtain ⟨b1, b2⟩ := b (by omega)
  have p := b1 (by show _ ≤ 6; omega)
  refine ⟨rfl, a, p, (b2 p).trans e, ?_⟩
  rintro rfl
  refine d 6 (by rw [e]; decide) _ fun v hv => ?_
  obtain ⟨m1, -⟩ := h.mem (l := 1) (by omega) (by omega)
  obtain ⟨m6, -⟩ := h.mem (l := 6) (by omega) (by omega)
  have root := ((checks h.toDeals (greets h.toFair) h.invites V).parts 1 m1).2.2 6 m6
  have s := shown_showing (O := R.O) (sort_ok (O := R.O) h.fits h.ok (dig R) 1) (V.highLen 1 6) (sieve R.O R.sid 1 6 (R.secret 1 6))
  rw [sieve_take (show R.sid.length = 64 from g_len ..), ← root] at s
  rw [sh, sid, show (judging R out).counted.sorted[me (R.drawn five[0]!) - 1]! = _ from lots_at h hi] at hv
  rw [show (judging R out).counted.sorted[me (R.drawn five[0]!) - 1]! = _ from lots_at h hi]
  exact Option.some.inj (hv.symm.trans s)
theorem shows_length (h : Seven R) : (shows R).length = R.sh.showingLen R.g :=
  showing_len (sort_ok (O := R.O) h.fits h.ok (dig R) 1) ((values h.toFair).highLen 1 6) _
/-- The coordinator after the showing. -/
def last (R : Run) (out : Deal) : Judging := { judging R out with counted := (judging R out).counted.noted [6] }
theorem settles (h : Seven R) (F : Forged R out) : disputes (results R out) 6 = [1] ∧
    (judging R out).settle R.O R.g (results R out) 6 [1] (shows R) = (last R out, results R out) ∧
    (∀ p ∈ R.g.s.parties, p ∈ (last R out).counted.dealt.named ↔ p ∈ [6, 7]) ∧ ∀ seed, ∃ p, (last R out).plan R.O R.g (results R out) seed = .ok p ∧
      p.1.plan.passing.Perm five ∧ p.1.counted.dealt.named = (last R out).counted.dealt.named := by
  have a0 := results_at h F (k := 0) (by omega); have a1 := results_at h F (k := 1) (by omega)
  have a2 := results_at h F (k := 2) (by omega); have a3 := results_at h F (k := 3) (by omega)
  have a4 := results_at h F (k := 4) (by omega)
  have sh : (judging R out).counted.dealt.shape = R.sh := (left_facts h F).2.1
  have good : (results R out).filter (·.passes) = results R out := by simp [results, List.range_succ, a0, a1, a2, a3, a4]
  have none : (results R out).filter (·.caught) = [] := by simp [results, List.range_succ, a0, a1, a2, a3, a4]
  refine ⟨by simp [disputes, results, List.range_succ, a0, a1, a2, a3, a4], ?_, fun p hp => ?_, fun seed => ?_⟩
  · have first : Judges.turn R.O R.g (judging R out) 6 [1] (shows R) (true, [], results R out) 0 = (false, [6], results R out) := by
      have e : (results R out)[0]! = (judging R out).examine R.O R.g 0 := rfl
      rw [Judges.turn, e, if_pos ⟨rfl, List.mem_singleton.2 a0.1, by rw [a0.2.2.2.1]; decide⟩, if_neg]
      · rfl
      rw [sh, show [1].length - 1 - _ = 0 from Nat.zero_sub _, Nat.mul_zero, cut, List.drop_zero, List.take_of_length_le (shows_length h).le]
      exact a0.2.2.2.2 rfl
    rw [Judges.settle_eq, if_neg (not_or.2 ⟨not_not.2 (h.mem (by omega) (by omega)).2, not_not.2 (by rw [sh, shows_length h]; simp)⟩),
      show List.range (results R out).length = 0 :: [1, 2, 3, 4] from rfl, List.foldl_cons, first]
    simp only [List.foldl_cons, List.foldl_nil, Judges.turn, Bool.false_eq_true, false_and, if_false]
    rfl
  · refine mem_notes.trans ((or_congr_left ((heard_facts h F).2.1 p hp)).trans ?_)
    simp [or_comm]
  · obtain ⟨p, e⟩ : ∃ p, (last R out).plan R.O R.g (results R out) seed = .ok p := by
      unfold Judging.plan
      dsimp only
      rw [good, if_neg (by rw [h.n]; exact (by decide : ¬ 5 ≤ 2))]
      exact ⟨_, rfl⟩
    obtain ⟨a, b⟩ := planned e
    rw [good] at a
    exact ⟨p, e, a, by rw [b, Judging.named, none]; rfl⟩

end Refine.Freshet.Prepare.Blame
