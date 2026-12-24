import Refine.Freshet.Witness.Blame.CaughtNeededDeal
import Refine.Freshet.Witness.Blame.Later
import Refine.Freshet.Statement.Prepare.Caught
/-! # From the tilted dealing to the results of examine -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (range_map_get cut_length cut_get)
open Refine.RangeKeys.Honest (Curve cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open Refine.Nilas (byteList)
open Check (set_get)
open Sharing Greet
variable {R : Run} {out : Deal}

abbrev three : List ℕ := [1, 2, 3]
abbrev six : List ℕ := [1, 2, 3, 4, 5, 6]
/-- The senders of round 6. -/
abbrev voices : List ℕ := [1, 2, 3, 6, 7]
section
variable (R out)
/-- The high points that l holds, or claims, of dealer i. Party 3 alone has other points than the true ones. -/
def highs (i l : ℕ) : Vals := if i = 7 ∧ l = 3 then (R.high 7 3).map (· + tilt R 3) else R.high i l
def digs (i : ℕ) : Bytes := headerDig R.O R.sid i ((deals R out i).front.take R.g.headerLen)
def store (l : ℕ) : Held := { R.held l with high := R.on R.S (highs R · l) [], headers := R.on R.S (digs R out) (zeros 64) }
def state (l : ℕ) : Dealt := { R.taken R.S l with held := store R out l }
def mark : Bytes := dealDig R.O R.sid R.dealReq (R.S.flatMap (digs R out))
def spared (i : ℕ) : List ℕ := (sort R.O R.g R.sh (mark R out) i).spare
def tally : Counted := ⟨kept R out, R.S, mark R out, sortAll R.O R.g R.sh (mark R out) R.S⟩
def echo (l : ℕ) : DealEchoed := ⟨R.session l, store R out l, R.S, mark R out⟩
def after (l : ℕ) : Spared := ⟨echo R out l, (tally R out).sorted, R.S.take R.g.s.t⟩
def seedsAt (i l : ℕ) : Vals := seedsOf (R.low i l) (spared R out i) ++
  seedsOf ((R.low i l).drop (R.sh.openingsAt R.g)) ((spared R out i).take (R.sh.keys * R.sh.spareKeys))
def sumsAt (i l : ℕ) : Vals := spotSums R.O R.g R.sh (mark R out) i (gather R.g (highs R i l) (spared R out i))
def replied (l : ℕ) : Bytes := pack (R.S.flatMap (seedsAt R out · l) ++ R.S.flatMap (sumsAt R out · l))
def judged : Judging := ⟨tally R out, R.S.flatMap (seedsAt R out · 0), voices, voices.map fun l => R.S.flatMap (sumsAt R out · l)⟩
end

theorem kept_eq (h : Seven R) (F : Tilted R out) : kept R out =
    { R.opened with fronts := R.on R.S (deals R out · |>.front) [], backs := R.on R.S (fun i => (R.dealing i).back) [] } := by
  have V := values h.toFair
  obtain ⟨m7, p7⟩ := h.mem (l := 7) (by omega) (by omega)
  have a := kept_fold h.toDeals h.invites V six [] (by rw [h.all]; decide) (by decide)
  rw [show R.checkingOn [] = R.opened by simp only [Run.checkingOn, on_nil]; rfl] at a
  have e : kept R out = ((R.checkingOn six).take R.O R.g 7 out.front out.back).2 := by
    rw [kept, h.all, show [1, 2, 3, 4, 5, 6, 7] = six ++ [7] from rfl, List.foldl_append]
    exact congrArg (fun c : Checking => (c.take R.O R.g 7 out.front out.back).2) a
  rw [e, Checking.take, if_pos ⟨p7, (all_mem h.toFair _ m7).trans_ne (keys_ne h.toFair 7), ⟨(on_at _ _ p7).trans (if_neg (by decide)), none_out ..⟩, F.length,
    F.back.1 ▸ (V.back 7).1, F.back.2, ((lives_eq h.toFair).2 7 m7).symm ▸ F.sealed⟩, h.all,
    show [1, 2, 3, 4, 5, 6, 7] = six ++ [7] from rfl, ← on_set _ _ p7, ← on_set _ _ p7, F.back.1,
    on_congr (T := six) (x := (deals R out · |>.front)) (y := R.front) [] fun i hi => by rw [deals, if_neg (by fin_cases hi <;> decide)]; rfl]
  rfl
theorem fronts_at (h : Seven R) (F : Tilted R out) {i : ℕ} (hi : i ∈ R.S) : (kept R out).fronts[i - 1]! = (deals R out i).front ∧
    (kept R out).backs[i - 1]! = (R.dealing i).back ∧ (deals R out i).front.length = R.sh.frontLen R.g ∧
      (deals R out i).front.drop (R.g.headerLen + 7219) = (R.dealing i).digests := by
  have f := front_facts h.toDeals h.invites (values h.toFair) hi
  rw [kept_eq h F]
  refine ⟨on_mem h.rising (deals R out · |>.front) [] hi, on_mem h.rising (fun i => (R.dealing i).back) [] hi, ?_⟩
  unfold deals
  split
  · subst i; exact ⟨F.length, F.digests⟩
  · exact ⟨f.length, f.digests⟩
theorem mem_five {l : ℕ} (hl : l ∈ three) : l ∈ five := by fin_cases hl <;> decide
theorem facing_state (h : Seven R) (F : Tilted R out) {l : ℕ} (hl : l ∈ three) :
    Facing R.O R.g (R.drawn l) (R.deal l) (kept R out) (state R out l) := by
  obtain ⟨m, p, -, n7⟩ := h.honest (mem_five hl)
  obtain ⟨m7, p7⟩ := h.mem (l := 7) (by omega) (by omega)
  have sub : ∀ i ∈ six, i ∈ R.S ∧ i ≠ 7 := fun i hi => by rw [h.all]; fin_cases hi <;> decide
  have l6 : l ∈ six := by fin_cases hl <;> decide
  have a := take_fold h.toDeals h.invites (values h.toFair) m six [l] (fun i hi => (sub i hi).1) List.mem_cons_self
  rw [taken_ext (T := [l] ++ six) (T' := six) fun j => by rw [List.mem_append, List.mem_singleton]; exact ⟨fun d => d.elim (· ▸ l6) id, .inr⟩,
    ← foldlM_congr (f := fun (x : Dealt) i => Prod.snd <$> x.take R.O R.g i (kept R out).fronts[i - 1]! (R.parcel i l))
      fun i hi x => by rw [(fronts_at h F (sub i hi).1).1, deals, if_neg (sub i hi).2]; rfl] at a
  have f := facing_fold (facing_kept h (mem_five hl)) a
  have I := inv h.ok h.std.lengths f
  have fr : (kept R out).fronts[7 - 1]! = out.front := (fronts_at h F m7).1
  obtain ⟨p1, p2, p3⟩ := F.passes l hl
  have t := (I.takes p7 (pc := out.parcels[l - 1]!)).2 ⟨(on_at (fun _ => 0) 1 p7).trans (if_neg (by decide)), p7, p, n7.symm,
    fr.trans_ne (List.ne_nil_of_length_pos (by rw [F.length, Shape.frontLen]; omega)), I.seat.joined, I.seat.shape ▸ p1, by
      rw [fr, I.seat.keys, show cut (R.drawn l).joined.keys _ 64 = _ from (keys_eq l).2 7 p7 n7.symm]; exact p2⟩
  have e := Dealings.take_good I.on p7 t (fr ▸ p3)
  refine .takes 7 _ f (e.trans (congrArg (fun z => Except.ok (0, z)) ?_))
  have fl : (six ++ [7]).filter (· ≠ l) = six.filter (· ≠ l) ++ [7] := by
    rw [List.filter_append, List.filter_cons_of_pos (a := 7) (by simpa using n7.symm)]; rfl
  have hi : (R.high 7 l).map (· + tilt R l) = highs R 7 l := by
    obtain ⟨t1, t2, -⟩ := tilt_facts h
    fin_cases hl <;> simp [highs, t1, t2]
  have h6 : R.on six (highs R · l) [] = R.on six (R.high · l) [] := on_congr [] fun i hi => if_neg fun c => (sub i hi).2 c.1
  have d6 : R.on six (digs R out) (zeros 64) = R.on six R.digest (zeros 64) := on_congr _ fun i hi => by
    rw [digs, deals, if_neg (sub i hi).2, show (R.deal i).front = R.front i from rfl,
      (front_facts h.toDeals h.invites (values h.toFair) (sub i hi).1).header]; rfl
  simp only [state, store, Run.held, Run.taken, Run.heldOn, Run.linksOn, h.all, show [1, 2, 3, 4, 5, 6, 7] = six ++ [7] from rfl, fl,
    ← on_set _ _ p7, h6, d6, hi, fr, F.digests]
  rfl
theorem count_all (h : Seven R) (F : Tilted R out) : (kept R out).count R.O R.g R.salt = .ok (tally R out, R.dealReq) := by
  have P : (R.g.s.parties.filter fun i => decide ((kept R out).fronts[i - 1]! ≠ [])) = R.S := filter_eq h.rising fun i hi => by
    have m : i ∈ R.S := by rwa [h.all, ← h.parties]
    obtain ⟨a, -, b, -⟩ := fronts_at h F m
    exact iff_of_true (decide_eq_true (a.trans_ne (List.ne_nil_of_length_pos (by rw [b, Shape.frontLen]; omega)))) m
  unfold Checking.count
  dsimp only
  rw [P, if_neg (not_lt.2 h.quorum), show (kept R out).shape = R.sh by rw [kept_eq h F]; rfl, show (kept R out).sid = R.sid by rw [kept_eq h F]; rfl,
    List.flatMap_congr (g := digs R out) fun i hi => by rw [(fronts_at h F hi).1]; rfl]
  rfl
theorem lots_all (h : Seven R) {i : ℕ} (hi : i ∈ R.S) : (tally R out).sorted[i - 1]! = sort R.O R.g R.sh (mark R out) i :=
  Laying.sortAll_get _ (fun _ => rising_mem h.rising) hi
theorem sends (h : Seven R) {l : ℕ} (hl : l ∈ three) :
    Sends R.O R.g (state R out l) R.dealReq (R.on voices (replied R out) []) (after R out l) := by
  obtain ⟨m, p, -⟩ := h.honest (mem_five hl)
  have full : ¬ ∃ i ∈ R.S, (store R out l).low[i - 1]! = [] := fun ⟨i, hi, e⟩ => by
    have := ((values h.toFair).curve i).1 l
    rw [← on_mem h.rising (R.low · l) [] hi, show (R.on R.S (R.low · l) [])[i - 1]! = [] from e, List.length_nil, Shape.low] at this
    omega
  have e₁ : (state R out l).check.1.echo R.O R.g R.dealReq = .ok (echo R out l, (R.links l).echo R.O (mark R out)) := by
    show Prepare.Checked.echo R.O R.g ⟨R.session l, store R out l⟩ _ = _
    unfold Prepare.Checked.echo
    dsimp only
    rw [show (R.session l).on R.g = .ok () from if_pos rfl]
    dsimp only [bind, Except.bind]
    rw [show numbers (R.dealReq.drop 32) = R.S by rw [Run.dealReq, List.drop_left' h.salt, h.all]; rfl,
      if_neg (by rw [Run.dealReq, List.length_append, h.salt]; omega),
      if_neg (not_or.2 ⟨not_lt.2 h.quorum, not_or.2 ⟨not_not.2 h.rising, full⟩⟩),
      List.flatMap_congr (f := fun i => (store R out l).headers[i - 1]!) (g := digs R out) fun i hi => on_mem h.rising (digs R out) (zeros 64) hi]
    rfl
  have e : ∀ i ∈ R.S, (store R out l).low[i - 1]! = R.low i l ∧ (store R out l).high[i - 1]! = highs R i l ∧ _ := fun i hi =>
    ⟨on_mem h.rising (R.low · l) _ hi, on_mem h.rising (highs R · l) _ hi, lots_all (out := out) h hi⟩
  have on : (echo R out l).session.on R.g = .ok () := if_pos rfl
  have hold : (echo R out l).held.links.hold R.O R.g (echo R out l).deal (R.tags (mark R out) l) = .ok () := (greets h.toFair).hold _ l m
  obtain ⟨cols, e₂⟩ : ∃ cols, (echo R out l).spares R.O R.g (R.tags (mark R out) l) = .ok (after R out l, replied R out l, cols) := by
    simp only [DealEchoed.spares, on, hold, bind, Except.bind, pure, Except.pure, replied]
    refine ⟨_, congrArg (fun v => Except.ok (_, pack v, _)) (congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => ?_)
      (List.flatMap_congr fun i hi => ?_))⟩ <;> simp only [tally] at e <;> simp only [echo, Run.session, e i hi] <;> rfl
  exact ⟨_, _, _, _, cols, e₁, e₂, (on_at _ _ p).trans (if_pos (by fin_cases hl <;> decide))⟩
theorem seeds_on (h : Seven R) (i : ℕ) : Curve R.g.s.f R.sh.opened (seedsAt R out i) := by
  have V := values h.toFair
  have ok := sort_ok (O := R.O) h.fits h.ok (mark R out) i
  obtain ⟨r1, r2, r3, -⟩ := spare_room ok
  have a := Curve.flatMap (L := spared R out i) (r := fun a l => cut (R.low i l) (17 * a) 17) fun a ha => (V.curve i).cut (r1 a ha)
  have b := Curve.flatMap (L := (spared R out i).take (R.sh.keys * R.sh.spareKeys))
    (r := fun a l => cut (R.low i l) (R.sh.openingsAt R.g + 17 * a) 17) fun a ha => (V.curve i).cut (r2 a ha)
  have c := a.append b
  rw [spared, r3, ok.2.1, ← Nat.mul_add] at c
  have e : seedsAt R out i = _ := funext fun l => by simp only [seedsAt, seedsOf, cut_drop]; rfl
  exact e ▸ c
theorem voices_rise (h : Seven R) : R.g.s.Rising voices := by rw [h.n]; unfold Setting.Rising Refine.Nilas.Rising; decide
theorem opens_all (h : Seven R) (F : Tilted R out) :
    Blame.Opens R.O R.g (kept R out) R.dealReq (R.on voices (replied R out) []) (judged R out) := by
  let R' : Run := { R with S := voices, count := 3 }
  have fair : R'.Fair := h.fewer (voices_rise h) (by decide)
  have c := Curve.flatMap (L := R.S) (r := fun i l => seedsAt R out i l) fun i _ => seeds_on h i
  have v : vectors R.g (R.on voices (replied R out) []) (R.sh.opened * R.S.length + 2 * R.S.length) = _ :=
    vectors_all fair (fun l => R.S.flatMap (seedsAt R out · l) ++ R.S.flatMap (sumsAt R out · l)) _ (by rw [h.all]; simp) fun l => by
      rw [List.length_append, c.1, length_flatMap (f := (sumsAt R out · l)) (m := 2) fun _ _ => spot_len ..]
  have r := robust_all fair _ _ (coins R.O [] (2 * (R.sh.opened * R.S.length))) c (valsG_length ..)
  refine ⟨R.salt, _, [], judged R out, [], h.salt, count_all h F, ?_, rfl⟩
  simp only [Counted.spares, show (tally R out).dealt.shape = R.sh by rw [tally, kept_eq h F]; rfl, show (tally R out).dealers = R.S from rfl, v,
    List.map_map, Function.comp_def, List.take_left' (c.1 _), List.drop_left' (c.1 _)]
  rw [show Refine.RangeKeys.Spec.robust R'.S (R'.S.map fun l => R.S.flatMap (seedsAt R out · l)) R.g.s.f _ = _ from r]
  rfl
theorem judged_ok (h : Seven R) (F : Tilted R out) : (judged R out).Ok R.g := by
  have sh : (judged R out).counted.dealt.shape = R.sh := by rw [judged, tally, kept_eq h F]; rfl
  refine ⟨⟨(inv h.ok h.std.lengths (facing_state h F (l := 1) (by decide))).ok, h.rising, h.quorum, fun i hi => ?_,
    by simp [judged, tally, sortAll, parties_length], fun i hi => ?_⟩, ?_, voices_rise h, List.length_map _, fun r hr => ?_⟩
  · obtain ⟨a, -, b, -⟩ := fronts_at h F hi
    exact a.trans_ne (List.ne_nil_of_length_pos (by rw [b, Shape.frontLen]; omega))
  · rw [show (judged R out).counted.sorted[i - 1]! = _ from lots_all h hi, sh]
    exact sort_ok h.fits h.ok ..
  · rw [sh]
    exact length_flatMap fun i _ => (seeds_on h i).1 0
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    exact length_flatMap fun _ _ => spot_len ..

end Refine.Freshet.Prepare.Caught
