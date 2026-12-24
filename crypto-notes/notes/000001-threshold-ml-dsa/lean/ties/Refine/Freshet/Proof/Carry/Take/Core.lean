import Refine.Freshet.Proof.Carry.Rel
import Refine.Freshet.Proof.Carry.Oracles
import Refine.Freshet.Proof.Carry.Take.Model
import Refine.Freshet.Proof.Bridge.Passes
/-! # Taking a dealing, on the specification -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
namespace Take
open Oracle
open Refine.RangeKeys (list_ext! get_set! take_get! drop_get!)
open Refine.RangeKeys.Bridge (blend_length ofFn_get bind_ok)

/-- The test that comes before the points. -/
def Opens (O : Oracles) (g : Group) (x : Dealt) (i : ℕ) (front pc : Bytes) : Prop :=
  x.verdicts[i - 1]! = 1 ∧ front.length = x.session.shape.frontLen g ∧ pc.length = x.session.shape.parcelLen g i x.session.me ∧
    Named O front x.session.me (cut x.keys (64 * (i - 1)) 64) pc ∧ Sealed O g x.session.sid i x.lives[i - 1]! front
omit [Lock] in
theorem opens_congr {O O' : Oracles} {S} (h : Agree O O' S)
    (hS : ["freshet/parcel", "freshet/digests", "freshet/ek", "freshet/header"] ⊆ S := by decide) : Opens O = Opens O' := by
  unfold Opens Named
  rw [(h.mono hS).sealed, (h.mono hS).parcelDig]
/-- What a party holds after a good verdict on the dealer at place j. -/
def keeps (h : Held) (j : ℕ) (digests hd : Bytes) (r : Received) : Held :=
  { h with
    low := h.low.set j r.low, high := h.high.set j r.high, digests := h.digests.set j digests
    headers := h.headers.set j hd, sieves := h.sieves.set j r.sieve
    links := { h.links with back := h.links.back.set j r.link, heard := h.links.heard.set j true } }
/-- The state after a good verdict, and after a complaint. -/
def good (x : Dealt) (j : ℕ) (digests hd : Bytes) (r : Received) : Dealt :=
  { x with verdicts := x.verdicts.set j 0, held := keeps x.held j digests hd r }
def bad (x : Dealt) (j : ℕ) (pc : Bytes) : Dealt := { x with verdicts := x.verdicts.set j 2, complaints := x.complaints.set j pc }
omit [Lock] in
theorem take_eq (O : Oracles) {g : Group} {x : Dealt} (hon : x.session.group = g.mark) (i : ℕ) (front pc : Bytes) :
    x.take O g i front pc = if i ∉ g.s.parties then .error .Malformed else .ok (if Opens O g x i front pc then
      match receive O g x.session.shape x.session.sid i x.session.me (front.take g.headerLen) pc x.seeds[i - 1]! with
      | .ok r => (0, good x (i - 1) (front.drop (g.headerLen + 7219)) (headerDig O x.session.sid i (front.take g.headerLen)) r)
      | .error _ => (2, bad x (i - 1) pc) else (x.verdicts[i - 1]!.val, x)) := by
  rw [Dealt.take, Session.on, if_pos hon]
  simp only [Bind.bind, Except.bind]
  split
  · rfl
  · by_cases c : Opens O g x i front pc
    · rw [if_pos c, if_neg (not_not.2 (by exact c))]; split <;> rename_i e <;> rw [e] <;> rfl
    · rw [if_neg c, if_pos (by exact c)]; rfl

/-! ## A corrupt dealer -/
omit [Lock] in
theorem readVals_length {x : Bytes} {n : ℕ} {v : Vals} (h : readVals x n = .ok v) : v.length = n := by
  unfold readVals unpack at h
  split at h <;> cases h
  simp
variable {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {j l : Party Y}
/-- If the code's test passes under the weights w, so does the model's, on the holding that the parcel gives. -/
theorem corrupt_passes (ok : Y.Ok) (hg : g.s = Y.s) {sh : Shape} (hs : Sizes Y g sh) {O : Oracles} {w : Dealing.Weights Y.G}
    {sid front pc seed : Bytes} {r : Received} (A : Agree O Y.O ["freshet/stream"])
    (W : ∀ x, Reads O "freshet/weights" x ([], weightVals w))
    (e : receive O g sh sid (j + 1) (l + 1) (front.take g.headerLen) pc seed = .ok r) : let h := parcelHolding g sid j l pc seed
    r.low = lowOf h.1 h.2 ∧ r.high = highOf h.1 h.2 ∧ Dealing.Passes w (scoresIn g (j + 1) front) h.1 h.2 l ∧
      pair sid (j + 1) (l + 1) <+: r.link ∧ pair sid (j + 1) (l + 1) <+: r.sieve := by
  intro h
  obtain ⟨v, hv, e⟩ := bind_ok e
  have all : ∃ all, all = parcelPoints (Y := Y) Y.O g sid (j + 1) (l + 1) pc seed ∧ all.length = Y.shape.low g + Y.shape.high g ∧
      let w := testWeights O g sh sid (j + 1) ((front.take g.headerLen).take g.scoresAt)
      maskedScores (all.take (sh.low g)) 128 16 w.1 ++ maskedScores (all.drop (sh.low g)) g.s.width 10 w.2 =
        claimed (v.take (16 * (g.s.f + 1))) (g.lowBase (j + 1)) 16 (l + 1) ++ claimed (v.drop (16 * (g.s.f + 1))) (g.highBase (j + 1)) 10 (l + 1) ∧
      r.low = all.take (sh.low g) ∧ r.high = all.drop (sh.low g) ∧ pair sid (j + 1) (l + 1) <+: r.link ∧
        pair sid (j + 1) (l + 1) <+: r.sieve := by
    rw [parcelPoints, ← A.stream, ← A.rest.decaps, ← hs.low, ← hs.high]
    dsimp only at e ⊢
    split at e
    · rename_i c
      rw [if_pos c]
      obtain ⟨_, ⟨⟩, e⟩ := bind_ok e
      split at e <;> cases e
      exact ⟨_, rfl, Sharing.stream_length .., ‹_ ∧ _›.1, rfl, rfl, List.prefix_append .., List.prefix_append ..⟩
    · rename_i c
      rw [if_neg c]
      obtain ⟨all, ha, e⟩ := bind_ok e
      cases hu : readVals (pc.drop 1568) (sh.low g + sh.high g) with
      | error _ => rw [hu] at ha; cases ha
      | ok u =>
        rw [hu] at ha; cases ha
        split at e <;> cases e
        refine ⟨addVals _ u, rfl, ?_, ‹_ ∧ _›.1, rfl, rfl, List.prefix_append .., List.prefix_append ..⟩
        rw [addVals, List.length_zipWith, Sharing.stream_length, readVals_length hu, min_self]
  obtain ⟨all, ea, len, test, lo, hi, pre⟩ := all
  rw [hs.low] at test lo hi
  obtain ⟨e1, e2⟩ := rows_holdingFrom ok hg (low := all.take (Y.shape.low g)) (high := all.drop (Y.shape.low g))
    (by rw [List.length_take, len]; omega) (by rw [List.length_drop, len]; omega) pc
  have eh : h = holdingFrom Y (all.take (Y.shape.low g)) (all.drop (Y.shape.low g)) pc := by rw [ea]; rfl
  rw [← eh] at e1 e2
  refine ⟨lo.trans e1.symm, hi.trans e2.symm, ⟨scoresIn_onPolys ok hg j front, ?_⟩, pre⟩
  obtain ⟨s1, s2⟩ := (scores_read ok hg hs (W _)).2 h.1 h.2
  rw [← e1, ← e2, s1, s2] at test
  obtain ⟨t1, t2⟩ := List.append_inj test (by rw [List.length_ofFn, claimed, blend_length])
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · simp only [scoresIn, hv, Except.toOption, Option.getD_some, ← t1, ofFn_get]
  · simp only [scoresIn, hv, Except.toOption, Option.getD_some, ← t2, ofFn_get]
omit [Lock] in
theorem fix_get (n : ℕ) (x : Bytes) (i : Fin n) : fix n x i = x[i.val]! := by
  rw [fix, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
/-- The digests of key lots give back their string. -/
theorem digests_flat {x : Bytes} (h : x.length = 64 * Y.shape.keyLots) :
    x = ((List.ofFn fun b : Lot Y => List.ofFn (digestsIn x b)).take Y.shape.keyLots).flatten := by
  have le : Y.shape.keyLots ≤ Y.lots := by unfold Setting.lots Shape.lots; omega
  have e : (List.ofFn fun b : Lot Y => List.ofFn (digestsIn x b)).take Y.shape.keyLots =
      List.ofFn fun b : Fin Y.shape.keyLots => List.ofFn (fix 64 (x.drop (64 * b.val))) :=
    List.ext_getElem (by simp [le]) fun i h₁ h₂ => by
      have : i < Y.shape.keyLots := by simpa using h₂
      simp only [List.getElem_take, List.getElem_ofFn, digestsIn, if_pos this]
  rw [e]
  refine list_ext! (by rw [Refine.RangeKeys.Bridge.flatten_length _ fun _ => List.length_ofFn, h]) fun i hi => ?_
  have := Refine.RangeKeys.Bridge.flatten_get (fun b : Fin Y.shape.keyLots => List.ofFn (fix 64 (x.drop (64 * b.val))))
    (fun _ => List.length_ofFn) ⟨i / 64, by omega⟩ (Nat.mod_lt i (by decide : 0 < 64))
  rw [Nat.div_add_mod] at this
  rw [this, ofFn_get _ ⟨i % 64, Nat.mod_lt i (by decide)⟩, fix_get, drop_get!, Nat.div_add_mod]
omit [Lock] in
theorem fix_cut {x : Bytes} {n : ℕ} {d : Dig} (h : cut x n 64 = .ofFn d) : fix 64 (x.drop n) = d := funext fun i => by
  rw [← ofFn_get d i, ← h, cut, take_get! _ _ _ i.isLt, fix_get]

/-! ## What the party holds -/
/-- The notes after a good verdict. -/
def notesAfter (g : Group) (n : Notes Y) (j : Party Y) (y : Got Y) (front : Bytes) : Notes Y :=
  { n with got := update n.got j (some y), hashed := frontStrings g n.sid (j + 1) front ++ n.hashed }
theorem held_took {N : Party Y → Notes Y} {p : Dealing.Process Y.G} {z x : Held} (H : HeldRel T a g κ l N p z x) (hg : g.s = Y.s) {s : Session}
    (ok : x.Ok g s) (hj : j ≠ l) {y : Got Y} {front : Bytes} {h mk} {r r' : Received} (low : r.low = lowOf h mk) (high : r.high = highOf h mk)
    (dig : front.drop (g.headerLen + 7219) = ((List.ofFn fun b => List.ofFn (y.2 b)).take Y.shape.keyLots).flatten)
    (sealed : front.take 64 = digestsDig Y.O (front.drop (g.headerLen + 7219))) (len : g.headerLen ≤ front.length)
    (pre : pair (N l).sid (j + 1) (l + 1) <+: r.link ∧ pair (N l).sid (j + 1) (l + 1) <+: r.sieve) (same : r'.link = r.link ∧ r'.sieve = r.sieve)
    (kind : if j ∈ Y.C then y = ((T (headerPoint g κ j front), scoresIn g (j + 1) front), digestsIn (front.drop (g.headerLen + 7219))) ∧
        r'.low = r.low ∧ r'.high = r.high
      else h = heldOf T κ j l ∧ mk = (coinsOf T κ j).maskAt l ∧ y = DealOut.got (outOf T a.2 κ j) ∧
        r'.low = .replicate (Y.shape.low g) 0 ∧ r'.high = .replicate (Y.shape.high g) 0 ∧ ∃ e ∈ (N j).links l, e.sid = (N l).sid ∧
          r.sieve = sieve Y.O e.sid (j + 1) (l + 1) e.secret ∧ r.link = link Y.O e.sid (j + 1) (l + 1) e.secret) :
    let hd := headerDig Y.O (N l).sid (j + 1) (front.take g.headerLen); let D := front.drop (g.headerLen + 7219)
    HeldRel T a g κ l (update N l (notesAfter g (N l) j y front)) (gets p j y h) (keeps z j D hd r') (keeps x j D hd r) := by
  intro hd D
  obtain ⟨-, -, l3, l4, l5, ⟨-, -, l6, l7⟩, -⟩ := ok
  obtain ⟨z1, z2, x1, x2⟩ := H.sizes
  obtain ⟨e1, e2, e3, e4⟩ := H.same
  rw [hg] at l3 l4 l5 l6 l7
  have get {α : Type} [Inhabited α] {v : List α} (c : v.length = Y.s.n) (u : α) (i : Party Y) :
      (v.set j u)[i.val]! = if i = j then u else v[i.val]! := by
    rw [get_set! _ _ _ _ (by rw [c]; exact j.isLt)]; simp only [Fin.ext_iff]
  have links (i : Party Y) : (update N l (notesAfter g (N l) j y front) i).links = (N i).links := by
    by_cases c : i = l
    · subst c; rw [update_self]; rfl
    · rw [update_of_ne c]
  refine ⟨?_, ?_, H.rows, fun i hi => ?_, fun i u hu => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simp only [keeps, e1, e2, e3, e4, same, and_self]
  · simp only [keeps, List.length_set, z1, z2, x1, x2, and_self]
  · rw [update_self] at hi
    have c : i ≠ j := fun c => by subst c; simp [notesAfter] at hi
    simp only [keeps, gets, get z1, get z2, get x1, get x2, get l7, if_neg c, update_of_ne c]
    exact H.none i (by simpa only [notesAfter, update_of_ne c] using hi)
  · simp only [links, update_self, keeps, gets, get z1, get z2, get x1, get x2, get l3, get l4, get l5, get l6, get l7] at hu ⊢
    by_cases c : i = j
    · subst c
      obtain rfl : y = u := by simpa [notesAfter] using hu
      simp only [if_true, update_self]
      refine ⟨h, mk, rfl, low, high, dig, fun _ => trivial, ⟨front, List.subset_append_left .., rfl, sealed, len, fun c => ?_⟩, ?_⟩
      · rw [if_pos c] at kind; exact kind.1
      · split <;> rename_i c
        · rw [if_pos c] at kind; exact kind.2
        · rw [if_neg c] at kind
          obtain ⟨k1, k2, k3, k4, k5, e, he, k6, k7, k8⟩ := kind
          exact ⟨k1, k2, k3, k4, k5, e, he, k6, k7, fun _ => k8⟩
    · simp only [if_neg c, update_of_ne c]
      obtain ⟨h', m', k1, k2, k3, k4, k5, ⟨f, k6, k7⟩, k8⟩ := H.some i u (by simpa only [notesAfter, update_of_ne c] using hu)
      exact ⟨h', m', k1, k2, k3, k4, k5, ⟨f, List.subset_append_of_subset_right _ k6, k7⟩, k8⟩
  · rw [update_self]; exact H.out
  · simp only [update_self, keeps, get l6, get l7]
    by_cases c : i = j
    · subst c; simp only [if_true]; exact ⟨hj, pre.1⟩
    · simp only [if_neg c]; exact H.linked i
  · simp only [update_self, keeps, get l5, get l7]
    by_cases c : i = j
    · subst c; simp only [if_true]; exact fun _ => pre.2
    · simp only [if_neg c]; exact H.sieved i

end Take
end Refine.Freshet.Whole
