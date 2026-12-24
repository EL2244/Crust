import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Sharing
/-! # A step of the specification depends only on the labels that it calls -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList first)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
namespace Oracle
variable {O O' O'' : Oracles} {s : String} {x : Bytes} {y : Bytes × Vals} {S S' : List String} {g : Group}

/-- O answers the input x under the label s with the bytes and values y. -/
structure Reads (O : Oracles) (s : String) (x : Bytes) (y : Bytes × Vals) : Prop where
  (g : O.g (label s) x = (y.1[·]!)) (gq : O.gq (label s) x = (fix 64 y.1, fun i => y.2[i.val]!))
  (values : ∀ n, O.values (label s) x n = (y.2[·]!))
/-- Both give one answer to the input x under the label s. -/
structure SameAt (O O' : Oracles) (s : String) (x : Bytes) : Prop where
  (g : O.g (label s) x = O'.g (label s) x) (gq : O.gq (label s) x = O'.gq (label s) x)
  (values : ∀ n, O.values (label s) x n = O'.values (label s) x n)
/-- The functions that are no hashes are the same. -/
structure Rest (O O' : Oracles) : Prop where
  (keygen : O.keygen = O'.keygen) (sign : O.sign = O'.sign) (verify : O.verify = O'.verify) (kemKey : O.kemKey = O'.kemKey)
  (kemValid : O.kemValid = O'.kemValid) (encaps : O.encaps = O'.encaps) (decaps : O.decaps = O'.decaps) (score : O.score = O'.score)
/-- Both answer alike under the labels S. -/
structure Agree (O O' : Oracles) (S : List String) : Prop where
  (same : ∀ s ∈ S, ∀ x, SameAt O O' s x) (rest : Rest O O')

theorem Reads.bytes (h : Reads O s x y) {n : ℕ} (hn : y.1.length = n) : bytesG O s x n = y.1 := by
  rw [bytesG, h.g]; exact List.ext_getElem (by simp [first, hn]) fun i _ hi => by simp [first, hi]
theorem Reads.bytes_take (h : Reads O s x y) {n : ℕ} (hn : n ≤ y.1.length) : bytesG O s x n = y.1.take n := by
  rw [bytesG, h.g]
  exact List.ext_getElem (by simp [first, hn]) fun i hi _ => by
    have : i < y.1.length := by simp [first] at hi; omega
    simp [first, this]
theorem Reads.vals (h : Reads O s x y) (head : ℕ) {n : ℕ} (hn : y.2.length = n) : valsG O s x head n = y.2 := by
  rw [valsG, h.values]; exact List.ext_getElem (by simp [hn]) fun i _ hi => by simp [hi]
theorem Reads.same {y : Bytes × Vals} (h : Reads O s x y) (h' : Reads O' s x y) : SameAt O O' s x := ⟨h.g.trans h'.g.symm, h.gq.trans h'.gq.symm, fun n => (h.values n).trans (h'.values n).symm⟩
theorem SameAt.reads (h : SameAt O O' s x) (h' : Reads O' s x y) : Reads O s x y := ⟨h.g.trans h'.g, h.gq.trans h'.gq, fun n => (h.values n).trans (h'.values n)⟩
theorem SameAt.bytes (h : SameAt O O' s x) (n : ℕ) : bytesG O s x n = bytesG O' s x n := by rw [bytesG, h.g, bytesG]
theorem SameAt.vals (h : SameAt O O' s x) (head n : ℕ) : valsG O s x head n = valsG O' s x head n := by rw [valsG, h.values, valsG]
theorem SameAt.refl : SameAt O O s x := ⟨rfl, rfl, fun _ => rfl⟩
theorem SameAt.symm (h : SameAt O O' s x) : SameAt O' O s x := ⟨h.g.symm, h.gq.symm, fun n => (h.values n).symm⟩
theorem SameAt.trans (h : SameAt O O' s x) (h' : SameAt O' O'' s x) : SameAt O O'' s x := 
  ⟨h.g.trans h'.g, h.gq.trans h'.gq, fun n => (h.values n).trans (h'.values n)⟩
theorem Rest.refl : Rest O O := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Rest.symm (h : Rest O O') : Rest O' O := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm⟩
theorem Rest.trans (h : Rest O O') (h' : Rest O' O'') : Rest O O'' := 
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5, h.6.trans h'.6, h.7.trans h'.7, h.8.trans h'.8⟩
theorem Agree.refl : Agree O O S := ⟨fun _ _ _ => .refl, .refl⟩
theorem Agree.symm (h : Agree O O' S) : Agree O' O S := ⟨fun s c x => (h.same s c x).symm, h.rest.symm⟩
theorem Agree.trans (h : Agree O O' S) (h' : Agree O' O'' S) : Agree O O'' S := ⟨fun s c x => (h.same s c x).trans (h'.same s c x), h.rest.trans h'.rest⟩
theorem Agree.mono (h : Agree O O' S) (hS : S' ⊆ S := by decide) : Agree O O' S' := ⟨fun s c => h.same s (hS c), h.rest⟩
theorem Agree.append (h : Agree O O' S) (h' : Agree O O' S') : Agree O O' (S ++ S') := 
  ⟨fun s c => (List.mem_append.1 c).elim (h.same s) (h'.same s), h.rest⟩
theorem Agree.bytes (h : Agree O O' S) (s : String) (hs : s ∈ S := by decide) : bytesG O s = bytesG O' s := 
  funext₂ fun x n => (h.same s hs x).bytes n
theorem Agree.vals (h : Agree O O' S) (s : String) (hs : s ∈ S := by decide) : valsG O s = valsG O' s := 
  funext₃ fun x a n => (h.same s hs x).vals a n
theorem Agree.bits (h : Agree O O' S) (s : String) (hs : s ∈ S := by decide) : O.g (label s) = O'.g (label s) := funext fun x => (h.same s hs x).g
theorem Agree.gq (h : Agree O O' S) (s : String) (hs : s ∈ S := by decide) : O.gq (label s) = O'.gq (label s) := funext fun x => (h.same s hs x).gq

/-! ## Parts -/
theorem Rest.signed (h : Rest O O') : Members.Signed O = Members.Signed O' := by delta Members.Signed; rw [h.verify]
theorem Rest.oneTime (h : Rest O O') : oneTime O = oneTime O' := by delta Prepare.oneTime; rw [h.keygen]
theorem Rest.checkCard (h : Rest O O') : checkCard O = checkCard O' := by delta Spec.checkCard Members.Check; rw [h.signed]
theorem Agree.newMembers (h : Agree O O' S) (hS : ["freshet/members"] ⊆ S := by decide) : newMembers O = newMembers O' := by
  have h := h.mono hS; delta Spec.newMembers; rw [h.bytes "freshet/members"]
theorem Agree.keyDig (h : Agree O O' S) (hS : ["freshet/ek"] ⊆ S := by decide) : keyDig O = keyDig O' := by
  have h := h.mono hS; delta Prepare.keyDig; rw [h.bytes "freshet/ek"]
theorem Agree.link (h : Agree O O' S) (hS : ["freshet/link"] ⊆ S := by decide) : link O = link O' := by
  have h := h.mono hS; delta Prepare.link; rw [h.bytes "freshet/link"]
theorem Agree.sieve (h : Agree O O' S) (hS : ["freshet/sieve"] ⊆ S := by decide) : sieve O = sieve O' := by
  have h := h.mono hS; delta Prepare.sieve; rw [h.bytes "freshet/sieve"]
theorem Agree.echoTag (h : Agree O O' S) (hS : ["freshet/echo"] ⊆ S := by decide) : echoTag O = echoTag O' := by
  have h := h.mono hS; delta Prepare.echoTag; rw [h.bytes "freshet/echo"]
theorem Agree.stamp (h : Agree O O' S) (hS : ["freshet/stamp"] ⊆ S := by decide) : stamp O = stamp O' := by
  have h := h.mono hS; delta Prepare.stamp; rw [h.bytes "freshet/stamp"]
theorem Agree.root (h : Agree O O' S) (hS : ["freshet/root"] ⊆ S := by decide) : root O = root O' := by
  have h := h.mono hS; delta Prepare.root; rw [h.bytes "freshet/root"]
theorem Agree.headerDig (h : Agree O O' S) (hS : ["freshet/header"] ⊆ S := by decide) : headerDig O = headerDig O' := by
  have h := h.mono hS; delta Prepare.headerDig; rw [h.bytes "freshet/header"]
theorem Agree.digestsDig (h : Agree O O' S) (hS : ["freshet/digests"] ⊆ S := by decide) : digestsDig O = digestsDig O' := by
  have h := h.mono hS; delta Prepare.digestsDig; rw [h.bytes "freshet/digests"]
theorem Agree.backDig (h : Agree O O' S) (hS : ["freshet/back"] ⊆ S := by decide) : backDig O = backDig O' := by
  have h := h.mono hS; delta Prepare.backDig; rw [h.bytes "freshet/back"]
theorem Agree.parcelDig (h : Agree O O' S) (hS : ["freshet/parcel"] ⊆ S := by decide) : parcelDig O = parcelDig O' := by
  have h := h.mono hS; delta Prepare.parcelDig; rw [h.bytes "freshet/parcel"]
theorem Agree.dealDig (h : Agree O O' S) (hS : ["freshet/deal"] ⊆ S := by decide) : dealDig O = dealDig O' := by
  have h := h.mono hS; delta Prepare.dealDig; rw [h.bytes "freshet/deal"]
theorem Agree.planDig (h : Agree O O' S) (hS : ["freshet/plan"] ⊆ S := by decide) : planDig O = planDig O' := by
  have h := h.mono hS; delta Prepare.planDig; rw [h.bytes "freshet/plan"]
theorem Agree.onceSeed (h : Agree O O' S) (hS : ["freshet/once"] ⊆ S := by decide) : onceSeed O = onceSeed O' := by
  have h := h.mono hS; delta Prepare.onceSeed; rw [h.bytes "freshet/once"]
theorem Agree.stream (h : Agree O O' S) (hS : ["freshet/stream"] ⊆ S := by decide) : stream O = stream O' := by
  have h := h.mono hS; delta Prepare.stream; rw [h.vals "freshet/stream"]
theorem Agree.columnPad (h : Agree O O' S) (hS : ["freshet/column"] ⊆ S := by decide) : columnPad O = columnPad O' := by
  have h := h.mono hS; delta Prepare.columnPad; rw [h.vals "freshet/column"]
theorem Agree.coins (h : Agree O O' S) (hS : ["freshet/coins"] ⊆ S := by decide) : coins O = coins O' := by
  have h := h.mono hS; delta Prepare.coins; rw [h.vals "freshet/coins"]
theorem Agree.spin (h : Agree O O' S) (hS : ["freshet/spins"] ⊆ S := by decide) : spin O = spin O' := by
  have h := h.mono hS; delta Prepare.spin; rw [h.bits "freshet/spins"]
theorem Agree.sort (h : Agree O O' S) (hS : ["freshet/spares"] ⊆ S := by decide) : Prepare.sort O = Prepare.sort O' := by
  have h := h.mono hS; delta Prepare.sort; rw [h.vals "freshet/spares"]
theorem Agree.sortAll (h : Agree O O' S) (hS : ["freshet/spares"] ⊆ S := by decide) : sortAll O = sortAll O' := by
  have h := h.mono hS; delta Prepare.sortAll; rw [h.sort]
theorem Agree.spotSums (h : Agree O O' S) (hS : ["freshet/spot"] ⊆ S := by decide) : spotSums O = spotSums O' := by
  have h := h.mono hS; delta Prepare.spotSums; rw [h.vals "freshet/spot"]
theorem Agree.testWeights (h : Agree O O' S) (hS : ["freshet/weights"] ⊆ S := by decide) : testWeights O = testWeights O' := by
  have h := h.mono hS; delta Prepare.testWeights; rw [h.vals "freshet/weights"]
theorem Agree.salted (h : Agree O O' S) (hS : ["freshet/grain"] ⊆ S := by decide) : salted O = salted O' := by
  have h := h.mono hS; delta Prepare.salted; rw [h.bytes "freshet/grain"]
theorem Agree.leaves (h : Agree O O' S) (hS : ["freshet/grain", "freshet/leaf"] ⊆ S := by decide) : leaves O = leaves O' := by
  have h := h.mono hS; delta Prepare.leaves Prepare.leaf; rw [h.salted, h.bytes "freshet/leaf"]
theorem Agree.commit (h : Agree O O' S) (hS : ["freshet/commit"] ⊆ S := by decide) : commit O = commit O' := by
  have h := h.mono hS; delta Prepare.commit; rw [h.gq "freshet/commit"]
theorem Agree.sealed (h : Agree O O' S) (hS : ["freshet/digests", "freshet/ek", "freshet/header"] ⊆ S := by decide) : Sealed O = Sealed O' := by
  have h := h.mono hS; delta Prepare.Sealed; rw [h.digestsDig, h.keyDig, h.headerDig, h.rest.verify]
theorem Agree.linksEcho (h : Agree O O' S) (hS : ["freshet/echo"] ⊆ S := by decide) : Links.echo O = Links.echo O' := by
  have h := h.mono hS; delta Links.echo; rw [h.echoTag]
theorem Agree.hold (h : Agree O O' S) (hS : ["freshet/echo"] ⊆ S := by decide) : Links.hold O = Links.hold O' := by
  have h := h.mono hS; delta Links.hold; rw [h.echoTag]
theorem Agree.admit (h : Agree O O' S) (hS : ["freshet/ek", "freshet/join"] ⊆ S := by decide) : Joined.admit O = Joined.admit O' := by
  have h := h.mono hS; delta Joined.admit joinBody; rw [h.keyDig, h.rest.signed, h.bytes "freshet/join"]
theorem Agree.sealAll (h : Agree O O' S) (hS : ["freshet/ek"] ⊆ S := by decide) : sealAll O = sealAll O' := by
  have h := h.mono hS; delta Prepare.sealAll; rw [h.keyDig, h.rest.encaps]
theorem Agree.receive (h : Agree O O' S) (hS : ["freshet/stream", "freshet/weights", "freshet/root", "freshet/grain", "freshet/leaf",
    "freshet/sieve", "freshet/link"] ⊆ S := by decide) : receive O = receive O' := by
  have h := h.mono hS; delta Prepare.receive; rw [h.stream, h.testWeights, h.root, h.leaves, h.sieve, h.link, h.rest.decaps]
theorem Agree.readTable (h : Agree O O' S) (hS : ["freshet/table"] ⊆ S := by decide) : readTable O = readTable O' := by
  have h := h.mono hS; delta Spec.readTable; rw [h.bytes "freshet/table"]
/-- The reader of a table calls its oracle for the digest alone. -/
theorem readTable_tab (O O' : Oracles) (s : Spec.Setting) (x : Bytes) :
    readTable O s x = (fun τ => { τ with tab := bytesG O "freshet/table" (le 1 s.n ++ x) 64 }) <$> readTable O' s x := by
  unfold readTable
  cases readTerms s x 64 with
  | error e => rfl
  | ok y => simp only [Bind.bind, Except.bind]; split_ifs <;> rfl
/-- The keys of a plan read the commitments at the openings that fit alone. -/
theorem planKeys_congr (π : Plan) (sid : Bytes) (sorted : List Sorted) (digests : List Bytes) (ops : Bytes)
    (h : ∀ e < π.sums.length * π.makers.length, SeedsFit (cut ops (51 * e) 51) → let i := π.makers[e % π.makers.length]!
      commit O sid i sorted[i - 1]!.keys[e / π.makers.length]! (cut ops (51 * e) 51) =
        commit O' sid i sorted[i - 1]!.keys[e / π.makers.length]! (cut ops (51 * e) 51)) :
    π.keys O g sid sorted digests ops = π.keys O' g sid sorted digests ops := by
  unfold Plan.keys
  dsimp only
  rw [List.filter_congr (q := fun e => ¬ (SeedsFit (cut ops (51 * e) 51) ∧ cut digests[π.makers[e % π.makers.length]! - 1]!
    (64 * sorted[π.makers[e % π.makers.length]! - 1]!.keys[e / π.makers.length]!) 64 = (commit O' sid π.makers[e % π.makers.length]!
      sorted[π.makers[e % π.makers.length]! - 1]!.keys[e / π.makers.length]! (cut ops (51 * e) 51)).1)) fun e he => by
    by_cases c : SeedsFit (cut ops (51 * e) 51)
    · simp only [h e (List.mem_range.1 he) c]
    · simp only [c, false_and]]
  generalize c : List.getLast? _ = o
  cases o
  swap
  · rfl
  · rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at c
    refine congrArg _ (List.flatMap_congr fun k hk => congrArg (fun v => (PK.of g.a (_ - v)).encode) (Finset.sum_congr rfl fun j hj => ?_))
    have hk := List.mem_range.1 hk; have hj := Finset.mem_range.1 hj
    have lt : k * π.makers.length + j < π.sums.length * π.makers.length := by
      have := Nat.mul_le_mul_right π.makers.length (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; omega
    have := c _ (List.mem_range.2 lt)
    rw [h _ lt (by simp only [decide_eq_true_eq, not_not] at this; exact this.1)]
theorem sift_subset (S : List ℕ) (y : ℕ → Fq) : sift g S y ⊆ S := by
  unfold sift; dsimp only; split
  · exact List.filter_subset_self _
  · exact List.nil_subset _
theorem sift_congr {S : List ℕ} {y y' : ℕ → Fq} (h : ∀ l ∈ S, y l = y' l) : sift g S y = sift g S y' := by
  unfold sift
  dsimp only
  rw [List.map_congr_left h, List.map_congr_left (f := fun l => y l - _) (g := fun l => y' l -
    inner (lagrange (points (S.take (g.s.f + 1))) l) (S.map y')) fun l hl => by rw [h l hl]]
  cases nearest S _ g.s.f
  · rfl
  · exact List.filter_congr fun l hl => by simp only [h l hl]
/-- The senders that pass one fold. -/
def refold (g : Group) (sent : ℕ → Vals) (w : Vals) (S : List ℕ) : List ℕ :=
  if 2 * g.s.f < S.length then sift g S fun l => inner (sent l) w else S
/-- The rows that the values sent by the parties give under the weights w. -/
def decodeFrom (g : Group) (sent : ℕ → Vals) (w : Vals) (len : ℕ) : Except Spec.Abort (List Vals) :=
  let S := refold g sent (w.drop (len * 1)) (refold g sent (w.drop (len * 0)) (g.s.parties.filter (sent · ≠ [])))
  if S.length ≤ 2 * g.s.f then .error .Columns else .ok (coefficients ((S.take (g.s.f + 1)).map sent) (points (S.take (g.s.f + 1))) 0 len)
theorem refold_subset (u : ℕ → Vals) (w : Vals) (S : List ℕ) : refold g u w S ⊆ S := by
  unfold refold; split
  exacts [sift_subset _ _, List.Subset.refl _]
theorem refold_congr {u u' : ℕ → Vals} {S : List ℕ} (h : ∀ l ∈ S, u l = u' l) (w : Vals) : refold g u w S = refold g u' w S := by
  unfold refold; rw [sift_congr fun l hl => by rw [h l hl]]
theorem decodeRows_eq (z : Prepare.Opened) (columns : List Bytes) (seed : Bytes) : z.decodeRows O g columns seed =
    decodeFrom g (fun l => if l = z.session.me then z.rows[0]! else if l ≤ columns.length ∧ z.links.heard[l - 1]! = true then
      z.uncover O l columns[l - 1]! else []) (coins O seed (2 * (36 * z.session.shape.views))) (36 * z.session.shape.views) := rfl
theorem decodeFrom_congr {u u' : ℕ → Vals} (h : ∀ l ∈ g.s.parties, u l = u' l) (w : Vals) (len : ℕ) :
    decodeFrom g u w len = decodeFrom g u' w len := by
  have s0 : g.s.parties.filter (u · ≠ []) ⊆ g.s.parties := List.filter_subset_self _
  have s1 := List.Subset.trans (refold_subset (g := g) u (w.drop (len * 0)) _) s0
  have s2 := List.Subset.trans (refold_subset (g := g) u (w.drop (len * 1)) _) s1
  unfold decodeFrom
  dsimp only
  rw [List.filter_congr (p := (u' · ≠ [])) (q := (u · ≠ [])) fun l hl => by simp only [h l hl], ← refold_congr fun l hl => h l (s0 hl),
    ← refold_congr fun l hl => h l (s1 hl), List.map_congr_left fun l hl => h l (s2 (List.take_subset _ _ hl))]
/-- The rows of a party outside the base read the pads under the keys of the links that it heard. -/
theorem decodeRows_congr (h : Agree O O' ["freshet/stamp", "freshet/coins"]) (z : Prepare.Opened)
    (hp : ∀ l ∈ g.s.parties, l ≠ z.session.me → z.links.heard[l - 1]! = true →
      columnPad O z.links.back[l - 1]! (36 * z.session.shape.views) = columnPad O' z.links.back[l - 1]! (36 * z.session.shape.views)) :
    z.decodeRows O g = z.decodeRows O' g := by
  funext columns seed
  rw [decodeRows_eq, decodeRows_eq]
  have un : ∀ l ∈ g.s.parties, l ≠ z.session.me → z.links.heard[l - 1]! = true → ∀ c, z.uncover O l c = z.uncover O' l c := fun l hl ne hh c => by
    unfold Opened.uncover
    dsimp only
    rw [h.stamp]
    split
    · rfl
    · split
      · rename_i v hv
        have : v.length = 36 * z.session.shape.views := by
          unfold readVals unpack at hv
          split at hv <;> cases hv
          simp
        rw [this, hp l hl ne hh]
      · rfl
  rw [h.coins]
  refine decodeFrom_congr (fun l hl => ?_) _ _
  split_ifs with c1 c2
  · rfl
  · exact un l hl c1 c2.2 _
  · rfl

/-! ## Steps -/
theorem Agree.hello (h : Agree O O' S) (hS : ["freshet/once", "freshet/ek"] ⊆ S := by decide) : hello O = hello O' := by
  have h := h.mono hS; delta Prepare.hello; rw [h.onceSeed, h.keyDig, h.rest.oneTime]
theorem Agree.join (h : Agree O O' S) (hS : ["freshet/session", "freshet/kem", "freshet/ek", "freshet/join"] ⊆ S := by decide) :
    Greeted.join O = Greeted.join O' := by
  have h := h.mono hS; delta Greeted.join sessionId joinBody; rw [h.bytes "freshet/session", h.bytes "freshet/kem", h.bytes "freshet/join", h.keyDig, h.rest.kemKey]
theorem Agree.take (h : Agree O O' S) (hS : ["freshet/parcel", "freshet/digests", "freshet/ek", "freshet/header", "freshet/stream",
    "freshet/weights", "freshet/root", "freshet/grain", "freshet/leaf", "freshet/sieve", "freshet/link"] ⊆ S := by decide) :
    Dealt.take O = Dealt.take O' := by
  have h := h.mono hS; delta Dealt.take Named; rw [h.parcelDig, h.sealed, h.receive, h.headerDig]
theorem Agree.echoDeal (h : Agree O O' S) (hS : ["freshet/deal", "freshet/echo"] ⊆ S := by decide) : Checked.echo O = Checked.echo O' := by
  have h := h.mono hS; delta Checked.echo; rw [h.dealDig, h.linksEcho]
theorem Agree.spares (h : Agree O O' S) (hS : ["freshet/echo", "freshet/spares", "freshet/spot", "freshet/column", "freshet/stamp"] ⊆ S := by decide) :
    DealEchoed.spares O = DealEchoed.spares O' := by
  have h := h.mono hS; delta DealEchoed.spares DealEchoed.covered; rw [h.hold, h.sortAll, h.spotSums, h.columnPad, h.stamp]
theorem Agree.shows (h : Agree O O' S) (hS : ["freshet/grain", "freshet/leaf"] ⊆ S := by decide) : Spared.show O = Spared.show O' := by
  have h := h.mono hS; delta Spared.show; rw [h.leaves, h.salted]
theorem Agree.echoPlan (h : Agree O O' S) (hS : ["freshet/plan", "freshet/echo"] ⊆ S := by decide) : Spared.echo O = Spared.echo O' := by
  have h := h.mono hS; delta Spared.echo; rw [h.planDig, h.linksEcho]
theorem Agree.opens (h : Agree O O' S) (hS : ["freshet/echo", "freshet/spins"] ⊆ S := by decide) : PlanEchoed.open O = PlanEchoed.open O' := by
  have h := h.mono hS; delta PlanEchoed.open PlanEchoed.nonce; rw [h.hold, h.spin]
variable [Lock]
theorem Agree.vouch (h : Agree O O' S) (hS : ["freshet/commit", "freshet/table", "freshet/once", "freshet/coins", "freshet/column",
    "freshet/stamp"] ⊆ S := by decide) : Opened.vouch O = Opened.vouch O' := by
  have h := h.mono hS; delta Opened.vouch Plan.keys tableFrom Opened.decodeRows Opened.uncover; rw [h.commit, h.readTable, h.onceSeed, h.coins, h.columnPad, h.stamp]
theorem Agree.spice (h : Agree O O' S) (hS : ["freshet/spice"] ⊆ S := by decide) : spice O = spice O' := by
  have h := h.mono hS; delta Spec.spice; rw [h.bytes "freshet/spice"]
theorem Agree.notarize (h : Agree O O' S) (hS : ["freshet/digest", "freshet/multipliers", "freshet/spice", "freshet/check", "freshet/tag"] ⊆ S :=
    by decide) : Holding.notarize O = Holding.notarize O' := by
  have h := h.mono hS
  have e : ∀ d i y, Spec.check O d 0 i y = Spec.check O' d 0 i y := fun d i y => by simp only [Spec.check, if_true, h.bytes "freshet/check"]
  delta Holding.notarize Holding.ballot mix multiplier Spec.digest Spec.tag
  simp only [e, h.spice, h.bytes "freshet/digest", h.bytes "freshet/tag", h.vals "freshet/multipliers"]
theorem Agree.checkClaim (h : Agree O O' S) (hS : ["freshet/digest", "freshet/salt", "freshet/check"] ⊆ S := by decide) :
    checkClaim O = checkClaim O' := by
  have h := h.mono hS
  have e : ∀ d i y, Spec.check O d 0 i y = Spec.check O' d 0 i y := fun d i y => by simp only [Spec.check, if_true, h.bytes "freshet/check"]
  delta Spec.checkClaim readClaim Claim.body Spec.digest Spec.salt
  simp only [e, h.rest.signed, h.bytes "freshet/digest", h.bytes "freshet/salt"]
theorem Agree.finalize (h : Agree O O' S) (hh : O.h = O'.h) (hS : ["freshet/spice", "freshet/key", "freshet/tag", "freshet/pad"] ⊆ S := by decide) :
    Holding.finalize O = Holding.finalize O' := by
  have h := h.mono hS
  have e : ∀ d i y, Spec.check O d 1 i y = Spec.check O' d 1 i y := fun d i y => by
    simp only [Spec.check, one_ne_zero, if_false, h.bytes "freshet/key"]
  delta Holding.finalize Holding.ballot Spec.Opened.challenge Spec.pad Spec.tag
  simp only [e, hh, h.spice, h.bytes "freshet/tag", h.vals "freshet/pad"]
/-- The test of a notarization reads one digest, one salt and the checks of the parties. -/
theorem checkClaim_congr (h : Rest O O') (s : Spec.Setting) (m : Members) (M b : Bytes) (hd : digest O (b.take 64) M = digest O' (b.take 64) M)
    (hp : ∀ p, readElems (b.take s.claimLen) 64 (s.f + 1) = .ok p → let d := digest O (b.take 64) M
      Spec.salt O d p = Spec.salt O' d p ∧ ∀ i ∈ s.parties, Spec.check O d 0 i (valueAt p i) = Spec.check O' d 0 i (valueAt p i)) :
    checkClaim O s m M b = checkClaim O' s m M b := by
  unfold checkClaim readClaim
  by_cases c : b.length < s.claimLen
  · rw [if_pos c, if_pos c]
  have t : (b.take s.claimLen).take 64 = b.take 64 := by rw [List.take_take, min_eq_left (by unfold Setting.claimLen; omega)]
  rw [if_neg c, if_neg c, t, ← hd]
  split
  · rfl
  cases e : readElems (b.take s.claimLen) 64 (s.f + 1) with
  | error _ => rfl
  | ok p =>
    obtain ⟨h1, h2⟩ := hp p e
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, ← h1]
    split
    · rfl
    · rename_i who hw
      have mem : ∀ j < who.length, who[j]! ∈ s.parties := fun j hj => by
        unfold signers at hw
        split at hw <;> cases hw
        rename_i k
        have m : (Spec.marked s (b.drop s.claimLen))[j]! ∈ Spec.marked s (b.drop s.claimLen) := by
          rw [getElem!_pos _ j hj]; exact List.getElem_mem _
        have := k.2.2.2.2.2 _ m
        obtain ⟨i, -, e⟩ := List.mem_map.1 m
        rw [Setting.parties, List.mem_range'_1]; omega
      refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
      rw [h.signed, Claim.body, Claim.body, h2 _ (mem j hj)]

end Oracle
end Refine.Freshet.Whole
