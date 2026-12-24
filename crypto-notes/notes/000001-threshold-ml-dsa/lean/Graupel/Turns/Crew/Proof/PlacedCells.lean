import Common.Hops.Proof.TableName
import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Turns.Crew.Proof.WrapsPlan
/-! # Graupel by turns: cells by name and by place -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Common (via_call via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept map_twice map_then then_map then_assoc lazy_of_fixed)
open scoped ENNReal
variable {α β Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## A program with other cells, in the box that renames -/
section
variable {T L X O : Type} {Y : T → Type} {V : O → Type}
abbrev Both (V : O → Type) (Y : T → Type) (L X : Type) : O ⊕ T × (L ⊕ X) → Type := Two V fun z => Y z.1
abbrev Asks (V : O → Type) (Y : T → Type) (L X : Type) : (T × L × X) ⊕ O → Type := Two (fun c => Y c.1) V
/-- The box's host, which passes other calls on. -/
abbrev noting (V : O → Type) (b : Bool) : (c : (T × L × X) ⊕ O) → List (T × L × X) →
    Prog (O ⊕ T × (L ⊕ X)) (Both V Y L X) (Asks V Y L X c × List (T × L × X)) := under V (Moment.reading b)
def boxed (b : Bool) (D : Prog ((T × L × X) ⊕ O) (Asks V Y L X) Bool) : Prog (O ⊕ T × (L ⊕ X)) (Both V Y L X) Bool :=
  D.serve (noting V b) [] >>= fun r => pure (r.1 && decide (Rename.Matched r.2))
theorem boxed_eq (ν₀ : (z : O) → PMF (V z)) (ν : (t : T) → PMF (Y t)) (D : Prog ((T × L × X) ⊕ O) (Asks V Y L X) Bool) :
    (lazy (laws ν₀ fun z : T × (L ⊕ X) => ν z.1) (boxed true D) (fun _ => none) true).toReal =
      (lazy (laws ν₀ fun z : T × (L ⊕ X) => ν z.1) (boxed false D) (fun _ => none) true).toReal := by
  let W : Layer Unit Nothing Unit Unit (fun c : T × L × X => Y c.1) Bool :=
    ⟨Unit, O, V, ν₀, fun _ => pure ((), ()), fun x => x.elim, fun _ _ => D⟩
  have e (b : Bool) : (Rename.game ν b).chance (W.run fun _ => pure ()) =
      (lazy (laws ν₀ fun z : T × (L ⊕ X) => ν z.1) (boxed b D) (fun _ => none) true).toReal := (comp_on W ..).trans (chance_on ..)
  rw [← e, ← e, Moment.renames.1]
/-- The same reads with no log. -/
def unnoted (b : Bool) : (c : (T × L × X) ⊕ O) → Prog (O ⊕ T × (L ⊕ X)) (Both V Y L X) (Asks V Y L X c)
  | .inl c => call (R := Both V Y L X) (Sum.inr (c.1, if b then .inl c.2.1 else .inr c.2.2))
  | .inr z => call (R := Both V Y L X) (Sum.inl z)
theorem boxed_le (g) (b : Bool) (D : Prog ((T × L × X) ⊕ O) (Asks V Y L X) Bool) :
    fixed g (boxed b D) true ≤ fixed g (D.via (unnoted b)) true := by
  unfold boxed
  generalize ([] : List (T × L × X)) = l
  induction D generalizing l with
  | ret a =>
    show PMF.pure (a && _) true ≤ PMF.pure a true
    cases a; exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm]
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun c _ => ih c l).trans_eq (bind_true ..).symm)
  | ask c k ih => rcases c with c | z <;> exact ih _ _
end
theorem fixed_route {O O' : Type} {V : O → Type} {V' : O' → Type} (g : (z : O') → V' z) (e : O → O') (m : (z : O) → V' (e z) → V z)
    (p : Prog O V α) : fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _

/-! ## Tags, names and places -/
def isOpener : Use → Bool | .wOpener => true | _ => false
abbrev Place := Digest × (Party × Party) × Seed × Digest
abbrev Entry := PrfCall × Digest × Place
/-- The cell with its view left out, or, for an opener, with all left out but the party, the view v and the attempt. -/
def tagOf : PrfCall → Digest → PrfCall
  | (k, .pad lo hi m x), _ => (k, .pad lo hi m { x with view := 0 })
  | (k, .coins i s u x), v => (bif isOpener u then (i, i) else k, .coins i (bif isOpener u then 0 else s) u
      ⟨bif isOpener u then v else 0, x.attempt, bif isOpener u then 0 else x.ciphertexts⟩)
  | c, _ => c
def nameOf : PrfCall → Digest
  | (_, .coins _ _ u x) => bif isOpener u then 0 else x.view
  | (_, y) => viewIn y
def placeOf : PrfCall → Digest → Place
  | (k, .coins _ s u x), v => bif isOpener u then (0, k, s, x.ciphertexts) else (v, 0, 0, 0)
  | _, v => (v, 0, 0, 0)
def entry (c : PrfCall) (v : Digest) : Entry := (tagOf c v, nameOf c, placeOf c v)
abbrev Named' := Prog (Entry ⊕ Cells) (Asks Cells.Ans PrfCall.Ans Digest Place)
def aside' (c : Cells) : Named' c.Ans := call (R := Asks Cells.Ans PrfCall.Ans Digest Place) (Sum.inr c)
def readAt : (c : PrfCall) → Digest → Named' c.Ans
  | (k, .pad lo hi m x), v => call (R := Asks Cells.Ans PrfCall.Ans Digest Place) (Sum.inl (entry (k, .pad lo hi m x) v))
  | (k, .coins i s u x), v => call (R := Asks Cells.Ans PrfCall.Ans Digest Place) (Sum.inl (entry (k, .coins i s u x) v))
  | (k, .gate lo hi _ towards), v => aside' (.inl (.inr (k, .gate lo hi v towards)))
abbrev Wide := Cells ⊕ PrfCall × (Digest ⊕ Place)
abbrev Wide.Ans : Wide → Type := Both Cells.Ans PrfCall.Ans Digest Place
/-- Where a cell lies among the cells of the box: by its name if b holds, and by its place if not. -/
def seat (b : Bool) : Cells → Wide
  | .inl (.inr (k, .pad lo hi m x)) => let c := (k, .pad lo hi m x)
    .inr (tagOf c x.view, bif b then .inl x.view else .inr (placeOf c x.view))
  | .inl (.inr (k, .coins i s u x)) => let c := (k, .coins i s u x)
    .inr (tagOf c x.view, bif b && !isOpener u then .inl x.view else .inr (placeOf c x.view))
  | .inr (.inr (i, rid, a)) => .inr (((i, i), .coins i 0 .wOpener ⟨rid, a, 0⟩), .inl 0)
  | c => .inl c
def seated (b : Bool) : (c : Cells) → (seat b c).Ans → c.Ans
  | .inl (.inl _) | .inl (.inr (_, .pad ..)) | .inl (.inr (_, .coins ..)) | .inl (.inr (_, .gate ..)) | .inr (.inl _)
  | .inr (.inr _) => id
def unseat : Wide → Cells
  | .inl c => c
  | .inr ((k, .pad lo hi m x), n) => .inl (.inr (k, .pad lo hi m { x with view := n.elim id (·.1) }))
  | .inr ((k, .coins i s u x), .inl n) =>
    bif isOpener u then .inr (.inr (i, x.view, x.attempt)) else .inl (.inr (k, .coins i s u { x with view := n }))
  | .inr ((k, .coins i s u x), .inr p) => .inl (.inr (bif isOpener u then (p.2.1, .coins i p.2.2.1 u ⟨x.view, x.attempt, p.2.2.2⟩)
      else (k, .coins i s u { x with view := p.1 })))
  | .inr (c, _) => .inl (.inr c)
theorem unseat_seat (b : Bool) : LeftInverse unseat (seat b) := by
  rintro ((z | ⟨k, _ | _ | ⟨i, s, u, x⟩⟩) | z | _) <;> cases b <;> first | rfl | cases u <;> rfl
def Wide.dist : (z : Wide) → PMF z.Ans := laws Cells.dist fun z => z.1.2.dist
theorem seat_keeps (b : Bool) (p : Here Bool) :
    lazy Wide.dist (p.via fun z => seated b z <$> call (seat b z)) (fun _ => none) = lazy Cells.dist p fun _ => none := by
  refine Moment.tables.1 _ _ _ _ _ _ _ _ _ p (unseat_seat b).injective ?_
  rintro ((z | ⟨k, ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩⟩) | z | _)
  exacts [PMF.map_id _, by cases m <;> exact PMF.map_id _, PMF.map_id _, by cases u <;> exact PMF.map_id _, PMF.map_id _, PMF.map_id _]

/-! ## Code that reads oracles and the wrapper's cells alone -/
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
def Plain : Cells → Prop | .inl (.inl _) | .inr (.inl _) => True | _ => False
def Valued : Call E ⊕ Extra → Prop | .inl (.prf _ (.gate ..)) | .inr (.approval ..) => True | _ => False
theorem plain_among {D f} (h : ∀ j, Only Valued (f j)) : Only (Valued (E := E)) (among D f) :=
  only_each fun j => Only.ite (h j).map trivial
theorem plain_valued {p : Code E α} (h : Only Valued p) (q) : Only Plain (p.via (answers F C true q)) := h.via fun x v => by
  rcases x with (_ | _ | ⟨_, _ | _ | _⟩) | _ | _ <;> first | exact v.elim | exact Only.ite trivial (only_call trivial)
theorem plain_answer (z state u) : Only Plain (Late.answer F C z state u) := by
  rcases z with z | q
  · exact (only_call trivial).map
  have base : Only Plain ((·, u) <$> ownCell (.base q)) := (only_call trivial).map
  refine Only.ite (Only.bind (plain_valued F C ?_ _) fun _ => Only.ite (only_call trivial).map base) base
  exact (plain_among fun _ => only_call trivial).bind fun _ => (plain_among fun _ => only_call trivial).map
theorem plain_opening (r S rid I msg s u) : Only Plain (Late.opening F Z C r S rid I msg s u) := by
  unfold Late.opening
  split
  swap; · trivial
  refine Only.ite (Only.bind (only_digest (fun _ => only_call trivial) ..) fun _ => Only.bind
    (plain_valued F C (plain_among fun _ => only_call trivial) _) fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) trivial
  beta_reduce
  generalize (if a ∈ I then _ else none : Option (Kept E)) = k
  cases k; exacts [trivial, (only_call trivial).map]
theorem plain_approval (S rid D msg s u) : Only Plain (Late.approval F Z C S rid D msg s u) :=
  Only.ite (Only.bind (only_digest (fun _ => only_call trivial) ..) fun _ => Only.bind
    (plain_valued F C (plain_among fun _ => only_call trivial) _) fun _ => trivial) trivial
variable (aim : Aim F Z α)
theorem plain_verdict (a w) : Only Plain (verdict F Z aim a w) := ((only_true _).via fun _ _ => only_call trivial).map

/-! ## The whole run -/
section
variable (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans)
def whole (A : Adversary F Z α) : Prog Q R Bool :=
  play ((fun y => (y.1, y.2, Late.start, Ghost.start)) <$> opening F Z C fun z => (oraCell z).via route)
    (hosting F Z (Ghost.answer F C route) fun r x s _ => Ghost.act F Z C route hidden r x s) (Ghost.last F Z route aim) A
theorem whole_via (f : (x : Q) → Prog Q' R' (R x)) {route' hidden'} (e : ∀ c, Plain c → (route c).via f = route' c)
    (e' : ∀ c v, (hidden c v).via f = hidden' c v) (A) : (whole F Z C aim route hidden A).via f = whole F Z C aim route' hidden' A := by
  have plain {β : Type} {p : Here β} (h : Only Plain p) : (p.via route).via f = p.via route' := (via_twice ..).trans (h.via_eq e)
  have ora (z) : ((oraCell z).via route).via f = (oraCell z).via route' := plain (only_call trivial)
  simp only [whole, via_play, Hop.via_map, opening_via, hosting_via, ora]
  congr 1
  · funext x g
    congr 1
    · funext z s u; exact (Hop.via_map ..).trans (congrArg _ (plain (plain_answer ..)))
    · funext r x s _ ⟨u, γ⟩
      rcases x with _ | _ | x
      · exact (Hop.via_map ..).trans (congrArg _ (plain (plain_opening ..)))
      · exact (Hop.via_map ..).trans (congrArg _ (plain (plain_approval ..)))
      · refine (Hop.via_map ..).trans (congrArg _ ((Hop.via_serve ..).trans ?_))
        congr 1
        funext c l
        rcases c with z | y | ⟨j, y⟩
        · exact (Hop.via_map ..).trans (congrArg _ (ora z))
        · rfl
        · refine (Hop.via_map ..).trans (congrArg _ ?_)
          split_ifs; exacts [rfl, e' .., rfl]
  · funext a g
    unfold Ghost.last
    split_ifs; exacts [plain (plain_verdict ..), rfl]
end
instance : ∀ z : Wide, Countable z.Ans := by rintro (_ | _) <;> infer_instance
/-- Read by place, the box gives no more than the game on Graupel's cells. -/
theorem by_place (A : Adversary F Z α) : (lazy Wide.dist (boxed false (whole F Z C aim aside' readAt A)) (fun _ => none) true).toReal ≤
    (placed F Z C aim).chance A := by
  have e : (placed F Z C aim).chance A = (lazy Cells.dist (whole F Z C aim call lowCell A) (fun _ => none) true).toReal := by
    simp only [whole, via_self]; exact chance_on ..
  rw [e, ← seat_keeps false, whole_via F Z C aim call lowCell _ (route' := fun c => (aside' c).via (unnoted false))
    (hidden' := fun c v => (readAt c v).via (unnoted false)), ← whole_via F Z C aim aside' readAt (unnoted false) (fun _ _ => rfl) fun _ _ => rfl]
  · exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => boxed_le ..)
  · rintro ((_ | _) | _ | _) h <;> first | rfl | exact h.elim
  · rintro ⟨k, _ | _ | ⟨_, _, u, _⟩⟩ v <;> first | rfl | cases u <;> rfl
end Graupel.Turns.Crew
