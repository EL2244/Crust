import Refine.Freshet.Proof.Carry.Take.Ends
/-! # Showing the leaves of spares -/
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

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
namespace Show
open Oracle Frame
variable {g : Group} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p p' : Proc} {r : Told} {d : Slice U8}

theorem closed_show (e : p'.read = p.read) : (closed g T a s κ l (.show d) R p p' r).1 = none ∧
    let s' := (closed g T a s κ l (.show d) R p p' r).2; s'.streams = s.streams ∧ s'.pads = s.pads ∧ s'.vouched = s.vouched := by
  unfold closed; rw [e]
  cases p.read
  case spared => rcases r with _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩
theorem after_show (n : Notes Y) (got y reply) : n.after g l R got y (.show d) y reply = n := by cases y <;> rfl
/-- A state that does not offer the call. -/
theorem off {y : Local} (h : ∀ x, y ≠ .spared x) :
    (∀ O, under g κ l R O y (.show d) = (y, none)) ∧ serves g κ l R t y (.show d) = pure (plainly (y, none) t) := by
  cases y <;> first | exact absurd rfl (h _) | exact ⟨fun _ => rfl, rfl⟩
theorem under_show (O : Oracles) (x : Spared) : under g κ l R O (.spared x) (.show d) =
    (.spared x, some ((x.show O g (bytes d.val)).map fun y => ([y], none))) := by
  show next _ _ _ = _
  cases x.show O g (bytes d.val) <;> rfl
/-- The points that the reduction filled in give the same showing, since the leaves of honest dealers do not read the points. -/
theorem show_eq (ok : Y.Ok) (hg : g.s = Y.s) {z x : Spared} (S : SparedRel T a g κ l t m z x) (G : x.Ok g)
    (len : ∀ j, ∀ e ∈ (t.notes κ j).links l, e.sid.length = 64) (dealers : Bytes) :
    let O := marked Y.O (.any ((List.finRange Y.s.n).filterMap fun j => ((t.notes κ j).links l).map (·.leaves j l)))
    Spared.show O g { z with earlier := { z.earlier with held := { z.earlier.held with high := t.filled κ l } } } dealers = x.show O g dealers := by
  intro O
  have hs := sizes ok hg κ
  have H := S.earlier.held
  unfold Spared.show
  simp only [S.earlier.session.2, S.earlier.same.1, S.same.1, H.same.2.2.2]
  refine congrArg _ (funext fun _ => ?_)
  split
  · rfl
  rename_i c
  refine congrArg _ (List.flatMap_congr fun i hi => ?_)
  have hc : i ∈ x.earlier.counted := (not_not.1 (not_or.1 c).2) hi
  have hp := G.1.2.2.1.2 i hc
  obtain ⟨j, rfl⟩ : ∃ j : Party Y, i = j + 1 := ⟨⟨i - 1, by rw [← hg]; omega⟩, by dsimp only; omega⟩
  obtain ⟨f₁, f₂⟩ := S.filled j hc
  rw [Nat.add_sub_cancel]
  by_cases hj : j ∈ Y.C
  · rw [f₁ hj]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun c => G.1.2.2.2.2 _ hc (H.none j c).2.1
  obtain ⟨_, _, -, -, -, -, -, -, kind⟩ := H.some j y hy
  rw [if_neg hj] at kind
  obtain ⟨-, -, -, -, -, e, he, -, key, -⟩ := kind
  have read := leaves_read (O := O) (g := g) ok κ hs.lots e j l (len j e he)
    (leaves_marked (only_shower _ l).mono (shower_leaves ok len l he))
  rw [S.earlier.session.1, key, (read _).1, (read _).1]
  refine congrArg _ (List.flatMap_congr fun b hb => ?_)
  unfold salted
  rw [hg, f₂ b hb]
end Show

open Show Frame Oracle in
theorem follows_show (dealers) : Follows T a k (.ask κ l (.show dealers)) := by
  refine follows_ask trivial fun s t m grp h hg hl _ => ?_
  intro g p z
  refine ⟨id, PMF.map_id _, fun R p' r good' e _ v hv => .inr ?_⟩
  have L : Lifts T a g κ l t m z p.read := lifts h hg κ hl
  have done (e' : p'.read = p.read) (hr : signedOf r = none) (hv : v ∈ (PMF.pure (((z, r, none, 0, t) : Served Y), m)).support) :=
    Take.quiet (R := R) h hg hl (c := .show dealers) trivial good' (closed_show e').1 (closed_show e').2 (fun _ _ => e' ▸ after_show ..)
      (fun _ _ => after_show ..) (e' ▸ L) hr v hv
  by_cases c : ∀ x, p.read ≠ .spared x
  · have c' (y) : z ≠ .spared y := fun e => by
      rw [e] at L
      generalize p.read = x at L c
      cases x <;> first | exact L | exact c _ rfl
    obtain ⟨e', rfl⟩ := Prod.mk.inj (e.trans ((off (t := t) c).1 _))
    rw [(off c').2, below_pure] at hv
    exact done e' rfl hv
  obtain ⟨x, hp⟩ : ∃ x, p.read = .spared x := by simpa using c
  obtain ⟨y, hz, S⟩ : ∃ y, z = .spared y ∧ SparedRel T a g κ l t m y x := by
    rw [hp] at L
    generalize z = y at L
    cases y <;> first | exact ⟨_, rfl, L.1⟩ | exact L.elim
  have G : x.Ok g := by
    have G := good h hg κ l
    change (s.hall.proc κ l).read = _ at hp
    generalize s.hall.proc κ l = p at hp G
    cases p <;> cases hp
    exact G.2.1
  rw [hp, under_show, show oraclesFor g T a s κ l R (.spared x) (.show dealers) = tabled a T κ (s.notes κ l).sid [] 0
    (.any ((List.finRange Y.s.n).filterMap fun j => ((s.notes κ j).links l).map (·.leaves j l))) from rfl,
    (tabled_marked (only_shower _ l).mono).shows, h.notes,
    ← show_eq h.ok rfl S G fun j e he => ((facts h hg κ).links j l e he).2.2.2.2] at e
  obtain ⟨e', rfl⟩ := Prod.mk.inj e
  refine done (e'.trans hp.symm) ?_ ?_
  · generalize Spared.show _ _ _ _ = w; cases w <;> rfl
  · rw [hz] at hv ⊢
    rw [serves, under_show, below_pure] at hv
    exact hv

end Refine.Freshet.Whole
