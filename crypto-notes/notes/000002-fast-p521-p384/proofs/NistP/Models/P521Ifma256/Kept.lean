import NistP.Models.P521Ifma256.Base
/-! # P-521, IFMA on 256-bit registers: the small comb with sums that keep their sign

The program of a lane is that of `small` on the negatives of all entries but the two that are first added on the second level. -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link

def turnLin (t : Nat → Bool) (l : PLin) : PLin := l.map fun e => (if t e.2 then -e.1 else e.1, e.2)

def turnPre (t : Nat → Bool) (f : Pat) : Pat :=
  match f.pt, f.args with
  | [(1, i)], [x, y, z] => if t i then { f with args := [x, .neg y, z] } else f
  | _, _ => f

/-- The rule for the negatives of the points `t`. -/
def turn (t : Nat → Bool) (sp : Spec) : Spec :=
  { sp with pre := sp.pre.map (turnPre t), forbid := sp.forbid.map (turnLin t), post := sp.post.map fun f => { f with pt := turnLin t f.pt } }

/-- Every premise names one point by Jacobian coordinates, or none. -/
def plainPre (sp : Spec) : Bool :=
  sp.looks.isEmpty && sp.pre.all fun f => f.pt.isEmpty || f.rep == Id.jac && f.bits.isEmpty && f.args.length == 3 && f.pt.map (·.1) == [1]

def turnPts (t : Nat → Bool) (P : List P521.Point) : List P521.Point := P.zipIdx.map fun e => if t e.2 then -e.1 else e.1

theorem turnPts_get (t : Nat → Bool) (P : List P521.Point) (i : Nat) :
    (turnPts t P).getD i 0 = if t i then -P.getD i 0 else P.getD i 0 := by
  simp only [turnPts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases P[i]? <;> simp

theorem eval_turn (t : Nat → Bool) (P : List P521.Point) : ∀ l : PLin, Lin.eval (turnPts t P) l = Lin.eval P (turnLin t l)
  | [] => rfl
  | e :: r => by
    have := eval_turn t P r
    simp only [turnLin, List.map_cons, Lin.eval, turnPts_get] at this ⊢
    rw [this]
    split <;> simp

theorem turn_sound {I : Interp P521.Point P521.F} {x : Nat} {sp : Spec} {R} (t : Nat → Bool) (h : sp.Sound I x R)
    (hp : plainPre sp = true) (hj : Has I (E.jac P521) := by rfl) : (turn t sp).Sound I x R := by
  intro a g b P y h1 h2 h3 h4 h5 h6 pre fb
  simp only [plainPre, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hp
  simp only [turn, hp.1, List.map_nil, List.append_nil, List.forall_mem_map] at pre fb ⊢
  have := h a g b (turnPts t P) y h1 h2 h3 (by simp only [turnPts, List.length_map, List.length_zipIdx]; exact h4) h5 h6
  simp only [hp.1, List.map_nil, List.append_nil] at this
  suffices s : ∀ f ∈ sp.pre, f.Holds I y (turnPts t P) (a ++ g) by
    obtain ⟨c, hc, q⟩ := this s fun l hl => eval_turn t P l ▸ fb l hl
    exact ⟨c, hc, fun f hf => by simpa only [Pat.Holds, eval_turn] using q f hf⟩
  intro f hf
  have k := pre f hf
  have w := hp.2 f hf
  obtain ⟨r, bs, pt, as⟩ := f
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at w
  rcases w with rfl | ⟨⟨⟨rfl, rfl⟩, w3⟩, w4⟩
  · exact k
  match pt, as, w3, w4 with
  | [(_, i)], [u, v, z], _, w4 =>
    obtain rfl : _ = (1 : Int) := by simpa using w4
    simp only [turnPre, Pat.Holds, eval_turn, turnLin, List.map_cons, List.map_nil] at k ⊢
    cases ht : t i <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at k ⊢
    · exact k
    · refine hj.intro (Q' := -Lin.eval P [(1, i)]) (by simp [Lin.eval]) (l' := [u.eval (a ++ g), - -v.eval (a ++ g), z.eval (a ++ g)])
        (by rw [neg_neg]) (jac_odd P521 _ _ _ _ (hj.elim k rfl rfl))

def early (i : Nat) : Bool := i != 14 && i != 21

def kept : Comb :=
  { small with
    lanes := small.lanes.map fun l => l.zipIdx.map fun e => (e.1.1, e.1.2.1, e.1.2.2 != early e.2)
    lane := .virt Formulas.p521_ifma256_comb_lane_22.prog (turn early Specs.p521_ifma256_comb_lane_22.spec) }

/-- The rule of a lane of this comb is right. -/
theorem kept_lane (R) (k x : Nat) : kept.lane.Sound (interp (baseExt kept k)) x R :=
  turn_sound early (Specs.p521_ifma256_comb_lane_22.sound _ _ _) (by decide +kernel)

end NistP.Models.P521Ifma256
