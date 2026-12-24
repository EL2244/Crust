import Shamir.Protocol.CoupleDefs
import Rep3.Protocol.PrivacyOrder
/-! Small facts about spread, lift and diff. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n} {R : Full G} {hw hw' : Wire → K}

theorem sum_spread (lw : G.scheme.LawsFor R.H) (v : K) : sum (spread R v) = v := (lw.one v).2

theorem scale_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (v : K) (p) : (G.scheme.one R.H).scale v i p = 0 := by
  simp [Table.scale, times, lw.oneOutside i p hi]

theorem spread_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (v : K) : spread R v i = 0 :=
  total_eq_zero fun p _ => scale_out lw hi v p

theorem proj_spread (A : Subfield) (v : K) (i) : A.proj (spread R v i) = spread R (A.proj v) i := by
  unfold spread sum
  rw [A.proj_total]
  refine total_congr fun p _ => ?_
  simp only [Table.scale, times]; split <;> simp

theorem lift_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (h : Item → K) (r) : lift R h r i = R.me r i := by
  have : (fun it p => (R.state r i).share it p + (G.scheme.one R.H).scale (h it) i p) = (R.state r i).share := by
    funext it p; rw [scale_out lw hi, K.add_zero]
  unfold lift; rw [this]; rfl

theorem diff_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (r p) : diff R hw r p i = 0 := by
  rw [diff, lift_out lw hi, K.add_self]

theorem rediff_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (q s slot) : rediff R hw q s slot i = 0 := by
  unfold rediff
  cases someStep (IsReshare R.path q s) with
  | none => rfl
  | some r =>
    simp only [Option.elim, rediffAt]; split
    · rw [lift_out lw hi, K.add_self, ite_self]
    · rfl

theorem oall_out (lw : G.scheme.LawsFor R.H) {i} (hi : R.H i = false) (it) : oall R hw i it = 0 := by
  unfold oall; split
  · cases role R.path _ with
    | none => rfl
    | some j => simp only [Option.elim, orole]; split <;> simp only [rediff_out lw hi, spread_out lw hi]
  · exact spread_out lw hi _

theorem someStep_eq {Q : Nat → Prop} {r} (h : Q r) (u : ∀ a b, Q a → Q b → a = b) : someStep Q = some r := by
  have e : ∃ r, Q r := ⟨r, h⟩
  rw [someStep, dite_eq_left e, u _ _ e.choose_spec h]

theorem proj_core (me : Me G) (p : Product) : p.field.proj (core me p) = core me p := by
  unfold core dot sum Me.operand
  rw [p.field.proj_add, p.field.proj_total, p.field.proj_total]
  simp

theorem proj_diff (r p i) : p.field.proj (diff R hw r p i) = diff R hw r p i := Subfield.mem_add (proj_core ..) (proj_core ..)

theorem proj_sum_diff (r p) : p.field.proj (sum (diff R hw r p)) = sum (diff R hw r p) := by
  unfold sum; rw [p.field.proj_total]; simp only [proj_diff]

theorem get_lift_congr {inputs a} {l : Lin} (av : l.Available inputs a) (h : ∀ w, l.Uses w → hw w = hw' w) (r i) :
    (lift R (ofWires hw) r i).get l = (lift R (ofWires hw') r i).get l := by
  funext k
  unfold Me.get
  congr 1
  exact Three.Priv.uses_congr av rfl fun w u => by simp only [lift, ofWires, h w u]

theorem diff_congr {inputs a} {p : Product} (av : ∀ l ∈ p.operands, l.Available inputs a) (h : ∀ w, p.Uses w → hw w = hw' w) (r i) :
    diff R hw r p i = diff R hw' r p i := by
  have e (l) (m : l ∈ p.operands) := get_lift_congr (R := R) (av l m) (fun w u => h w ⟨l, m, u⟩) r i
  unfold diff core Me.operand
  rw [e p.x (by simp [Product.operands]), e p.y (by simp [Product.operands]), e p.a (by simp [Product.operands])]

end Faest.Shamir.Cpl
