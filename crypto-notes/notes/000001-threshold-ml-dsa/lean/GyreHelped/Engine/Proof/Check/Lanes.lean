import GyreHelped.Engine.Proof.Check.Field
import GyreHelped.Engine.Proof.Check.Rules
/-! # The check on lanes

On lanes in the clear, sixteen held values are sixteen vectors of lanes; lane `s` of them is an element of the field of coins.
Every step of the check acts lane by lane. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function

variable {κ : ℕ}
/-- Lane `s` of sixteen held values on lanes. -/
def Ext.lane (x : Ext (Fin κ → Fq)) (s : Fin κ) : Ext Fq := fun k => x k s
@[simp] theorem Ext.lane_apply (x : Ext (Fin κ → Fq)) (s : Fin κ) (k : Fin 16) : x.lane s k = x k s := rfl
@[simp] theorem Ext.lane_add (x y : Ext (Fin κ → Fq)) (s : Fin κ) : (x + y).lane s = x.lane s + y.lane s := rfl
@[simp] theorem Ext.lane_sub (x y : Ext (Fin κ → Fq)) (s : Fin κ) : (x - y).lane s = x.lane s - y.lane s := rfl
@[simp] theorem Ext.lane_neg (x : Ext (Fin κ → Fq)) (s : Fin κ) : (-x).lane s = -x.lane s := rfl
@[simp] theorem Ext.lane_zero (s : Fin κ) : (0 : Ext (Fin κ → Fq)).lane s = 0 := rfl
@[simp] theorem Ext.lane_sum {ι : Type} (t : Finset ι) (f : ι → Ext (Fin κ → Fq)) (s : Fin κ) :
    (∑ i ∈ t, f i).lane s = ∑ i ∈ t, (f i).lane s := by
  funext k; simp [Ext.lane, Finset.sum_apply]
@[simp] theorem Ext.lane_list_sum (l : List (Ext (Fin κ → Fq))) (s : Fin κ) : l.sum.lane s = (l.map (·.lane s)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]
@[simp] theorem Ext.lane_act (r : Ext Fq) (x : Ext (Fin κ → Fq)) (s : Fin κ) : (r.act x).lane s = r.act (x.lane s) := by
  funext k; simp only [Ext.lane, Ext.act, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
@[simp] theorem Ext.lane_of (x : Fin κ → Fq) (s : Fin κ) : (Ext.of x).lane s = Ext.of (x s) := by
  funext k; simp only [Ext.lane, Ext.of]; split_ifs <;> rfl
@[simp] theorem Ext.lane_scale (r : Ext Fq) (x : Fin κ → Fq) (s : Fin κ) : (r.scale x).lane s = r.scale (x s) := by
  funext k; simp [Ext.lane, Ext.scale]
@[simp] theorem Ext.lane_read (τ : ℕ → Fin κ → Fq) (i : ℕ) (s : Fin κ) : (Ext.read τ i).lane s = Ext.read (τ · s) i := rfl
theorem lane_interp (lo n : ℕ) (v : ℕ → Ext (Fin κ → Fq)) (r : Ext Fq) (s : Fin κ) :
    (interp lo n v r).lane s = interp lo n (fun j => (v j).lane s) r := by
  simp [interp]
theorem ev_lane_interp (lo n : ℕ) (v : ℕ → Ext (Fin κ → Fq)) (r : Ext Fq) (s : Fin κ) :
    ((interp lo n v r).lane s).ev =
      (Lagrange.interpolate (Ico lo (lo + n)) (Nat.cast : ℕ → F16) fun j => ((v j).lane s).ev).eval r.ev := by
  rw [lane_interp, ev_interp]

/-- Coordinate `k` of the product, as a sum over products of coordinates. -/
theorem prodShow_value (ab : List (Ext (Fin κ → Fq) × Ext (Fin κ → Fq))) (l : Fin κ → Fq) (k : Fin 16) (s : Fin κ) :
    (prodShow ab l k).value s = (ab.map fun p => (p.1.lane s).mul (p.2.lane s)).sum k - l s := by
  have key : ∀ ab : List (Ext (Fin κ → Fq) × Ext (Fin κ → Fq)),
      ((ab.flatMap fun p => (List.finRange 16).map fun i => ((if i ≤ k then 1 else 5 : Fq) • p.1 i, p.2 (k - i))).map
        fun q => q.1 * q.2).sum s = (ab.map fun p => (p.1.lane s).mul (p.2.lane s)).sum k := by
    intro ab
    induction ab with
    | nil => simp
    | cons p ab ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, Pi.add_apply, ih, List.map_cons, List.sum_cons]
      congr 1
  simp only [prodShow, Show.value, Pi.add_apply, Pi.neg_apply, key]
  ring_nf

/-- The claim `⟨u, v⟩ = z` on vectors of `len` entries holds in lane `s`. -/
def LaneClaim (s : Fin κ) (len : ℕ) (u v : ℕ → Ext (Fin κ → Fq)) (z : Ext (Fin κ → Fq)) : Prop :=
  ∑ i ∈ range len, ((u i).lane s).ev * ((v i).lane s).ev = (z.lane s).ev
end GyreHelped.Engine
