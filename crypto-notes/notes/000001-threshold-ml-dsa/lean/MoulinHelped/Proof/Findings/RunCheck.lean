import MoulinHelped.Proof.Findings.RunShows
open MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin (Fp)
variable {G : Setup} {γ : Type} {t : Task G} {o : Party G → PartyState G}

theorem sum_squares (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Agree t o) (k : ℕ) (hk : k < t.plan.signs) :
    ((∑ j ∈ t.dealers.toFinset, (o j).padded t j 3 t.plan.signs (fun n => t.plan.eval t j (o j) (cell false n) ^ 2)) k).1 =
      totals t o false k ^ 2 := by
  have hpad := congrFun (pads_cancel hA (s := t.dealers.toFinset) (subset_refl _) (.opening (.ofNat 32 3))) k
  have hc := sum_claim hG ht hn hA ([(cell false k, cell false k)], 0)
  simp only [onPoints, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
  have e0 : ∀ j, t.plan.eval t j (o j) 0 = 0 := fun j => rfl
  have e1 : read (totals t o) 0 = 0 := rfl
  simp only [e0, e1, add_zero] at hc
  simp only [PartyState.padded, Finset.sum_apply, Prod.fst_sum, cut, if_pos hk, Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul, ofP, Prod.fst_mul]
  have hp' : ∑ j ∈ t.dealers.toFinset, (padOver j t.dealers.toFinset (o j).streams (.opening (.ofNat 32 3)) k).1 = 0 := by
    have := congrArg Prod.fst hpad
    rw [Finset.sum_apply, Prod.fst_sum] at this
    simpa using this
  rw [hp', add_zero, sq]
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq]

theorem trueFor_congr {q q' : Party G → PreCommit G γ} {L : List (Broadcast G)} (h : ∀ j, q j = q' j) (hT : TrueFor t o q L) :
    TrueFor t o q' L := by
  have e : q = q' := funext h
  subst e; exact hT

theorem products_append (a b : List OpenedRelation) : products (a ++ b) = products a + products b := by
  simp [products]

theorem zip_pairs (cl : List (Relation Affine)) (M : List Affine) (hM : cl.length ≤ M.length) :
    (List.zipWith (fun c r => (c.pairs, c.v - r)) cl M).map (fun e => e.1.length) = cl.map (·.pairs.length) := by
  induction cl generalizing M with
  | nil => simp
  | cons a cl ih =>
    cases M with
    | nil => simp at hM
    | cons r M => simp [ih M (by simpa using hM)]

theorem shows_sizes {β : Type} (i : Party G) (top : Bool → ℕ) (last : β → Prop) : ∀ (p : Program Affine β) (at' : Bool → ℕ)
    (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G) (s cl pr : ℕ) (L : List (Broadcast G)) (k : ℕ) (b : β) (seen' : List OpenedRelation)
    (n' : ℕ), p.Within top last at' s cl pr → Ends (t.plan.openings t i p at' seen n x) L k (b, seen', n') →
    seen'.length ≤ seen.length + cl ∧ products seen' ≤ products seen + pr := by
  intro p
  induction p with
  | done b₀ =>
    intro at' seen n x s cl pr L k b seen' n' _ he
    cases k with
    | zero => cases he; omega
    | succ k => exact he.elim
  | fail => intro at' seen n x s cl pr L k b seen' n' _ he; cases k <;> exact he.elim
  | step c f ih =>
    intro at' seen n x s cl pr L k b seen' n' hw he
    cases L with
    | nil => cases k <;> exact he.elim
    | cons r L =>
      cases k with
      | zero => exact he.elim
      | succ k =>
        obtain ⟨_, hcl, _, hpr, _, _, hk⟩ := hw
        let m := assign c at'
        let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c m.1
        let y := (List.range l.length).map fun idx => (r.sum idx).1
        have hlen : l.length = c.length := by simp [l, m, assign_length]
        have hy : y.length = c.length := by simp [y, hlen]
        have := ih _ m.2 (seen ++ l.zip y) (n + 1) (fun _ => {}) (s - 1) (cl - c.length) (pr - (c.map (·.pairs.length)).sum)
          L k b seen' n' (hk y hy) he
        have hzl : (l.zip y).length = c.length := by simp [hlen, hy]
        have hzp : products (l.zip y) = (c.map (·.pairs.length)).sum := by
          unfold products
          have e1 : (l.zip y).map (fun e : (List (Affine × Affine) × Affine) × Fp => e.1.1.length) =
              ((l.zip y).map Prod.fst).map (fun e : List (Affine × Affine) × Affine => e.1.length) := by rw [List.map_map]; rfl
          rw [e1, List.map_fst_zip (by omega), zip_pairs c m.1 (by simp [m, assign_length])]
        rw [List.length_append, hzl, products_append, hzp] at this
        omega

theorem shows_within (planned : Planned) (hG : G.Ok) (ht : t.Ok) (hk : t.slots = 0) (r : Broadcast G) (i : Party G) (x : PartyState G → Message G)
    (L : List (Broadcast G)) (k : ℕ) (b : Outputs Affine) (seen : List OpenedRelation) (n : ℕ)
    (he : Ends (t.plan.openings t i (t.plan.program (signsOf r.sum) (candidateOf t r)) t.plan.start
      ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)) 4 x) L k (b, seen, n)) :
    products seen ≤ t.plan.products ∧ seen.length ≤ 2 ^ 22 := by
  have fits : t.plan.Fits t := planned G hG t ht hk
  have hs := shows_sizes i _ _ _ _ _ 4 x 20 _ _ L k b seen n (fits.within r.sum r) he
  have hl0 : ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], (0 : Affine)), (r.sum n).1)).length =
      t.plan.signs := by simp
  have hp0 : products ((List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], (0 : Affine)), (r.sum n).1)) =
      t.plan.signs := by
    unfold products
    simp only [List.map_map, Function.comp_def, List.length_cons, List.length_nil, zero_add]
    simp
  rw [hl0, hp0] at hs
  have c1 := fits.counts.1
  have c2 := fits.counts.2.1
  constructor <;> omega

end MoulinHelped.Find
