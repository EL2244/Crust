import Model.Batch.PackedSound
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM

variable {E : Type} [Field E] {ι : Type} [DecidableEq ι]

namespace Fold
variable {Φ : Fold E}

theorem z1_add (z z' : E) (v v' : Nat → E) (γ : E) :
    Φ.z1 (z + z') (fun j => v j + v' j) γ = Φ.z1 z v γ + Φ.z1 z' v' γ := by
  unfold z1
  rw [← interp_add]
  refine interp_congr (fun j _ => ?_) γ
  split
  · rw [lsum_add]; grind
  · rfl

theorem z2_add (z z' : E) (v v' : Nat → E) (γ : E) :
    Φ.z2 (z + z') (fun j => v j + v' j) γ = Φ.z2 z v γ + Φ.z2 z' v' γ := by
  unfold z2
  rw [← interp_add]
  refine interp_congr (fun j _ => ?_) γ
  split
  · rw [lsum_add]; grind
  · rfl

/-- The weight of the random pair at γ''. -/
def l0 (Φ : Fold E) (γ2 : E) : E := lag Φ.e2 (List.range (Φ.M2 + 1)) 0 γ2

theorem f2_l0 (a0 : E) (a : Nat → E) (γ2 : E) : Φ.f2 a0 a γ2 = Φ.l0 γ2 * a0 + Φ.f2 0 a γ2 := by
  unfold f2 interp l0
  rw [lsum_range_succ', lsum_range_succ']
  simp only [if_true, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, if_false]
  grind

theorem l0_ne (h : Φ.Ok) {γ2 : E} (hγ : ∀ j, 1 ≤ j → j ≤ Φ.M2 → γ2 ≠ Φ.e2 j) : Φ.l0 γ2 ≠ 0 := by
  obtain ⟨l, hl, e⟩ := f2_mask h hγ
  have := e 1 fun _ => 0
  rw [f2_l0] at this
  grind

end Fold

namespace Prog
variable {P : Prog E} {Φ : Fold E}

def Hv1 (P : Prog E) (Φ : Fold E) (a b : Nat → E → E) (ς γ x : E) : E :=
  lsum (List.range P.κ) (fun g => ς ^ (g + 1) * in1 Φ ((P.log a b).first γ ς) x (P.sl g)) + in1 Φ ((P.log a b).second γ) x 0
def Hv2 (P : Prog E) (Φ : Fold E) (a b : Nat → E → E) (ς γ γ1 x : E) : E :=
  lsum (List.range P.κ) (fun g => ς ^ (g + 1) * in2 Φ (P.x0.fn a) (P.y0.fn a) ((P.log a b).first γ ς) γ1 x (P.sl g))
    + in2 Φ (P.x0'.fn b) (P.y0'.fn b) ((P.log a b).second γ) γ1 x 0

theorem lz_zero (h : P.Ok Φ) (a b : Nat → E → E) {ς : E} (hς : ς ≠ 0) (γ γ1 γ2 : E)
    (t1 : ∀ k, k < P.n1 → ∀ g, g < P.κ → (P.log a b).err k g = 0) (t2 : ∀ t, t < P.n2 → (P.log a b).err' t = 0)
    (s1 s2 : Nat → E) :
    P.lz Φ a b ς γ γ1 γ2 s1 s2 0
      = lsum (List.range P.κ) (fun g => ς ^ (g + 1) * (P.lx Φ a b ς γ γ1 γ2 (P.sl g) * P.ly Φ a b ς γ γ1 γ2 (P.sl g)))
        + P.lx' Φ a b γ γ1 γ2 0 * P.ly' Φ a b γ γ1 γ2 0
        + Φ.z2 (Φ.z1 0 (fun j => (P.h1 j).fn b 0 + s1 j - P.Hv1 Φ a b ς γ (Φ.e1 j)) γ1)
            (fun j => (P.h2 j).fn b 0 + s2 j - P.Hv2 Φ a b ς γ γ1 (Φ.e2 j)) γ2 := by
  rw [lz_true h a b hς γ γ1 γ2 t1 t2 (s1 := fun j => P.Hv1 Φ a b ς γ (Φ.e1 j) - (P.h1 j).fn b 0)
    (s2 := fun j => P.Hv2 Φ a b ς γ γ1 (Φ.e2 j) - (P.h2 j).fn b 0) (fun j _ _ => by unfold Hv1; grind)
    (fun j _ _ => by unfold Hv2; grind)]
  unfold lz
  rw [← Fold.z2_add, ← Fold.z1_add]
  congr 1
  · congr 1
    · grind
    · funext j; grind
  · funext j; grind

def honSum (P : Prog E) (pt : ι → E) (S D H : List ι) (ς : E) (Q1 Q2 hh : ι → E) : E :=
  lsum H fun i => P.Lsig pt S ς i * Q1 i + if i ∈ D then lag pt D i 0 * (Q2 i - hh i) else 0

theorem honSum_eq {pt : ι → E} {S D H : List ι} (hS : Distinct pt S) (hD : D.Nodup) (hDS : D ⊆ S) (hH : H.Nodup)
    (hHS : H ⊆ S) (ς : E) {n n' : Nat} {Q1 Q2 hh Q1' Q2' hh' : E → E} (h1 : IsPoly n Q1) (h1' : IsPoly n Q1')
    (hn : n ≤ S.length) (h2 : IsPoly n' Q2) (h3 : IsPoly n' hh) (h2' : IsPoly n' Q2') (h3' : IsPoly n' hh')
    (hn' : n' ≤ D.length) (c1 : ∀ j ∈ S, j ∉ H → Q1' (pt j) = Q1 (pt j))
    (c2 : ∀ j ∈ D, j ∉ H → Q2' (pt j) = Q2 (pt j) ∧ hh' (pt j) = hh (pt j))
    (e : hh' 0 - (lsum (List.range P.κ) (fun g => ς ^ (g + 1) * Q1' (P.sl g)) + Q2' 0)
      = hh 0 - (lsum (List.range P.κ) (fun g => ς ^ (g + 1) * Q1 (P.sl g)) + Q2 0)) :
    P.honSum pt S D H ς (fun i => Q1' (pt i)) (fun i => Q2' (pt i)) (fun i => hh' (pt i))
      = P.honSum pt S D H ς (fun i => Q1 (pt i)) (fun i => Q2 (pt i)) fun i => hh (pt i) := by
  have f := foldSum_eq (P := P) hS hD hDS ς (h1'.sub h1) hn (h2'.sub h2) (h3'.sub h3) hn' (lsum_zero S)
  simp only [foldSum] at f
  rw [lsum_subset hS.nodup hH hHS fun j hj hj' => by
    rw [c1 j hj hj']
    split
    · rename_i hd; rw [(c2 j hd hj').1, (c2 j hd hj').2]; grind
    · grind] at f
  have g1 := lsum_sub (List.range P.κ) (fun g => ς ^ (g + 1) * Q1' (P.sl g)) fun g => ς ^ (g + 1) * Q1 (P.sl g)
  rw [lsum_congr (l := List.range P.κ) (g := fun g => ς ^ (g + 1) * Q1' (P.sl g) - ς ^ (g + 1) * Q1 (P.sl g))
    fun g _ => by grind, g1] at f
  have g2 := lsum_sub H
    (fun i => P.Lsig pt S ς i * Q1' (pt i) + if i ∈ D then lag pt D i 0 * (Q2' (pt i) - hh' (pt i)) else 0)
    fun i => P.Lsig pt S ς i * Q1 (pt i) + if i ∈ D then lag pt D i 0 * (Q2 (pt i) - hh (pt i)) else 0
  rw [lsum_congr (l := H) (g := fun i =>
    (P.Lsig pt S ς i * Q1' (pt i) + if i ∈ D then lag pt D i 0 * (Q2' (pt i) - hh' (pt i)) else 0)
      - (P.Lsig pt S ς i * Q1 (pt i) + if i ∈ D then lag pt D i 0 * (Q2 (pt i) - hh (pt i)) else 0))
    fun i _ => by split <;> grind, g2] at f
  unfold honSum
  grind

def _root_.MM.Packed.Aff.on (φ : Aff E) (p : Nat → Prop) : Prop := ∀ q ∈ φ.terms, p q.2

theorem _root_.MM.Packed.Aff.congr_on {φ : Aff E} {p : Nat → Prop} (h : φ.on p) {a b : Nat → E → E} {x y : E}
    (hab : ∀ k, p k → a k x = b k y) : φ.fn a x = φ.fn b y := by
  unfold Aff.fn; rw [lsum_congr fun q hq => by rw [hab _ (h q hq)]]

def ReadsS (P : Prog E) (p : Nat → Prop) : Prop :=
  (∀ k, ∀ q ∈ P.prods k, q.1.on p ∧ q.2.on p) ∧ ∀ k, (P.lin k).on p ∧ (P.mixed k).on p
def ReadsW (P : Prog E) (p : Nat → Prop) : Prop := ∀ k, ∀ q ∈ P.prods' k, q.1.on p ∧ q.2.on p

theorem first_on {p : Nat → Prop} (h : P.ReadsS p) {a a' : Nat → E → E} (b b' : Nat → E → E) {x : E}
    (ha : ∀ k, p k → a k x = a' k x) (γ ς : E) :
    ent1 ((P.log a b).first γ ς) x = ent1 ((P.log a' b').first γ ς) x ∧
      ent2 ((P.log a b).first γ ς) x = ent2 ((P.log a' b').first γ ς) x := by
  have e : ((P.log a b).first γ ς).map (ev x) = ((P.log a' b').first γ ς).map (ev x) := by
    simp only [Log.first, log, List.map_append, List.map_flatMap, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · congr 1
      · congr 1
        funext k
        refine List.map_congr_left fun q hq => ?_
        simp only [Function.comp, ev, Aff.congr_on (h.1 k q hq).1 ha, Aff.congr_on (h.1 k q hq).2 ha]
      · simp only [ev, fun k => Aff.congr_on (h.2 k).1 ha]
    · refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp, ev, fun k => Aff.congr_on (h.2 k).2 ha]
      rfl
  constructor <;> (funext t; simp only [ent1, ent2, e])

theorem second_on {p : Nat → Prop} (h : P.ReadsW p) (a a' : Nat → E → E) {b b' : Nat → E → E} {x : E}
    (hb : ∀ k, p k → b k x = b' k x) (γ : E) :
    ent1 ((P.log a b).second γ) x = ent1 ((P.log a' b').second γ) x ∧
      ent2 ((P.log a b).second γ) x = ent2 ((P.log a' b').second γ) x := by
  have e : ((P.log a b).second γ).map (ev x) = ((P.log a' b').second γ).map (ev x) := by
    simp only [Log.second, log, List.map_flatMap, List.map_map]
    congr 1
    funext k
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp, ev, Aff.congr_on (h k q hq).1 hb, Aff.congr_on (h k q hq).2 hb]
  constructor <;> (funext t; simp only [ent1, ent2, e])

theorem Ok.readsS (h : P.Ok Φ) : P.ReadsS (· < P.nS) := ⟨h.rp, h.rl⟩
theorem Ok.readsW (h : P.Ok Φ) : P.ReadsW (· < P.nW) := h.rp'

end Prog
end MM.Packed
