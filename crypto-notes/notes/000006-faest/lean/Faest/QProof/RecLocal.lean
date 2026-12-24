import Faest.QProof.RecSplit
/-! One query at one point. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {J : Type}

/-- Linear maps `v j y` that together preserve the norm, for each answer `y`. -/
structure Iso (l : List J) (v : J → BitVec m → QState d → QState d) : Prop where
  sub : ∀ j y a b, v j y (qsub a b) = qsub (v j y a) (v j y b)
  av : ∀ j y (f : BitVec m → QState d), v j y (fun w => avg fun a => f a w) = fun w => avg fun a => v j y (f a) w
  norm : ∀ y ψ, lsum l (fun j => qnorm (v j y ψ)) = qnorm ψ

def app (v : J → BitVec m → QState d → QState d) (x : Query) (j : J) (g : PState m d) : PState m d :=
  fun H => v j (H x) (g H)

theorem Iso.comm {l} {v : J → BitVec m → QState d → QState d} (h : Iso l v) {x ws} (hx : x ∉ ws) (j) :
    Comm ws (app v x j) where
  sub g g' := by funext H; exact h.sub ..
  pa y hy g := by
    funext H
    have ne : x ≠ y := fun e => hx (e ▸ hy)
    show (fun w => avg fun a => v j (upd H y a x) (g (upd H y a)) w) = v j (H x) (fun w => avg fun a => g (upd H y a) w)
    rw [h.av]; simp only [upd_ne _ _ ne]

theorem Iso.wt {l} {v : J → BitVec m → QState d → QState d} (h : Iso l v) (L ω x) (g : PState m d) :
    lsum l (fun j => Wt L ω (app v x j g)) = Wt L ω g := by
  unfold Wt E0
  rw [← Es_lsum]
  refine Es_congr fun H => ?_
  simp only [app, lsum_mul_left, h.norm]

theorem qn_tri3 (a b M : QState d) {t : Rat} (ht : 0 < t) :
    qnorm (qsub a M) ≤ (1 + t) * qnorm (qsub a b) + (1 + 1 / t) * (2 * qnorm b + 2 * qnorm M) := by
  simp only [qnorm_eq, ← lsum_mul_left, ← lsum_add]
  refine lsum_mono fun w _ => ?_
  have h1 := Tri.sq (a w - b w) (b w - M w) t ht
  have h2 := sq_pos (b w + M w)
  have h3 := one_div_pos ht
  have h4 : (b w - M w) ^ 2 ≤ 2 * (b w * b w) + 2 * (M w * M w) := by grind
  have h5 := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + 1 / t by grind)
  simp only [qsub]
  generalize 1 / t = u at *
  grind

theorem jensen (g : BitVec m → QState d) :
    qnorm (fun w => avg fun a => g a w) ≤ avg fun a => qnorm (g a) := by
  have := vec_pyth g
  have := avg_nonneg (f := fun a => qnorm (qsub (g a) fun w => avg fun b => g b w)) fun _ => qn_nonneg _
  grind

theorem local_tri {l} {v : J → BitVec m → QState d → QState d} (h : Iso l v) (ω : BitVec m → Rat)
    (h0 : ∀ a, 0 ≤ ω a) {δ r : Rat} (hδ : avg ω ≤ δ) (hr : 5 * δ ≤ r * r) (g : BitVec m → QState d) :
    Tri (lsum l fun j => avg fun a => ω a * qnorm (qsub (v j a (g a)) fun w => avg fun b => v j b (g b) w))
      (avg fun a => ω a * qnorm (qsub (g a) fun w => avg fun b => g b w)) r (avg fun a => qnorm (g a)) := by
  intro t ht
  let gb : QState d := fun w => avg fun b => g b w
  let M : J → QState d := fun j w => avg fun b => v j b (g b) w
  have hM : lsum l (fun j => qnorm (M j)) ≤ avg fun a => qnorm (g a) := by
    refine Rat.le_trans (lsum_mono fun j _ => jensen fun b => v j b (g b)) ?_
    rw [← avg_lsum]; simp only [h.norm]; exact Rat.le_refl
  have hg : qnorm gb ≤ avg fun a => qnorm (g a) := jensen g
  rw [← avg_lsum]
  have key : ∀ a, lsum l (fun j => ω a * qnorm (qsub (v j a (g a)) (M j))) ≤
      (1 + t) * (ω a * qnorm (qsub (g a) gb)) +
        ω a * ((1 + 1 / t) * (2 * qnorm gb + 2 * lsum l fun j => qnorm (M j))) := fun a => by
    have := lsum_mono (l := l) fun j _ => qn_tri3 (v j a (g a)) (v j a gb) (M j) ht
    simp only [← h.sub, lsum_add, lsum_mul_left, h.norm] at this
    have := Rat.mul_le_mul_of_nonneg_left this (h0 a)
    rw [lsum_mul_left]; grind
  refine Rat.le_trans (avg_mono key) ?_
  rw [avg_add, avg_mul_left, avg_mul_right]
  have N0 : 0 ≤ avg fun a => qnorm (g a) := avg_nonneg fun _ => qn_nonneg _
  have w0 := avg_nonneg h0
  have h3 := one_div_pos ht
  have a1 : avg ω * (2 * qnorm gb + 2 * lsum l fun j => qnorm (M j)) ≤ avg ω * (4 * avg fun a => qnorm (g a)) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) w0
  have a2 : (4 * avg ω) * (avg fun a => qnorm (g a)) ≤ r * r * avg fun a => qnorm (g a) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) N0
  have a3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a1 (show _ ≤ r * r * avg fun a => qnorm (g a) by grind))
    (show 0 ≤ 1 + 1 / t by grind)
  generalize 1 / t = u at *
  grind

/-- The same for purified states, when `ω` has small mean over `x`. -/
theorem Wt_tri {l} {v : J → BitVec m → QState d → QState d} (h : Iso l v) {L x} (hx : x ∈ L)
    {ω : Fn m → Rat} (h0 : ∀ H, 0 ≤ ω H) {δ r : Rat} (hr : 5 * δ ≤ r * r) (bad : Fn m → Prop)
    (hb : ∀ H a, bad (upd H x a) ↔ bad H) (h1 : ∀ H, bad H → ω H = 1)
    (hδ : ∀ H, ¬ bad H → avg (fun a => ω (upd H x a)) ≤ δ) (g : PState m d) :
    Tri (lsum l fun j => Wt L (fun H => ind (bad H)) (PA x (app v x j g)) + Wt L ω (PB x (app v x j g)))
      (Wt L (fun H => ind (bad H)) (PA x g) + Wt L ω (PB x g)) r (Wt L (fun _ => 1) g) := by
  unfold Wt E0
  simp only [← Es_add, ← Es_lsum]
  rw [Es_resample hx, Es_resample hx (fun H => _ + _), Es_resample hx (fun H => 1 * _)]
  refine Tri.Es fun H => ?_
  simp only [PB, psub, PA_upd, Rat.one_mul, hb]
  by_cases b : bad H
  · have e : ∀ a, ω (upd H x a) = 1 := fun a => h1 _ ((hb H a).2 b)
    simp only [e, ind_true b, Rat.one_mul, avg_lsum, avg_add, avg_const]
    have p1 := vec_pyth fun a => g (upd H x a)
    have p2 : lsum l (fun j => qnorm (PA x (app v x j g) H) +
        avg fun a => qnorm (qsub (app v x j g (upd H x a)) (PA x (app v x j g) H))) =
        avg fun a => qnorm (g (upd H x a)) := by
      refine (lsum_congr fun j _ => vec_pyth fun a => app v x j g (upd H x a)).trans ?_
      rw [← avg_lsum]
      simp only [app, h.norm]
    rw [p2]
    refine Tri.of_le ?_ ?_ (avg_nonneg fun _ => qn_nonneg _)
    · have := Rat.mul_nonneg (sq_pos r) (avg_nonneg (f := fun a => qnorm (g (upd H x a))) fun _ => qn_nonneg _)
      have p1' : qnorm (PA x g H) + avg (fun a => qnorm (qsub (g (upd H x a)) (PA x g H))) = _ := p1
      grind
    · exact Rat.add_nonneg (qn_nonneg _) (avg_nonneg fun _ => qn_nonneg _)
  · simp only [ind_false b, Rat.zero_mul, Rat.zero_add, avg_lsum]
    have := local_tri h (fun a => ω (upd H x a)) (fun _ => h0 _) (hδ H b) hr fun a => g (upd H x a)
    simp only [app, upd_same]
    refine cast ?_ this
    congr 1
    refine lsum_congr fun j _ => avg_congr fun a => ?_
    congr 3; funext w; simp only [PA, app, upd_same]

theorem Wt_PA_PB_le {L x} (hx : x ∈ L) (g : PState m d) :
    Wt L (fun _ => 1) (PA x g) + Wt L (fun _ => 1) (PB x g) = Wt L (fun _ => 1) g :=
  Wt_pyth hx (fun _ _ => rfl) g

/-- A state that fixes the value at `x` has little weight that is independent of `x`. -/
theorem Wt_thin {L x} (hx : x ∈ L) {g : PState m d} {y} (hg : ∀ H w, g H w ≠ 0 → H x = y) :
    Wt L (fun _ => 1) (PA x g) ≤ 1 / 2 ^ m * Wt L (fun _ => 1) g := by
  unfold Wt E0
  rw [Es_resample hx (fun H => 1 * qnorm (g H)), ← Es_mul_left]
  refine Es_mono fun H => ?_
  have z : ∀ a w, g (upd H x a) w = ind (a = y) * g (upd H x y) w := fun a w => by
    by_cases e : a = y
    · rw [ind_true e, e, Rat.one_mul]
    · rw [ind_false e, Rat.zero_mul]
      exact Classical.byContradiction fun n => e (by simpa using hg _ _ n)
  have c : avg (fun a : BitVec m => ind (a = y)) = 1 / 2 ^ m := by
    rw [avg_ind_eq]; simp [card, Enum.elems]
  have e1 : PA x g H = fun w => 1 / 2 ^ m * g (upd H x y) w := by
    funext w; show avg (fun a => g (upd H x a) w) = _
    rw [avg_congr fun a => z a w, avg_mul_right, c]
  have e2 : ∀ a, 1 * qnorm (g (upd H x a)) = ind (a = y) * qnorm (g (upd H x y)) := fun a => by
    by_cases e : a = y
    · rw [ind_true e, e]
    · rw [ind_false e, Rat.zero_mul, qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by
        rw [z a w, ind_false e]; simp, lsum_zero]; simp
  rw [avg_congr e2, avg_mul_right, c, e1, qnorm_eq, qnorm_eq, ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left]
  exact lsum_mono fun w _ => by grind

end Rc
end Faest
