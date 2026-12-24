import Aggregate.Circuit.Statement.Fidelity.OuterMeaning
import Aggregate.Circuit.Statement.Fidelity.Values
open Aggregate.Iop.MessageClaim

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K} {α β : Type}

theorem Spec.both {p : M R α} {Φ Ψ : α → Prop} (h : Spec X σ p Φ) (h' : Spec X σ p Ψ) :
    Spec X σ p fun a => Φ a ∧ Ψ a := fun s g => ⟨(h s g).1, (h s g).2, (h' s g).2⟩

theorem absorbed_free (id : ℕ) (m : List (Option (Lc R))) :
    List.Forall₂ (fun x a => x = none → ∃ v, a = var X.O v) m (absorbed X.O id m) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [absorbed], fun i _ _ hv => ?_⟩
  simp only [List.get_eq_getElem] at hv
  exact ⟨unitCol id i, by simp [absorbed, hv]⟩

theorem spec_calls_free (loop : Bool) (n : ℕ) (m : List (Option (Lc R))) (cap : ℕ → Lc R) :
    Spec X σ (calls X.O loop n m cap) fun r =>
      List.Forall₂ (fun x a => x = none → ∃ v, a = var X.O v) m r.1 := by
  induction n generalizing m cap with
  | zero =>
    unfold calls
    exact (spec_flushIf _).bind fun _ => (spec_unitA m cap).bind fun id => (spec_flushIf _).bind fun _ =>
      .pure fun _ _ _ _ => absorbed_free id m
  | succ n ih =>
    unfold calls
    refine spec_flush.bind fun _ => (spec_unitA _ cap).bind fun id =>
      (ih (m.drop 16) _).bind fun r => .pure fun _ hr _ _ => ?_
    have := List.rel_append (absorbed_free (X := X) id (m.take 16)) hr
    simpa only [List.take_append_drop] using this

theorem spec_hashIn_free (dom : ℕ) (m : List (Option (Lc R))) :
    Spec X σ (hashIn X.O (salt X.O) dom m) fun r =>
      List.Forall₂ (fun x a => x = none → ∃ v, a = var X.O v) m r.1 :=
  (spec_calls_free _ _ m _).bind fun _ => .pure fun _ h => h

theorem hold_vars {l : List (Lc R)} (h : ∀ a ∈ l, ∃ v, a = var X.O v) : Hold σ l (l.map (vk σ)) := by
  rw [Hold, List.map_map]
  exact List.map_congr_left fun a ha => by
    obtain ⟨v, rfl⟩ := h a ha
    simp [vk_var]

theorem hold_said {l : List (Lc R)} {a n : ℕ} (hl : l.length = n)
    (h : ∀ i < n, ev σ (l.getD i []) = algebraMap K R (σ (stmt (a + i)))) : Hold σ l (said σ a n) := by
  refine List.ext_getElem (by simp [said, hl]) fun i h1 _ => ?_
  have hi : i < l.length := by simpa using h1
  have := h i (hl ▸ hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  simpa [said] using this

theorem Hold.vk {l : List (Lc R)} {w : List K} (h : Hold σ l w) : l.map (Fidelity.vk σ) = w := by
  induction l generalizing w with
  | nil => cases w <;> simp_all [Hold]
  | cons a l ih =>
    cases w with
    | nil => simp [Hold] at h
    | cons k w =>
      simp only [Hold, List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, vk_eq h.1, ih h.2]

theorem spec_demand (b : Bool) : Spec X σ (demand (R := R) b) fun _ => b = true := fun _ g =>
  have h := Bool.or_eq_false_iff.1 g.ok
  ⟨⟨h.1, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩, by simpa using h.2⟩

theorem order_from {R β : Type} [Add R] [Mul R] (f : InnerRows R β × ℕ → List (Claim R))
    (ls : List (InnerRows R β)) (n : ℕ) (h : ∀ l ∈ ls, ∀ c, (f (l, c)).length = 6) :
    ((ls.zipIdx n).flatMap f).length = 6 * ls.length ∧ ∀ c l, ls[c]? = some l → ∀ i < 6,
      ((ls.zipIdx n).flatMap f)[6 * c + i]? = (f (l, n + c))[i]? := by
  induction ls generalizing n with
  | nil => simp
  | cons a ls ih =>
    have ha := h a List.mem_cons_self n
    obtain ⟨i1, i2⟩ := ih (n + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)
    rw [List.zipIdx_cons, List.flatMap_cons]
    refine ⟨by rw [List.length_append, ha, i1, List.length_cons]; omega, fun c l hl i hi => ?_⟩
    cases c with
    | zero =>
      obtain rfl : a = l := by simpa using hl
      simp [List.getElem?_append_left (ha ▸ hi)]
    | succ c =>
      rw [List.getElem?_append_right (by omega), ha, show 6 * (c + 1) + i - 6 = 6 * c + i by omega,
        i2 c l (by simpa using hl) i hi, show n + 1 + c = n + (c + 1) by omega]

theorem resize_eq {R : Type} (l : List (Lc R)) (n : ℕ) (h : l.length ≤ n) :
    resize l n = l ++ List.replicate (n - l.length) [] := List.take_of_length_le (by simp; omega)

theorem point_sound : PointStmt := by
  intro K R _ _ _ X σ MU M Cz c slot row L h1 hrow hfit hzo hzc
  simp only [pointFits, decide_eq_true_eq, hrow] at hfit
  obtain ⟨-, hmu, -, hm, -⟩ := hfit
  have hb : ∀ x n i, i < n → ev σ ((bitForms X.O x n).getD i []) = bits x i := fun x n i hi => by
    simp only [bitForms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, bits]
    cases x.testBit i <;> simp [ev_const h1, X.one, ClaimFold.bit]
  have lb : ∀ x n, (bitForms X.O x n).length = n := fun x n => by simp [bitForms]
  have rz : ∀ (l : List (Lc R)) n i, l.length ≤ i → (l ++ List.replicate n []).getD i [] = [] := by
    intro l n i hi
    rw [List.getD_append_right _ _ _ _ hi, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  unfold stackPoint
  dsimp only
  rw [resize_eq (bitForms X.O c 2 ++ slot) MU (by simp [lb]; omega)]
  generalize hA : bitForms X.O c 2 ++ slot ++ List.replicate (MU - (bitForms X.O c 2 ++ slot).length) [] = A
  have lA : A.length = MU := by rw [← hA]; simp [lb]; omega
  rw [resize_eq _ _ (by simp [lA, hrow]; omega)]
  generalize hB : A ++ row.take 4 ++ row.drop 6 = B
  have lB : B.length = MU + 18 := by rw [← hB]; simp [lA, hrow]
  refine List.ext_getElem (by simp [lB, lb, hrow]; omega) fun x hx hx' => ?_
  have hx6 : x < MU + M + 6 := by rwa [List.length_ofFn] at hx'
  rw [List.getElem_map, List.getElem_ofFn, ← List.getD_eq_getElem (d := [])]
  simp only [claim, point, pad, rowOf, selOf, OfNat.ofNat_ne_zero,
    if_false, lt_irrefl]
  have lC : (B ++ List.replicate (MU + M - B.length) []).length = MU + M := by simp [lB]; omega
  by_cases x2 : x < MU + M
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    by_cases x3 : x < MU + 18
    · rw [List.getD_append _ _ _ _ (by omega), ← hB]
      by_cases x1 : x < MU
      · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega), if_pos x1, ← hA]
        by_cases y : x < slot.length + 2
        · rw [if_pos y, List.getD_append _ _ _ _ (by simp [lb]; omega)]
          by_cases y2 : x < 2
          · rw [if_pos y2, List.getD_append _ _ _ _ (by simp [lb]; omega), hb _ _ _ y2]
          · rw [if_neg y2, List.getD_append_right _ _ _ _ (by simp [lb]; omega), lb, hzo _ (by omega)]
        · rw [if_neg y, rz _ _ _ (by simp [lb]; omega), ev_nil]
      · rw [if_neg x1, if_pos x2, if_pos (by omega)]
        by_cases y : x - MU < 4
        · rw [if_pos y, List.getD_append _ _ _ _ (by simp [lA, hrow]; omega),
            List.getD_append_right _ _ _ _ (by omega), lA, hzc _ (by omega)]
          simp [List.getD_eq_getElem?_getD, y]
        · rw [if_neg y, List.getD_append_right _ _ _ _ (by simp [lA, hrow]; omega), hzc _ (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_append, lA,
            List.length_take, hrow]
          rw [show 6 + (x - (MU + min 4 20)) = x - MU + 2 by omega]
    · rw [rz _ _ _ (by omega), if_neg (by omega), if_pos x2, if_neg (by omega), ev_nil]
  · rw [if_neg (by omega), if_neg x2]
    by_cases x4 : x < MU + M + 2
    · rw [if_pos x4, List.getD_append _ _ _ _ (by simp [lB, hrow]; omega),
        List.getD_append_right _ _ _ _ (by omega), lC, hzc _ (by omega)]
      simp [List.getD_eq_getElem?_getD, show x - (MU + M) < 2 by omega]
    · rw [if_neg x4, List.getD_append_right _ _ _ _ (by simp [lB, hrow]; omega), List.length_append, lC,
        hb _ _ _ (by simp [hrow]; omega)]
      simp [hrow]

end Aggregate.Iop.Fidelity
