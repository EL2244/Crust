import Sylvanite.Proof.Math.Uc.QConjDefs
import Sylvanite.Proof.Math.Uc.QConjComm
/-! The change of frame between the two games, and how it commutes with each operation. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Ren
open Function
variable {K Q A Ref Key : Type} {RK : K → Type} [DecidableEq Ref] [DecidableEq K]
  [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Nonempty A] [DecidableEq Q] [Fintype A] {M : Reg K}
  {D : Finset Q} (X : Ren RK Q Ref Key) (hD : X.Closed D)

/-- The joint basis: register, inner database, outer database. -/
abbrev B (RK : K → Type) [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] (M : Reg K) (A : Type)
    (D : Finset Q) := Bas (fun _ => A) (M.withDb RK D)

abbrev DQ (A : Type) (D : Finset Q) := D → Option A

def tD (κ : Ref → Option Key) (x : D) : D := ⟨X.turn κ x, hD.turn κ x.2⟩

theorem tD_tD (κ) (x : D) : X.tD hD κ (X.tD hD κ x) = x := Subtype.ext (X.turn_turn κ x)

/-- The registers of the outer database, permuted. -/
def perm (κ : Ref → Option Key) : Equiv.Perm (DQ A D) where
  toFun d := d ∘ X.tD hD κ
  invFun d := d ∘ X.tD hD κ
  left_inv d := funext fun x => congrArg d (X.tD_tD hD κ x)
  right_inv d := funext fun x => congrArg d (X.tD_tD hD κ x)

/-- The frame for keys `κ` that depend on the inner database. -/
noncomputable def fr (κ : Db RK M → Ref → Option Key) : Lin (B RK M A D) :=
  LinearMap.funLeft ℂ ℂ fun b => (b.1, X.perm hD (κ b.1.2) b.2)

theorem fr_apply (κ) (ψ : Vec (B RK M A D)) (b) :
    X.fr hD κ ψ b = ψ (b.1, X.perm hD (κ b.1.2) b.2) := rfl

theorem nsq_fr (κ) (ψ : Vec (B RK M A D)) : nsq (X.fr hD κ ψ) = nsq ψ :=
  nsq_comp_equiv (Equiv.prodCongrRight fun w : Bas RK M => X.perm (A := A) hD (κ w.2)) ψ

open Classical in
/-- An operator on the register and the inner database. -/
noncomputable def inn (T : Lin (Bas RK M)) : Lin (B RK M A D) :=
  onW (M := M.withDb RK D) (@LinearMap.toMatrix' _ _ _ _ (Classical.decEq _) _ T)

theorem inn_apply (T : Lin (Bas RK M)) (ψ : Vec (B RK M A D)) (b) :
    inn T ψ b = T (fun w => ψ (w, b.2)) b.1 :=
  congrFun (@LinearMap.toMatrix'_mulVec _ _ _ _ (Classical.decEq _) _ T fun w => ψ (w, b.2)) b.1

theorem nsq_slices (ψ : Vec (B RK M A D)) : nsq ψ = ∑ d, nsq fun w => ψ (w, d) :=
  Fintype.sum_prod_type_right _

theorem sum_nsq_inn {γ : Type} [Fintype γ] (T : γ → Lin (Bas RK M))
    (h : ∀ φ, ∑ i, nsq (T i φ) ≤ nsq φ) (ψ : Vec (B RK M A D)) : ∑ i, nsq (inn (T i) ψ) ≤ nsq ψ := by
  simp only [nsq_slices (ψ := inn _ _), inn_apply]
  rw [Finset.sum_comm, nsq_slices]
  exact Finset.sum_le_sum fun d _ => h _

theorem nsq_inn_le {T : Lin (Bas RK M)} (h : ∀ φ, nsq (T φ) ≤ nsq φ) (ψ : Vec (B RK M A D)) :
    nsq (inn T ψ) ≤ nsq ψ := by
  simpa using sum_nsq_inn (γ := Unit) (fun _ => T) (by simpa using h) ψ

/-- The frame commutes with `inn T` when the value of `T` at `b` depends only on states with the keys that `κ'` gives `b`. -/
theorem fr_inn {T : Lin (Bas RK M)} {κ κ' : Db RK M → Ref → Option Key}
    (h : ∀ (φ φ' : Vec (Bas RK M)) b, (∀ b', κ b'.2 = κ' b.2 → φ b' = φ' b') → T φ b = T φ' b)
    (ψ : Vec (B RK M A D)) : X.fr hD κ' (inn T ψ) = inn T (X.fr hD κ ψ) := by
  funext b
  rw [fr_apply, inn_apply, inn_apply]
  exact h _ _ _ fun b' e => by rw [fr_apply, e]

theorem fr_onW (κ) (T) (ψ : Vec (B RK M A D)) :
    X.fr hD κ (inn (onW T) ψ) = inn (onW T) (X.fr hD κ ψ) :=
  X.fr_inn hD (fun _ _ _ h => Finset.sum_congr rfl fun w _ => by rw [h (w, _) rfl]) ψ

theorem fr_ctrl (κ) (L q) (ψ : Vec (B RK M A D)) :
    X.fr hD κ (inn (ctrl L q) ψ) = inn (ctrl L q) (X.fr hD κ ψ) :=
  X.fr_inn hD (fun _ _ b h => h (src L q b, b.2) rfl) ψ

theorem fr_proj {κ κ'} {p : Bas RK M → Prop} (hp : ∀ b, p b → κ b.2 = κ' b.2) (ψ : Vec (B RK M A D)) :
    X.fr hD κ' (inn (proj p) ψ) = inn (proj p) (X.fr hD κ ψ) :=
  X.fr_inn hD (fun _ _ b h => by
    classical
    rw [proj_apply, proj_apply]; split_ifs with e
    exacts [h b (hp b e), rfl]) ψ

theorem fr_take (κ) (x r) (ψ : Vec (B RK M A D)) :
    X.fr hD (fun db => κ (update db x (some r))) (inn (take x r) ψ) = inn (take x r) (X.fr hD κ ψ) :=
  X.fr_inn hD (fun _ _ b h => by
    rw [take_apply, take_apply]; split_ifs
    exacts [h _ rfl, rfl]) ψ

/-! ### The commutator -/

/-- The keys `κ` and `κ'` differ on a column that is not empty. -/
def Moves (κ κ' : Ref → Option Key) (d : DQ A D) : Prop :=
  ∃ x : D, d x ≠ none ∧ κ (X.col x) ≠ κ' (X.col x)

theorem moves_perm (κ κ' κ₀) (d : DQ A D) : X.Moves κ κ' (X.perm hD κ₀ d) ↔ X.Moves κ κ' d :=
  ⟨fun ⟨x, h, e⟩ => ⟨X.tD hD κ₀ x, h, by simpa [tD, col_turn] using e⟩,
   fun ⟨x, h, e⟩ => ⟨X.tD hD κ₀ x, by simpa [perm, tD_tD] using h, by simpa [tD, col_turn] using e⟩⟩

theorem perm_eq {κ κ'} {d : DQ A D} (h : ¬ X.Moves κ κ' d) : X.perm hD κ d = X.perm hD κ' d := by
  funext x
  by_cases e : κ (X.col x) = κ' (X.col x)
  · exact congrArg d (Subtype.ext (by simp [tD, turn, e]))
  · have : ∀ κ₀, d (X.tD hD κ₀ x) = none := fun κ₀ => by_contra fun n =>
      h ⟨_, n, by simpa [tD, col_turn] using e⟩
    exact (this κ).trans (this κ').symm

/-- On the states of `ψ`, a new entry at `x` moves a column with probability at most `e`. -/
def Still (κ : Db RK M → Ref → Option Key) (x : M.D) (e : ℝ≥0∞) (ψ : Vec (B RK M A D)) : Prop :=
  ∀ b, ψ b ≠ 0 → ∀ db, Pr (unif RK x.1)
    (fun u => X.Moves (κ (update db x (some u))) (κ (update db x none)) b.2) ≤ e

theorem comm_at (κ) (t : M.W → Option M.D) {e} {ψ : Vec (B RK M A D)}
    (h : ∀ w x, t w = some x → X.Still κ x e ψ) :
    nsq (fun b : B RK M A D => (t b.1.1).elim 0 fun x =>
      X.fr hD κ (inn (swap x) ψ) b - inn (swap x) (X.fr hD κ ψ) b) ≤ 32 * e * nsq ψ := by
  classical
  have split : ∀ F : B RK M A D → ℝ≥0∞, ∑ b, F b =
      ∑ w, ∑ b : Bas RK M, if b.1 = w then ∑ d, F (b, d) else 0 := fun F => by
    rw [Finset.sum_comm, Fintype.sum_prod_type]; simp
  rw [nsq, nsq, split, split fun b => ‖ψ b‖ₑ ^ 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  cases hw : t w with
  | none =>
    refine (Finset.sum_eq_zero fun b _ => ?_).trans_le zero_le
    split_ifs with hb
    · simp [hb, hw]
    · rfl
  | some x =>
    rw [sum_fibre x, sum_fibre x fun b => if b.1 = w then _ else 0, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b.1 = w
    · split_ifs
      · have := comm_perm (vec x.1) (nsq_vec x.1) (fun o => X.perm (A := A) hD (κ (update b.2 x o))) none
          (fun d o => X.Moves (κ (update b.2 x o)) (κ (update b.2 x none)) d)
          (fun _ d => funext fun o => propext (X.moves_perm hD ..)) (fun o d n => X.perm_eq hD n)
          (fun o d => ψ (put b x o, d)) (e := e) fun o d n => by
            refine le_trans (le_of_eq ?_) (h w x hw _ n b.2)
            rw [pr_eq_ex, ex_unif_eq, nsq, Fintype.sum_option]
            have : ¬ X.Moves (κ (update b.2 x none)) (κ (update b.2 x none)) d := fun ⟨_, _, e⟩ => e rfl
            simp only [this, if_false, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, zero_add]
            exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        refine le_trans (le_of_eq ?_) this
        refine Finset.sum_congr rfl fun o _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [hb, hw, Option.elim, fr_apply, inn_apply, swap_put]
        rw [← enorm_neg]
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 2; ring
      · simp
    · simp [hb]

theorem comm_swap' (κ) {x e} {ψ : Vec (B RK M A D)} (h : X.Still κ x e ψ) :
    nsq (X.fr hD κ (inn (swap x) ψ) - inn (swap x) (X.fr hD κ ψ)) ≤ 32 * e * nsq ψ :=
  X.comm_at hD κ (fun _ => some x) fun _ _ e => by cases e; exact h

theorem comm_swapAt' (κ) {L q e} {ψ : Vec (B RK M A D)}
    (h : ∀ w x, target L q w = some x → X.Still κ x e ψ) :
    nsq (X.fr hD κ (inn (swapAt L q) ψ) - inn (swapAt L q) (X.fr hD κ ψ)) ≤ 32 * e * nsq ψ := by
  refine le_trans (le_of_eq ?_) (X.comm_at hD κ _ h)
  congr 1; funext b
  cases ht : target L q b.1.1 with
  | none => simp [fr_apply, inn_apply, swapAt_of_none ht]
  | some x => simp [fr_apply, inn_apply, swapAt_of_some ht]

/-! ### The outer oracle -/

theorem fr_put (κ : Db RK M → Ref → Option Key) (ψ : Vec (B RK M A D)) (b : B RK M A D) (x : D) (o) :
    X.fr hD κ ψ (put b (X.tD hD (κ b.1.2) x) o) = ψ (put (b.1, X.perm hD (κ b.1.2) b.2) x o) := by
  rw [fr_apply]
  congr 2
  funext y
  by_cases e : y = x
  · subst e; simp [perm]
  · have : X.tD hD (κ b.1.2) y ≠ X.tD hD (κ b.1.2) x := fun n => e (by
      rw [← X.tD_tD hD _ y, n, tD_tD])
    simp [perm, update_of_ne e, update_of_ne this]

theorem swap_fr (κ : Db RK M → Ref → Option Key) (ψ : Vec (B RK M A D)) (b : B RK M A D) (x : D) :
    swap (M := M.withDb RK D) (X.tD hD (κ b.1.2) x) (X.fr hD κ ψ) b =
      X.fr hD κ (swap (M := M.withDb RK D) x ψ) b := by
  have : ∀ q q' : Q, vec (R := fun _ => A) q = vec (R := fun _ => A) q' := fun _ _ =>
    funext fun o => by cases o <;> rfl
  simp only [swap_apply, fr_put, this _ x.1]; rfl

/-- The tables of the two games. -/
def Logs (κ : Ref → Option Key) (LA LB : Log Q fun _ => A) : Prop :=
  ∀ q, LB.get (X.turn κ q) = LA.get q

theorem view_turn {κ LA LB} (h : X.Logs κ LA LB) (d : DQ A D) (q) :
    view (M := M.withDb RK D) LB d (X.turn κ q) = view (M := M.withDb RK D) LA (X.perm hD κ d) q := by
  unfold view
  rw [h]
  by_cases e : q ∈ D
  · rw [dif_pos e, dif_pos (hD.turn κ e)]; rfl
  · rw [dif_neg e, dif_neg fun n => e (by simpa [turn_turn] using hD.turn κ n)]

variable {L : Log K RK} {F : Fixed Ref Key} {LA LB : Log Q fun _ => A}

/-- The keys in force, by the inner database. -/
abbrev keys (L : Log K RK) (F : Fixed Ref Key) (db : Db RK M) := X.force F (view L db)

theorem fr_cquery (m : Mixed RK M (fun _ => A) D) (h : ∀ v, X.Logs (X.force F v) LA LB)
    (ψ : Vec (B RK M A D)) : X.fr hD (X.keys L F) (cquery LA (m.mid L) ψ) =
      cquery LB (X.turned hD m L F) (X.fr hD (X.keys L F) ψ) := by
  have ht : ∀ w : Bas RK M, target LB (X.turned hD m L F) w =
      (target LA (m.mid L) w).map (X.tD hD (X.keys L F w.2)) := fun w => Option.ext fun x => by
    rw [target_eq_some, Option.map_eq_some_iff]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨c, e, e'⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨⟨c, m.dom _ _ e⟩, target_eq_some.2 ⟨e, by rw [← h, e', h2]⟩, Subtype.ext e'⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := target_eq_some.1 hy
      exact ⟨congrArg (Option.map _) h1, (h _ _).trans h2⟩
  have hs : ∀ φ, X.fr hD (X.keys L F) (swapAt LA (m.mid L) φ) =
      swapAt LB (X.turned hD m L F) (X.fr hD (X.keys L F) φ) := fun φ => funext fun b => by
    cases e : target LA (m.mid L) b.1 with
    | none => rw [swapAt_of_none (by rw [ht, e]; rfl), fr_apply]; exact swapAt_of_none (by exact e) _
    | some x => rw [swapAt_of_some (by rw [ht, e]; rfl), swap_fr, fr_apply, fr_apply]; exact swapAt_of_some (by exact e) _
  have hc : ∀ φ, X.fr hD (X.keys L F) (ctrl LA (m.mid L) φ) =
      ctrl LB (X.turned hD m L F) (X.fr hD (X.keys L F) φ) := fun φ => funext fun b => by
    have : (view (M := M.withDb RK D) LB b.2).total ∘ X.turn (X.keys L F b.1.2) =
        (view (M := M.withDb RK D) LA (X.perm hD (X.keys L F b.1.2) b.2)).total :=
      funext fun q => by simp only [comp, Part.total, X.view_turn hD (h _)]
    rw [fr_apply, ctrl_apply, ctrl_apply, fr_apply]
    simp only [src, turned, Mixed.mid, Equiv.prodCongrLeft_symm]
    rw [← this]; rfl
  rw [cquery_eq, cquery_eq, hs, hc, hs]

theorem fr_read {κ : Db RK M → Ref → Option Key} {x y : D} (h : ∀ db, X.tD hD (κ db) x = y) (r)
    (ψ : Vec (B RK M A D)) :
    X.fr hD κ (take (M := M.withDb RK D) x r (swap (M := M.withDb RK D) x ψ)) =
      take (M := M.withDb RK D) y r (swap (M := M.withDb RK D) y (X.fr hD κ ψ)) := by
  have : swap (M := M.withDb RK D) y (X.fr hD κ ψ) = X.fr hD κ (swap (M := M.withDb RK D) x ψ) :=
    funext fun b => by rw [← h b.1.2, swap_fr]
  rw [this]
  funext b
  rw [take_apply, ← h b.1.2, fr_put]; rfl

end Sylvanite.Quantum.Ren
