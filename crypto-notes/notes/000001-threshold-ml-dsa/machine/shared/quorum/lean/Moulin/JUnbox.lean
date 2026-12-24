import Moulin.JUnboxA
/-! The store over the oracle on Pt is the store of the model; collisions are rare. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog E2E E2E.RO Fields MM Classical
attribute [local irreducible] unifT

theorem unbox (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (g : α → Rat) :
    runP (T.via (boxP cd nk cm) ({}, {})) (fun r => g r.1) = (T.out (boxSys K cd nk cm)).E g := by
  refine (via_sm cd nk cm T _ _ tab_nil (fun r => g r.1.1) (fun r => g r.1) fun _ _ _ _ => rfl).trans (Eq.symm ?_)
  rw [out, E_map, E_bind]
  exact (E_map (fun s : KSt K.toKem => (({} : BSt K), s)) (.pure {}) _).trans (E_pure ..)

def isRo : Pt → Nat | .ro _ => 1 | _ => 0
def CollT (τ : Table Pt Big) : Prop := ∃ c c' b b', look τ (.ro c) = some b ∧ look τ (.ro c') = some b' ∧ c ≠ c' ∧ b.y = b'.y
/-- The starts of the answers to calls. -/
def starts : Table Pt Big → List Y
  | [] => []
  | (.ro _, b) :: τ => b.y :: starts τ
  | _ :: τ => starts τ
theorem mem_starts {τ : Table Pt Big} {c : RCall} {b : Big} (h : look τ (.ro c) = some b) : b.y ∈ starts τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨x, a⟩ := e
    rw [look] at h
    split at h
    · next e => subst e; cases h; exact List.mem_cons_self
    · cases x <;> first | exact List.mem_cons_of_mem _ (ih h) | exact ih h
theorem coll_cons {τ : Table Pt Big} {x : Pt} {a : Big} (h : CollT ((x, a) :: τ)) : CollT τ ∨ (isRo x = 1 ∧ a.y ∈ starts τ) := by
  obtain ⟨c, c', b, b', h1, h2, hn, hy⟩ := h
  rw [look] at h1 h2
  split at h1 <;> split at h2
  · next e e' => exact absurd (Pt.ro.inj (e.symm.trans e')) hn
  · next e _ => cases h1; exact .inr ⟨by rw [e]; rfl, hy ▸ mem_starts h2⟩
  · next _ e => cases h2; exact .inr ⟨by rw [e]; rfl, hy ▸ mem_starts h1⟩
  · exact .inl ⟨c, c', b, b', h1, h2, hn, hy⟩
theorem length_starts (τ : Table Pt Big) (x : Pt) (a : Big) : (starts ((x, a) :: τ)).length = (starts τ).length + isRo x := by
  cases x <;> rfl
theorem num_new {w m c n x y p : Rat} (hw : 0 ≤ w) (hn : 0 ≤ n) (hc : c = 0 ∨ c = 1) (hp : p ≤ m * w)
    (h : x ≤ y + (n * (m + c) + n * n) * w + c * p) : x ≤ y + ((n + c) * m + (n + c) * (n + c)) * w := by
  have a := Rat.mul_nonneg hn hw
  rcases hc with rfl | rfl <;> grind
theorem num_old {w m c n x y : Rat} (hw : 0 ≤ w) (hn : 0 ≤ n) (hm : 0 ≤ m) (hc : c = 0 ∨ c = 1) (h : x ≤ y + (n * m + n * n) * w) :
    x ≤ y + ((n + c) * m + (n + c) * (n + c)) * w := by
  have a := Rat.mul_nonneg hn hw
  have b := Rat.mul_nonneg hm hw
  rcases hc with rfl | rfl <;> grind
theorem num_one {x y z a b : Rat} (h1 : x ≤ y + a) (h2 : y ≤ z + b) : x ≤ z + a + b := by grind
theorem le_add_nn {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by grind
theorem le_add_nn' {a b : Rat} (h : 0 ≤ a) : b ≤ a + b := by grind
theorem coll_new (τ : Table Pt Big) (x : Pt) (a : Big) :
    SB.I (CollT ((x, a) :: τ)) ≤ SB.I (CollT τ) + (isRo x : Nat) * SB.I (a.y ∈ starts τ) := by
  have q1 : 0 ≤ ((isRo x : Nat) : Rat) * SB.I (a.y ∈ starts τ) := Rat.mul_nonneg Rat.natCast_nonneg (SB.I_nonneg _)
  by_cases c : CollT ((x, a) :: τ)
  · rw [SB.I_pos c]
    rcases coll_cons c with d | ⟨d, e⟩
    · rw [SB.I_pos d]; exact le_add_nn q1
    · rw [SB.I_pos e, d, Rat.mul_one]; exact le_add_nn' (SB.I_nonneg _)
  · rw [SB.I_neg c]; exact Rat.add_nonneg (SB.I_nonneg _) q1
theorem coll_run {α : Type} {u : List Big} {w : Rat} (hw : 0 ≤ w) (h1 : (unif u).mass = 1)
    (hu : ∀ l : List Y, (unif u).E (fun b => SB.I (b.y ∈ l)) ≤ l.length * w) (T : PP α) (n : Nat) (hT : T.Budget isRo n) (τ : Table Pt Big) :
    (T.run (lazy u) τ).E (fun r => SB.I (CollT r.2)) ≤ SB.I (CollT τ) + ((n : Rat) * (starts τ).length + n * n) * w := by
  have nn : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have pos : ∀ n m : Nat, 0 ≤ ((n : Rat) * m + n * n) * w := fun n m =>
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (nn n) (nn m)) (Rat.mul_nonneg (nn n) (nn n))) hw
  induction T generalizing n τ with
  | ret a => rw [run, E_pure]; exact le_add_nn (pos _ _)
  | coin d k ih =>
    rw [run, E_bind]
    exact E_le_const _ (Rat.add_nonneg (SB.I_nonneg _) (pos _ _)) fun b hb => ih b n (hT b hb) τ
  | ask x k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + isRo x := ⟨n - isRo x, by have := hT.1; omega⟩
    have hk : ∀ a, (k a).Budget isRo j := fun a => (hT.2 a).mono (by omega)
    have hc : ((isRo x : Nat) : Rat) = 0 ∨ ((isRo x : Nat) : Rat) = 1 := by cases x <;> first | exact .inl rfl | exact .inr rfl
    rw [run, E_bind, Rat.natCast_add]
    cases hx : look τ x with
    | some a => rw [E_lazy_some hx]; exact num_old hw (nn _) (nn _) hc (ih a j (hk a) τ)
    | none =>
      rw [E_lazy_none hx]
      refine num_new hw (nn j) hc (hu (starts τ)) (Rat.le_trans (E_mono _ fun a => num_one (ih a j (hk a) _) (coll_new τ x a)) ?_)
      simp only [length_starts, Rat.natCast_add]
      rw [E_add, E_const, h1, Rat.one_mul, E_mul_left]

theorem budget_ro {α : Type} {s : BK} {c : RCall} {f : BK → Big → PP α} {n : Nat} (h : ∀ s b, (f s b).Budget isRo n) :
    (roP s c f).Budget isRo (n + 1) := ⟨Nat.le_add_left .., fun _ => h _ _⟩
theorem budget_key {α : Type} {nk : Nat} {s : BK} {p : Party} {f : BK → Bytes × Bytes → PP α} {n : Nat}
    (h : ∀ s b, (f s b).Budget isRo n) : (keyP nk s p f).Budget isRo n := by
  unfold keyP
  split
  · exact h _ _
  · split
    · exact budget_fail _ _
    · exact ⟨Nat.zero_le _, fun _ => h _ _⟩
theorem budget_tags {α : Type} {th : Y} {i : Place} {w : Wt} (l : List (Place × Nat)) (s : BK) {f : BK → List Bytes → PP α} {n : Nat}
    (h : ∀ s b, (f s b).Budget isRo n) : (tagsP th i w l s f).Budget isRo (n + l.length) := by
  induction l generalizing s f with
  | nil => exact h _ _
  | cons x l ih => exact budget_ro (n := n + l.length) fun s a => ih s fun s r => h _ _
theorem budget_box (cd : Codec) (nk cm : Nat) (s : BK) (q : BQ K) : (boxP cd nk cm s q).Budget isRo q.isCall := by
  cases q with
  | hash x => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | hedge p => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | ek p => unfold boxP; refine budget_key fun _ _ => ?_; trivial
  | dec p ct => unfold boxP; refine budget_key fun _ _ => ?_; trivial
  | enc sv tk i j p =>
    unfold boxP
    refine budget_key fun s x => ?_
    split
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · split
      · exact budget_fail _ _
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | pair a b i j cx lo hi => exact ⟨Nat.le_succ 1, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
  | vkey th i w l =>
    unfold boxP
    refine Budget.mono (budget_tags (n := 0) l s fun _ _ => ?_) (by simp [BQ.isCall]); trivial
  | «seal» sk th i w m hs => exact ⟨Nat.le_add_left 1 (hs.length + 1), fun _ => trivial⟩
  | sum sk b => trivial
  | mention y | tell y => trivial
  | _ => exact ⟨Nat.le_refl _, fun _ => trivial⟩
theorem budget_boxed (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (n : Nat) (hT : T.Budget BQ.isCall n) (s : BK) :
    (T.via (boxP cd nk cm) s).Budget isRo n := by
  induction T generalizing n s with
  | ret a => trivial
  | ask q k ih =>
    exact (budget_bind (budget_box cd nk cm s q) fun r => ih r.1 _ (hT.2 r.1) r.2).mono (by have := hT.1; omega)
  | coin d k ih => exact fun b hb => ih b n (hT b hb) s

theorem num_end (n w : Rat) : 0 + (n * ((0 : Nat) : Rat) + n * n) * (1 / w) = n ^ 2 / w := by
  rw [Rat.div_def, Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl]; grind
theorem coll_le (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (n : Nat) (hT : T.Budget BQ.isCall n) :
    runP (T.via (boxP cd nk cm) ({}, {})) (fun r => ind (decide (Coll r.2.1.ro))) ≤ (n : Rat) ^ 2 / 2 ^ 512 := by
  have a := via_sm cd nk cm T _ _ tab_nil (fun r => ind (decide (Coll r.1.2.1.ro))) (fun r => SB.I (Coll r.2.1.ro))
    fun _ _ _ _ => (SB.I_eq _).symm
  have b := via_sm cd nk cm T _ _ tab_nil (fun r => SB.I (CollT r.2)) (fun r => SB.I (Coll r.2.1.ro)) fun _ s τ h => by
    simp only [Coll, CollT, h.ro]
  have c := coll_run (SB.w_nonneg 512) (big_unif ▸ SB.big_mass) (fun l => Rat.le_trans (le_of_eq'
    ((E_bigY fun y => SB.I (y ∈ l)).trans (by rw [← y_unif]; rfl))) (SB.P_mem_y l)) _ n (budget_boxed cd nk cm T n hT ({}, {})) []
  rw [SB.I_neg (p := CollT []) fun ⟨_, _, _, _, h, _⟩ => nomatch h] at c
  refine Rat.le_trans (le_of_eq' (a.trans b.symm)) (Rat.le_trans c (le_of_eq' ?_))
  exact num_end _ _
end Threshold.Moulin
