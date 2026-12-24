import Moulin.JUnbox
import Model.PH.PtWalk
/-! Collisions on 64 bytes among the points of a class. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog E2E E2E.RO Fields MM Classical
attribute [local irreducible] unifT

def isC : Pt → Nat | .h x => cls x | _ => 0
theorem isC_01 (x : Pt) : isC x = 0 ∨ isC x = 1 := by
  cases x <;> first | exact .inl rfl | skip
  unfold isC cls; dsimp only; split
  · exact .inr rfl
  · exact .inl rfl
def Meet (τ : Table Pt Big) : Prop :=
  ∃ x x' b b', isC x = 1 ∧ isC x' = 1 ∧ look τ x = some b ∧ look τ x' = some b' ∧ x ≠ x' ∧ b.take 64 = b'.take 64
def fronts : Table Pt Big → List Bytes
  | [] => []
  | e :: τ => if isC e.1 = 1 then e.2.take 64 :: fronts τ else fronts τ
theorem mem_fronts {τ : Table Pt Big} {x : Pt} {b : Big} (c : isC x = 1) (h : look τ x = some b) : b.take 64 ∈ fronts τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨y, a⟩ := e
    rw [look] at h
    rw [fronts]
    split at h
    · next e => subst e; cases h; rw [if_pos c]; exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (ih h)
      · exact ih h
theorem meet_cons {τ : Table Pt Big} {x : Pt} {a : Big} (h : Meet ((x, a) :: τ)) : Meet τ ∨ (isC x = 1 ∧ a.take 64 ∈ fronts τ) := by
  obtain ⟨c, c', b, b', k1, k2, h1, h2, hn, hy⟩ := h
  rw [look] at h1 h2
  split at h1 <;> split at h2
  · next e e' => exact absurd (e.symm.trans e') hn
  · next e _ => cases h1; exact .inr ⟨e ▸ k1, hy ▸ mem_fronts k2 h2⟩
  · next _ e => cases h2; exact .inr ⟨e ▸ k2, hy ▸ mem_fronts k1 h1⟩
  · exact .inl ⟨c, c', b, b', k1, k2, h1, h2, hn, hy⟩
theorem length_fronts (τ : Table Pt Big) (x : Pt) (a : Big) : (fronts ((x, a) :: τ)).length = (fronts τ).length + isC x := by
  rw [fronts]
  rcases isC_01 x with e | e
  · rw [if_neg (by rw [e]; decide), e]; rfl
  · rw [if_pos e, e]; rfl
theorem meet_new (τ : Table Pt Big) (x : Pt) (a : Big) :
    SB.I (Meet ((x, a) :: τ)) ≤ SB.I (Meet τ) + (isC x : Nat) * SB.I (a.take 64 ∈ fronts τ) := by
  have q1 : 0 ≤ ((isC x : Nat) : Rat) * SB.I (a.take 64 ∈ fronts τ) := Rat.mul_nonneg Rat.natCast_nonneg (SB.I_nonneg _)
  by_cases c : Meet ((x, a) :: τ)
  · rw [SB.I_pos c]
    rcases meet_cons c with d | ⟨d, e⟩
    · rw [SB.I_pos d]; exact le_add_nn q1
    · rw [SB.I_pos e, d, Rat.mul_one]; exact le_add_nn' (SB.I_nonneg _)
  · rw [SB.I_neg c]; exact Rat.add_nonneg (SB.I_nonneg _) q1
theorem meet_run {α : Type} {u : List Big} {w : Rat} (hw : 0 ≤ w) (h1 : (unif u).mass = 1)
    (hu : ∀ l : List Bytes, (unif u).E (fun b => SB.I (b.take 64 ∈ l)) ≤ l.length * w) (T : PP α) (n : Nat) (hT : T.Budget isC n)
    (τ : Table Pt Big) :
    (T.run (lazy u) τ).E (fun r => SB.I (Meet r.2)) ≤ SB.I (Meet τ) + ((n : Rat) * (fronts τ).length + n * n) * w := by
  have nn : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have pos : ∀ n m : Nat, 0 ≤ ((n : Rat) * m + n * n) * w := fun n m =>
    Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (nn n) (nn m)) (Rat.mul_nonneg (nn n) (nn n))) hw
  induction T generalizing n τ with
  | ret a => rw [run, E_pure]; exact le_add_nn (pos _ _)
  | coin d k ih =>
    rw [run, E_bind]
    exact E_le_const _ (Rat.add_nonneg (SB.I_nonneg _) (pos _ _)) fun b hb => ih b n (hT b hb) τ
  | ask x k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + isC x := ⟨n - isC x, by have := hT.1; omega⟩
    have hk : ∀ a, (k a).Budget isC j := fun a => (hT.2 a).mono (by omega)
    have hc : ((isC x : Nat) : Rat) = 0 ∨ ((isC x : Nat) : Rat) = 1 := (isC_01 x).imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
    rw [run, E_bind, Rat.natCast_add]
    cases hx : look τ x with
    | some a => rw [E_lazy_some hx]; exact num_old hw (nn _) (nn _) hc (ih a j (hk a) τ)
    | none =>
      rw [E_lazy_none hx]
      refine num_new hw (nn j) hc (hu (fronts τ)) (Rat.le_trans (E_mono _ fun a => num_one (ih a j (hk a) _) (meet_new τ x a)) ?_)
      simp only [length_fronts, Rat.natCast_add]
      rw [E_add, E_const, h1, Rat.one_mul, E_mul_left]
theorem meet_le {α : Type} (T : PP α) (n : Nat) (hT : T.Budget isC n) :
    (T.run (lazy (univ Big)) []).E (fun r => SB.I (Meet r.2)) ≤ (n : Rat) ^ 2 / 2 ^ 512 := by
  have c := meet_run (SB.w_nonneg 512) (big_unif ▸ SB.big_mass) (fun l => by
    rw [← big_unif]
    exact Rat.le_trans (SB.P_mono _ (q := fun b : Big => ∃ z ∈ l, b.take 64 = z) fun b h => ⟨_, h, rfl⟩)
      (SB.P_exists _ l _ fun z _ => SB.take_point 64 (by decide) z)) T n hT []
  rw [SB.I_neg (p := Meet []) fun ⟨_, _, _, _, _, _, h, _⟩ => nomatch h] at c
  exact Rat.le_trans c (le_of_eq' (num_end _ _))

theorem cls_key {α : Type} {nk : Nat} {s : BK} {p : Party} {f : BK → Bytes × Bytes → PP α}
    (h : ∀ s b, (f s b).Budget isC 0) : (keyP nk s p f).Budget isC 0 := by
  unfold keyP
  split
  · exact h _ _
  · split
    · exact budget_fail _ _
    · exact ⟨Nat.zero_le _, fun _ => h _ _⟩
theorem cls_tags {α : Type} {th : Y} {i : Place} {w : Wt} (l : List (Place × Nat)) (s : BK) {f : BK → List Bytes → PP α}
    (h : ∀ s b, (f s b).Budget isC 0) : (tagsP th i w l s f).Budget isC 0 := by
  induction l generalizing s f with
  | nil => exact h _ _
  | cons x l ih => exact ⟨Nat.le_refl _, fun a => ih _ fun s r => h _ _⟩
theorem cls_box (cd : Codec) (nk cm : Nat) (s : BK) (q : BQ K) : (boxP cd nk cm s q).Budget isC q.isCls := by
  cases q with
  | ek p => unfold boxP; refine cls_key fun _ _ => ?_; trivial
  | dec p ct => unfold boxP; refine cls_key fun _ _ => ?_; trivial
  | enc sv tk i j p =>
    unfold boxP
    refine cls_key fun s x => ?_
    split
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · split
      · exact budget_fail _ _
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | pair a b i j cx lo hi => exact ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
  | vkey th i w l => unfold boxP; refine cls_tags l s fun _ _ => ?_; trivial
  | sum sk b => trivial
  | mention y | tell y => trivial
  | _ => exact ⟨Nat.le_refl _, fun _ => trivial⟩
theorem lazy_le {u : List Big} (τ : Table Pt Big) (x : Pt) {f g : Big × Table Pt Big → Rat}
    (h : ∀ b τ', look τ' x = some b → (∀ y c, look τ y = some c → look τ' y = some c) → f (b, τ') ≤ g (b, τ')) :
    (lazy u τ x).E f ≤ (lazy u τ x).E g := by
  cases hx : look τ x with
  | some a => rw [E_lazy_some hx, E_lazy_some hx]; exact h a τ hx fun _ _ e => e
  | none =>
    rw [E_lazy_none hx, E_lazy_none hx]
    refine E_mono _ fun a => h a _ (by rw [look, if_pos rfl]) fun y c e => ?_
    rw [look, if_neg fun z : x = y => by rw [z, e] at hx; cases hx]; exact e
end Threshold.Moulin
