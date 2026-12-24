import Model.Batch.PackedLayout4
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

theorem cons_base {φ : F → E} (hφ : IsHom φ) {pt : ι → F} {H : List ι} (hH : Distinct pt H) {d : Nat} (hl : d + 1 ≤ H.length)
    {v : ι → F} (h : Cons (fun i => φ (pt i)) d H fun i => φ (v i)) : Cons pt d H v := by
  have l : (H.take (d + 1)).length = d + 1 := by rw [List.length_take]; omega
  rw [cons_iff_syn (hH.take _) l (List.take_subset _ _)]
  intro j hj
  have := (cons_iff_syn (hφ.distinct (hH.take _)) l (List.take_subset _ _) _).1 h j hj
  rw [← hφ.syn] at this
  exact hφ.inj (this.trans hφ.zero.symm)

theorem blind_cons {pt : ι → E} {d : Nat} {H : List ι} {bl : E → E} {n : Nat} {a : Nat → E → E} {γ : E}
    (h : ∀ k, k < n → Cons pt d H fun j => a k (pt j)) (hc : Cons pt d H fun j => comb bl n a γ (pt j)) :
    Cons pt d H fun j => bl (pt j) := by
  refine (comb_shift bl n (a := fun _ _ => 0) γ (fun k hk => (h k hk).congr fun j _ => by grind) hc).congr fun j _ => ?_
  unfold comb; rw [lsum_eq_zero fun _ _ => by grind]; grind

theorem elt_cons (X : Ext F E) {pt : ι → F} {d : Nat} {H : List ι} {v : Nat → ι → F}
    (h : Cons (fun i => X.emb (pt i)) d H fun j => X.ofCoords fun k => v k j) {k : Nat} (hk : k < X.dim) : Cons pt d H (v k) := by
  obtain ⟨w, hw⟩ := h.fit
  exact ((X.fit_iff _ _ _ _ _).1 hw k hk).cons.congr fun j _ => (X.coord_ofCoords (fun k => v k j) k hk).symm

theorem Prog.log_on {P : Prog E} {p q : Nat → Prop} (hS : P.ReadsS p) (hW : P.ReadsW q)
    (hn : ∀ k g, (P.nc k g).on q ∧ (P.td k g).on q) (hu : ∀ k, (P.up k).on q) {a a' b b' : Nat → E → E}
    (ea : ∀ n, p n → a n = a' n) (eb : ∀ n, q n → b n = b' n) : P.log a b = P.log a' b' := by
  have fa : ∀ φ : Aff E, φ.on p → φ.fn a = φ.fn a' := fun φ h => funext fun x => Aff.congr_on h fun n hn => by rw [ea n hn]
  have fb : ∀ φ : Aff E, φ.on q → φ.fn b = φ.fn b' := fun φ h => funext fun x => Aff.congr_on h fun n hn => by rw [eb n hn]
  unfold Prog.log
  congr 1
  · funext k; exact List.map_congr_left fun t ht => by rw [fa _ (hS.1 k t ht).1, fa _ (hS.1 k t ht).2]
  · funext k; exact fa _ (hS.2 k).1
  · funext k; exact fa _ (hS.2 k).2
  · funext k g; exact fb _ (hn k g).1
  · funext k g; exact fb _ (hn k g).2
  · funext k; exact List.map_congr_left fun t ht => by rw [fb _ (hW k t ht).1, fb _ (hW k t ht).2]
  · funext k; exact fb _ (hu k)

namespace Layout
open Lay
variable {T : Task} (L : Layout F E ι T)

variable {L} {H HW : List ι}

def coinOf (δ : Prog.Coins E) (e : Nat) : E := if e = 0 then δ.1.1.2 else if e = 1 then δ.1.1.1 else if e = 2 then δ.1.2 else δ.2
def isCoin (T : Task) (n : Nat) : Prop := oE T ≤ n ∧ n < oE T + 48
instance (n : Nat) : Decidable (isCoin T n) := inferInstanceAs (Decidable (_ ∧ _))
theorem noCoin (h : L.Ok H) : L.P.ReadsW (¬ isCoin T ·) ∧ (∀ k g, (L.P.nc k g).on (¬ isCoin T ·) ∧ (L.P.td k g).on (¬ isCoin T ·)) ∧
    (∀ k, (L.P.up k).on (¬ isCoin T ·) ∧ (L.P.h1 k).on (¬ isCoin T ·) ∧ (L.P.h2 k).on (¬ isCoin T ·)) ∧
    L.P.x0'.on (¬ isCoin T ·) ∧ L.P.y0'.on (¬ isCoin T ·) := by
  have o := oS_lt (T := T)
  have b := baseW_eq (T := T)
  have m1 : 0 < T.M1 := m1_pos _
  have nc : ∀ p g, p < T.b → g < T.κ → ¬ isCoin T (T.un (T.n6 L.live p) g) ∧ ¬ isCoin T (baseW T + T.κ * p + g) := fun p g hp hg => by
    have := T.un_lt (n6_lt' h hp) hg
    unfold isCoin; unfold oS at o; omega
  refine ⟨fun t q hq => ?_, fun k g => ⟨?_, ?_⟩, fun k => ⟨?_, ?_, ?_⟩, elt_on h fun x hx => by unfold isCoin iel; omega,
    elt_on h fun x hx => by unfold isCoin iel; omega⟩
  · simp only [P, uprods, List.mem_map] at hq
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hq
    have w : ∀ lst : List (F × WAtom), lst ⊆ p.1 ++ p.2 → (L.wform lst).on (¬ isCoin T ·) := fun lst hs y hy => by
      simp only [wform, List.mem_flatMap] at hy
      obtain ⟨x, hx, hy⟩ := hy
      have ok := h.usp t p hp x (hs hx)
      cases e : x.2 with
      | nc p g =>
        rw [e] at ok hy
        simp only [watom, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact (nc _ _ ok.1 ok.2).1
        · exact (nc _ _ ok.1 ok.2).2
      | sh j => rw [e] at ok hy; obtain rfl := List.mem_singleton.1 hy; simp only [isCoin, oU] at o ⊢; omega
    exact ⟨em_on (w _ (List.subset_append_left _ _)), em_on (w _ (List.subset_append_right _ _))⟩
  all_goals simp only [P]; split <;> first | exact zr0_on _ | skip
  · rename_i c
    refine em_on fun t ht => ?_
    simp only [ncA, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (nc _ _ c.1 c.2).1
    · exact (nc _ _ c.1 c.2).2
  · rename_i c
    refine em_on fun t ht => ?_
    unfold tdA at ht
    split at ht
    · cases ht
    · obtain rfl := List.mem_singleton.1 ht
      have := T.un_lt (n11_lt' (by omega) c.1) c.2
      simp only [isCoin, oS] at o ⊢; omega
  · exact em_on fun t ht => by obtain rfl := List.mem_singleton.1 ht; simp only [isCoin, oE]; omega
  · exact elt_on h fun x hx => by unfold isCoin iel; omega
  · exact elt_on h fun x hx => by unfold isCoin iel e2; split <;> omega

end Layout
end MM.Packed
