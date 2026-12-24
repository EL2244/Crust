import Ogive.Proof.Circuit.Views
/-! # The equations can be met, and honest play meets them -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ} {C : Circuit}

/-- A map in which each value reads values of lower rank alone has a fixed point. -/
theorem exists_fix {V A : Type} [Zero A] (rank : V → ℕ) (F : (V → A) → V → A) (h : ∀ x x' v, (∀ u, rank u < rank v → x u = x' u) → F x v = F x' v) : ∃ x, F x = x := by
  have st (r) : ∀ v n m, rank v = r → r < n → r < m → F^[n] 0 v = F^[m] 0 v := by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rintro v (_ | n) (_ | m) rfl a b <;> try omega
      rw [iterate_succ_apply', iterate_succ_apply']
      exact h _ _ v fun u hu => ih _ hu u _ _ rfl (by omega) (by omega)
  refine ⟨fun v => F^[rank v + 1] 0 v, funext fun v => ?_⟩
  rw [iterate_succ_apply']
  exact h _ _ v fun u hu => st _ u _ _ rfl (by omega) hu
theorem solvable : Solvable := by
  rintro C ord J c lie ⟨toC, sent, fromC, passed, order, follows⟩ s pad
  obtain ⟨n₁, n₂, n₃, e₁, e₂, -⟩ := three c
  let at' (g : Fin 3) (z : ℕ → Bits J) : Store J := ⟨ext (s g).1, ext (s g).2, z⟩
  let view (X : Fin 4 × ℕ → Bits J) : C.View J := (fun t => X (0, t), fun t => X (1, t) + pad t)
  let F (X : Fin 4 × ℕ → Bits J) (v : Fin 4 × ℕ) : Bits J := ![
    if v.2 < C.size then C.term (c + 2) (at' (c + 2) fun t => X (0, t)) (at' (c + 1) fun t => X (3, t)) v.2 else 0,
    if v.2 < C.size then C.term (c + 1) (at' (c + 1) fun t => X (1, t)) (at' c fun t => X (2, t)) v.2 else 0,
    ext (lie (view X)).1 v.2, ext ((lie (view X)).2 + pad) v.2] v.1
  obtain ⟨X, hX⟩ := exists_fix (fun v : Fin 4 × ℕ => ![toC, sent, fromC, passed] v.1 (C.layer v.2)) F fun X X' ⟨k, t⟩ h => by
    have before {n} (h : ∀ u : Fin 4 × ℕ, ![toC, sent, fromC, passed] u.1 (C.layer u.2) < n → X u = X' u) : C.Before toC sent n (view X) (view X') :=
      ⟨fun u hu => h (0, u) hu, fun u hu => congrArg (· + pad u) (h (1, u) hu)⟩
    by_cases ht : t < C.size; swap
    · fin_cases k <;> simp [F, ext, ht]
    fin_cases k
    · exact if_congr .rfl (Circuit.term_congr rfl rfl rfl rfl (ord.lower ht fun u hu => ⟨h (0, u) (order _ _ hu).1, h (3, u) (order _ _ hu).2.1⟩)) rfl
    · exact if_congr .rfl (Circuit.term_congr rfl rfl rfl rfl (ord.lower ht fun u hu => ⟨h (1, u) (order _ _ hu).2.2.1, h (2, u) (order _ _ hu).2.2.2⟩)) rfl
    · exact (dif_pos ht).trans (((follows _ _ ⟨t, ht⟩).1 (before h)).trans (dif_pos (c := t < C.size) (t := fun h => (lie (view X')).1 ⟨t, h⟩) ht).symm)
    · exact (dif_pos ht).trans ((congrArg (· + pad _) ((follows _ _ ⟨t, ht⟩).2 (before h))).trans
        (dif_pos (c := t < C.size) (t := fun h => ((lie (view X')).2 + pad) ⟨t, h⟩) ht).symm)
  let x : Places J := fun i => if i = c + 1 then (at' (c + 1) fun t => X (1, t), at' c fun t => X (2, t)) else (at' (c + 2) fun t => X (0, t), at' (c + 1) fun t => X (3, t))
  have x₁ : x (c + 1) = _ := if_pos rfl
  have x₂ : x (c + 2) = _ := if_neg n₃
  have seen : C.seen c pad x = view X := by simp only [Circuit.seen, x₁, x₂, view, at']
  refine ⟨x, fun i hi => ?_, by rw [seen, x₁]; exact funext fun t => (congrFun hX (2, t)).symm, by rw [seen, x₂]; exact funext fun t => (congrFun hX (3, t)).symm⟩
  rcases (cases₃ c i).resolve_left hi with rfl | rfl
  · rw [Circuit.Honest, x₁, e₁]; exact ⟨rfl, rfl, rfl, rfl, fun t => (congrFun hX (1, t)).symm⟩
  · rw [Circuit.Honest, x₂, e₂]; exact ⟨rfl, rfl, rfl, rfl, fun t => (congrFun hX (0, t)).symm⟩

/-- The strings that place c computes from the strings y that it receives. -/
def mine (C : Circuit) (c : Fin 3) (s : Fin 3 → C.Streams J) (y : C.Strings J) : C.Strings J := fun t => (C.run (fun _ _ _ => ext y) s c).1.z t
variable (ord : C.Ordered) (c : Fin 3) (s : Fin 3 → C.Streams J)
include ord
theorem mine_meets (y : C.Strings J) : C.Meets c (store (s c) (mine C c s y)) (store (s (c + 2)) y) := by
  have st := settles C ord J (fun _ _ _ => ext y) s
  have a : _ = store (s c) (mine C c s y) := Store.ext' (st.ledBit c) (st.ledBlind c) (st.honest c).led
  have b : _ = store (s (c + 2)) y := Store.ext' (st.heldBit c) (st.heldBlind c) (funext fun t => (st.got c t).trans (by
    simp only [ext]; split_ifs <;> rfl))
  exact a ▸ b ▸ st.meets c
theorem mine_follows : C.Follows fun y => (mine C c s y.1, y.2) := by
  have early (y y' : C.Strings J) (m) : ∀ t : Fin C.size, C.layer t = m → (∀ u : Fin C.size, C.layer u < m → y u = y' u) → mine C c s y t = mine C c s y' t := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro t rfl h
      have a := mine_meets ord c s y t t.2; have b := mine_meets ord c s y' t t.2
      simp only [ext_val] at a b
      rw [a, b]
      refine Circuit.term_congr rfl rfl rfl rfl (ord.lower t.2 fun u hu => ?_)
      simp only [ext]; split_ifs with hu'
      exacts [⟨ih _ hu ⟨u, hu'⟩ rfl fun v hv => h v (hv.trans hu), h ⟨u, hu'⟩ hu⟩, ⟨rfl, rfl⟩]
  exact ⟨(4 * ·), (4 * · + 2), (4 * · + 5), (4 * · + 3), fun m l h => by dsimp only; omega, fun y y' t =>
    ⟨fun h => early _ _ _ t rfl fun u hu => h.1 u (by dsimp only; omega), fun h => h.2 t (by dsimp only; omega)⟩⟩
omit ord c s in
theorem plays : Plays := fun C ord J s => by
  refine ⟨fun c => ⟨_, mine_follows ord c s, fun h pad => ?_⟩, fun δ pad i => ?_⟩
  · have st := settles C ord J faithful (update s (c + 1) h)
    have a (i) := st.agree (st.arrives (i := i) fun _ _ _ => rfl)
    generalize C.run faithful _ = x at *
    refine ⟨fun i _ => st.honest i, ?_, by rw [(st.honest (c + 1)).changed, ← (three c).2.2.2.2.2.1, a]; exact (add_eq_left.2 (ext_sum_zero.2 rfl)).symm⟩
    have m := mine_meets ord c s (C.seen c pad x).1
    have held : (x c).2 = store (s (c + 2)) (C.seen c pad x).1 := (st.faithful_held c).trans
      (Store.ext' (by rw [st.ledBit, update_of_ne (three c).2.2.1]) (by rw [st.ledBlind, update_of_ne (three c).2.2.1]) (st.honest _).led)
    rw [a, (st.honest c).led]
    refine congrArg _ (funext fun ⟨t, ht⟩ => ?_)
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      refine (st.meets c t ht).trans (.trans ?_ ((m t ht).symm.trans (dif_pos ht)))
      rw [held]
      exact Circuit.term_congr (by rw [st.ledBit, update_of_ne (three c).1.symm]) (by rw [st.ledBlind, update_of_ne (three c).1.symm]) rfl rfl
        (ord.reads ht fun u hu => ⟨(ih u hu (hu.trans ht)).trans (ext_val _ ⟨u, hu.trans ht⟩).symm, rfl⟩)
  · have st := settles C ord J (fun _ z i => z i + ext (δ i)) s
    refine ⟨st.honest i, funext fun t => ?_⟩
    simp only [st.got, (three i).2.2.2.1, Pi.add_apply, Circuit.cut, le_refl, if_true, ext, Circuit.wire]
    split_ifs
    · rw [add_right_comm _ _ (pad i _), add_assoc (Store.z _ _), twice, add_zero]
    · rfl
end Ogive.Wires
