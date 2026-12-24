import Quant.TowerFacts
import Quant.Wise
import Target.ThinSym
/-! Polynomials with k uniform coefficients are uniform on k points at a time. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist Classical Target Lean.Grind
open FinSum (FinT univ peval padd IsPoly)

theorem unif_bij {α β : Type} [FinT α] [FinT β] (f : α → β) (hi : ∀ a b, f a = f b → a = b) (hc : FinSum.card β ≤ FinSum.card α)
    (g : β → Rat) : (unif (univ α)).E (fun a => g (f a)) = (unif (univ β)).E g := by
  have p : ((univ α).map f).Perm (univ β) :=
    (List.perm_ext_iff_of_nodup (FinSum.nodup_map_of_injOn f FinSum.nodup_univ fun a _ b _ => hi a b) FinSum.nodup_univ).2 fun b =>
      ⟨fun _ => FinSum.mem_univ _, fun _ => (FinSum.surj_of_injective f hi hc b).elim fun a e => List.mem_map.2 ⟨a, FinSum.mem_univ _, e⟩⟩
  rw [E_unif, E_unif, ← sum_perm p, lsum_map, ← p.length_eq, List.length_map]
theorem unif_fst {α β : Type} [FinT α] [FinT β] (b : β) (g : α → Rat) : (unif (univ (α × β))).E (fun a => g a.1) = (unif (univ α)).E g := by
  have n : ((univ β).length : Rat) ≠ 0 := fun e => List.ne_nil_of_mem (FinSum.mem_univ b) (List.length_eq_zero_iff.1 (Rat.natCast_eq_zero_iff.1 e))
  have l : (univ (α × β)).length = (univ α).length * (univ β).length := FinSum.length_pairs ..
  have s : lsum (univ (α × β)) (fun a => g a.1) = lsum (univ α) fun a => ((univ β).length : Rat) * g a := by
    show lsum (FinSum.pairs _ _) _ = _
    unfold FinSum.pairs
    simp only [lsum_flatMap, lsum_map, lsum_const]
  have i := Rat.mul_inv_cancel _ n
  rw [E_unif, E_unif, s, l, lsum_mul_left, Rat.natCast_mul, Rat.inv_mul_rev]
  grind

section
variable {K : Type} [CommRing K] [FinT K]
theorem unif_add (c : K) (g : K → Rat) : (unif (univ K)).E (fun a => g (a + c)) = (unif (univ K)).E g :=
  unif_bij (· + c) (fun a b e => by grind) (Nat.le_refl _) g
theorem iid_shift : ∀ (k : Nat) (e : List K), e.length ≤ k → ∀ f : List K → Rat,
    (iid (unif (univ K)) k).E (fun cs => f (padd cs e)) = (iid (unif (univ K)) k).E f
  | _, [], _, f => E_congr _ fun cs => by cases cs <;> rfl
  | k + 1, c :: e, h, f => by
    simp only [iid, E_bind, E_map, padd]
    rw [← unif_add c fun a => (iid (unif (univ K)) k).E fun l => f (a :: l)]
    exact E_congr _ fun a => iid_shift k e (Nat.le_of_succ_le_succ h) fun l => f ((a + c) :: l)
theorem iid_mass (k : Nat) : (iid (unif (univ K)) k).mass = 1 := by
  induction k with
  | zero => exact E_pure _ _
  | succ k ih =>
    unfold mass at ih ⊢
    simp only [iid, E_bind, E_map, ih]
    exact mass_unif (List.ne_nil_of_mem (FinSum.mem_univ 0))
/-- The value at a new point is uniform and independent of the values at fewer than k other points. -/
theorem poly_fresh (hK : IsField K) {k : Nat} (x : K) (S : List K) (hx : x ∉ S) (hk : S.length < k) (g : K → Rat) (G : (K → K) → Rat)
    (hG : ∀ p p', (∀ z ∈ S, p z = p' z) → G p = G p') :
    (iid (unif (univ K)) k).E (fun cs => g (peval cs x) * G (peval cs)) = (unif (univ K)).E g * (iid (unif (univ K)) k).E fun cs => G (peval cs) := by
  have nz : ∀ l : List K, x ∉ l → FinSum.lprod l (fun z => (x - z) * 1) ≠ 0 := fun l hl => by
    induction l with
    | nil => exact fun e => hK.1 e.symm
    | cons z l ih =>
      rw [List.mem_cons, _root_.not_or] at hl
      exact hK.mul_ne (fun e => hl.1 (by grind)) (ih hl.2)
  obtain ⟨i, hi⟩ := hK.2 _ (nz S hx)
  have one : ∀ c, (iid (unif (univ K)) k).E (fun cs => g (peval cs x) * G (peval cs)) =
      (iid (unif (univ K)) k).E fun cs => g (c + peval cs x) * G (peval cs) := fun c => by
    obtain ⟨e, l, he⟩ := (IsPoly.lprod_linear (l := S) (g := fun z y => (y - z) * 1) fun z _ => .linear z 1).smul (c * i)
    rw [← iid_shift k e (by omega)]
    refine E_congr _ fun cs => ?_
    rw [hG (peval (padd cs e)) (peval cs) fun z hz => by
      rw [FinSum.peval_padd, ← he]; dsimp only; rw [FinSum.lprod_eq_zero hz (by grind)]; grind, FinSum.peval_padd, ← he]
    congr 2; grind
  have m := mass_unif (List.ne_nil_of_mem (FinSum.mem_univ (0 : K)))
  refine Eq.trans (by rw [E_const, m, Rat.one_mul]) ((E_congr (unif (univ K)) one).trans ?_)
  rw [E_comm, ← E_mul_left]
  exact E_congr _ fun cs => by rw [E_mul_right, unif_add]
end

variable {X Y : Type}
/-- Tables with the value y0 outside zs, whose value at a point of zs is uniform and independent of fewer than k others. -/
structure Fresh (uY : List Y) (y0 : Y) (zs : List X) (k : Nat) (D : Dist (X → Y)) : Prop where
  mass : D.mass = 1
  off : ∀ h, D.Supp h → ∀ x, x ∉ zs → h x = y0
  new : ∀ x ∈ zs, ∀ S : List X, x ∉ S → S.length < k → ∀ (g : Y → Rat) (G : (X → Y) → Rat), (∀ h h', (∀ z ∈ S, h z = h' z) → G h = G h') →
    D.E (fun h => g (h x) * G h) = (unif uY).E g * D.E G
theorem Fresh.wise {uY : List Y} {y0 : Y} {zs : List X} {k : Nat} {D D' : Dist (X → Y)} (a : Fresh uY y0 zs k D) (b : Fresh uY y0 zs k D') :
    Wise k D D' := fun l hl => by
  unfold Dist.Pr
  induction l with
  | nil => exact a.mass.trans b.mass.symm
  | cons e l ih =>
    have ih := ih (Nat.le_of_succ_le hl)
    have s : ∀ h : X → Y, ind ((e :: l).all fun e => h e.1 = e.2) = ind (h e.1 = e.2) * ind (l.all fun e => h e.1 = e.2) := fun h => by
      by_cases c : h e.1 = e.2 <;> simp [c]
    simp only [s]
    by_cases z : e.1 ∈ zs
    · by_cases m : e.1 ∈ l.map (·.1)
      · obtain ⟨e', m, w⟩ := List.mem_map.1 m
        have t : ∀ h : X → Y, ind (h e.1 = e.2) * ind (l.all fun e => h e.1 = e.2) = ind (e'.2 = e.2) * ind (l.all fun e => h e.1 = e.2) :=
          fun h => by
            cases c : l.all fun e => decide (h e.1 = e.2)
            · simp
            · rw [← w, _root_.of_decide_eq_true (List.all_eq_true.1 c e' m)]
        simp only [t, E_mul_left, ih]
      · have loc : ∀ h h' : X → Y, (∀ z ∈ l.map (·.1), h z = h' z) →
            ind (l.all fun e => h e.1 = e.2) = ind (l.all fun e => h' e.1 = e.2) := fun h h' w =>
          congrArg ind (Bool.eq_iff_iff.2 (by
            simp only [List.all_eq_true]
            exact forall_congr' fun x => forall_congr' fun m => by rw [w _ (List.mem_map_of_mem m)]))
        have n : (l.map (·.1)).length < k := by rw [List.length_map]; exact hl
        rw [a.new _ z _ m n (fun y => ind (y = e.2)) _ loc, b.new _ z _ m n (fun y => ind (y = e.2)) _ loc, ih]
    · rw [E_congr_supp fun h hh => by rw [a.off h hh _ z], E_congr_supp (d := D') fun h hh => by rw [b.off h hh _ z], E_mul_left, E_mul_left, ih]
theorem tabs_fresh {uY : List Y} (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) (k : Nat) : Fresh uY y0 zs k (tabs uY y0 zs) where
  mass := tabs_mass hY y0 zs
  off := by
    clear hn
    induction zs with
    | nil => exact fun h hh x _ => by rw [supp_pure hh]
    | cons z zs ih =>
      intro h hh x hx
      obtain ⟨y, -, h1⟩ := supp_bind hh
      obtain ⟨h', h2, rfl⟩ := supp_map h1
      rw [List.mem_cons, _root_.not_or] at hx
      rw [setAt_ne _ _ hx.1, ih h' h2 x hx.2]
  new x hx S hS _ g G hG := by
    rw [tabs_resample hY y0 hn hx, ← E_mul_left]
    refine E_congr _ fun h => ?_
    rw [← E_mul_right]
    exact E_congr _ fun y => by rw [setAt_self, hG (setAt h x y) h fun z hz => setAt_ne _ _ fun e => hS (e ▸ hz)]
theorem poly_table {K : Type} [CommRing K] [FinT K] (hK : IsField K) {uY : List Y} (φ : K → Y)
    (hφ : ∀ g : Y → Rat, (unif (univ K)).E (fun a => g (φ a)) = (unif uY).E g) (y0 : Y) {zs : List X} {name : X → K}
    (hi : ∀ x ∈ zs, ∀ y ∈ zs, name x = name y → x = y) (k : Nat) :
    Fresh uY y0 zs k ((iid (unif (univ K)) k).map fun cs x => if x ∈ zs then φ (peval cs (name x)) else y0) where
  mass := (E_map ..).trans (iid_mass k)
  off h hh x hx := by obtain ⟨cs, -, rfl⟩ := supp_map hh; exact if_neg hx
  new x hx S hS hk g G hG := by
    rw [E_map, E_map, ← hφ]
    simp only [if_pos hx]
    refine poly_fresh hK (name x) ((S.filter (· ∈ zs)).map name) (fun m => ?_)
      (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (List.length_filter_le ..) hk) (fun a => g (φ a))
      (fun p => G fun x => if x ∈ zs then φ (p (name x)) else y0) fun p p' w => hG _ _ fun z hz => ?_
    · obtain ⟨y, m, e⟩ := List.mem_map.1 m
      rw [List.mem_filter, decide_eq_true_eq] at m
      exact hS (hi y m.2 x hx e ▸ m.1)
    · by_cases c : z ∈ zs
      · rw [if_pos c, if_pos c, w _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hz, decide_eq_true c⟩))]
      · rw [if_neg c, if_neg c]
end MlDsa.Quant
