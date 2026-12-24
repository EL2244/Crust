import Oracle.EnvDef
import Oracle.Octets
/-! The transforms of a uniform matrix are uniform. -/
namespace Threshold.Orc
open Skel Skel.Dist
open E2E (Mat Env unifNat matLaw envLaw tab)

attribute [local irreducible] Pm.hat Pm.poly Pm.unhat

theorem tab_getD {α : Type} {n i : Nat} (f : Nat → α) (a : α) (h : i < n) : (tab n f).getD i a = f i := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem tab_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem tab_fin {α : Type} (n : Nat) (f : Nat → α) : tab n f = (List.finRange n).map fun i => f i.val := by
  rw [tab, E2E.PF.range_eq, List.map_map]; rfl
theorem flatten_getD {m : Nat} {ls : List (List Nat)} (h : ∀ l ∈ ls, l.length = m) (n : Nat) {j : Nat} (hj : j < m) :
    ls.flatten.getD (m * n + j) 0 = (ls.getD n []).getD j 0 := by
  induction ls generalizing n with
  | nil => simp
  | cons l ls ih =>
    have hl := h l (by simp)
    cases n with
    | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hj : j < l.length)]
    | succ n =>
      rw [List.getD_cons_succ, ← ih (fun l hl => h l (by simp [hl])) n, List.flatten_cons]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hl, Nat.mul_succ]; omega), hl, Nat.mul_succ]
      congr 2; omega

/-- The transform of a table of coefficients. -/
def hatL (l : List Nat) : List Nat := tab 256 (Pm.hat (Pm.poly (l.getD · 0)))
theorem hatL_law (g : List Nat → Rat) : (iid (unifNat 8380417) 256).E (fun l => g (hatL l)) = (iid (unifNat 8380417) 256).E g := by
  rw [← unifT_list 256 8380417, ← unifT_list 256 8380417]
  let L : (Fin 256 → Fin 8380417) → List Nat := fun y => (List.finRange 256).map fun i => (y i).val
  have hL : ∀ y (j : Fin 256), (L y).getD j.val 0 = (y j).val := fun y j => by
    simp [L, List.getD_eq_getElem?_getD]
  let σ : (Fin 256 → Fin 8380417) → Fin 256 → Fin 8380417 := fun y k => ⟨Pm.hat (Pm.poly ((L y).getD · 0)) k, Pm.hat_lt _ _⟩
  rw [← E2E.PF.unifT_inj σ (fun a b e => ?_) fun y => g (L y)]
  · exact E_congr _ fun y => congrArg g (tab_fin ..)
  · have p : Pm.poly ((L a).getD · 0) = Pm.poly ((L b).getD · 0) :=
      Pm.ext_hat fun k hk => congrArg Fin.val (congrFun e ⟨k, hk⟩)
    funext j
    have c := Pm.coef_poly ((L a).getD · 0) j.isLt
    rw [p, Pm.coef_poly _ j.isLt, hL, hL, Nat.mod_eq_of_lt (a j).isLt, Nat.mod_eq_of_lt (b j).isLt] at c
    exact Fin.ext (by omega)
theorem matOf_eq (v : Nat → Nat) (r s : Nat) : E2E.matOf v r s = Pm.poly fun j => v (256 * (5 * r + s) + j) := by
  unfold Pm.poly; rfl

theorem length_hats (A : Mat) (n : Nat) : (hats A n).length = 256 := by simp [hats, tab]
theorem hats_lt (A : Mat) (n : Nat) : ∀ v ∈ hats A n, v < 8380417 := fun v hv => by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
  exact Pm.hat_lt _ _
theorem matLaw_hats (G : List (List Nat) → Rat) :
    matLaw.E (fun A => G (tab 30 (hats A))) = (iid (iid (unifNat 8380417) 256) 30).E G := by
  unfold matLaw
  rw [E_map]
  refine Eq.trans (E_congr _ fun v => ?_) ((draws_iid _ 0 (30 * 256) fun l =>
    G (tab 30 fun n => tab 256 (Pm.hat (Pm.poly fun j => l.getD (256 * n + j) 0)))).trans ?_)
  · refine congrArg G (tab_congr fun n hn => ?_)
    rw [hats, matOf_eq, Pm.poly_congr (b := fun j => (tab (30 * 256) v).getD (256 * n + j) 0) fun j hj => by
      rw [tab_getD _ _ (by omega), show 5 * (n / 5) + n % 5 = n by omega]]
  · rw [show 30 * 256 = 256 * 30 from rfl, iid_mul,
      ← iid_congr (d := (iid (unifNat 8380417) 256).map hatL) (fun g => by rw [E_map, hatL_law]) 30 G, iid_map]
    refine E_congr_supp fun ls h => congrArg G ?_
    obtain ⟨h1, h2⟩ := iid_supp h
    apply List.ext_getElem
    · simp [tab, h1]
    · intro n a b
      have hn : n < ls.length := by simpa using b
      simp only [tab, List.getElem_map, List.getElem_range, hatL]
      rw [Pm.poly_congr (b := (ls[n].getD · 0)) fun j hj => by
        rw [flatten_getD (fun l hl => (iid_supp (h2 l hl)).1) n hj, List.getD_eq_getElem?_getD (l := ls),
          List.getElem?_eq_getElem hn, Option.getD_some]]
theorem matrix_hats {A : Mat} (h : matLaw.Supp A) : Fips.matrix (tab 30 (hats A)) = A := by
  obtain ⟨v, hv, rfl⟩ := supp_map h
  funext r s
  refine (Fips.matrix_eq ..).trans (Pm.unhat_of fun k hk => ?_)
  by_cases c : 5 * r + s < 30
  · rw [tab_getD _ _ c, hats, tab_getD _ _ hk, Nat.mod_eq_of_lt (Pm.hat_lt _ _), matOf_eq, matOf_eq,
      show 5 * ((5 * r + s) / 5) + (5 * r + s) % 5 = 5 * r + s by omega]
  · have z : (tab 30 (hats (E2E.matOf v))).getD (5 * r + s) [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [tab]; omega)]; rfl
    have e : Pm.poly (fun _ => 0) = Pm.poly (fun _ => 0) - Pm.poly (fun _ => 0) := by
      have : Pm.poly (fun _ => 0) = 0 := Pm.poly_of_coef fun j _ => by rw [Sig.Assemble.coef_zero]; rfl
      rw [this]; grind
    rw [z, matOf_eq, Pm.poly_congr (b := fun _ => 0) fun j _ => by rw [(draws_supp hv).2 _ (by omega)], e, Pm.hat_sub]
    have := Pm.hat_lt (Pm.poly fun _ => 0) k
    simp only [List.getD_nil]; omega
theorem envLaw_supp {E : Env} (h : envLaw.Supp E) (ρ : E2E.Rho) : matLaw.Supp (E.xa ρ) := by
  obtain ⟨xa, hx, h⟩ := supp_bind h
  obtain ⟨sb, _, rfl⟩ := supp_map h
  exact prodF_supp hx ρ (MM.mem_univ ρ)
end Threshold.Orc
