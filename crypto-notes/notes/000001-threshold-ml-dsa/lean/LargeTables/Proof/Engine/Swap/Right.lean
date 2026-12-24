import LargeTables.Proof.Engine.Swap.Steps
import LargeTables.Proof.Engine.Shift.Same

/-! Y is affine in the points, and the change of y₀ keeps it. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {Pr : G.Program} {y y' : G.H → G.Pts} {e : G.H → Givens G} {δ : G.H → G.Priv} {h : G.Vals} {v : Option G.Seen}
variable {ρ : G.Rg}
def Affine (f : G.Pts → G.P ρ) : Prop := ∀ a m, f (a + m) - f a = f m - f 0
theorem Affine.const (c : G.P ρ) : Affine fun _ => c := fun _ _ => rfl
theorem affine_line (x : G.Line ρ) : Affine fun y => x.at (y ρ <| .prog ·) := fun a m => by
  simp only [Line.at, Pi.add_apply, mul_add, List.sum_map_add, Pi.zero_apply, mul_zero, List.sum_map_zero]; ring
theorem affine_right (t : G.Term ρ) : Affine fun y => (t.factors y).2 := by
  cases t with
  | prod a b => exact affine_line b
  | lifted l c => intro a m; simp only [Term.factors, Pi.add_apply, Pi.zero_apply]; ring
/-- The right factors of a row are affine. -/
def Rights (r : G.Pts → List (G.Summand ρ)) : Prop := ∃ L : List (G.Pts → G.P ρ), (∀ f ∈ L, Affine f) ∧ ∀ y, (r y).map (·.2.2.2) = L.map (· y)
theorem Rights.nil : Rights (ρ := ρ) fun _ => [] := ⟨[], by simp, fun _ => rfl⟩
theorem Rights.cons (θ : G.P ρ) (s : G.σ) (a : G.Pts → G.P ρ) {b : G.Pts → G.P ρ} (hb : Affine b) {r} (h : Rights r) : Rights fun y => (θ, s, a y, b y) :: r y :=
  let ⟨L, l, e⟩ := h; ⟨b :: L, List.forall_mem_cons.2 ⟨hb, l⟩, fun y => congrArg (_ :: ·) (e y)⟩
theorem Rights.map {ι : Type} (l : List ι) (θ : ι → G.P ρ) (s : ι → G.σ) (a : ι → G.Pts → G.P ρ) {b : ι → G.Pts → G.P ρ} (hb : ∀ i, Affine (b i)) :
    Rights fun y => l.map fun i => (θ i, s i, a i y, b i y) :=
  ⟨l.map b, List.forall_mem_map.2 fun i _ => hb i, fun y => by simp [Function.comp_def]⟩
theorem rights_bits (l : G.Lift ρ) (a : G.Pos G.bit) : Rights fun y => Pr.bitsRow y l a := by
  unfold bitsRow
  rcases Pr.lift ρ l with _ | ⟨m, r, _ | φ⟩
  · exact .nil
  · exact .cons _ _ _ (.const _) .nil
  · exact .cons _ _ _ (.const _) (.map φ _ _ (fun t y => (t.factors y).1) affine_right)
theorem rights (z : G.Row ρ) : Rights fun y => Pr.row y z := by
  cases z with
  | value v =>
    simp only [Setting.Program.row]
    rcases Pr.value ρ v with _ | u
    · exact .nil
    · exact .cons _ _ _ (.const _) (.map (Pr.reads u.how) _ _ (fun t y => (t.2.2.factors y).1) fun t => affine_right t.2.2)
  | guard x i =>
    simp only [Setting.Program.row]; split_ifs
    exacts [.nil, .map _ _ id (fun _ y => y ρ x) fun _ => .const 1]
  | square l a =>
    simp only [Setting.Program.row]; split_ifs
    exacts [.nil, .cons _ _ _ (fun a m => by simp only [Pi.add_apply, Pi.zero_apply]; ring) .nil]
  | inverse l a =>
    simp only [Setting.Program.row]; split_ifs
    exacts [.nil, .cons _ _ _ (fun a m => by simp only [Pi.add_apply, Pi.zero_apply]; ring) (.cons _ _ _ (.const 1) .nil)]
  | bits ρ' l e a => cases e; exact rights_bits l a
  | further e => exact .map (Pr.further ρ e) _ _ (fun t y => (t.2.2.factors y).1) fun t => affine_right t.2.2
theorem first_Y_gap (a m : G.Pts) (c : G.Coins) (n : ℕ) :
    (Pr.first ρ (a + m) c).Y n - (Pr.first ρ a c).Y n = (Pr.first ρ m c).Y n - (Pr.first ρ 0 c).Y n := by
  have key : ∃ f : G.Pts → G.P ρ, Affine f ∧ ∀ y, (((Pr.lead ρ n).bind fun z => (Pr.row y z.1)[z.2]?).map fun t => (G.kind ρ).right t.2.2.2).getD 0 =
      (G.kind ρ).right (f y) := by
    rcases Pr.lead ρ n with _ | ⟨z, i⟩
    · exact ⟨_, .const 0, fun _ => (G.kind ρ).right_zero.symm⟩
    obtain ⟨L, l, e⟩ := rights (Pr := Pr) z
    have e' (y) : ((Pr.row y z)[i]?).map (fun t => (G.kind ρ).right t.2.2.2) = (L[i]?).map fun f => (G.kind ρ).right (f y) := by
      have := congrArg (fun x => (x[i]?).map (G.kind ρ).right) (e y)
      simpa only [List.getElem?_map, Option.map_map, Function.comp_def] using this
    simp only [Option.bind_some, e']
    rcases c : L[i]? with _ | f
    · exact ⟨_, .const 0, fun _ => (G.kind ρ).right_zero.symm⟩
    · exact ⟨f, l f (List.mem_of_getElem? c), fun _ => rfl⟩
  obtain ⟨f, af, e⟩ := key
  have := congrArg (G.kind ρ).rightHom (af a m)
  simp only [map_sub, Kind.rightHom_apply] at this
  simp only [Setting.Program.first, e, Pi.add_apply, Kind.join_add, Pi.zero_apply, Kind.join_zero]
  split_ifs <;> linear_combination this
theorem folded_Y_gap (a m : G.Pts) (w : G.Seen) (i n : ℕ) :
    (Pr.folded ρ (a + m) w i).Y n - (Pr.folded ρ a w i).Y n = (Pr.folded ρ m w i).Y n - (Pr.folded ρ 0 w i).Y n := by
  induction i generalizing n with
  | zero => exact first_Y_gap ..
  | succ i ih => simp only [Setting.Program.folded, Kind.fold, ← sum_sub_distrib, ← smul_sub, ih]
theorem early_y₀ (j : G.H) (t) : (early C C' Pr y e δ h j).1 ρ (.y₀ t) = 0 := by simp only [early, iterate_succ_apply', next]
theorem base_open' (d : Data C C' Pr e δ h v) {w} (hw : v = some w) (hρ : ρ ∈ Pr.rings) (j : G.H) (a : G.Pts) :
    (Pr.final ρ (a + Pr.moved (base C C' Pr y e δ h v j) (e j)) w).Y 0 = (Pr.final ρ a w).Y 0 := by
  let u : G.Pts := fun ρ => fun | .y₀ t => (base C C' Pr y e δ h v j).1 ρ (.y₀ t) | _ => 0
  have eu : Pr.moved (base C C' Pr y e δ h v j) (e j) = Pr.moved (early C C' Pr y e δ h j) (e j) + u := by
    funext ρ x
    by_cases c : ∃ t, x = .y₀ t
    · obtain ⟨t, rfl⟩ := c
      simp only [moved, Pi.add_apply, early_y₀, zero_add, u]
    · rw [moved_base j fun t e => c ⟨t, e⟩, Pi.add_apply, Pi.add_apply, left_eq_add]
      cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ c
  have au : Aside u := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have ck := d.good.checks ρ hρ
  have unit := Pr.coef_unit w ck.2.2.1 (d.clear w hw ρ hρ) ck.2.2.2.1.2.1
  have gap := folded_Y_gap (Pr := Pr) (ρ := ρ) a (Pr.moved (early C C' Pr y e δ h j) (e j)) w (Pr.blocks ρ).length 0
  rw [eu, ← add_assoc, final, Pr.folded_Y_aside w au]
  simp only [u, base, hw, Option.map_some, Option.getD_some, hρ, if_true, Kind.join_unjoin, final, neg_smul, smul_neg, smul_smul, Ring.mul_inverse_cancel _ unit,
    one_smul]
  linear_combination gap
theorem unjoin_has {S : Finset G.H} {d : ℕ} {a : G.H → (G.kind ρ).Wide} {m} (hh : (G.kind ρ).Has (G.kind ρ).rightHom S d a m) (t) :
    (G.kind ρ).Has (.id _) S d (fun j => (G.kind ρ).unjoin (a j) t) fun s => (G.kind ρ).unjoin (m s) t := by
  have inj := (G.kind ρ).join_bijective.1
  have add (x x' : (G.kind ρ).Wide) : (G.kind ρ).unjoin (x + x') = fun t => (G.kind ρ).unjoin x t + (G.kind ρ).unjoin x' t :=
    inj (((G.kind ρ).join_unjoin _).trans (by rw [Kind.join_add, (G.kind ρ).join_unjoin x, (G.kind ρ).join_unjoin x']))
  have mul (c : G.P ρ) (x : (G.kind ρ).Wide) : (G.kind ρ).unjoin ((G.kind ρ).right c * x) = fun t => c * (G.kind ρ).unjoin x t :=
    inj (((G.kind ρ).join_unjoin _).trans (by rw [Kind.join_mul, (G.kind ρ).join_unjoin x]))
  exact hh.map (k' := (G.kind ρ).toRing) (AddMonoidHom.mk' (fun x => (G.kind ρ).unjoin x t) fun x x' => congrFun (add x x') t)
    (fun _ x => congrFun (mul _ x) t) fun _ x => congrFun (mul _ x) t
theorem unjoin_zero (t) : (G.kind ρ).unjoin 0 t = 0 :=
  congrFun ((G.kind ρ).join_bijective.1 (((G.kind ρ).join_unjoin 0).trans (G.kind ρ).join_zero.symm)) t
end LargeTables.Engine.Swap
