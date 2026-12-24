import Refine.LargeEngine.Proof.Wedged.List
/-! The list that aims the slots. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

theorem aimedAt_lt {t : Terms} {κ : Kind} {j r : ℕ} (h : r ∈ aimedAt t ρ κ j) : r < (aimMap t ρ κ j).rows + (aimMap t ρ κ j).cols := by
  have sub (f : List ℕ → ℕ → List ℕ) (hf : ∀ l x y, y ∈ f l x → y ∈ l ∨ y = x) (l a : List ℕ) : ∀ y ∈ l.foldl f a, y ∈ a ∨ y ∈ l := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih => exact fun y hy => by rcases ih _ y hy with c | c <;> [rcases hf _ _ _ c with c | c; skip] <;> simp [c]
  unfold aimedAt at h
  dsimp only at h
  split at h
  · have := List.mem_range.1 h; omega
  · simpa using sub _ (fun l x y hy => by split at hy <;> simp_all) _ _ r h
theorem lanes_map (t : Terms) (ρ : Ring) (j : ℕ) : (aimMap t ρ (.Wire .Lanes) j).cols = t.slots.val * lanes ρ ∧
    (aimMap t ρ (.Wire .Lanes) j).rows = slotsOf t .Gate * coords ρ := by
  simp [aimMap, unknowns, basis, slotsOf, Single, List.length_flatMap]
theorem square_eq (t : Terms) (ρ : Ring) (κ : Kind) (j i u : ℕ) : (aimSquare t ρ κ j).val i u =
    let (r, m) := ((aimedAt t ρ κ j).getD i 0, aimMap t ρ κ j)
    if r < m.rows then m.val r u else if κ = .Gate ∧ r - m.rows = u then 1 else 0 := by
  simp only [aimSquare, aimRow]
  split_ifs <;> first | rfl | tauto

variable [L : Laws B ρ] (ne : ρ ≠ .Huge)
include L ne
theorem list_spec (t : Terms) (κ : Kind) (me : Usize) {out : Text} {l : Bits} (v : Valid t) (h : InUse t ρ κ) (hme : me.val < t.n.val)
    (ho : Wrote out l) (hl : l.length < 2 ^ 59 + 2 ^ 57) {x : Planes Self (UScalar ty)} {slots : Grid} (ha : Aims t ρ κ me.val) (hx : Holds ρ x slots)
    (hp : slots.planes = slotsOf t κ * coords ρ) (hc : slots.count < 2 ^ 37) {cover y} (gate : y.isSome ↔ κ = .Gate)
    (hy : Covers ρ (aimMap t ρ κ me.val).cols slots.count cover y)
    (hv : ∀ a ∈ cover, ∀ g ∈ y, Holds ρ a.1 g.1 ∧ g.1.planes = t.slots.val * lanes ρ ∧ g.1.count = slots.count) :
    wedge.list B (t, me) (κ, x) cover out ⦃ r out' => Holds ρ r (aimed t ρ κ me.val slots y).1 ∧ Wrote out' (l ++ (aimed t ρ κ me.val slots y).2) ⦄ := by
  have sz := sizes_facts v κ
  have b1 : slotsOf t κ * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le ρ)
  unfold wedge.list
  refine spec_bind (aim_spec B ne t κ me v h hme) fun ⟨m, taken⟩ ⟨hm, ht⟩ => ?_
  have mc := hm.cols
  have caps := hm.caps
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Calls.Matrix.new_spec _ _ (by omega) (by omega)) fun sq ⟨s1, s2⟩ =>
    spec_bind (Calls.Planes.new_spec B _ _ (by omega) (hx.count ▸ hx.caps.2)) fun known hk => ?_
  rw [mc] at s1
  rw [mc, hx.count] at hk
  set g := (y.map fun y => slots.addScaled ((aimMap t ρ (.Wire .Lanes) me.val).times y.1) (-1)).getD slots with eg
  have gp : g.planes = slots.planes ∧ g.count = slots.count := by cases y <;> exact ⟨rfl, rfl⟩
  refine spec_bind (Pₘ := fun z => z.1 = cover ∧ Holds ρ z.2 g) ?_ fun ⟨_, x1⟩ ⟨rfl, h1⟩ => ?_
  · rcases cover with _ | ⟨a, own⟩ <;> rcases y with _ | y <;> try exact hy.elim
    · exact (spec_ok _).2 ⟨rfl, hx⟩
    obtain ⟨v1, v2, v3⟩ := hv _ rfl _ rfl
    obtain rfl := gate.1 rfl
    dsimp only
    refine spec_bind (aim_spec B ne t _ me v (by simp [InUse, CodeOk, Admits, ne]) hme) fun ⟨m', _⟩ ⟨hm', _⟩ => ?_
    exact spec_bind (Calls.Matrix.times_spec B m' _ hm' a _ v1 (v2.trans (lanes_map ..).1.symm)) fun z hz => spec_bind L.minus fun i hi =>
      spec_bind (Calls.Planes.add_scaled_spec B x _ hx z _ hz i _ hi v3 (hp.trans (lanes_map t ρ me.val).2.symm).le) fun u hu => (spec_ok _).2 ⟨rfl, hu⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (known_spec B ne hm h1 (gp.1.trans hp) (by rw [← nats_length, ht, ha.1]) (fun r hr => aimedAt_lt (ht ▸ hr)) (gp.2 ▸ hy) (s1 ρ) s2
    (gp.2 ▸ hk)) fun ⟨sq', known'⟩ ⟨q1, q2⟩ => ?_
  have q1 : IsMat ρ sq' (aimSquare t ρ κ me.val) := q1.congr rfl rfl fun i _ u _ => by simp only [ht, square_eq, gate]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Calls.Matrix.inverse_spec B sq' _ q1 ne rfl) fun o ho' => ?_
  rcases o with _ | inv
  · exact absurd ha.2 ho'
  simp only [core.option.Option.expect, Result.ofOption, bind_tc_ok]
  refine spec_bind (Calls.Matrix.times_spec B inv _ ho'.2.1 known' _ q2 rfl) fun u hu => spec_bind (Calls.Matrix.times_spec B m _ hm u _ hu rfl) fun z hz =>
    spec_bind L.minus fun i hi => spec_bind (Calls.Planes.add_scaled_spec B x1 _ h1 z _ hz i _ hi rfl (gp.1.trans hp).le) fun x2 h2 =>
    spec_bind (rest_spec B h2 taken ho (by omega) (gp.2 ▸ hc) (by simp only [addScaled_planes]; omega) m.rows (hm.rows.trans (gp.1.trans hp).symm))
    fun out' h3 => (spec_ok _).2 ?_
  rw [ht] at hu h3
  rw [hm.rows] at h3
  exact ⟨hu, h3⟩

end Refine.LargeEngine.Proof.Wedge
