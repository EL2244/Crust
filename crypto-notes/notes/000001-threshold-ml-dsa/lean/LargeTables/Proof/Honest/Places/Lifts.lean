import LargeTables.Proof.Honest.Places.Values

/-! # An honest batch: lifts -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Ring.Down
variable {H σ : Type} {k k' : Ring H σ} (e : Down k k')
/-- The parity of a value, as a map of rings. -/
def par : k.A →+* k'.A := ZMod.castHom (by rw [e.size.1, e.size.2.2]; exact dvd_pow_self 2 (by have := e.size.2.1; omega)) (ZMod k'.N)
theorem par_eq (x : k.A) : (x.val : k'.A) = e.par x := by rw [par, ZMod.castHom_apply, ZMod.natCast_val]
include e
theorem bits (a b : k'.A) : (a = b ∨ -1 - a = b) ∧ a + a = 0 := by
  have := e.size.2.2
  revert a b; unfold Ring.A; rw [this]; decide
/-- Some root of the square has the asked parity. -/
theorem exists_root (r : k.A) (b : k'.A) : ∃ x : k.A, (x.val : k'.A) = b ∧ x ^ 2 + x = r ^ 2 + r := by
  rcases (e.bits (e.par r) b).1 with h | h
  · exact ⟨r, (e.par_eq r).trans h, rfl⟩
  · exact ⟨-1 - r, by rw [e.par_eq, map_sub, map_neg, map_one, h], by ring⟩
theorem isUnit_step (x : k.A) : IsUnit (-1 - 2 * x) := by
  have two : (2 : k.A) ^ e.n = 0 := by exact_mod_cast (show ((2 ^ e.n : ℕ) : ZMod k.N) = 0 from e.size.1 ▸ ZMod.natCast_self k.N)
  have : IsNilpotent (2 * x) := ⟨e.n, by rw [mul_pow, two, zero_mul]⟩
  rw [show -1 - 2 * x = -(1 + 2 * x) by ring]
  exact this.isUnit_one_add.neg
end Ring.Down
namespace Setting.Fixed
open Program
variable {G : Setting} {F : G.Fixed} {ρ : G.Rg} {M : G.Moving} (ok : F.Ok) (h : F.Alg M.taken M.slices) {l : G.Lift ρ} {u : G.Lifting}
  (e : F.P.lift ρ l = some u) (hr : F.P.liftRound l = M.taken + 1)
include ok hr in
theorem through_root (s : G.σ) : through univ (F.pts (F.next M)) s ρ (.root l) = (G.kind ρ).inn (F.P.roots F.c (F.msgs M) ρ l s) := by
  have := congrFun (fill_laned ok (F.P.roots F.c (F.msgs M) ρ l)).2 s
  rw [Ring.Shape.values_on _ _ _ ((ok.ok.shapes ρ).1.1 ▸ mem_univ s)] at this
  simpa only [through, next_root hr] using this
include ok hr in
theorem through_iota (s : G.σ) : through univ (F.pts (F.next M)) s ρ (.iota l) =
    (G.kind ρ).inn fun b => _root_.Ring.inverse (-1 - 2 * F.P.roots F.c (F.msgs M) ρ l s b) := by
  have := congrFun (fill_laned ok fun s b => _root_.Ring.inverse (-1 - 2 * F.P.roots F.c (F.msgs M) ρ l s b)).2 s
  rw [Ring.Shape.values_on _ _ _ ((ok.ok.shapes ρ).1.1 ▸ mem_univ s)] at this
  simpa only [through, next_iota hr] using this
include ok h e hr
theorem seed_stands : F.P.slice (.seed l) = 1 ∧ 1 ≤ M.taken ∧ M.taken < F.P.depth ∧ u.round = M.taken + 1 := by
  have := ok.good.liftRound e
  exact ⟨by simp [Program.slice, e], by omega, by omega, by omega⟩
/-- The seed holds lanes x, and the root that the coordinator picks has their square and the parity that was sent. -/
theorem root_spec (s : G.σ) : ∃ x, through univ (F.pts M.slices) s ρ (.seed l) = (G.kind ρ).inn x ∧ ∀ b, let y := F.P.roots F.c (F.msgs M) ρ l s b
    F.P.gap l * (y ^ 2 + y) = F.P.gap l * (x b ^ 2 + x b) ∧ (y.val : G.V G.bit) = match u.form with
      | some φ => (G.kind G.bit).out (Form.at φ (through univ (F.pts M.slices) s)) ((G.down ρ l).lane b) + (x b).val
      | none => 0 := by
  obtain ⟨one, h1, h2, ur⟩ := seed_stands ok h e hr
  have sh := h.shaped ρ (.seed l) (by omega) (by omega)
  have lan := (ok.ok.shapes ρ).1
  obtain ⟨x, hx⟩ := (lan.2 _).1 sh.2 s
  replace hx : through univ (F.pts M.slices) s ρ (.seed l) = (G.kind ρ).inn x := (Ring.Shape.values_on _ _ _ (lan.1 ▸ mem_univ s)).symm.trans hx
  have dr : F.P.Drafted (.seed l) := ⟨by omega, nofun, nofun⟩
  refine ⟨x, hx, fun b => ?_⟩
  choose macs hm using msgs_places (M := M) (F := F) h1 h2
  have fit := h.fit ok ρ (.seed l) ⟨by omega, by omega⟩
  have sq : (G.kind ρ).extend univ (fun j => F.pts M.slices j ρ (.seed l) ^ 2) ((G.kind ρ).slots.a s) = (G.kind ρ).inn x * (G.kind ρ).inn x := by
    simp only [sq]; rw [(fit.mul fit).extend subset_rfl (by have := ok.ok.two_lt; omega), hx]
  have zero := congrFun ((ok.words ρ).2.2.2.2.1 l (by omega) s) b
  have val : (G.kind ρ).out (slotsOf ρ (fun j => (F.P.lifted (F.drafts j) (F.pts M.slices j) (M.taken + 1) ρ l).2 + F.P.gap l • (F.c j).2.1 ρ (.square l)) s) b =
      F.P.gap l * (x b ^ 2 + x b) := by
    simp only [slotsOf, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Ring.extend_sub, map_sub, Pi.zero_apply] at zero
    simp only [through] at hx
    simp only [lifted, e, ur, Option.map_some, Option.getD_some, if_true, slotsOf, Ring.extend_add, Ring.extend_smul, Ring.extend_sub, sq, hx, map_add, map_smul,
      map_sub, Ring.out_mul, Ring.out_inn, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    linear_combination -F.P.gap l * zero
  intro y
  have spec := epsilon_spec (p := fun z : G.V ρ => (z.val : G.V G.bit) = (if F.P.Formed l then (G.kind G.bit).out (slotsOf G.bit (fun j =>
      (F.P.lifted (F.drafts j) (F.pts M.slices j) (M.taken + 1) ρ l).1 - (F.c j).2.2 ρ l) s) ((G.down ρ l).lane b) else 0) ∧ F.P.gap l * (z ^ 2 + z) =
      (G.kind ρ).out (slotsOf ρ (fun j => (F.P.lifted (F.drafts j) (F.pts M.slices j) (M.taken + 1) ρ l).2 + F.P.gap l • (F.c j).2.1 ρ (.square l)) s) b)
    (((G.down ρ l).exists_root (x b) _).imp fun z hz => ⟨hz.1, by rw [val, hz.2]⟩)
  generalize ey : @epsilon (G.V ρ) _ _ = y' at spec
  obtain rfl : y = y' := by rw [← ey]; simp only [y, roots, hm]
  rw [val] at spec
  refine ⟨spec.2, spec.1.trans ?_⟩
  cases f : u.form with
  | none => simp [Formed, e, f]
  | some φ =>
    have fm : F.P.Formed l := by simp [Formed, e, f]
    have par := congrFun ((ok.words ρ).2.2.2.1 l fm s) ((G.down ρ l).lane b)
    have form := slotsOf_form ok h (φ := φ) (fun a ha => (ur ▸ (ok.good.lifts ρ l u e).2.2.2.2.2.2 φ f a ha).in) s
    have sd : (fun j => (F.drafts j - F.c j).1 ρ (.seed l)) = (F.pts M.slices · ρ (.seed l)) := funext fun j => by
      rw [pts_drafted dr, h.seeds ρ l j (by omega) h1]; simp [sub_eq_add_neg]
    simp only [through] at hx
    rw [sd, Ring.Down.out] at par
    simp only [slotsOf, hx, Ring.out_inn, Prod.snd_sub, Pi.sub_apply, Ring.extend_sub, map_sub] at par form
    simp only [fm, if_true, lifted, e, ur, f, Option.map_some, Option.getD_some, slotsOf, Ring.extend_sub, Ring.extend_add, form, map_sub, map_add,
      Pi.sub_apply, Pi.add_apply, ← par]
    ring
theorem through_seed (s : G.σ) : through univ (F.pts (F.next M)) s ρ (.seed l) = through univ (F.pts M.slices) s ρ (.seed l) := by
  obtain ⟨one, h1, -⟩ := seed_stands ok h e hr
  exact through_next ok s ρ _ ⟨by omega, by omega⟩
theorem square_next (a : G.Pos ρ) : F.P.rowValue (through univ (F.pts (F.next M))) (.square l a) = 0 := by
  obtain ⟨x, hx, k⟩ := root_spec ok h e hr a.1
  rw [F.P.rowValue_square _ (by omega), through_seed ok h e hr, through_root ok hr, hx, ← (G.kind ρ).inn_one, ← map_sub, ← map_add, ← map_add, Ring.out_mul]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
  linear_combination (k a.2).1
omit h e in
theorem inverse_next (a : G.Pos ρ) : F.P.rowValue (through univ (F.pts (F.next M))) (.inverse l a) = 0 := by
  have two (x : (G.kind ρ).Lane → G.V ρ) : 1 + 2 * (G.kind ρ).inn x = (G.kind ρ).inn (1 + x + x) := by
    rw [map_add, map_add, (G.kind ρ).inn_one]; ring
  rw [F.P.rowValue_inverse _ (by omega), through_iota ok hr, through_root ok hr, two, Ring.out_mul]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply]
  linear_combination -F.P.gap l * _root_.Ring.inverse_mul_cancel _ ((G.down ρ l).isUnit_step (F.P.roots F.c (F.msgs M) ρ l a.1 a.2))
theorem bits_next (a : G.Pos G.bit) : F.P.rowValue (through univ (F.pts (F.next M))) (.bits ρ l rfl a) = 0 := by
  obtain ⟨s, b⟩ := a
  obtain ⟨b, rfl⟩ := (G.down ρ l).lane.surjective b
  obtain ⟨x, hx, k⟩ := root_spec ok h e hr s
  have ur := (seed_stands ok h e hr).2.2.2
  replace k := (k b).2
  rw [F.P.rowValue_bits _ e]
  cases f : u.form with
  | none => rw [f] at k; simp only [through_root ok hr, Ring.Down.out, Ring.out_inn, k]
  | some φ =>
    rw [f] at k
    simp only at k ⊢
    rw [Form.at_congr (fun a ha => (ur ▸ (ok.good.lifts ρ l u e).2.2.2.2.2.2 φ f a ha).in) (through_next ok s), through_seed ok h e hr, through_root ok hr, hx]
    simp only [map_add, Pi.add_apply, Ring.Down.out, Ring.out_inn, k]
    linear_combination ((G.down ρ l).bits ((x b).val : G.V G.bit) 0).2 +
      ((G.down ρ l).bits ((G.kind G.bit).out (Form.at φ (through univ (F.pts M.slices) s)) ((G.down ρ l).lane b)) 0).2
end Setting.Fixed
end LargeTables
