import Refine.Frazil.Statement.Digits
import Refine.SeedEngine.Proof.Large
/-! # Residues modulo P, as lists of words -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.SeedEngine.Large

theorem inP : InP := inP_holds
theorem P_eq : P = 506115506930881 := by norm_num [P, Refine.SeedEngine.q]
theorem P_spec : large.P ⦃ r => r.val = 506115506930881 ⦄ := P_eq ▸ inP.1
theorem mul_lt {a b : U64} (ha : a.val < P) (hb : b.val < P) : a.val * b.val < 2 ^ 110 := by
  rw [P_eq] at ha hb
  calc a.val * b.val ≤ 506115506930881 * 506115506930881 := Nat.mul_le_mul ha.le hb.le
    _ < 2 ^ 110 := by norm_num
theorem mul_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.mul a b ⦃ r => IsP r (resP a * resP b) ⦄ :=
  inP.2.2.2.1 a b (mul_lt ha hb)
theorem add_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.add a b ⦃ r => IsP r (resP a + resP b) ⦄ :=
  ((inP.2.2.2.2.1 a b ha).1 hb).1
theorem sub_spec (a b : U64) (ha : a.val < P) (hb : b.val < P) : large.sub a b ⦃ r => IsP r (resP a - resP b) ⦄ :=
  ((inP.2.2.2.2.1 a b ha).1 hb).2
theorem power_spec (a b : U64) (ha : a.val < P) (hb : b.val < 2 ^ 49) : large.power a b ⦃ r => IsP r (resP a ^ b.val) ⦄ :=
  (inP.2.2.2.2.1 a b ha).2.1 hb
theorem inverse_spec (a : U64) (ha : a.val < P) : large.inverse a ⦃ r => IsP r (resP a)⁻¹ ⦄ := by
  have := (inP.2.2.2.2.1 a a ha).2.2
  rwa [Ring.inverse_eq_inv'] at this

theorem val_resP {a : U64} (h : a.val < P) : (resP a).val = a.val := ZMod.val_cast_of_lt h
theorem val_of {r : U64} {y : Fp} (h : IsP r y) : r.val = y.val := by rw [← h.2, val_resP h.1]
theorem isP_of_val {r : U64} {y : Fp} (h : r.val = y.val) : IsP r y :=
  ⟨h ▸ ZMod.val_lt y, by rw [resP, h, ZMod.natCast_zmod_val]⟩
theorem isP_self {r : U64} (h : r.val < P) : IsP r (resP r) := ⟨h, rfl⟩
theorem eq_iff {r s : U64} {x y : Fp} (h : IsP r x) (h' : IsP s y) : r = s ↔ x = y :=
  ⟨fun e => by rw [← h.2, ← h'.2, e], fun e => UScalar.eq_of_val_eq (by rw [val_of h, val_of h', e])⟩
theorem zero_iff {r : U64} {x : Fp} (h : IsP r x) : r = 0#u64 ↔ x = 0 :=
  eq_iff h (s := 0#u64) (y := 0) (isP_of_val (by simp))

theorem _root_.Refine.Frazil.Keygen.Hold.length {v : List U64} {l : List Fp} (h : Hold v l) : v.length = l.length := by
  simpa [nats] using congrArg List.length h
theorem _root_.Refine.Frazil.Keygen.Hold.red {v : List U64} {l : List Fp} (h : Hold v l) : RedP v := by
  intro x hx
  have : x.val ∈ nats v := List.mem_map_of_mem hx
  rw [h] at this
  obtain ⟨y, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt y
theorem _root_.Refine.Frazil.Keygen.Hold.eq {v : List U64} {l : List Fp} (h : Hold v l) : residues v = l := by
  have : (nats v).map (Nat.cast : ℕ → Fp) = residues v := by simp [nats, residues, resP]
  rw [← this, h]
  simp
theorem hold_self {v : List U64} (h : RedP v) : Hold v (residues v) := by
  simp only [Hold, nats, residues, List.map_map]
  exact List.map_congr_left fun x hx => (val_resP (h x hx)).symm
theorem hold_nil : Hold [] [] := rfl
theorem _root_.Refine.Frazil.Keygen.Hold.append {v w : List U64} {l m : List Fp} (h : Hold v l) (h' : Hold w m) : Hold (v ++ w) (l ++ m) := by
  simp only [Hold, nats, List.map_append] at *
  rw [h, h']
theorem _root_.Refine.Frazil.Keygen.Hold.snoc {v : List U64} {l : List Fp} {r : U64} {y : Fp} (h : Hold v l) (h' : IsP r y) : Hold (v ++ [r]) (l ++ [y]) :=
  h.append (by simp [Hold, nats, val_of h'])
theorem _root_.Refine.Frazil.Keygen.Hold.isP {v : List U64} {l : List Fp} (h : Hold v l) {i : ℕ} (hi : i < v.length) : IsP v[i] l[i]! := by
  refine isP_of_val ?_
  have hl := h.length
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some] at this
  rw [getElem!_pos l i (hl ▸ hi)]
  exact Option.some.inj this
theorem residues_get {v : List U64} {i : ℕ} (hi : i < v.length) : (residues v)[i]! = resP v[i] := by
  rw [getElem!_pos _ i (by simpa [residues] using hi)]; simp [residues]
theorem residues_length (v : List U64) : (residues v).length = v.length := by simp [residues]

end Refine.Frazil.Keygen.Proof
