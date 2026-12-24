import LargeTables.Proof.Join.Values.Run
import MoulinCores.Proof.Engine.Gates

/-! # Gates, sums and circuits of a sketch, on the last values -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame LargeTables.Setting.Program
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit)
variable {p : Profile} {F : Frame p} {L : F.Layout} {w : F.setting.Vals} {s : F.Sketch} {ρ : Rg} {x : F.Wires ρ}

section
variable (ok : F.Ok) (hP : (s.program L).Sane) (hw : (s.program L).Begins w)
theorem role_gate {h r φ o} (e : s.made ρ x = some (h, .gate r φ, o)) : (s.program L).role ρ x = .kept r := by simp only [Sketch.program, e]
theorem role_sums {h r g o} (e : s.made ρ x = some (h, .sums r g, o)) : (s.program L).role ρ x = .kept r := by simp only [Sketch.program, e]
theorem role_source {h r o} (e : s.made ρ x = some (h, .source r, o)) : (s.program L).role ρ x = r := by simp only [Sketch.program, e]
theorem shape_of {h m o} (e : s.made ρ x = some (h, m, o)) : (s.program L).shape ρ x = F.shape ρ h := by simp only [Sketch.program, e]; rfl
include ok hP hw in
theorem last_within {h m o r} (e : s.made ρ x = some (h, m, o)) (k : (s.program L).role ρ x = .kept r) : F.Within ρ (((s.program L).last w).1 ρ x) h := by
  have two := (hP.wires ρ x).2.2; rw [k] at two
  have := last_mem' hP hw (x := x) (by simp only [Program.slice, k]; have := two.1; omega)
  rw [shape_of e] at this; exact ((ok.shapes ρ h).2 _).1 this
include ok hw in
theorem start_within {h o} (e : s.made ρ x = some (h, .source .drawn, o)) : F.Within ρ (w.1 ρ x) h := by
  have := hw.1 ρ x (by simp only [Program.slice, role_source e]; omega)
  rw [shape_of e] at this; exact ((ok.shapes ρ h).2 _).1 this
include hP in
theorem gate_out {h r φ o} (e : s.made ρ x = some (h, .gate r φ, o)) (a : F.setting.Pos ρ) (ha : h = .low → a.1 ∈ Set.range F.zslot) :
    (F.kind ρ).out (((s.program L).last w).1 ρ x a.1) a.2 = (φ.map fun t => t.value ((s.program L).last w) a).sum := by
  have v : (s.program L).value ρ (x, a) = some ⟨x, a, F.unit ρ a h, .elements [(1, a, x)]⟩ := by simp only [Sketch.program, e, if_pos ha]
  have c : (s.program L).cover ρ x = some (r, φ) := by simp only [Sketch.program, e]
  conv_lhs => rw [last_kept hP (role_gate e)]
  refine (settle_out hP _ v _).trans ?_
  simp [aim, reads, c, List.map_map, Function.comp_def]
include hP in
theorem sums_out {h r g o} (e : s.made ρ x = some (h, .sums r g, o)) {a : F.setting.Pos ρ} {l} (ha : g a = some l) :
    (F.kind ρ).out (((s.program L).last w).1 ρ x a.1) a.2 = (l.map fun t => t.1 * t.2.2.value ((s.program L).last w) t.2.1).sum := by
  have v : (s.program L).value ρ (x, a) = some ⟨x, a, F.unit ρ a h, .values l⟩ := by simp only [Sketch.program, e, ha, Option.map_some]
  conv_lhs => rw [last_kept hP (role_sums e)]
  exact settle_out hP _ v _
include hP in
theorem sums_free {r g o} (e : s.made ρ x = some (.lanes, .sums r g, o)) {a : F.setting.Pos ρ} (ha : g a = none) :
    (F.kind ρ).out (((s.program L).last w).1 ρ x a.1) a.2 = (F.kind ρ).out (w.1 ρ x a.1) a.2 := by
  conv_lhs => rw [last_kept hP (role_sums e)]
  refine settle_other (P := s.program L) _ _ fun (⟨y, b⟩ : F.Wires ρ × F.setting.Pos ρ) u hu ex => ?_
  have : y = x := by
    simp only [Sketch.program] at hu
    split at hu
    · split_ifs at hu; cases hu; exact ex
    · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hu; exact ex
    · cases hu
  subst this
  simp only [Sketch.program, e] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hu
  have ne : b ≠ a := fun h => by rw [h, ha] at hl; cases hl
  simp only [Frame.unit]
  by_cases h1 : a.1 = b.1
  · rw [h1, Pi.single_eq_same, Ring.out_inn, Pi.single_eq_of_ne fun h2 => ne (Prod.ext h1.symm h2.symm)]
  · rw [Pi.single_eq_of_ne h1, map_zero]; rfl
include ok hP hw
theorem gate_laned {r φ o} (e : s.made ρ x = some (.laned, .gate r φ, o)) :
    ((s.program L).last w).1 ρ x = fun z => (F.kind ρ).inn fun b => (φ.map fun t => t.value ((s.program L).last w) (z, b)).sum := by
  funext z
  obtain ⟨y, hy⟩ := last_within ok hP hw e (role_gate e) z
  rw [hy]; congr 1; funext b
  have := gate_out (w := w) hP e (z, b) (by simp)
  rwa [hy, Ring.out_inn] at this
theorem sums_plain {r l o} (e : s.made ρ x = some (.plain, .sums r (once l), o)) :
    ((s.program L).last w).1 ρ x = fun _ => algebraMap _ _ (l.map fun t => t.1 * t.2.2.value ((s.program L).last w) t.2.1).sum := by
  obtain ⟨y, hy⟩ := last_within ok hP hw e (role_sums e)
  have := sums_out (w := w) hP e (a := pos ρ (F.base, F.first)) (l := l) (if_pos rfl)
  rw [hy, Ring.out_algebraMap] at this
  funext z; rw [hy, this]
theorem sums_one {r l o} (e : s.made ρ x = some (.one, .sums r (once l), o)) :
    ((s.program L).last w).1 ρ x = Pi.single F.base (algebraMap _ _ (l.map fun t => t.1 * t.2.2.value ((s.program L).last w) t.2.1).sum) := by
  obtain ⟨y, hy⟩ := last_within ok hP hw e (role_sums e)
  have := sums_out (w := w) hP e (a := pos ρ (F.base, F.first)) (l := l) (if_pos rfl)
  rw [hy] at this ⊢
  simp only [pos, Pi.single_eq_same, Ring.out_algebraMap] at this
  rw [this]
theorem sums_lanes {ι : Type} {r o} {use : ι → Prop} {at' : ι → F.setting.Pos ρ} {y} (e : s.made ρ x = some (.lanes, .sums r (named use at' y), o))
    {v : ι → F.setting.V ρ} (hv : ∀ i, use i → ((y i).map fun t => t.1 * t.2.2.value ((s.program L).last w) t.2.1).sum = v i) :
    ((s.program L).last w).1 ρ x = Pi.single F.base (mixed use at' v (w.1 ρ x) F.base) := by
  obtain ⟨m, hm⟩ := last_within ok hP hw e (role_sums e)
  have key (b) : m b = (named use at' v (F.base, b)).getD ((F.kind ρ).out (w.1 ρ x F.base) b) := by
    have o : m b = (F.kind ρ).out (((s.program L).last w).1 ρ x F.base) b := by rw [hm, Pi.single_eq_same, Ring.out_inn]
    by_cases h : ∃ i, use i ∧ at' i = (F.base, b)
    · rw [o, sums_out hP e (a := (F.base, b)) (dif_pos h), named, dif_pos h, hv _ h.choose_spec.1]; rfl
    · rw [o, sums_free hP e (a := (F.base, b)) (dif_neg h), named, dif_neg h]; rfl
  rw [hm, mixed]; congr 2; funext b; exact key b
end

/-! ## Bits -/
theorem two (F : Frame p) : F.bits.N = 2 := F.downS.size.2.2
/-- A bit as a value of the ring of bits. -/
def up (F : Frame p) : Bit →+* F.bits.A := ZMod.castHom (two F ▸ dvd_rfl) _
theorem up_val (b : Bit) : ((b.val : ℕ) : F.bits.A) = up F b := by rw [up, ZMod.castHom_apply, ZMod.natCast_val]
theorem up_down (a : F.bits.A) : up F (a.val : Bit) = a := by rw [map_natCast, ZMod.natCast_zmod_val]
theorem val_up (b : Bit) : (up F b).val = b.val := by
  rw [← up_val, ZMod.val_natCast, two F, Nat.mod_eq_of_lt (ZMod.val_lt b)]
theorem down_up (b : Bit) : (((up F b).val : ℕ) : Bit) = b := by rw [val_up, ZMod.natCast_zmod_val]
theorem inn_const {H σ : Type} (k : Ring H σ) (a : k.A) : k.inn (fun _ => a) = algebraMap _ _ a := by
  rw [show (fun _ => a : k.Lane → k.A) = a • (1 : k.Lane → k.A) by funext; simp, map_smul, k.inn_one, Algebra.algebraMap_eq_smul_one]
theorem mul_inn {H σ : Type} (k : Ring H σ) (c : ℕ) (y : k.Lane → k.A) : (c : k.P) * k.inn y = k.inn fun b => c * y b := by
  rw [← nsmul_eq_mul, ← map_nsmul]; congr 1; funext b; simp
/-- The sum g holds the bits β in the lanes of a slot, on the elements y. -/
def Laned (g : F.setting.Line .bit) (y : F.BitWire → F.bits.P) (β : F.bits.Lane → Bit) : Prop := g.at y = F.bits.inn fun b => up F (β b)
theorem at_wire {ρ : Rg} (x : F.Wires ρ) (c : ℤ) (y) : (wire x c).at y = y x + c := by simp [wire, Line.at]
theorem at_one {ρ : Rg} (y) : (one (F := F) (ρ := ρ)).at y = 1 := by simp [one, Line.at]
theorem Laned.lin {V : Type} {g : V → F.setting.Line .bit} {y} {β : V → F.bits.Lane → Bit} (h : ∀ u, Laned (g u) y (β u)) (l : Lin Unit V) :
    Laned (lin g l) y fun b => l.value () (β · b) := by
  obtain ⟨t, c⟩ := l
  simp only [Laned, Frame.lin, Line.at, Lin.value] at h ⊢
  induction t with
  | nil => simp [← inn_const, ← up_val, ← map_natCast (algebraMap F.bits.A F.bits.P)]
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mul_assoc,
      List.sum_map_mul_left, map_add, map_mul] at ih ⊢
    have := congrArg (((a.2 ()).val : F.bits.P) * ·) (h a.1)
    simp only [mul_add, mul_inn, up_val] at this
    rw [show (fun b => up F (a.2 ()) * up F (β a.1 b) + up F (t.map fun t => t.2 () * β t.1 b).sum + up F (c ())) =
      (fun b => up F (a.2 ()) * up F (β a.1 b)) + fun b => up F (t.map fun t => t.2 () * β t.1 b).sum + up F (c ()) from funext fun _ => add_assoc ..,
      map_add, ← this, ← ih]
    ring
theorem quad_value {V : Type} {g : V → F.setting.Line .bit} {v : F.setting.Vals} {z} {β : V → F.bits.Lane → Bit}
    (h : ∀ u, Laned (g u) (v.1 .bit · z) (β u)) (φ : Quad Unit V) (b) : ((quad g φ).map fun t => t.value v (z, b)).sum = up F (φ.value () (β · b)) := by
  have pr (l l' : Lin Unit V) : (Term.prod (lin g l) (lin g l')).value v (z, b) = up F (l.value () (β · b) * l'.value () (β · b)) := by
    show F.bits.out (_ * _) b = _
    rw [Laned.lin h l, Laned.lin h l', Ring.out_mul, map_mul]; rfl
  have li : (Term.prod (lin g φ.lin) one).value v (z, b) = up F (φ.lin.value () (β · b)) := by
    show F.bits.out (_ * _) b = _
    rw [Laned.lin h, at_one, mul_one, Ring.out_inn]
  simp only [quad, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, pr, li, Quad.value, map_add, map_list_sum, add_comm]
/-- The wires of a circuit hold its values. -/
theorem circuit_laned {I : Type} {c : Circuit Unit I} (hc : c.Layered) {v : F.setting.Vals} {z} {g : I ⊕ c.Gate → F.setting.Line .bit} {name : c.Gate → F.BitWire}
    {β : I → F.bits.Lane → Bit} (hi : ∀ i, Laned (g (.inl i)) (v.1 .bit · z) (β i)) (hg : ∀ x, g (.inr x) = wire (name x))
    (hv : ∀ x, v.1 .bit (name x) z = F.bits.inn fun b => ((quad g (c.form x)).map fun t => Term.value (G := F.setting) (ρ := .bit) v (z, b) t).sum) (u) :
    Laned (g u) (v.1 .bit · z) fun b => c.wires () (β · b) u := by
  let K : I ⊕ c.Gate → F.bits.Lane → Bit := Sum.elim β fun x b => (F.bits.out (v.1 .bit (name x) z) b).val
  have hK : ∀ u, Laned (g u) (v.1 .bit · z) (K u) := by
    rintro (i | x)
    · exact hi i
    · simp only [Laned, hg, at_wire, K, Sum.elim_inr, up_down, Int.cast_zero, add_zero]; rw [hv, Ring.out_inn]
  have : ∀ b, (K · b) = c.wires () (β · b) := fun b => MoulinCores.Run.Circuit.solves hc () _ _ (fun _ => rfl) fun x => by
    simp only [K, Sum.elim_inr]; rw [hv, Ring.out_inn, quad_value hK, down_up]
  simpa only [← this] using hK u
theorem laned_of_inn {x : F.BitWire} {y : F.BitWire → F.bits.P} (h : ∃ m, y x = F.bits.inn m) : Laned (wire x) y fun b => (F.bits.out (y x) b).val := by
  obtain ⟨m, h⟩ := h
  simp only [Laned, at_wire, Int.cast_zero, add_zero, up_down, h, Ring.out_inn]

end LargeTables.Run.Over
