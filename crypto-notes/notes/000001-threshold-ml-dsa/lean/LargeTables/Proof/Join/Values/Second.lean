import LargeTables.Proof.Join.Values.First
import LargeTables.Proof.Join.Values.Small
import MoulinCores.Proof.Circuits.Bits

/-! # The values of the second batch of key generation -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame LargeTables.Setting.Program
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {L : F.Layout} {w : F.setting.Vals}

theorem res_eq (ok : F.Ok) (y : F.res.P) : algebraMap F.res.A F.res.P (F.res.out y F.only) = y := by
  obtain ⟨x, rfl⟩ := inn_res ok y
  rw [Ring.out_inn, ← inn_const]; congr 1; funext b; rw [lane_only ok b]
theorem rot_apply {n : ℕ} {S : Type} [CommRing S] {ς : ℕ} (h : ς < 256) (v : Vec n S) (l : Fin (n * 256)) :
    rot (ς : ZMod 512) v l = (if ς ≤ l.modNat.val then 1 else -1) * v (finProdFinEquiv (l.divNat, l.modNat - .ofNat 256 ς)) := by
  have e : (ς : ZMod 512).val = ς := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have k2 := l.modNat.2
  simp only [rot, Common.scale, ringMul, e]
  rw [sum_eq_single (l.modNat - .ofNat 256 ς)]
  · have a : ((l.modNat - (l.modNat - Fin.ofNat 256 ς) : Fin 256) : ℕ) = ς := by rw [sub_sub_cancel]; exact Nat.mod_eq_of_lt h
    have b : l.modNat - Fin.ofNat 256 ς ≤ l.modNat ↔ ς ≤ l.modNat.val := by simp only [Fin.le_def, Fin.sub_def, Fin.ofNat]; omega
    simp only [a, b, if_true]; split_ifs <;> simp
  · intro c _ hc
    have a : ς ≠ ((l.modNat - c : Fin 256) : ℕ) := fun a => hc (by
      have : l.modNat - c = Fin.ofNat 256 ς := Fin.ext (a.symm.trans (Nat.mod_eq_of_lt h).symm)
      rw [← this, sub_sub_cancel])
    have b : ς ≠ ((l.modNat - c : Fin 256) : ℕ) + 256 := by omega
    simp [a, b]
  · simp
theorem number_testBit (x : ℕ) : number (fun k : Fin 64 => (((x.testBit k).toNat : ℕ) : Bit)) = x % 2 ^ 64 := by
  rw [← MoulinCores.Circuits.low_bitAt, ← MoulinCores.Circuits.number_fun]
  congr 1; funext k
  rw [Nat.toNat_testBit, MoulinCores.Circuits.bitAt]; exact ZMod.natCast_mod _ 2

variable (ok : F.Ok) {g : F.Dg} {o : F.Opened} (hP : ((F.secondBatch g o).program L).Sane) (hw : ((F.secondBatch g o).program L).Begins w)
omit ok hP in
theorem second_given {ρ : Rg} {x : F.Wires ρ} {h r b} (e : (F.secondBatch g o).made ρ x = some (h, .source r, b)) (k : ∀ n, r ≠ .kept n)
    (k' : ∀ ρ' l e, r ≠ .parity ρ' l e) : (((F.secondBatch g o).program L).last w).1 ρ x = w.1 ρ x :=
  run_source (by rw [role_source e]; exact k) (by rw [role_source e]; exact k') _
include hw in
omit ok hP in
theorem second_known {ρ : Rg} {x : F.Wires ρ} {h y b} (e : (F.secondBatch g o).made ρ x = some (h, .source (.known y), b)) :
    (((F.secondBatch g o).program L).last w).1 ρ x = y :=
  (second_given e (by simp) (by simp)).trans (hw.2 ρ x y (role_source e))
include ok hP hw
theorem second_copy' (e) : (((F.secondBatch g o).program L).last w).1 .res (.copy e) = fun _ => F.toQ.symm (copyOf w o e) := by
  refine (sums_plain (ρ := .res) (x := .copy e) ok hP hw rfl).trans (funext fun _ => ?_)
  have pr (x : F.ResWire) (a) : (Term.prod (wire (F := F) (ρ := .res) x) one).value (((F.secondBatch g o).program L).last w) (pos .res a) =
      F.res.out ((((F.secondBatch g o).program L).last w).1 .res x a.1) F.only := by
    show F.res.out (_ * _) _ = _
    rw [at_one, mul_one, at_wire, Int.cast_zero, add_zero]; rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, pr, map_add, neg_mul, map_neg]
  rw [res_eq ok, res_eq ok, second_known hw (ρ := .res) (x := .opened _ _) rfl, second_given (ρ := .res) (x := .r _ _) rfl (by simp) (by simp),
    eq_comm, RingEquiv.symm_apply_eq]
  simp [copyOf, sub_eq_add_neg, map_ofNat]
theorem second_turn' (ς : Fin F.κz) {i : Fin (5 * 256)} (hi : F.κz ∣ i.val) : (((F.secondBatch g o).program L).last w).1 .res (.turn ς i) =
    fun z => F.toQ.symm (Wire.bundle (R := F.rings) (rot (ς.val : ZMod 512) fun k => copyOf w o (.inl k)) i z) := by
  have made : (F.secondBatch g o).made .res (.turn ς i) = some _ := if_pos hi
  have dv : F.κz ∣ 256 := ok.messages.bundles
  have le : F.κz ≤ 256 := Nat.le_of_dvd (by norm_num) dv
  funext z
  by_cases hz : z ∈ Set.range F.zslot
  · obtain ⟨s, rfl⟩ := hz
    have lt : i.val % 256 + s.val < 256 := by
      obtain ⟨a, ha⟩ := (Nat.dvd_mod_iff dv).2 hi
      obtain ⟨c, hc⟩ := dv
      have h1 : F.κz * a < F.κz * c := by rw [← ha, ← hc]; exact Nat.mod_lt _ (by norm_num)
      have h2 : F.κz * (a + 1) ≤ F.κz * c := Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h1)
      have := s.2; rw [mul_add] at h2; omega
    have i2 := i.2
    let l : Fin (5 * 256) := ⟨i.val + s.val, by omega⟩
    have b : Wire.bundle (R := F.rings) (rot (ς.val : ZMod 512) fun k => copyOf w o (.inl k)) i (F.zslot s) =
        rot (ς.val : ZMod 512) (fun k => copyOf w o (.inl k)) l := by
      rw [Wire.bundle, sum_eq_single_of_mem s (by simp) fun c hc ne => absurd (F.zslot.injective (mem_filter.1 hc).2) ne,
        sum_eq_single_of_mem l (by simp [l]) fun c hc ne => absurd (Fin.ext (mem_filter.1 hc).2) ne]
    have d : l.divNat = i.divNat := Fin.ext (by simp only [Fin.divNat, l]; omega)
    have m : l.modNat = i.modNat + .ofNat 256 s.val := Fin.ext (by simp only [Fin.modNat, l, Fin.add_def, Fin.ofNat]; omega)
    have m' : l.modNat.val = i.modNat.val + s.val := by simp only [Fin.modNat, l]; omega
    rw [b, rot_apply (by have := ς.2; omega), d, m', m]
    refine (res_eq ok _).symm.trans ?_
    refine (congrArg _ (gate_out (w := w) hP made (F.zslot s, F.only) fun _ => ⟨s, rfl⟩)).trans ?_
    have pr (c : F.res.P) (t : Fin F.κz) (e) : (Term.prod (G := F.setting) (ρ := .res) ⟨[(c, .select t)], 0⟩ (wire (.copy e))).value
        (((F.secondBatch g o).program L).last w) ((F.zslot s, F.only) : F.setting.Pos .res) = if t = s then F.res.out (c * F.toQ.symm (copyOf w o e)) F.only else 0 := by
      show F.res.out (_ * _) _ = _
      rw [at_wire, second_copy' ok hP hw, Line.at]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_zero]
      rw [second_known hw (ρ := .res) (x := .select t) rfl]
      split_ifs with h
      · rw [h, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne fun e => h (F.zslot.injective e).symm]; simp
    simp only [List.map_map, Function.comp_def, pr, ← Fin.sum_univ_def, sum_ite_eq', mem_univ, if_true]
    rw [res_eq ok, map_mul]; split_ifs <;> simp
  · rw [last_within ok hP hw made (role_gate made) z hz, Wire.bundle, sum_eq_zero fun c hc => absurd ⟨c, (mem_filter.1 hc).2⟩ hz, map_zero]
theorem second_less' (hb : ∀ b s, ∃ x, w.1 .bit (.maskBit b) s = F.bits.inn x) (s : F.σ) :
    (lin (fun x => wire (.compareGate x)) F.compare.out).at (fun x => (((F.secondBatch g o).program L).last w).1 .bit x s) =
      F.bits.inn fun b => ∑ i with F.maskAt i = (s, b), ((compared o i (number fun k => bitAt w (.maskBit k) (s, b))).val : F.bits.A) := by
  let y (b : F.bits.Lane) (u : Bool × Fin 64) : Bit := ∑ i with F.maskAt i = (s, b), (((o.bound i u.1).testBit u.2).toNat : ℕ)
  have ins : ∀ u : Fin 64 ⊕ Bool × Fin 64, Laned (F.compareWire ((Equiv.sumAssoc ..) (.inl u))) ((((F.secondBatch g o).program L).last w).1 .bit · s)
      fun b => Sum.elim (fun k => bitAt w (.maskBit k) (s, b)) (y b) u := by
      rintro (k | u)
      · have e := second_given (L := L) (w := w) (g := g) (o := o) (ρ := .bit) (x := .maskBit k) rfl (by simp) (by simp)
        have := laned_of_inn (x := .maskBit k) (y := fun x => (((F.secondBatch g o).program L).last w).1 .bit x s) (by simpa only [e] using hb k s)
        simp only [e] at this
        exact this
      · show (wire (F := F) (ρ := .bit) (.bound u)).at _ = _
        rw [at_wire, Int.cast_zero, add_zero, second_known hw (ρ := .bit) (x := .bound u) rfl]
        simp only [y, Sum.elim_inr, map_sum, map_natCast, Nat.cast_sum]
  have gates (u) := circuit_laned ok.circuits.2.2.2.2.1 (v := ((F.secondBatch g o).program L).last w) (z := s)
    (g := fun v => F.compareWire ((Equiv.sumAssoc ..) v)) (name := .compareGate)
    (β := fun u b => Sum.elim (fun k => bitAt w (.maskBit k) (s, b)) (y b) u) ins (fun _ => rfl)
    (fun x => congrFun (gate_laned (ρ := .bit) (x := .compareGate x) ok hP hw rfl) s) u
  refine (Laned.lin (g := fun x => wire (.compareGate x)) (fun x => gates (.inr x)) F.compare.out).trans (congrArg _ (funext fun b => ?_))
  refine (congrArg _ (ok.circuits.2.2.2.2.2 (fun k => bitAt w (.maskBit k) (s, b)) (y b))).trans ?_
  by_cases h : ∃ i, F.maskAt i = (s, b)
  · obtain ⟨i, hi⟩ := h
    have e : univ.filter (F.maskAt · = (s, b)) = {i} := by ext c; simp [← hi]
    have t : o.bound i true % 2 ^ 64 = o.bound i true := Nat.mod_mod _ _
    simp only [y, e, sum_singleton, number_testBit, up_val, compared, t]
  · have e : univ.filter (F.maskAt · = (s, b)) = ∅ := filter_eq_empty_iff.2 fun i _ hi => h ⟨i, hi⟩
    simp only [y, e, sum_empty]
    simp [MoulinCores.Circuits.number]

end LargeTables.Run.Over
