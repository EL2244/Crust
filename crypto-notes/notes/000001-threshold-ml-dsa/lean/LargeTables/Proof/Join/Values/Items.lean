import LargeTables.Proof.Join.Values.Star

/-! # The values of attempts and kits -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame LargeTables.Setting.Program
open MoulinTables (product cross)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {L : F.Layout} {w : F.setting.Vals}

theorem number_high (β : Fin 64 → Bit) : number β / 2 ^ 57 = number fun b : Fin 7 => β ⟨57 + b.val, by omega⟩ := by
  have : number β = number (fun b : Fin 57 => β (b.castAdd 7)) + 2 ^ 57 * number fun b : Fin 7 => β ⟨57 + b.val, by omega⟩ := by
    simp only [MoulinCores.Circuits.number]
    rw [Fin.sum_univ_add (a := 57) (b := 7), mul_sum]
    simp only [Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_assoc]; rfl
  rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (number_lt _), zero_add]

section Attempts
variable (ok : F.Ok) {kid : Option F.Dg} {n : ℕ} (hP : ((F.attempts kid n).program L).Sane) (hw : ((F.attempts kid n).program L).Begins w)
include ok hP hw
theorem wide_laned {i} (hi : Has n i) (e z u) : Laned (wideWire i e u) ((((F.attempts kid n).program L).last w).1 .bit · z)
    fun b => F.wide.gates.wires () (wideBits w i e (z, b)) u := by
  refine circuit_laned ok.circuits.1.1 (β := fun k b => wideBits w i e (z, b) k) (name := .wideGate i e) ?_ (fun _ => rfl) (fun x => ?_) u
  · rintro (_ | k)
    · exact laned_parity (ρ := .short) (x := .sign i (.inl e)) (l := .sign i (.inl e)) hP (if_pos hi) (if_pos hi) z
    · exact laned_drawn (x := .wideIn i e k) ok hw (if_pos hi) z
  · exact congrFun (gate_laned (ρ := .bit) (x := .wideGate i e x) ok hP hw (if_pos hi)) z
theorem narrow_laned {i} (hi : Has n i) (e z u) : Laned (narrowWire i e u) ((((F.attempts kid n).program L).last w).1 .bit · z)
    fun b => F.narrow.gates.wires () (narrowBits w i e (z, b)) u := by
  refine circuit_laned ok.circuits.2.1.1 (β := fun k b => narrowBits w i e (z, b) k) (name := .narrowGate i e) ?_ (fun _ => rfl) (fun x => ?_) u
  · rintro (_ | k)
    · exact laned_parity (ρ := .short) (x := .sign i (.inr e)) (l := .sign i (.inr e)) hP (if_pos hi) (if_pos hi) z
    · exact laned_drawn (x := .narrowIn i e k) ok hw (if_pos hi) z
  · exact congrFun (gate_laned (ρ := .bit) (x := .narrowGate i e x) ok hP hw (if_pos hi)) z
theorem attempts_x' {i} (hi : Has n i) (e : Entry) : (((F.attempts kid n).program L).last w).1 .short (.x i e) =
    fun s => F.short.inn fun b => (doubled (nonceAt w i (s, F.downS.lane b)) e : ℤ) := by
  rcases e with e | e
  · refine (gate_laned (ρ := .short) (x := .x i (.inl e)) ok hP hw (if_pos hi)).trans (funext fun z => congrArg _ (funext fun b => ?_))
    have s := lifted_value (ρ := .short) (a := (z, b)) (last_lift_source (ρ := .short) (w := w) hP (l := .sign i (.inl e)) (if_pos hi) z (F.downS.lane b))
    have t (k) := lifted_value (ρ := .short) (a := (z, b)) ((last_lift_form (ρ := .short) (w := w) hP (l := .wide i e k) (if_pos hi) z (F.downS.lane b)).trans
      (quad_value (wide_laned ok hP hw hi e z) _ _))
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, s, t, ← Fin.sum_univ_def, doubled, nonceAt, Sum.elim_inl,
      MoulinTables.Run.PlaceCircuit.value, MoulinCores.Circuits.number]
    push_cast; simp only [wideBits]; ring
  · refine (gate_laned (ρ := .short) (x := .x i (.inr e)) ok hP hw (if_pos hi)).trans (funext fun z => congrArg _ (funext fun b => ?_))
    have s := lifted_value (ρ := .short) (a := (z, b)) (last_lift_source (ρ := .short) (w := w) hP (l := .sign i (.inr e)) (if_pos hi) z (F.downS.lane b))
    have t (k) := lifted_value (ρ := .short) (a := (z, b)) ((last_lift_form (ρ := .short) (w := w) hP (l := .narrow i e k) (if_pos hi) z (F.downS.lane b)).trans
      (quad_value (narrow_laned ok hP hw hi e z) _ _))
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, s, t, ← Fin.sum_univ_def, doubled, nonceAt, Sum.elim_inr,
      MoulinTables.Run.PlaceCircuit.value, MoulinCores.Circuits.number]
    push_cast; simp only [narrowBits, mul_sub, mul_sum, pow_succ]
    simp only [show ∀ a c : F.setting.V .short, a * 2 * c = 2 * (a * c) from fun a c => by ring]; ring
theorem attempts_u' {s : Pair} (hk : ∀ e, w.1 .short (.key e) = fun _ => ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P)) (k) :
    (((F.attempts kid n).program L).last w).1 .short (.u k) = Pi.single F.base (mixed (ρ := .short)
      (fun z : F.Index × Fin 256 => z.1.val < n ∧ (F.uAt z).1 = k) (fun z => pos .short (F.base, (F.uAt z).2))
      (fun z => product (nonceAt w (F.spot z.1).1 (F.spot z.1).2) s z.2) (w.1 .short (.u k)) F.base) := by
  refine sums_lanes (ρ := .short) (x := .u k) ok hP hw rfl fun z hz => ?_
  let x := nonceAt w (F.spot z.1).1 (F.spot z.1).2
  refine (star_value 1 z.2 (X := (x.1, 2 * x.2)) (S := s) (fun e => ?_) fun e => ?_).trans ?_
  · rw [at_wire, attempts_x' ok hP hw ⟨z.1, hz.1, rfl⟩, Int.cast_zero, add_zero, Ring.out_inn]
    simp only [pos, Frame.lane, Equiv.apply_symm_apply]
    cases e <;> rfl
  · have : (((F.attempts kid n).program L).last w).1 .short (.key e) = w.1 .short (.key e) :=
      run_source (by rw [role_source (ρ := .short) (x := .key e) rfl]; cases kid <;> simp) (by rw [role_source (ρ := .short) (x := .key e) rfl]; cases kid <;> simp) _
    rw [at_wire, this, hk]; split_ifs <;> simp
  · congr 1; simp only [product, one_mul, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, ← twisted, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
omit ok hw in
theorem attempts_u_free' (k) {b : F.short.Lane} (hb : ¬ ∃ z : F.Index × Fin 256, (z.1.val < n ∧ (F.uAt z).1 = k) ∧ pos .short (F.base, (F.uAt z).2) = (F.base, b)) :
    F.short.out ((((F.attempts kid n).program L).last w).1 .short (.u k) F.base) b = F.short.out (w.1 .short (.u k) F.base) b :=
  sums_free (ρ := .short) (x := .u k) hP rfl (a := (F.base, b)) (dif_neg hb)
theorem attempts_u_form' (k) : ∃ m, (((F.attempts kid n).program L).last w).1 .short (.u k) = Pi.single F.base (F.short.inn m) :=
  last_within (ρ := .short) (x := .u k) ok hP hw rfl (role_sums rfl)
end Attempts

section Kits
variable (ok : F.Ok) {n : ℕ} (hP : ((F.kits n).program L).Sane) (hw : ((F.kits n).program L).Begins w)
include ok hP hw
theorem toss_laned {i} (hi : Has n i) (z u) : Laned (tossWire i u) ((((F.kits n).program L).last w).1 .bit · z)
    fun b => F.kit.toss.wires () (fun k => bitAt w (.coinIn i k) (z, b)) u :=
  circuit_laned ok.circuits.2.2.1.layered.1 (β := fun k b => bitAt w (.coinIn i k) (z, b)) (name := .tossGate i) (fun k => laned_drawn (x := .coinIn i k) ok hw (if_pos hi) z)
    (fun _ => rfl) (fun x => congrFun (gate_laned (ρ := .bit) (x := .tossGate i x) ok hP hw (if_pos hi)) z) u
theorem cell_laned {i} (hi : Has n i) (z u) : Laned (cellWire i u) ((((F.kits n).program L).last w).1 .bit · z) fun b => F.kit.cells.wires ()
    (Sum.elim (fun k : Fin 7 => liftAt w .long (.o i ⟨57 + k.val, by omega⟩) (z, b)) (F.kit.aboveBits fun k => bitAt w (.coinIn i k) (z, b))) u := by
  refine circuit_laned ok.circuits.2.2.1.layered.2 (β := fun k b => Sum.elim (fun k : Fin 7 => liftAt w .long (.o i ⟨57 + k.val, by omega⟩) (z, b))
    (F.kit.aboveBits fun k => bitAt w (.coinIn i k) (z, b)) k) (name := .cellGate i) ?_ (fun _ => rfl)
    (fun x => congrFun (gate_laned (ρ := .bit) (x := .cellGate i x) ok hP hw (if_pos hi)) z) u
  rintro (k | k)
  · exact laned_parity (ρ := .long) (x := .cell i k) (l := .o i ⟨57 + k.val, by omega⟩) hP (if_pos hi) (if_pos hi) z
  · exact Laned.lin (toss_laned ok hP hw hi z) _
theorem kits_rho' (k) : (((F.kits n).program L).last w).1 .long (.rho k) = Pi.single F.base (mixed (ρ := .long)
      (fun a : F.Index => a.val < n ∧ (F.rhoAt a).1 = k) (fun a => pos .long (F.base, (F.rhoAt a).2))
      (fun a => (kitAt w (F.spot a).1 (F.spot a).2).mask.val) (w.1 .long (.rho k)) F.base) := by
  refine sums_lanes (ρ := .long) (x := .rho k) ok hP hw rfl fun a ha => ?_
  have hi : Has n (F.spot a).1 := ⟨a, ha.1, rfl⟩
  have ln (l : F.LongLift) : (F.setting.down .long l).lane (pos .long (F.spot a).2).2 = (F.spot a).2.2 := Equiv.apply_symm_apply ..
  have o (b) := lifted_value (ρ := .long) (a := pos .long (F.spot a).2) (l := .o (F.spot a).1 b) (by
    rw [ln]; exact last_lift_source (ρ := .long) (l := .o (F.spot a).1 b) (w := w) hP (if_pos hi) _ _)
  have d (b) := lifted_value (ρ := .long) (a := pos .long (F.spot a).2) (l := .dither (F.spot a).1 b) (by
    rw [ln]; exact last_lift_source (ρ := .long) (l := .dither (F.spot a).1 b) (w := w) hP (if_pos hi) _ _)
  have l (b) := lifted_value (ρ := .long) (a := pos .long (F.spot a).2) (l := .low (F.spot a).1 b) (by
    rw [ln]; exact (last_lift_form (ρ := .long) (l := .low (F.spot a).1 b) (w := w) hP (if_pos hi) _ _).trans (quad_value (toss_laned ok hP hw hi _) _ _))
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, o, d, l, one_mul, ← Fin.sum_univ_def]
  have N : F.long.N = 2 ^ 64 := ok.messages.sizes.2
  have c (y : ℤ) : (((y : Long).val : ℕ) : F.long.A) = y := by
    rw [← Int.cast_natCast, ZMod.val_intCast]; exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by rw [N]; simp)
  have := c ((number fun b => liftAt w .long (.o (F.spot a).1 b) (F.spot a).2 : ℕ) - 2 ^ 22 * (number fun b => liftAt w .long (.dither (F.spot a).1 b) (F.spot a).2 : ℕ) -
    2 ^ 42 * ((F.kit.coin fun b => bitAt w (.coinIn (F.spot a).1 b) (F.spot a).2).1 : ℕ))
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at this
  refine Eq.trans ?_ this.symm
  simp only [KitGates.coin, MoulinCores.Circuits.number, pos, pow_add, mul_assoc, neg_mul, sum_neg_distrib, ← mul_sum]
  push_cast; ring
theorem kits_verdict' {a : F.Index} (ha : a.val < n) (j) : (((F.kits n).program L).last w).1 .bit (.verdict a j) =
    Pi.single F.base (if (kitAt w (F.spot a).1 (F.spot a).2).Passes j.val then 1 else 0) := by
  refine (sums_one (ρ := .bit) (x := .verdict a j) ok hP hw (if_pos ha)).trans (congrArg _ ?_)
  have := quad_value (cell_laned ok hP hw ⟨a, ha, rfl⟩ (F.spot a).2.1) (F.kit.verdict j) (F.spot a).2.2
  rw [ok.circuits.2.2.1.verdict] at this
  simp only [List.map_map, Function.comp_def, one_mul]
  refine (congrArg _ this).trans ?_
  have e : (kitAt w (F.spot a).1 (F.spot a).2).cell = number fun k : Fin 7 => liftAt w .long (.o (F.spot a).1 ⟨57 + k.val, by omega⟩) (F.spot a).2 := by
    simp only [kitAt, Kit.cell]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (number_lt _)]; exact number_high _
  simp only [Kit.Passes, e]
  split_ifs with h h' h' <;> first | exact absurd h h' | exact absurd h' h | simp
end Kits

end LargeTables.Run.Over
