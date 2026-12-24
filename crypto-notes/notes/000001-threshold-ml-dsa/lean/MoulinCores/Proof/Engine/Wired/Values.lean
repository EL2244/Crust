import MoulinCores.Statement.Engine.Programs
import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.PlainRun
import SeedEngine.Proof.Sharing

/-! # The values of the written wires: sums, constants, factors and gates -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits

section General
variable {G : Setting} [G.Chosen] (P : G.Program) {k : Kind G.H G.σ} (z : Option G.H) (h : G.Hand) (e : G.Replies) {Pub V : Type}

variable {s : G.σ}
theorem wire_const (c : G.Replies → k.V) : P.wire (const s k c) z h e = k.up (c e) := wire_public P z h e _ _
theorem wire_times (c : G.Replies → k.V) (w : G.Wire k) : P.wire (times c w) z h e = k.up (c e) * P.wire w z h e :=
  wire_map P z h e _ _
theorem wire_draw (g : G.Stream → k.V) : P.wire (drawn s k g) z h e = k.pts.at (k.slot s) z fun U => k.up (g (h.t U)) :=
  wire_drawn P z h e _ _
theorem wire_draw_none (g : G.Stream → k.V) : P.wire (drawn s k g) none h e = ∑ U, k.up (g (h.t U)) := wire_drawn_none P h e _ _
/-- Values add, whatever the slots are. -/
theorem wire_plus (w w' : G.Wire k) : P.wire (w.add w') none h e = P.wire w none h e + P.wire w' none h e :=
  wire_add P none h e (w := w) (w' := { w' with slot := w.slot }) rfl
theorem wire_total (ws : List (G.Wire k)) : P.wire (total s ws) none h e = (ws.map fun w => P.wire w none h e).sum := by
  induction ws with
  | nil => exact wire_public P none h e _ _
  | cons w ws ih => rw [List.map_cons, List.sum_cons, ← ih]; exact wire_plus P h e _ _
theorem wire_lin (l : Lin Pub V) (π : G.Replies → Pub) (w : V → G.Wire G.bits) : P.wire (lin s l π w) none h e =
    G.bits.up (l.const (π e)) + (l.terms.map fun t => G.bits.up (t.2 (π e)) * P.wire (w t.1) none h e).sum := by
  simp only [lin, wire_total, List.map_cons, List.sum_cons, List.map_map, wire_const, comp_def, wire_times]
/-- A sum of bits on wires that hold bits. -/
theorem lin_value (l : Lin Pub V) (π : G.Replies → Pub) (w : V → G.Wire G.bits) (x : V → Bit) {T : V → Prop} (hl : l.Reads T)
    (hx : ∀ v, T v → P.wire (w v) none h e = G.bits.up (x v)) : P.wire (lin s l π w) none h e = G.bits.up (l.value (π e) x) := by
  rw [wire_lin, Lin.value]
  change _ = ZMod.castHom (dvd_refl 2) G.E _
  rw [map_add, map_list_sum, List.map_map, add_comm]
  congr 2
  exact List.map_congr_left fun t ht => by rw [hx _ (hl t ht), comp_apply, map_mul]
theorem quad_value (φ : Quad Pub V) (π : G.Replies → Pub) (w : V → G.Wire G.bits) (x : V → Bit) {T : V → Prop} (hφ : φ.Reads T)
    (hx : ∀ v, T v → P.wire (w v) none h e = G.bits.up (x v)) : P.form (quad s φ π w) 1 none h e = G.bits.up (φ.value (π e) x) := by
  rw [form_one, Quad.value]
  change _ = ZMod.castHom (dvd_refl 2) G.E _
  rw [map_add, map_list_sum]
  simp only [quad, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [lin_value P h e _ π w x hφ.2 hx]
  congr 2
  exact List.map_congr_left fun t ht => by
    rw [comp_apply, comp_apply, lin_value P h e _ π w x (hφ.1 t ht).1 hx, lin_value P h e _ π w x (hφ.1 t ht).2 hx, map_mul]
end General

theorem _root_.MoulinCores.Run.Lin.reads_all {Pub V : Type} (l : Lin Pub V) : l.Reads fun _ => True := fun _ _ => trivial
theorem _root_.MoulinCores.Run.Quad.reads_all {Pub V : Type} (φ : Quad Pub V) : φ.Reads fun _ => True :=
  ⟨fun t _ => ⟨t.1.reads_all, t.2.reads_all⟩, φ.lin.reads_all⟩
theorem _root_.MoulinCores.Run.Lin.value_congr {Pub V : Type} {l : Lin Pub V} {T : V → Prop} (hl : l.Reads T) (π : Pub)
    {x y : V → Bit} (h : ∀ v, T v → x v = y v) : l.value π x = l.value π y := by
  unfold Lin.value
  rw [List.map_congr_left fun t ht => by rw [h _ (hl t ht)]]
theorem _root_.MoulinCores.Run.Quad.value_congr {Pub V : Type} {φ : Quad Pub V} {T : V → Prop} (hφ : φ.Reads T) (π : Pub)
    {x y : V → Bit} (h : ∀ v, T v → x v = y v) : φ.value π x = φ.value π y := by
  unfold Quad.value
  rw [Lin.value_congr hφ.2 π h, List.map_congr_left fun t ht => by
    rw [Lin.value_congr (hφ.1 t ht).1 π h, Lin.value_congr (hφ.1 t ht).2 π h]]

/-! ## Values modulo powers of 2 -/
section Words
variable {H σ : Type} {n : ℕ} (w : Words H σ n) (m : Fin (n + 1))
/-- What `pr` reads, as a value modulo `2^(m + 1)`. -/
abbrev rd (y : w.R) : ZMod (2 ^ (m.val + 1)) := (w.kind m).pr y
theorem rd_alg (c) : rd w m (w.alg c) = ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1))) c :=
  congrArg (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1)))) (w.pr_alg c)
theorem rd_mul {a b : w.R} (ha : a ∈ w.alg.range) (hb : b ∈ w.alg.range) : rd w m (a * b) = rd w m a * rd w m b := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rw [← map_mul, rd_alg, rd_alg, rd_alg, map_mul]
theorem rd_up (v : ZMod (2 ^ (m.val + 1))) : rd w m ((w.kind m).up v) = v := (w.kind m).pr_up v
theorem rd_intCast (c : ℤ) : rd w m c = c := by rw [← map_intCast w.alg, rd_alg, map_intCast]
/-- A factor `± 2^b` carries a value modulo `2^(m + 1)` to one modulo `2^(m' + 1)`, if `m' ≤ m + b`. -/
theorem rd_scale (m' : Fin (n + 1)) {c : ℤ} (hc : (2 : ℤ) ^ (m'.val + 1) ∣ c * 2 ^ (m.val + 1)) {a : w.R} (ha : a ∈ w.alg.range) :
    rd w m' (c * a) = c * ((rd w m a).val : ZMod (2 ^ (m'.val + 1))) := by
  obtain ⟨a, rfl⟩ := ha
  rw [rd_mul w m' (intCast_mem _ c) ⟨a, rfl⟩, rd_intCast, rd_alg, rd_alg, ← ZMod.natCast_zmod_val a]
  generalize a.val = v
  rw [map_natCast, map_natCast, ZMod.val_natCast]
  have e : (c * (v : ℤ) : ℤ) = c * ((v % 2 ^ (m.val + 1) : ℕ) : ℤ) + c * 2 ^ (m.val + 1) * ((v / 2 ^ (m.val + 1) : ℕ) : ℤ) := by
    have := Nat.mod_add_div v (2 ^ (m.val + 1))
    rw [mul_assoc, ← mul_add]; congr 1; exact_mod_cast this.symm
  have z : ((c * 2 ^ (m.val + 1) : ℤ) : ZMod (2 ^ (m'.val + 1))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hc)
  have := congrArg (Int.cast : ℤ → ZMod (2 ^ (m'.val + 1))) e
  rwa [Int.cast_add, Int.cast_mul (c * _), z, zero_mul, add_zero, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
theorem scale_respects (m' : Fin (n + 1)) {c : ℤ} (hc : (2 : ℤ) ^ (m'.val + 1) ∣ c * 2 ^ (m.val + 1)) : (w.scale m m' c).Respects :=
  fun a ha h0 => by
    have := rd_scale w m m' hc ha
    rw [show rd w m a = 0 from h0, ZMod.val_zero, Nat.cast_zero, mul_zero] at this
    exact this
theorem words_respects : (w.kind m).Respects := respects_of_into (w.into m)
theorem words_exact (hm : m.val = n) : (w.kind m).Exact := by
  rintro _ ⟨c, rfl⟩ h0
  have h1 := rd_alg w m c
  rw [show rd w m (w.alg c) = 0 from h0, ← ZMod.natCast_zmod_val c, map_natCast, eq_comm, ZMod.natCast_eq_zero_iff, hm,
    ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at h1
  rw [h1, map_zero]
end Words

theorem parity_eq {n : ℕ} (x : ZMod (2 ^ (n + 1))) : parity x = ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2) x := by
  rw [parity, ZMod.castHom_apply, ZMod.natCast_val]
theorem parity_sum {n : ℕ} {ι : Type} (s : Finset ι) (x : ι → ZMod (2 ^ (n + 1))) : parity (∑ i ∈ s, x i) = ∑ i ∈ s, parity (x i) := by
  simp only [parity_eq, map_sum]

end MoulinCores.Run.Wired
