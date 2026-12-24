import Refine.GlazeLasting.Proof.Use.Coin
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinCore.Proof.Field.RootsCode
/-! # Lists of residues modulo P, and the small calls of the layout -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

attribute [step] MoulinUnaided.fp_add MoulinUnaided.fp_sub MoulinUnaided.fp_mul MoulinUnaided.fp_neg
theorem word_zero : Word moulin_core.field.Fp.ZERO (0 : F) := MoulinUnaided.fp_zero
theorem word_one : Word moulin_core.field.Fp.ONE (1 : F) := MoulinUnaided.fp_one
theorem Word.congr {a : U64} {x y : F} (h : Word a x) (e : x = y) : Word a y := e ▸ h
theorem Word.inj {a b : U64} {x y : F} (h : Word a x) (h' : Word b y) : a = b ↔ x = y :=
  ⟨fun e => ZMod.val_injective _ (by rw [← h, ← h', e]), fun e => UScalar.eq_of_val_eq (by rw [h, h', e])⟩
theorem fp_ne {a b : U64} {x y : F} (h : Word a x) (h' : Word b y) :
    core.cmp.PartialEq.ne.trait_default moulin_core.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => (r = true ↔ x ≠ y) ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq, Word.inj h h']
theorem half_spec : moulin_mpc.program.HALF ⦃ r => Word r oneHalf ⦄ := by
  unfold moulin_mpc.program.HALF
  rw [Refine.Moulin.P_eq]
  simp only [bind_tc_ok, Std.lift]
  have e : (UScalar.hcast .I64 16476570255361#u64).val = 16476570255361 := by decide
  step; step
  refine spec_mono (MoulinUnaided.fp_from_i64 _) fun r hr => Word.congr hr ?_
  have : i3.val = 8238285127681 := by simp_all
  rw [this]
  exact eq_inv_of_mul_eq_one_left (by decide : ((8238285127681 : ℤ) : ZMod 16476570255361) * 2 = 1)

/-- The list holds the n values f 0, f 1 and so on. -/
def Has (l : List U64) (n : ℕ) (f : ℕ → F) : Prop := l.length = n ∧ ∀ i < n, Word l[i]! (f i)
namespace Has
variable {l l' : List U64} {n m : ℕ} {f g : ℕ → F}
theorem congr (h : Has l n f) (e : ∀ i < n, f i = g i) : Has l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem get (h : Has l n f) {i} (hi : i < l.length) : Word l[i] (f i) := by have := h.2 i (h.1 ▸ hi); rwa [getElem!_pos l i hi] at this
theorem nil : Has [] 0 f := ⟨rfl, nofun⟩
theorem set (h : Has l n f) (i : ℕ) {a y} (ha : Word a y) : Has (l.set i a) n (Function.update f i y) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  have := h.1
  by_cases e : j = i
  · subst e; rw [Function.update_self, getElem!_pos _ j (by simp; omega)]; simpa using ha
  · rw [Function.update_of_ne e, getElem!_pos _ j (by simp; omega), List.getElem_set_ne (Ne.symm e)]; exact h.get (by omega)
theorem append (h : Has l n f) (h' : Has l' m g) : Has (l ++ l') (n + m) fun i => if i < n then f i else g (i - n) := by
  have := h.1; have := h'.1
  refine ⟨by simp [*], fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; omega), List.getElem_append]
  dsimp only
  split
  · rw [if_pos (by omega)]; exact h.get _
  · rw [if_neg (by omega)]; exact Word.congr (h'.get _) (by rw [h.1])
theorem push (h : Has l n f) {a} (ha : Word a (f n)) : Has (l ++ [a]) (n + 1) f :=
  (h.append (g := fun _ => f n) (m := 1) ⟨rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                                              exact ha⟩).congr fun i hi => by split <;> [rfl; (congr 1; omega)]
theorem replicate {a y} (ha : Word a y) : Has (List.replicate n a) n fun _ => y :=
  ⟨by simp, fun i hi => by rw [getElem!_pos _ i (by simpa)]; simpa using ha⟩
theorem slice (h : Has l n f) {a c : ℕ} (hc : c ≤ n) : Has (l.slice a c) (c - a) fun i => f (a + i) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp [List.slice]; omega)]
  simpa [List.slice] using h.get (i := a + i) (by omega)
theorem drop (h : Has l n f) (a : ℕ) : Has (l.drop a) (n - a) fun i => f (a + i) := by
  have := h.1
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; omega)]
  simpa using h.get (i := a + i) (by omega)
theorem holding {x : List F} (h : Has l n f) (hx : x.length = n) (e : ∀ i < n, x[i]! = f i) : Holding l x := by
  have := h.1
  refine List.ext_getElem (by simp [nats, *]) fun i h1 h2 => ?_
  simp only [nats, List.length_map] at h1 h2
  have := h.get h1
  rw [← e i (by omega), getElem!_pos x i h2] at this
  simpa [nats, Word] using this
theorem holding_map (h : Has l n f) : Holding l ((List.range n).map f) := h.holding (by simp) fun i hi => by simp [hi]
theorem of {x : List F} (h : Holding l x) : Has l x.length (x[·]!) := by
  have e : l.length = x.length := by simpa [nats] using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (e ▸ hi : i < l.length), Option.map_some,
    Option.some.injEq] at this
  dsimp only
  rw [getElem!_pos l i (by omega), getElem!_pos x i hi]; exact this
end Has
theorem holding_append {a b : List U64} {u v : List F} (h : Holding a u) (h' : Holding b v) : Holding (a ++ b) (u ++ v) := by
  unfold Holding nats at *; rw [List.map_append, List.map_append, h, h']
theorem holding_length {a : List U64} {u : List F} (h : Holding a u) : a.length = u.length := (Has.of h).1
theorem fp_clone (a : U64) : moulin_core.field.Fp.Insts.CoreCloneClone.clone a = ok a := rfl
theorem zeros_spec (n : Usize) : alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone moulin_core.field.Fp.ZERO n ⦃ v => Has v.val n.val fun _ => 0 ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  rw [hv.1]; exact Has.replicate word_zero
@[simp] theorem secret_new {T : Type} (i : moulin_core.secret.Wipe T) (v : T) : moulin_core.secret.Secret.new i v = ok v := rfl
@[simp] theorem secret_deref {T : Type} (i : moulin_core.secret.Wipe T) (v : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref i v = ok v := rfl
@[simp] theorem secret_deref_mut {T : Type} (i : moulin_core.secret.Wipe T) (v : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun x => x) := rfl

/-! ## The layout -/
@[simp] theorem lanes_val : claims.LANES.val = 5 := by simp [claims.LANES]
@[simp] theorem link_val : layout.LINK.val = 4 := by simp [layout.LINK]
@[simp] theorem low_val : program.LOW.val = 23 := by simp [program.LOW]
@[step] theorem high_spec : program.HIGH ⦃ r => r.val = 31 ⦄ := by unfold program.HIGH; have := low_val; step*
@[step] theorem terms_spec : program.TERMS ⦃ r => r.val = 47 ⦄ := by unfold program.TERMS; step*
@[step] theorem formed_spec : program.FORMED ⦃ r => r.val = 55 ⦄ := by unfold program.FORMED; step*
@[step] theorem seven_spec : claims.SEVEN ⦃ r => Word r (7 : F) ⦄ := by
  unfold claims.SEVEN; exact spec_mono (MoulinUnaided.fp_from_i64 _) fun r hr => Word.congr hr (by simp)
variable {l : layout.Layout} {L : Layout} (h : LayoutIs l L)
include h
theorem masks_spec : layout.Layout.impl.masks l ⦃ r => r.val = L.masks ⦄ := by simp [layout.Layout.impl.masks, h.asked.2]
theorem sources_spec : l.sources ⦃ r => r.val = L.sources ⦄ := by
  have := h.fits.sources_le; have := h.chain; have := h.index
  unfold layout.Layout.sources Layout.sources at *; step*
theorem squares_spec : l.squares ⦃ r => r.val = L.squares ⦄ := by
  have := h.fits.squares_le; have := h.asked.2
  unfold layout.Layout.squares Layout.squares at *
  step with sources_spec h; step*
theorem coins_spec : l.coins ⦃ r => r.val = L.coins ⦄ := by
  have := h.fits.coins_le'; have := h.per; have := h.blocks
  unfold layout.Layout.coins Layout.coins at *
  step; simp [*]
theorem sevens_spec : l.sevens ⦃ r => r.val = L.masks / 2 ⦄ := by
  have := h.asked.2; unfold layout.Layout.sevens; step*
theorem source_spec (k i : Usize) (hk : L.source k.val i.val ≤ 2 ^ 20) : l.source k i ⦃ r => r.val = L.source k.val i.val ⦄ := by
  have := h.fits.squares_le
  unfold layout.Layout.source Layout.source at *
  step with squares_spec h; step; step; step; simp [*]
theorem mask_spec (k i : Usize) (hk : L.mask k.val i.val ≤ 2 ^ 20) : l.mask k i ⦃ r => r.val = L.mask k.val i.val ⦄ := by
  unfold layout.Layout.mask Layout.mask at *
  have : L.sources + i.val ≤ 2 ^ 20 := by unfold Layout.source at hk; omega
  step with sources_spec h; step
  exact spec_mono (source_spec h _ _ (by simpa [*] using hk)) fun r hr => by simp [*]
theorem plain_spec (k : Usize) (hk : k.val < L.coins) : l.plain k ⦃ r => r.val = L.plain k.val ⦄ := by
  have := Layout.plain_lt hk; have := h.fits.used_le
  unfold layout.Layout.plain Layout.plain at *
  step with squares_spec h
  exact spec_mono (source_spec h _ _ (by rw [i_post]; omega)) fun r hr => by simp [*]
theorem mu_spec (b j : Usize) (hb : L.mu b.val j.val ≤ 2 ^ 20) : l.mu b j ⦃ r => r.val = L.mu b.val j.val ⦄ := by
  unfold layout.Layout.mu Layout.mu at *
  have : 4 * b.val + j.val ≤ 2 ^ 20 := by unfold Layout.source at hb; omega
  have := link_val
  step with coins_spec h; step; step
  exact spec_mono (source_spec h _ _ (by simpa [*] using hb)) fun r hr => by simp [*]
theorem spare_spec (g a i : Usize) (hb : L.spare g.val a.val i.val ≤ 2 ^ 20) : l.spare g a i ⦃ r => r.val = L.spare g.val a.val i.val ⦄ := by
  unfold layout.Layout.spare Layout.spare at *
  have e : (5 * g.val + a.val) * (L.squares + 1) + i.val ≤ 2 ^ 20 := by unfold Layout.mu Layout.source at hb; omega
  have : 5 * g.val + a.val ≤ (5 * g.val + a.val) * (L.squares + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have := lanes_val; have := h.fits.squares_le; have := h.blocks
  step; step; step with squares_spec h; step; step; step
  exact spec_mono (mu_spec h _ _ (by simpa [*] using hb)) fun r hr => by simp [*]
theorem spare_plain_spec (g a : Usize) (hg : g.val < L.groups) (ha : a.val < 5) : l.spare_plain g a ⦃ r => r.val = L.spare g.val a.val L.squares ⦄ := by
  have := Layout.spare_lt hg ha (le_refl L.squares); have := h.fits.used_le
  unfold layout.Layout.spare_plain
  step with squares_spec h
  exact spec_mono (spare_spec h _ _ _ (by rw [i_post]; omega)) fun r hr => by simp [*]
theorem weight_spec (i : Usize) : claims.weight l i ⦃ r => Word r (L.weight i.val) ⦄ := by
  unfold claims.weight Layout.weight Glaze.Lasting.spareWeight
  step with sevens_spec h
  split
  · rw [if_pos (by scalar_tac)]; exact seven_spec
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 word_one

end Refine.GlazeLasting.Coin
