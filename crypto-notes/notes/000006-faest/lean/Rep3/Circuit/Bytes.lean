import Rep3.Circuit.Logic
/-! Products of bytes that lie in a subfield. -/
namespace Faest.Rep3
open Tower
attribute [local irreducible] K.bit K.coord Subfield.proj
variable {X : Type} {R : Quads X} {Γ : Frame} {t t₀ ρ o : Nat}

instance decForallByte {P : B8 → Prop} [d : DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff ((List.range 256).all (fun i => @decide _ (d (byte i))) = true)
    ⟨fun h x => by simpa [byte] using List.all_eq_true.1 h x.val.toNat (List.mem_range.2 x.val.isLt), fun h => by simp [h]⟩

theorem Tower.g_sq : g * g = g + 1 := by decide +kernel
theorem Tower.w_sq : w * w = w + g := by decide +kernel
theorem Tower.Y_sq : Y * Y = Y + g * w := by decide +kernel

/-- The byte lies in `F₄` or in `F₁₆`. -/
def Subfield.Has : Subfield → B8 → Prop | .F4, x => x ^ 4 = x | .F16, x => x ^ 16 = x | _, _ => False

theorem Aff.up {x : X → B8} (h : Aff R x) : Aff R fun s => up (x s) := by
  have := h.val
  simp only [Tower.up, Subfield.decode_F16]; aff
theorem Aff.down {x : X → K} (h : Aff R x) : Aff R fun s => down (x s) := by unfold Tower.down; aff
theorem Aff.hi {x : X → B8} (h : Aff R x) : Aff R fun s => hi (x s) := by unfold Tower.hi; aff
theorem Aff.lo {x : X → B8} (h : Aff R x) : Aff R fun s => lo (x s) := h.add (h.hi.muls _)
theorem Aff.hi' {x : X → B8} (h : Aff R x) : Aff R fun s => hi' (x s) := by unfold Tower.hi'; aff
theorem Aff.lo' {x : X → B8} (h : Aff R x) : Aff R fun s => lo' (x s) := h.add (h.hi'.muls _)
aff_rules Aff.hi, Aff.lo, Aff.hi', Aff.lo'

theorem Tower.down_add (a b : K) : down (a + b) = down a + down b := by
  simp only [down, K.coord_add, GF.ofBool_xor]; grind

private def inK (a b c d : Bool) : K := .ofBool a + (.ofBool b * K.g + (.ofBool c * K.w + .ofBool d * (K.g * K.w)))
private def inB (a b c d : Bool) : B8 := .ofBool a + .ofBool b * g + .ofBool c * w + .ofBool d * (g * w)

private theorem inK_eq (a b c d) : Subfield.F16.decode [a, b, c, d] = inK a b c d := by rw [Subfield.decode_F16]; rfl
private theorem down_inK (a b c d) : down (inK a b c d) = inB a b c d := by
  have h := Subfield.F16.encode_decode (l := [a, b, c, d]) rfl
  simp only [inK_eq, Subfield.encode_F16, List.cons.injEq] at h
  simp only [down, inB, h]
private theorem up_inB (a b c d) : up (inB a b c d) = inK a b c d := by
  rw [← inK_eq]; refine congrArg Subfield.F16.decode ?_
  revert a b c d; decide +kernel
private theorem split2 {x : B8} (h : x * x = x) : ∃ b, x = .ofBool b := GF.bit_of_mul (by grind)
private theorem split4 {x : B8} (h : x ^ 4 = x) : ∃ a b, x = .ofBool a + .ofBool b * g := by
  have := g_sq
  obtain ⟨b, hb⟩ := split2 (x := x + x * x) (by grind)
  obtain ⟨a, ha⟩ := split2 (x := x + (x + x * x) * g) (by clear hb; grind)
  exact ⟨a, b, by rw [← ha, ← hb]; grind⟩
theorem Tower.mem' {x : B8} (h : x ^ 16 = x) : lo' x ^ 4 = lo' x ∧ hi' x ^ 4 = hi' x := by
  have : w ^ 4 = w + 1 := by decide +kernel
  unfold lo' hi'; constructor <;> grind
private theorem split16 {x : B8} (h : x ^ 16 = x) : ∃ a b c d, x = inB a b c d := by
  obtain ⟨a, b, e⟩ := split4 (mem' h).1
  obtain ⟨c, d, e'⟩ := split4 (mem' h).2
  refine ⟨a, b, c, d, ?_⟩
  clear h; unfold inB; unfold lo' at e; grind

private theorem down_mul (a b c d a' b' c' d') : down (inK a b c d * inK a' b' c' d') = inB a b c d * inB a' b' c' d' := by
  have z : down 0 = 0 := by have := down_add 0 0; simp at this; grind
  have sm (b : Bool) (x : K) : down (.ofBool b * x) = .ofBool b * down x := by cases b <;> simp [z] <;> grind
  have kg := K.g_sq; have kw := K.w_sq; have bg := g_sq; have bw := w_sq
  have G (a b c d) : K.g * inK a b c d = inK b (a ^^ b) d (c ^^ d) := by simp only [inK, GF.ofBool_xor]; grind only
  have W (a b c d) : K.w * inK a b c d = inK d (c ^^ d) (a ^^ c) (b ^^ d) := by clear G; simp only [inK, GF.ofBool_xor]; grind only
  have e (y : K) : inK a b c d * y = .ofBool a * y + .ofBool b * (K.g * y) + .ofBool c * (K.w * y) + .ofBool d * (K.g * (K.w * y)) := by
    clear G W sm; unfold inK; grind only
  simp only [e, W, G, down_add, sm, down_inK]
  clear e G W sm; simp only [inB, GF.ofBool_xor]; grind only

private theorem coords {F : Subfield} {x : B8} (h : F.Has x) : ∃ a b c d, x = inB a b c d ∧ F.proj (up x) = inK a b c d := by
  cases F with
  | F2 | big => cases h
  | F16 =>
    obtain ⟨a, b, c, d, e⟩ := split16 h
    exact ⟨a, b, c, d, e, by rw [e, up_inB, ← inK_eq, Subfield.proj_decode]⟩
  | F4 =>
    obtain ⟨a, b, e⟩ := split4 h
    have e : x = inB a b false false := by simp only [inB, GF.ofBool_false]; grind
    have k : inK a b false false = Subfield.F4.decode [a, b] := by simp [Subfield.decode_F4, inK]
    exact ⟨a, b, _, _, e, by rw [e, up_inB, k, Subfield.proj_decode]⟩

private theorem down_value {F : Subfield} {x y a : B8} (hx : F.Has x) (hy : F.Has y) (ha : F.Has a) :
    down (F.proj (up x) * F.proj (up y) + F.proj (up a)) = x * y + a := by
  obtain ⟨_, _, _, _, x1, x2⟩ := coords hx
  obtain ⟨_, _, _, _, y1, y2⟩ := coords hy
  obtain ⟨_, _, _, _, a1, a2⟩ := coords ha
  rw [x2, y2, a2, down_add, down_mul, down_inK, ← x1, ← y1, ← a1]

theorem Holds.mulBytes {F : Subfield} {x y a : Sec B8} (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y)
    (ha : Aff (Γ.R t ρ) a) (mx : F.Has (x Γ.s)) (my : F.Has (y Γ.s)) (ma : F.Has (a Γ.s)) :
    Holds Γ (mulBytes t F x y a) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s * y Γ.s + a Γ.s :=
  (Holds.mul ht hx.up hy.up ha.up).bind fun _ h => .pure ⟨h.1.down, (congrArg down h.2).trans (down_value mx my ma)⟩

theorem Holds.maskedBytes {F : Subfield} {x y a : Sec B8} (ht : t < Γ.last) (ho : o < 16) (hx : Aff (Γ.R t (16 * t + o)) x)
    (hy : Aff (Γ.R t (16 * t + o)) y) (ha : Aff (Γ.R t (16 * t + o)) a) (mx : F.Has (x Γ.s)) (my : F.Has (y Γ.s)) (ma : F.Has (a Γ.s)) :
    Holds Γ (maskedBytes t o F x y a) fun z => z.Ok Γ 0 (t + 1) (16 * t + o + 1) ∧ z.m Γ.s + z.r Γ.s = x Γ.s * y Γ.s + a Γ.s :=
  (Holds.maskedMul ht ho hx.up hy.up ha.up).bind fun _ h => .pure ⟨⟨h.1.m.map down, h.1.r.down⟩,
    (down_add ..).symm.trans ((congrArg down h.2).trans (down_value mx my ma))⟩

/-- Between the rounds of a gadget that started after `t₀` rounds, `h` holds the bytes `v`. -/
def HoldsBytes {κ : Type} (Γ : Frame) (t₀ t : Nat) (h : κ → Held B8) (v : κ → B8) : Prop :=
  ∀ i, (h i).Ok Γ t₀ t (16 * t) ∧ (h i).m Γ.s + (h i).r Γ.s = v i

theorem HoldsBytes.onHeld {κ : Type} {h : κ → Held B8} {v} {l : Layer κ} (hl : l.Affine) (k : HoldsBytes Γ t₀ t h v) :
    HoldsBytes Γ t₀ t (l.onHeld h) (l.mix v) := fun i =>
  ⟨⟨(Fixed.pi fun j => (k j).1.m).map (l.mix · i), (Aff.mix hl (fun j => (k j).1.r) i).add (.const _)⟩, by
    rw [← funext fun j => (k j).2, hl]; simp only [Layer.onHeld]; grind⟩

end Faest.Rep3
