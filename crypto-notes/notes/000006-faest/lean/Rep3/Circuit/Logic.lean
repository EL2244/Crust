import Rep3.Circuit.Aff
/-! A program logic for `Build`. One triple gives the order of rounds, condition (L1) and the value. -/
namespace Faest.Rep3
variable {α β ι V : Type} [Space V]

/-- A netlist with at most `last` rounds, and the state `s` at the end of a correct run. `Aff (R t ρ) x` says that linear instructions
compute `x` after `t` rounds, and that only the masks of products of rank below `ρ` have a path to it. -/
structure Frame where
  has : Name → Gate → Prop
  last : Nat
  R : (t ρ : Nat) → Quads State
  s : State
  mono : ∀ {t t' ρ ρ' a b c d}, t ≤ t' → ρ ≤ ρ' → R t' ρ' a b c d → R t ρ a b c d
  result : ∀ {n g ρ}, has n g → g.masked = false → Aff (R g.round ρ) g.x → Aff (R g.round ρ) g.y → Aff (R g.round ρ) g.a →
    Aff (R (g.round + 1) ρ) (·.val (.result n)) ∧ s.val (.result n) = (g.product n).value s
  masked : ∀ {n g}, has n g → g.masked = true → Aff (R 0 (g.rank + 1)) (·.val (.mask n)) ∧ Fixed (R (g.round + 1) 0) (·.pub n) ∧
    s.pub n + s.val (.mask n) = (g.product n).value s

variable {Γ : Frame} {t t' t₀ ρ ρ' o : Nat}

/-- After `t` rounds, with the masks of those rounds. -/
abbrev Frame.At (Γ : Frame) (t : Nat) := Γ.R t (16 * t)

theorem Aff.mono {x : Sec V} (h : Aff (Γ.R t ρ) x) (ht : t ≤ t' := by omega) (hρ : ρ ≤ ρ' := by omega) : Aff (Γ.R t' ρ') x :=
  ⟨fun q => h.bal (Γ.mono ht hρ q)⟩
theorem Fixed.mono {x : Sec α} (h : Fixed (Γ.R t ρ) x) (ht : t ≤ t' := by omega) (hρ : ρ ≤ ρ' := by omega) : Fixed (Γ.R t' ρ') x :=
  ⟨fun q => h.eq (Γ.mono ht hρ q)⟩
macro_rules | `(tactic| aff_step) => `(tactic| (apply Aff.mono; with_reducible assumption); omega; omega)

structure Frame.Fits (Γ : Frame) (g : Gate) : Prop where
  round : g.round < Γ.last
  order : g.order < 16
  operands : ∃ ρ, (g.masked = true → ρ ≤ g.rank) ∧ Aff (Γ.R g.round ρ) g.x ∧ Aff (Γ.R g.round ρ) g.y ∧ Aff (Γ.R g.round ρ) g.a

inductive Holds (Γ : Frame) : Build α → (α → Prop) → Prop where
  | pure {a} {Q : α → Prop} : Q a → Holds Γ (.pure a) Q
  | gate {g k Q} : Γ.Fits g → (∀ n, Γ.has n g → Holds Γ (k n) Q) → Holds Γ (.gate g k) Q

/-- The public part is known after `t` rounds. The mask is known after `t₀`, and only masks of rank below `ρ` reach it. -/
structure Held.Ok (h : Held V) (Γ : Frame) (t₀ t ρ : Nat) : Prop where
  m : Fixed (Γ.R t 0) h.m
  r : Aff (Γ.R t₀ ρ) h.r

theorem Held.Ok.mono {h : Held V} {t₁} (k : h.Ok Γ t₀ t ρ) (h₀ : t₀ ≤ t₁ := by omega) (ht : t ≤ t' := by omega) (hρ : ρ ≤ ρ' := by omega) :
    h.Ok Γ t₁ t' ρ' := ⟨k.m.mono, k.r.mono⟩

attribute [local irreducible] K.bit K.coord Subfield.proj

namespace Holds
theorem bind {b : Build α} {f : α → Build β} {P Q} (h : Holds Γ b P) (k : ∀ a, P a → Holds Γ (f a) Q) : Holds Γ (b >>= f) Q := by
  induction h with
  | pure p => exact k _ p
  | gate ok _ ih => exact .gate ok fun n hn => ih n hn k

theorem imp {b : Build α} {P Q : α → Prop} (h : Holds Γ b P) (k : ∀ a, P a → Q a) : Holds Γ b Q := by
  induction h with
  | pure p => exact .pure (k _ p)
  | gate ok _ ih => exact .gate ok fun n hn => ih n hn k

theorem each [DecidableEq ι] {other : ι → α} {f : ι → Build α} {Q : ι → α → Prop} : ∀ {l : List ι}, (∀ i ∈ l, Holds Γ (f i) (Q i)) →
    Holds Γ (Build.each other f l) fun r => (∀ i ∈ l, Q i (r i)) ∧ ∀ i, i ∉ l → r i = other i
  | [], _ => .pure ⟨nofun, fun _ _ => rfl⟩
  | i :: _, h => (h i (.head _)).bind fun a ha => (each fun j hj => h j (.tail _ hj)).bind fun r hr => .pure (by grind)

theorem mul {F : Subfield} {x y a : Lin} (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y) (ha : Aff (Γ.R t ρ) a) :
    Holds Γ (mul t F x y a) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = F.proj (x Γ.s) * F.proj (y Γ.s) + F.proj (a Γ.s) :=
  .gate ⟨ht, Nat.zero_lt_succ _, ρ, nofun, hx, hy, ha⟩ fun _ h => .pure (Γ.result h rfl hx hy ha)

theorem mulK {x y : Lin} (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y) :
    Holds Γ (Rep3.mul t .big x y) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s * y Γ.s :=
  (mul ht hx hy (.const 0)).imp fun _ h => ⟨h.1, by simpa using h.2⟩

theorem mulField {n : Nat} {x y : Sec (GF n)} (hn : n = 128) (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y) :
    Holds Γ (mulField t x y) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = x Γ.s * y Γ.s := by
  subst hn
  exact (mulK ht (hx.val.setWidth _).toField (hy.val.setWidth _).toField).bind fun _ h =>
    .pure ⟨(h.1.val.setWidth _).toField, by simpa only [BitVec.setWidth_eq] using h.2⟩

theorem maskedMul {F : Subfield} {x y a : Lin} (ht : t < Γ.last) (ho : o < 16) (hx : Aff (Γ.R t (16 * t + o)) x)
    (hy : Aff (Γ.R t (16 * t + o)) y) (ha : Aff (Γ.R t (16 * t + o)) a) : Holds Γ (maskedMul t o F x y a) fun z =>
      z.Ok Γ 0 (t + 1) (16 * t + o + 1) ∧ z.m Γ.s + z.r Γ.s = F.proj (x Γ.s) * F.proj (y Γ.s) + F.proj (a Γ.s) :=
  .gate ⟨ht, ho, _, fun _ => Nat.le_refl _, hx, hy, ha⟩ fun _ h => have k := Γ.masked h rfl; .pure ⟨⟨k.2.1, k.1⟩, k.2.2⟩

theorem mulBits {x y a : Sec Bool} (ht : t < Γ.last) (hx : Aff (Γ.R t ρ) x) (hy : Aff (Γ.R t ρ) y) (ha : Aff (Γ.R t ρ) a) :
    Holds Γ (mulBits t x y a) fun z => Aff (Γ.R (t + 1) ρ) z ∧ z Γ.s = ((x Γ.s && y Γ.s) ^^ a Γ.s) :=
  (mul ht hx.ofBool hy.ofBool ha.ofBool).bind fun _ h => .pure ⟨h.1.bit, by
    simp only [h.2, Subfield.proj_ofBool, ← GF.ofBool_and, K.bit_add, K.bit_ofBool]⟩

theorem maskedBits {x y a : Sec Bool} (ht : t < Γ.last) (hx : Aff (Γ.At t) x) (hy : Aff (Γ.At t) y) (ha : Aff (Γ.At t) a) :
    Holds Γ (maskedBits t x y a) fun z => z.Ok Γ 0 (t + 1) (16 * t + 1) ∧ (z.m Γ.s ^^ z.r Γ.s) = ((x Γ.s && y Γ.s) ^^ a Γ.s) :=
  (maskedMul (o := 0) ht (by omega) hx.ofBool hy.ofBool ha.ofBool).bind fun _ h => .pure ⟨⟨h.1.m.map K.bit, h.1.r.bit⟩, by
    simpa only [Subfield.proj_ofBool, ← GF.ofBool_and, K.bit_add, K.bit_ofBool] using congrArg K.bit h.2⟩
end Holds

end Faest.Rep3
