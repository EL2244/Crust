import Sylvanite.Proof.Impl.ReduceSharp
import Sylvanite.Proof.Impl.ReduceChainPrices
import Sylvanite.Proof.Math.Cost.SharpLeak
import Sylvanite.Spec.ParSteps
/-! The proved prices fit the rates of Spec/Cost/Sharp.lean. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain.Fine
open Cost Final

/-- Eleven counts; tests, their bytes, corruptions; ticks, bytes, and bytes in calls. -/
abbrev V := Fin 17 → ℕ

def Aff (f : V → ℕ) : Prop := ∀ v w, f (v + w) + f 0 = f v + f w

namespace Aff
variable {f g : V → ℕ}
theorem const (c : ℕ) : Aff fun _ => c := fun _ _ => rfl
theorem proj (i) : Aff fun v => v i := fun _ _ => rfl
theorem add (a : Aff f) (b : Aff g) : Aff fun v => f v + g v := fun v w => by
  have := a v w; have := b v w; dsimp only; omega
theorem left (c : ℕ) (a : Aff f) : Aff fun v => c * f v := fun v w => by
  dsimp only; rw [← mul_add, a, mul_add]
theorem right (c : ℕ) (a : Aff f) : Aff fun v => f v * c := fun v w => by
  dsimp only; rw [← add_mul, a, add_mul]

theorem le (a : Aff f) (b : Aff g) (h : f 0 ≤ g 0 ∧ ∀ i, f (Pi.single i 1) + g 0 ≤ g (Pi.single i 1) + f 0) (v) :
    f v ≤ g v := by
  suffices f v + g 0 ≤ g v + f 0 by omega
  induction v using Pi.single_induction with
  | zero => omega
  | add v w x y => have := a v w; have := b v w; omega
  | single i n =>
    induction n with
    | zero => rw [Pi.single_zero]; omega
    | succ n ih =>
      rw [Pi.single_add]
      have := a (Pi.single i n) (Pi.single i 1); have := b (Pi.single i n) (Pi.single i 1); have := h.2 i
      omega
end Aff

def cnt (v : V) : Count := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10⟩
def cnt₀ (v : V) : Count := ⟨v 0, v 1, v 2, v 3, 0, v 5, 0, 0, v 8, v 9, v 10⟩
def ext (v : V) : Extra := ⟨v 11, v 12, v 13⟩
def vec (n : Count) (x : Extra) (t l m : ℕ) : V :=
  ![n.hash, n.key, n.upkeep, n.eval, n.value, n.check, n.session, n.close, n.load, n.start, n.finish,
    x.tests, x.bytes, x.spare, t, l, m]

theorem aff_checks (Λ : Lin2) : Aff fun v => Λ.checks (cnt₀ v) (ext v) (v 14) (v 15) (v 16) := fun v w => by
  simp only [Lin2.checks, Lin2.each, cnt₀, ext, Pi.add_apply, Pi.zero_apply]; ring
theorem aff_asks (Λ : Lin2) : Aff fun v => Λ.asks (cnt v) (ext v) (v 14) (v 15) (v 16) := fun v w => by
  simp only [Lin2.asks, Lin2.each, cnt, ext, Pi.add_apply, Pi.zero_apply]; ring
theorem aff_told (n Λ) : Aff fun v => toldAsks n (cnt v) (ext v) (v 14) (v 15) (v 16) Λ := fun v w => by
  simp only [toldAsks, cnt, ext, Pi.add_apply, Pi.zero_apply]; ring

section
variable {π : Prices} {g : Guess.Quick} {r : FastRates} {ρ : Cost.Rates} {φ : V → Lin2 → ℕ} {lo : V → ℕ}
  (h : ∀ Λ, Aff (φ · Λ))
include h

theorem aff_one (l : Aff lo) (b) : Aff fun v => oneCost2 π g (φ v) (lo v) b :=
  ((Aff.const _).add (((Aff.const _).add (h _)).add ((l.left _).add (.const _)))).add
    ((((l.add (.const _)).left _).add (l.left _)).left _)

theorem aff_lo : Aff fun v => 2 ^ 17 + (1024 * φ v linUses.lift + 1) * 2 ^ 18 :=
  (Aff.const _).add ((((h _).left _).add (.const _)).right _)

theorem aff_via (n Λ) : Aff fun v => viaCost2 n (v 1) (φ v) Λ :=
  ((((((((Aff.proj 1).add (.const _)).right _).add (.const _)).add ((Aff.proj 1).right _)).add (.const _)).add
    (.const _)).add (h _)).add ((h _).right _)

omit h in
variable (π g r ρ φ lo) in
/-- The conditions of `Fit2`, at zero and at the unit vectors. -/
def Check : Prop :=
  ∀ p ∈ [(fun v => φ v (Lin.calls fun op => if op = 6 ∨ 8 ≤ op then 1 else 0).lift, fun _ => 0),
      (fun v => φ v (Lin.calls fun op => if op = 2 then 1 else 0).lift, fun v => v 1),
      (fun v => oneCost2 π g (φ v) (lo v) ⟨0, 0, 0, 1, 0, 0, 0⟩, fun v => v 3),
      (fun v => oneCost2 π g (φ v) (lo v) ⟨0, 0, 0, 0, 1, 0, 0⟩, fun v => v 11),
      (fun v => oneCost2 π g (φ v) (lo v) ⟨0, 1, 0, 0, 0, 0, 0⟩ + 2 ^ 9 * v 3 + v 11 + 3 + (2 * v 6 + v 9),
        fun v => strings (cnt v) + ρ.weight * v 11),
      (fun v => oneCost2 π g (φ v) (lo v) ⟨1, 0, 0, 0, 0, 0, 0⟩ + π.c₀ +
        π.c₁ * (oneCost2 π g (φ v) (lo v) ⟨0, 1, 1, 0, num(digestBytes + 1), 1, 1⟩ + num(digestBytes + 2) * lo v) +
        π.cH * oneCost2 π g (φ v) (lo v) ⟨0, 1, 0, 0, 0, 0, 0⟩ + π.cE * v 3 + π.cV * v 11,
        fun v => v 14 + ρ.slow (cnt v) (ext v) (v 15) (v 16)),
      (fun v => 2 ^ 58 + oneCost2 π g (φ v) (lo v) ⟨1, r.hH, r.hB, r.eE, r.cV, r.eB, r.cB⟩ + 2 ^ 17 * lo v +
        2 ^ 10 * (num(digestBytes + 2) * lo v) + 2 ^ 38 * v 3, fun v => v 14 + ρ.steps (cnt v) (ext v) (v 15) (v 16))],
    p.1 0 ≤ p.2 0 ∧ ∀ i, p.1 (Pi.single i 1) + p.2 0 ≤ p.2 (Pi.single i 1) + p.1 0

omit h in
instance : Decidable (Check π g r ρ φ lo) := by unfold Check; infer_instance

theorem Check.fit (x : Check π g r ρ φ lo) (l : Aff lo) (v) :
    Fit2 π g r (φ v) (lo v) (v 1) (v 14 + ρ.slow (cnt v) (ext v) (v 15) (v 16))
      (v 14 + ρ.steps (cnt v) (ext v) (v 15) (v 16)) (strings (cnt v) + ρ.weight * v 11 - (2 * v 6 + v 9))
      (v 3) (v 11) ∧ 2 * v 6 + v 9 ≤ strings (cnt v) + ρ.weight * v 11 := by
  simp only [Check, List.forall_mem_cons] at x
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, -⟩ := x
  have o := aff_one (π := π) (g := g) h l
  have p := Aff.proj
  have a : Aff fun v => strings (cnt v) + ρ.weight * v 11 := fun v w => by
    simp only [strings, cnt, Pi.add_apply, Pi.zero_apply]; ring
  have b : Aff fun v => v 14 + ρ.slow (cnt v) (ext v) (v 15) (v 16) := fun v w => by
    simp only [Cost.Rates.slow, overhead, cnt, ext, Pi.add_apply, Pi.zero_apply]; ring
  have c : Aff fun v => v 14 + ρ.steps (cnt v) (ext v) (v 15) (v 16) := fun v w => by
    simp only [Cost.Rates.steps, overhead, cnt, ext, Pi.add_apply, Pi.zero_apply]; ring
  have y := (((((o _).add ((p 3).left _)).add (p 11)).add (.const _)).add (((p 6).left 2).add (p 9))).le a x5 v
  exact ⟨⟨Nat.le_zero.1 ((h _).le (.const 0) x1 v), (h _).le (p 1) x2 v, (o _).le (p 3) x3 v, (o _).le (p 11) x4 v,
    by omega, ((((((o _).add (.const _)).add (((o _).add (l.left _)).left _)).add ((o _).left _)).add
      ((p 3).left _)).add ((p 11).left _)).le b x6 v,
    (((((Aff.const _).add (o _)).add (l.left _)).add ((l.left _).left _)).add ((p 3).left _)).le c x7 v⟩, by omega⟩
end

theorem ok_of {g r ρ}
    (a : Check prices g r ρ (fun v Λ => Λ.checks (cnt₀ v) (ext v) (v 14) (v 15) (v 16)) (· 16))
    (b : Check prices g r ρ (fun v => viaCost2 prices.forger (v 1) (·.asks (cnt v) (ext v) (v 14) (v 15) (v 16)))
      fun v => 2 ^ 17 + (1024 * linUses.lift.asks (cnt v) (ext v) (v 14) (v 15) (v 16) + 1) * 2 ^ 18)
    (c : Check prices g r ρ
      (fun v => viaCost2 prices.forger (v 1) (toldAsks prices.victim (cnt v) (ext v) (v 14) (v 15) (v 16)))
      fun v => 2 ^ 17 + (1024 * toldAsks prices.victim (cnt v) (ext v) (v 14) (v 15) (v 16) linUses.lift + 1) * 2 ^ 18) :
    Ok2 prices g r ρ := by
  refine ⟨fun n x t l m h1 h2 h3 => ?_, fun n x t l m => ?_, fun n x t l m => ?_⟩
  · have := (a.fit aff_checks (.proj _) (vec n x t l m)).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := n
    obtain rfl := h1; obtain rfl := h2; obtain rfl := h3
    exact { this with calls := this.calls.trans (Nat.sub_le ..) }
  · have := b.fit (aff_via (φ := fun v Λ => Λ.asks (cnt v) (ext v) (v 14) (v 15) (v 16)) aff_asks _)
      (aff_lo (φ := fun v Λ => Λ.asks (cnt v) (ext v) (v 14) (v 15) (v 16)) aff_asks) (vec n x t l m)
    exact ⟨_, (add_le_add le_rfl (Nat.le_add_right _ n.start)).trans (Nat.sub_add_cancel this.2).le, this.1⟩
  · have := c.fit (aff_via (φ := fun v => toldAsks prices.victim (cnt v) (ext v) (v 14) (v 15) (v 16)) (aff_told _) _)
      (aff_lo (φ := fun v => toldAsks prices.victim (cnt v) (ext v) (v 14) (v 15) (v 16)) (aff_told _))
      (vec n x t l m)
    exact ⟨_, (Nat.sub_add_cancel this.2).le, this.1⟩

theorem ok_plain : Ok2 prices Guess.quickU plainRates .plain :=
  ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ok_tagged : Ok2 prices Guess.quickT taggedRates .tagged :=
  ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Prices of a test that hold up for long strings. -/
def longLine (h : ℕ) : Line := ⟨num(stepsLongT), 47, h, num(bytesTest + bytesTags) + 67 * 65536, 0⟩
def longJudge : Line := ⟨num(stepsJudge + 256) + 4 * 65535, 0, 1, num(bytesJudge + 256) + 4 * 65535, 0⟩
def longRates : FastRates := ⟨70000, 826, 2 ^ 37, 826, num(rateLong), 826⟩
def longQuick (h : ℕ) : Guess.Quick := ⟨num(stepsQuickLongT + 8), 203, h, num(bytesQuick + bytesTags + 67 * 65534), 2⟩

theorem lines_long {cx cf x h} (l : Lines cx cf x judgeLine) (hh : h ≤ Env.fuel)
    (t : ∀ sv (m : RMsg) w z, (∀ v ∈ m.val, v.val.length ≤ z) → ((omuProgram cf cx).code (.Ready sv) 3#u8 m w).Total →
      ((omuProgram cf cx).code (.Ready sv) 3#u8 m w).Fits (num(stepsLongT) + 47 * z) h (num(bytesTest + bytesTags) + 67 * 65536 + 0 * z)) :
    Lines cx cf (longLine h) longJudge :=
  ⟨fun sv m w z _ => t sv m w z, fun sv i x o la op m w z _ _ a b c d =>
    (l.judge sv i x o la op m w 65535 a.le b.le a b c d).mono (Nat.le_add_right ..) le_rfl (Nat.le_add_right ..),
    hh, l.few.2⟩

open Leak Leak.Bound in
theorem quick_long {id col n h} (s : Guess.Sharp id col n)
    (long : ∀ O st msg l, Guess.Wf 0 st → Guess.Five l msg →
      Guess.Rd O id col st 7#u8 msg (fun _ => True) ⟨num(stepsQuickLongT) + 203 * l, l + 262144, h, num(bytesQuick + bytesTags + 67 * 65534) + 2 * l⟩) :
    Guess.Sharp id col (longQuick h) :=
  { s with
    test := fun O st m w wf hm hv => by
      obtain ⟨a, b, c⟩ := Guess.ready_within (by decide) (long O st m (size (ofMsg m)) wf
        ⟨hm.five.1, hm.five.2.mono fun _ a => a.trans (min_le_left ..)⟩) hv
      exact ⟨a.trans (by simp only [longQuick]; omega), b, c⟩ }

theorem ok_plain_long : Ok2 prices (longQuick 2) longRates Cost.Rates.plain.long :=
  ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ok_tagged_long : Ok2 prices (longQuick 67) longRates Cost.Rates.tagged.long :=
  ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem sharp_of [Nonempty (Fin (C.suite N).P.m)] {T : Setting C N} {cx id conf} {K b c : ℕ} {setup g r ρ}
    (e : api.context id = .ok (some cx)) (p : Nonempty (Parts T cx id conf K prices))
    (p' : Parts2 (N := N) (cx := cx) (id := id) (conf := conf) g r) (ok : Ok2 prices g r ρ) (cl : T.ClientCores b)
    (sv : Setting.ServerCores T setup K) {Leak} (f : ℕ → Leak) :
    (T.data setup).Sharp ρ id conf f (((T.data setup).spec.mapLeak f).play (T.data setup).good Rom) ⟨K, b, c⟩ :=
  p.elim fun p => ⟨cx, e, (sharp (p := p) p' ok cl sv).mapLeak f⟩

end Sylvanite.Impl.Chain.Fine
