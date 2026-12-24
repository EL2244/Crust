import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Game.Face
import Rime.Proof.Game.SimBase
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Shake.PlainFlip
import Rime.Witness.Live.KeyEval
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Plain
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
variable {VK σ β : Type} (L : ℕ)
def part : (z : Hash) → Prog (Wide.Spot ⊕ Hash) (Wide.With (Ans L)) (Ans L z)
  | .inl y => if h : ∃ p, spot p = y then .ask (.inl h.choose) .ret else .ask (.inr (.inl y)) .ret
  | .inr y => .ask (.inr (.inr y)) .ret
theorem part_one (z : Hash) : ∃ (y : Wide.Spot ⊕ Hash) (m : Wide.With (Ans L) y → Ans L z), part L z = .ask y fun r => .ret (m r) := by
  rcases z with y | y
  · rw [part]; split_ifs with h
    exacts [⟨.inl h.choose, id, rfl⟩, ⟨.inr (.inl y), id, rfl⟩]
  · exact ⟨.inr (.inr y), id, rfl⟩
theorem part_law (μ : PMF Wide.Stream) (ν : (z : Hash) → PMF (Ans L z))
    (a : ∀ y, ν (.inl y) = if ∃ p, spot p = y then μ else unif Wide.Stream) (b : ∀ y, ν (.inr y) = unif (B L)) (p : Code L Bool) :
    lazy (laws (fun _ => μ) (law L)) (p.via (part L)) (fun _ => none) = lazy ν p fun _ => none := by
  let V' : (Bytes ⊕ Wide.Spot) ⊕ Bytes → Type := Two (fun _ => Wide.Stream) fun _ => B L
  let ν' : (z : (Bytes ⊕ Wide.Spot) ⊕ Bytes) → PMF (V' z) := laws (Sum.elim (fun _ => unif Wide.Stream) fun _ => μ) fun _ => unif (B L)
  let e : Hash → (Bytes ⊕ Wide.Spot) ⊕ Bytes := fun
    | .inl y => .inl (if h : ∃ p, spot p = y then .inr h.choose else .inl y) | .inr y => .inr y
  let m : (z : Hash) → V' (e z) → Ans L z := fun | .inl _ => id | .inr _ => id
  let e' : (Bytes ⊕ Wide.Spot) ⊕ Bytes → Wide.Spot ⊕ Hash := fun
    | .inl (.inl y) => .inr (.inl y) | .inl (.inr p) => .inl p | .inr y => .inr (.inr y)
  let m' : (z : (Bytes ⊕ Wide.Spot) ⊕ Bytes) → Wide.With (Ans L) (e' z) → V' z :=
    fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
  have i : Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
    · split_ifs at h with u v
      · rw [← u.choose_spec, ← v.choose_spec, Sum.inr.inj h]
      · exact Sum.inl.inj h
    · exact h
  have i' : Injective e' := by rintro ((a | a) | a) ((b | b) | b) h <;> simp_all [e']
  have k : ∀ z, (ν' (e z)).map (m z) = ν z := by
    rintro (y | y)
    · refine (PMF.map_id _).trans ?_
      rw [a]
      show Sum.elim (fun _ => unif Wide.Stream) (fun _ => μ) (if h : ∃ p, spot p = y then Sum.inr h.choose else Sum.inl y) = _
      split_ifs <;> rfl
    · exact (PMF.map_id _).trans (b y).symm
  rw [← tools.tables.1 _ _ _ _ V' ν ν' e m p i k, ← tools.tables.1 _ _ _ V' (Wide.With (Ans L)) ν' (laws (fun _ => μ) (law L)) e' m' _ i'
      (by rintro ((_ | _) | _) <;> exact PMF.map_id _), Small.via_via]
  congr 2
  funext z
  rcases z with y | y
  · have u (b) (hb : e (.inl y) = .inl b) : (m (.inl y) <$> call (e (.inl y)) : Prog _ V' _) = .ask (.inl b) .ret :=
      congrArg (fun b => (.ask (.inl b) .ret : Prog _ V' Wide.Stream)) (Sum.inl.inj hb)
    by_cases h : ∃ p, spot p = y
    · rw [part, dif_pos h, u _ (congrArg Sum.inl (dif_pos h))]; rfl
    · rw [part, dif_neg h, u _ (congrArg Sum.inl (dif_neg h))]; rfl
  · rfl
theorem kept_law {Z : Type} {V : Z → Type} (μ : PMF Wide.Full) (ν : (z : Z) → PMF (V z)) (p : Prog (Wide.Spot ⊕ Z) (Wide.With V) Bool) :
    lazy (laws (fun _ => μ) ν) (p.via kept) (fun _ => none) =
      lazy (laws (fun _ => μ.map (·.1)) ν) p fun _ => none := by
  let m : (z : Wide.Spot ⊕ Z) → Wide.Kept V (id z) → Wide.With V z := fun | .inl _ => (·.1) | .inr _ => id
  rw [← tools.tables.1 _ _ _ (Wide.With V) (Wide.Kept V) (laws (fun _ => μ.map (·.1)) ν)
    (laws (fun _ => μ) ν) id m p injective_id fun | .inl _ => rfl | .inr _ => PMF.map_id _]
  congr 2; funext z; cases z <;> rfl
theorem streams : Streams := fun L VK σ S c ok D v M pos b n => by
  let f : Code L (VK × Key × VK × List Rime.Signed) := do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, [])
  let h : (x : Hash ⊕ Rime.Signed × Key) → Key × VK × List Rime.Signed → Code L (Signs L σ x × Key × VK × List Rime.Signed) := fun
    | .inl z, s => (·, s) <$> call z
    | .inr (y, rnd), s => (fun o => (o, s.1, s.2.1, if o.isSome then y :: s.2.2 else s.2.2)) <$> S.sign s.1 y.1 y.2 rnd
  let l : Option (Rime.Signed × σ) → Key × VK × List Rime.Signed → Code L Bool := fun a s =>
    a.elim (pure false) fun y => (fun b => b && decide (y.1 ∉ s.2.2)) <$> S.verify s.2.1 y.1.1 y.1.2 y.2
  have e₁ : forging S = .on (lawU L) f h l := by unfold forging; congr 1
  have e₂ : plain S = .on (law L) f h l := by unfold plain forging; congr 1
  have up {γ : Type} {p : Code L γ} (u : Law.Calls (fun _ => true) p c) : Law.Calls Sum.isLeft (p.via (part L)) c := by
    simpa using calls_via (k := 1) (c' := Sum.isLeft) u fun z => by
      obtain ⟨y, m, e⟩ := part_one L z
      rw [e]; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  have vk : Nonempty VK := by obtain ⟨a, _⟩ := Sim.Drawless.pure (fun | .inl _ => 0 | .inr _ => 0) (ok.plain.1 0); exact ⟨a⟩
  rw [e₁, e₂, chance_on, chance_on, ← part_law L ((unif Wide.Full).map (·.1)) (lawU L) (fun _ => by rw [lawU]) fun _ => rfl, ← kept_law,
    ← part_law L (unif Wide.Stream) (law L) (fun _ => (ite_self _).symm) fun _ => rfl, via_play]
  refine flip (law L) ⟨0, vk.some, []⟩ (fun x s hx => ?_) (up ?_) (fun x s hx => up ?_) (fun a s => up ?_) pos b n
  · rcases x with z | x
    · obtain ⟨y, m, e⟩ := part_one L z
      exact ⟨y, m, (Hop.via_map ..).trans (by rw [show (call z : Code L _).via (part L) = part L z from bind_pure (part L z), e]; rfl)⟩
    · cases hx
  · exact calls_le (n := 0) (calls_sample _) (fun xi => calls_add (m := 0) (ok.costs.1 xi) fun _ => trivial) (by omega)
  · rcases x with z | ⟨y, rnd⟩
    · exact (hx rfl).elim
    · exact Law.calls_map.2 (ok.costs.2.1 ..)
  · cases a with
    | none => trivial
    | some y => exact Law.calls_map.2 (ok.costs.2.2 ..)
theorem small : Small := fun q n => by
  have : (0 : ℝ) ≤ 1 + ((1 : ℕ) * q + n) * (1 / 2 ^ 1400) := by positivity
  simp only [gap, Wide.hidden, Gains.counted, add_zero]
  rw [Real.sq_sqrt this, add_sub_cancel_left, Nat.cast_one, one_mul, mul_one_div]
end Rime.Shake.Plain
