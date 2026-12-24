import Aggregate.Inner.Proof.GameBase.Honest
import Aggregate.Unregistered.Proof.Inner.Top
import Aggregate.Unregistered.Statement.Games.Inner
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Fields Aggregate.Iop.Inner.Any Aggregate.Iop.Inner.FrontProof

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

open Aggregate.Iop.Inner.Any (pairRow)

def asInner (l : KInner) : Decode.InnerStmt :=
  ⟨fun π x c u => if h : π < 2 then pairRow l ⟨π, h⟩ x c u else 0, ∅, fun _ => [], l.clear⟩

theorem keyCol_asInner (l : KInner) (n : ℕ) (π : Fin 2) (z : ZMod (prime π)) (c h : ℕ) :
    keyCol (asInner l) n π z c h = Any.pairCol l n π z c h := by
  simp only [keyCol, asInner, Any.pairCol, π.2, dif_pos]

theorem val_eq {l l' : KInner} {n : ℕ} {π : Fin 2} {x : ℕ × ℕ}
    (he : ∀ w, leafItem β l n π x w = leafItem β l' n π x w) (i : ℕ) :
    Any.leafVal l n π (regPoint π x) i = Any.leafVal l' n π (regPoint π x) i := by
  have : NeZero (prime π) := ⟨by fin_cases π <;> norm_num [prime]⟩
  have h := congrArg (wordNat β) (he (i / 2))
  simp only [leafItem, wordNat_wordOf] at h
  have b : ∀ z : ZMod (prime π), z.val < 2 ^ 23 := fun z => (ZMod.val_lt z).trans (prime_lt π)
  have b1 := b (Any.leafVal l n π (regPoint π x) (2 * (i / 2)))
  have b2 := b (Any.leafVal l n π (regPoint π x) (2 * (i / 2) + 1))
  have b3 := b (Any.leafVal l' n π (regPoint π x) (2 * (i / 2)))
  have b4 := b (Any.leafVal l' n π (regPoint π x) (2 * (i / 2) + 1))
  apply ZMod.val_injective
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · rw [show i = 2 * (i / 2) by omega]; omega
  · rw [show i = 2 * (i / 2) + 1 by omega]; omega

theorem rows_eq {l l' : KInner} {n : ℕ} (hn : n ≤ 12) (π : Fin 2)
    (he : ∀ x : ℕ × ℕ, x.1 < 512 ∧ x.2 < 8192 → ∀ w, leafItem β l n π x w = leafItem β l' n π x w)
    {i c u : ℕ} (h16 : 16 ≤ i) (hi : i < 2 ^ n) (h37 : 37 ≤ c) (hc : c < 69) (hu : u < 256) :
    l.rows π i c u ≡ l'.rows π i c u [ZMOD prime π] := by
  have := coeff_eq (l := asInner l) (l' := asInner l') (c := c) (h := u / 64) hn π (fun x hx => by
    have := val_eq (he x hx) (4 * (c - 37) + u / 64)
    simp only [Any.leafVal, if_pos (show 4 * (c - 37) + u / 64 < 128 by omega)] at this
    rwa [show 37 + (4 * (c - 37) + u / 64) / 4 = c by omega,
      show (4 * (c - 37) + u / 64) % 4 = u / 64 by omega, ← keyCol_asInner, ← keyCol_asInner] at this)
    hi (Nat.mod_lt u (by norm_num : 64 > 0))
  rw [show 64 * (u / 64) + u % 64 = u by omega] at this
  simpa only [asInner, π.2, dif_pos, pairRow, if_neg (show ¬ i < 16 by omega)] using this

theorem IsC0.at {Row : Type} {wd : Row → ℕ → K} {Z : Digested} {c₀ : ℕ → Row} (h : IsC0 wd Z c₀)
    (x : ℕ × ℕ) (hx : x.1 < 512 ∧ x.2 < 8192) (π : Fin 2) (w : ℕ) :
    half wd Z.pins.n π (c₀ (index Z.pins.capLog x)) w = leafItem β Z.l Z.pins.n π x w := by
  unfold IsC0 positions at h
  simp only [mem_product, mem_range] at h
  exact h x hx π w

theorem listed {S : Digested} {a f₁ : Tab K} (h : S.Fits) (ha : On S.pins.g₀ S.ids₁ a)
    (hf : Commits cm S.pins.g₀ S.ids₁ a f₁) : a ∈ S.list f₁ := by
  refine ⟨ha, ?_⟩
  have e : {x : Fin (2 ^ (S.pins.g₀.logMsg + S.pins.g₀.rate)) |
      ∀ c ∈ S.ids₁, enc S.pins.g₀.logMsg (a c) (cm x) = f₁ x c} = Set.univ :=
    Set.eq_univ_of_forall fun x c hc => (hf x.1 x.2 c hc).symm
  rw [e, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (Any.Top.numbers h).codes.2.2.2.2

theorem inner_honest : InnerHonestStmt := by
  intro T U Y L F st h hh c₀ c₁ ρ a b t Z hP hc hon hcom hg h' hh' a' b' Z' hc'
  obtain rfl : h = h' := Option.some.inj ((Option.mem_def.1 hh).symm.trans hh')
  have hF : Z'.Fits := ⟨hP.1.pin, hP.1.ok, hP.1.sizes, hP.1.lines, hP.1.items, hP.1.count, hP.1.cols⟩
  refine ⟨t, listed hF hon hcom, ?_⟩
  have hn : h.pins.n ≤ 12 := (Any.Top.numbers hP.1).g1.2.2.2.2.2.1.trans (by norm_num)
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨h1, fun π hπ u hu => ?_, h3, h4⟩
  have e : ∀ i ∈ Ico 16 Z.l.s, ∀ c, 37 ≤ c → c < 69 → ∀ u < 256,
      Z'.l.rows π i c u ≡ Z.l.rows π i c u [ZMOD Decode.qHalf π] := fun i hi c h37 h69 u hu => by
    have := (rows_eq (l := Z.l) (l' := Z'.l) hn ⟨π, hπ⟩
      (fun x hx w => (hc.at x hx _ w).symm.trans (hc'.at x hx _ w)) (mem_Ico.1 hi).1
      ((mem_Ico.1 hi).2.trans_le hP.1.count.2.2) h37 h69 hu).symm
    interval_cases π <;> exact this
  refine ⟨fun k hk => Int.ModEq.trans ?_ ((h2 π hπ u hu).1 k hk),
    fun k hk => Int.ModEq.trans ?_ ((h2 π hπ u hu).2 k hk)⟩ <;>
  exact sum_modEq _ fun j hj => sum_modEq _ fun i hi => mulX_modEq _ _
    (turn_modEq (e j hj) (by omega) (mem_range.1 hi) (by omega) (by omega))

end Aggregate.Iop.InnerGame.Any
