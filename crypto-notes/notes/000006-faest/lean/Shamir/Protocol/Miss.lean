import Shamir.Protocol.MissHit
import Shamir.Protocol.MissStable
import Shamir.Protocol.MissMeet
import Shamir.Protocol.MissLink
import Shamir.Protocol.MissShift
import Rep3.Protocol.Paths
/-! The bound for a check that accepts a wrong product. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (element elements)
open List (finRange range)
namespace Miss
variable {n : Nat}

theorem redraw {N m : Nat} (h : m ≤ N) (c : Nat → K) (g : (Nat → K) → Rat) :
    avg (fun v : BitVec (128 * N) => g fun k => if k < m then c k + element (toBits v) k else 0) =
      avg fun v : BitVec (128 * m) => g (element (toBits v)) := by
  let c' : BitVec (128 * m) := ofBits _ (elements ((range m).map c))
  rw [← ((Reg.xor_left c').comp (Reg.setWidth (m := 128 * N) (Nat.mul_le_mul_left 128 h))) fun v => g (element (toBits v))]
  refine avg_congr fun v => congrArg g (funext fun k => ?_)
  split
  · next l =>
    have e : c k = element (elements ((range m).map c)) k := by simp [l]
    rw [e]
    refine congrArg GF.mk (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    show ((element _ k).val ^^^ (element _ k).val).getLsbD i = (element _ k).val.getLsbD i
    have h1 : 128 * k + i < 128 * m := by omega
    have h2 : 128 * k + i < 128 * N := by omega
    have tb {M} (x : BitVec M) (j) (hj : j < M) : Three.bitAt (toBits x) j = x.getLsbD j := by simp [Three.bitAt, toBits, hj]
    simp only [BitVec.getLsbD_xor, Three.getLsbD_element, tb _ _ h1, tb _ _ h2, c', getLsbD_ofBits, BitVec.getLsbD_setWidth, hi, h1,
      decide_true, Bool.true_and]
    rfl
  · next l => exact (Three.element_of_le (by simp [toBits]; omega)).symm

theorem toss_le (hl : LinkStep) (hm : MeetStep) (hv : ValueStep) (ho : OrderStep) (hoff : OffsetStep) (hs : ShapeStep) (I : Inst n) (box final)
    (ad : I.Adaptive box final) (s : Nat) :
    avg (fun σ => ind (∃ S : Site, S.s = s ∧ Hit I.C I.P (I.sim box σ (final σ)) S)) ≤
      ((if s = 0 then 130 else if s = 1 then 28 else 2 : Nat) : Rat) / 2 ^ 128 := by
  obtain ⟨shift, hsh⟩ := hoff n I
  have good (σ) : (I.sim box σ (final σ)).Good I.C I.P I.D := I.good ..
  obtain ⟨lead, hlead⟩ := (good 0).exists_H
  let F σ := I.sim box σ (final σ)
  let δ (κ : Output × Site) (v : BitVec (128 * κ.2.Y.p.tossed κ.2.s)) := shift (I.path κ.1) (κ.2.theta (I.path κ.1) lead (element (toBits v)))
  let key (σ) (κ : Output × Site) := (F σ).out = κ.1 ∧ κ.2.s = s ∧ Key I.C I.P (F σ) κ.2
  have link {σ κ} (k : key σ κ) (τ v) : κ.2.Link I κ.1 τ (τ ^^^ δ κ v) (element (toBits v)) :=
    hl n I shift hsh κ.2 κ.1 lead τ _ (k.1 ▸ k.2.2.1) hlead
  have inv (σ κ v) (k : key σ κ) : key (σ ^^^ δ κ v) κ := by
    obtain ⟨⟨a, M⟩, k'⟩ := hm n I box final ad κ.2 σ _ _ k.2.2 (k.1 ▸ link k σ v)
    exact ⟨M.out.trans k.1, k.2.1, k'⟩
  have pos : (0 : Rat) ≤ ((if s = 0 then 130 else if s = 1 then 28 else 2 : Nat) : Rat) / 2 ^ 128 := by
    split; · decide +kernel
    split <;> decide +kernel
  refine shift_le' (fun κ : Output × Site => 128 * κ.2.Y.p.tossed κ.2.s) key δ _ pos (fun σ k k' a b => Prod.ext (a.1.symm.trans b.1)
    (Key.unique hv hs (good σ) a.2.2 b.2.2 (a.2.1.trans b.2.1.symm))) inv (fun σ ⟨S, e, h⟩ => ⟨(_, S), rfl, e, h.1⟩) fun σ κ k => ?_
  have hit {v} (h : ∃ S : Site, S.s = s ∧ Hit I.C I.P (F (σ ^^^ δ κ v)) S) : Hit I.C I.P (F (σ ^^^ δ κ v)) κ.2 := by
    obtain ⟨S, e, h⟩ := h
    rwa [← Key.unique hv hs (good _) h.1 (inv σ κ v k).2.2 (e.trans k.2.1.symm)]
  have stab {σ} (k : key σ κ) : Stable (F σ) κ.2.Y := by
    obtain ⟨a, e, d, -⟩ := k.2.2.2.1
    exact e ▸ ((hs _ _ _ _ _ _ (good σ)).chk a d.1).2
  by_cases ex : ∃ v, ∃ S : Site, S.s = s ∧ Hit I.C I.P (F (σ ^^^ δ κ v)) S
  · obtain ⟨v₀, h₀⟩ := ex
    obtain ⟨k₀, nc₀, nu₀, i₀, re₀, -⟩ := hit h₀
    have E₀ := ended hv ho (good _) k₀.1 (stab (inv σ κ v₀ k)) nc₀ nu₀ re₀
    have at_ : κ.2.At (I.path κ.1) := k.1 ▸ k.2.2.1
    have facts := Three.checkStep _ _ at_.1.valid
    have le := facts.sound.choose_spec.2.1 κ.2.s (((F (σ ^^^ δ κ v₀)).state κ.2.Y.last i₀).tosses κ.2.Y.q)
      (errs (F (σ ^^^ δ κ v₀)) κ.2.Y (((F (σ ^^^ δ κ v₀)).state κ.2.Y.last i₀).tosses κ.2.Y.q)) at_.2
    rw [← redraw (Nat.le_refl _) (fun j => ((F (σ ^^^ δ κ v₀)).state κ.2.Y.last i₀).tosses κ.2.Y.q κ.2.s j + element (toBits v₀) j)
      fun t => ind (facts.sound.choose κ.2.s _ _ t)] at le
    refine Rat.le_trans (avg_mono fun v => ind_mono fun h => ?_) (Rat.le_trans le (by rw [k.2.1]; exact Rat.le_refl))
    obtain ⟨k₁, nc, nu, i, re, l⟩ := hit h
    have back := link k (σ ^^^ δ κ v₀) v₀
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at back
    obtain ⟨⟨a, M⟩, -⟩ := hm n I box final ad κ.2 _ _ _ k₀ ((inv σ κ v₀ k).1 ▸ back.trans (link k σ v))
    obtain ⟨e1, e2⟩ := transfer ho (good _) (hs _ _ _ _ _ _ (good _)).shape M k₀.1 (stab (inv σ κ v₀ k)) (stab (inv σ κ v k)) E₀
      (ended hv ho (good _) k₁.1 (stab (inv σ κ v k)) nc nu re)
    rw [e1, e2, Three.Misses.lucky, dite_eq_left facts] at l
    refine cast (congrArg _ (funext fun j => ?_)) l
    split
    · grind
    · rfl
  · exact avg_le fun v => by rw [ind_false fun h => ex ⟨v, h⟩]; exact pos

end Miss
open Miss

theorem missStep (hoff : OffsetStep) (ht : TwinStep) (hr : ReachStep) (hc : CausalStep) (ho : OrderStep) (hx : ExtractStep) (hv : ValueStep) : MissStep := by
  intro n I box final ad
  refine Rat.le_trans (avg_mono fun σ => ind_mono (hit_of_miss hv ho shapeStep (I.good ..))) (Rat.le_trans (avg_ind_exists_le _ _) ?_)
  exact Rat.le_trans (lsum_mono fun s _ => toss_le (linkStep ht hr hv shapeStep) (meetStep hc ho hx hv shapeStep) hv ho hoff shapeStep I box final ad s) (by decide +kernel)

end Faest.Shamir
