import Aggregate.Inner.Proof.RingCheckBase.Link
import Aggregate.Unregistered.Proof.Key.LinkAll
import Aggregate.Unregistered.Statement.Inner.Front
open Aggregate.Circuit.Unregistered.KOk

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered (sigWord wordAt wordEl wordWeight linkSum pt closedWeight AllHold link_all)
open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN)
open Aggregate.Iop.Inner.FrontProof
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Fr

theorem sum_spread {M : Type} [AddCommMonoid M] (G : ℕ → ℕ → M) :
    ∑ a ∈ range (2 ^ 13), (if 3840 ≤ a % 4096 then G (256 * (a / 4096) + (a % 4096 - 3840)) a else 0) =
      ∑ x ∈ range (2 ^ 9), G x (4096 * (x / 256) + 3840 + x % 256) := by
  rw [← sum_filter]
  refine sum_nbij' (fun a => 256 * (a / 4096) + (a % 4096 - 3840)) (fun x => 4096 * (x / 256) + 3840 + x % 256)
    (fun a ha => ?_) (fun x hx => ?_) (fun a ha => ?_) (fun x hx => ?_) (fun a ha => ?_)
  · simp only [mem_filter, mem_range] at ha ⊢; omega
  · simp only [mem_filter, mem_range] at hx ⊢; omega
  · simp only [mem_filter, mem_range] at ha ⊢; omega
  · simp only [mem_range] at hx ⊢; omega
  · simp only [mem_filter, mem_range] at ha
    exact congrArg (G _) (by omega)

theorem eqN_eqv {E : Type} [Field E] [CharP E 2] (n : ℕ) (p : ℕ → E) (j : ℕ) : eqN n p j = eqv n p j :=
  prod_congr rfl fun k _ => by rw [CharTwo.sub_eq_add]

theorem eqv_spread {E : Type} [Field E] (p : ℕ → E) {x : ℕ} (hx : x < 2 ^ 9) :
    eqv 13 p (4096 * (x / 256) + 3840 + x % 256) =
      (∏ i ∈ Ico 8 12, p i) * eqv 9 (fun k => if k < 8 then p k else p 12) x := by
  have h8 : x % 256 < 2 ^ 8 := by omega
  have a1 := eqv_split 8 5 p (2 ^ 4 * (x / 256) + 15) h8
  have a2 := eqv_split 4 1 (fun i => p (8 + i)) (x / 256) (show 15 < 2 ^ 4 by norm_num)
  have a3 := eqv_split 8 1 (fun k => if k < 8 then p k else p 12) (x / 256) h8
  have a4 : eqv 4 (fun i => p (8 + i)) 15 = ∏ i ∈ Ico 8 12, p i := by
    rw [prod_Ico_eq_prod_range]
    exact prod_congr rfl fun i hi => if_pos (by have := mem_range.1 hi; interval_cases i <;> decide)
  rw [show 2 ^ 8 * (2 ^ 4 * (x / 256) + 15) + x % 256 = 4096 * (x / 256) + 3840 + x % 256 by omega] at a1
  rw [show 2 ^ 8 * (x / 256) + x % 256 = x by omega] at a3
  rw [show 13 = 8 + 5 from rfl, a1, show 5 = 4 + 1 from rfl, a2, a4, show 9 = 8 + 1 from rfl, a3,
    Front.eqv_congr (n := 8) (p := fun k => if k < 8 then p k else p 12) (p' := p) fun b hb => if_pos hb,
    Front.eqv_congr (n := 1) (p := fun i => if 8 + i < 8 then p (8 + i) else p 12) (p' := fun i => p (8 + (4 + i)))
      fun b hb => by obtain rfl : b = 0 := by omega
                     rfl]
  ring

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

def sigTab (n lr0 : ℕ) (a : Tab K) : Tab K := fun j i => slot n lr0 a i (sigWord j)

omit [Field K] [Algebra (ZMod 2) K] in
theorem slot_sigTab (n lr0 : ℕ) (a : Tab K) (i j : ℕ) :
    slot n 0 (sigTab n lr0 a) i j = slot n lr0 a i (sigWord j) := by
  unfold slot
  rw [pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
  rfl

theorem clear_old (l : KInner) (n lr0 : ℕ) (a : Tab K) :
    Clear l (slots β n lr0 a) ↔ l.view.Clear (slots β n 0 (sigTab n lr0 a)) := by
  have : slots β n 0 (sigTab n lr0 a) = sigOf (slots β n lr0 a) :=
    funext fun i => funext fun j => by unfold slots; rw [slot_sigTab]; rfl
  rw [this]
  rfl

theorem one_old (l : KInner) (n lr0 : ℕ) (a : Tab K) (u : E) :
    LinkAt β n lr0 1 (link1 β l u) a ↔ (linkAt β l.view u).Holds β n 0 9 (sigTab n lr0 a) := by
  unfold LinkAt Link.Holds
  refine Eq.congr_left (sum_congr rfl fun i _ => ?_)
  have h := sum_spread fun x j => ∑ b : Fin 64, eqv n (linkAt β l.view u).pl i * (linkAt β l.view u).wt b x *
    bitE β (slot n lr0 a i (114688 + j)) b
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (h.trans (sum_congr rfl fun x hx => ?_))
  · by_cases hj : 3840 ≤ j % 4096
    · rw [if_pos hj]
      exact sum_congr rfl fun b _ => by
        rw [show (link1 β l u).wt b j = _ from if_pos hj]; rfl
    · rw [if_neg hj]
      exact sum_eq_zero fun b _ => by
        rw [show (link1 β l u).wt b j = 0 from if_neg hj, mul_zero, zero_mul]
  · have := mem_range.1 hx
    rw [slot_sigTab, show sigWord (7168 + x) = 114688 + (4096 * (x / 256) + 3840 + x % 256) by
      unfold sigWord; omega]

theorem el_slots (n lr0 : ℕ) (a : Tab K) (i j : ℕ) (b : Fin 64) :
    (el ((slots β n lr0 a i j).getLsbD b) : E) = bitE β (slot n lr0 a i j) b := by
  have h := bit_wordOf β (wordNat β (slot n lr0 a i j)) b
  rw [wordOf_wordNat] at h
  unfold bitE slots el
  rw [h, BitVec.getLsbD_ofNat]
  cases (wordNat β (slot n lr0 a i j)).testBit b <;> simp

theorem three_iff [CharP E 2] (X : E) (l : KInner) (n lr0 : ℕ) (a : Tab K) (u : E) :
    LinkAt β n lr0 3 (link3 X l n u) a ↔
      linkSum X n (slots β n lr0 a) (fun i => u ^ 2 ^ (13 + i)) (fun i => u ^ 2 ^ i) =
        pt X n (rowsOf l) (fun i => u ^ 2 ^ (13 + i)) (fun i => u ^ 2 ^ i) := by
  rw [(link_all.2.2.1 E X _).1]
  unfold LinkAt
  refine Eq.congr_left (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [sum_range]
  refine sum_congr rfl fun b _ => ?_
  rw [eqN_eqv, el_slots]
  rfl

theorem wordEl_injective {x : K} (hβ : ∀ b, β b = x ^ (b : ℕ)) :
    Function.Injective (wordEl (algebraMap K E x)) := by
  have e : ∀ w : BitVec 64, wordEl (algebraMap K E x) w = algebraMap K E (wordOf β w.toNat) := fun w => by
    unfold wordEl wordOf el
    rw [map_sum, sum_range]
    refine sum_congr rfl fun b _ => ?_
    rw [BitVec.testBit_toNat]
    split
    · rw [hβ, map_pow, one_mul]
    · rw [map_zero, zero_mul]
  intro v w h
  rw [e, e] at h
  have := congrArg (wordNat β) ((algebraMap K E).injective h)
  rw [wordNat_wordOf, wordNat_wordOf, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at this
  exact BitVec.eq_of_toNat_eq this

theorem links : LinksStmt := by
  intro K E _ _ _ _ _ _ β x l n lr0 a hn hβ
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc u => ?_, fun hc u => ?_⟩
  · obtain ⟨P, hP, eP, zP⟩ := curve 13 (gapTable (E := E) β l.view n 0 (sigTab n lr0 a))
    have h0 : P ≠ 0 := fun e => hc ((clear_old β l n lr0 a).2 ((clear_iff β l.view n 0 _).2 (zP e)))
    refine (chance_mono fun u hu => ?_).trans ((Front.chance_roots P h0 hP.le).trans (by push_cast; rfl))
    show P.eval u = 0
    rw [eP, ← holds_iff β l.view hn, ← one_old]
    exact hu
  · obtain ⟨S, hS, h⟩ := (link_all.2.1 E (algebraMap K E x) n (rowsOf l) (slots β n lr0 a)).2
      (wordEl_injective β hβ) hc
    refine (chance_mono (B := (S : Set E)) fun u hu => h u ((three_iff β _ l n lr0 a u).1 hu)).trans
      ((Front.chance_of_ncard (a := 2 ^ (13 + n)) _ (by rw [Set.ncard_coe_finset]; exact hS.le)).trans
        (by push_cast; rfl))
  · show LinkAt β n lr0 1 (link1 β l u) a
    rw [one_old, holds_iff β l.view hn]
    exact sum_eq_zero fun j hj => by
      rw [(clear_iff β l.view n 0 _).1 ((clear_old β l n lr0 a).1 hc) j (mem_range.1 hj), mul_zero]
  · exact (three_iff β _ l n lr0 a u).2 ((link_all.2.1 E _ n (rowsOf l) _).1 hc _ _)

theorem link_weights : LinkWeightStmt := by
  intro K E _ _ _ _ _ β x l n u ps pj hβ
  refine ⟨?_, ?_, ?_⟩
  · have h := link_weight K E β x l.view u ps (fun k => if k < 8 then pj k else pj 12) hβ
    have e1 : ∏ k ∈ range 4, (1 + u ^ 2 ^ k + if k < 8 then pj k else pj 12) =
        ∏ k ∈ range 4, (1 + u ^ 2 ^ k + pj k) :=
      prod_congr rfl fun k hk => by rw [if_pos (by have := mem_range.1 hk; omega)]
    have e2 : (fun k => if 4 + k < 8 then pj (4 + k) else pj 12) = fun k => if k < 4 then pj (4 + k) else pj 12 :=
      funext fun k => if_congr (by omega) rfl rfl
    beta_reduce at h
    rw [e1, e2] at h
    beta_reduce
    rw [← h, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have s := sum_spread fun y j => eqv 6 ps b * eqv 13 pj j * (linkAt β l.view u).wt b y
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (s.trans (sum_congr rfl fun y hy => ?_))
    · by_cases hj : 3840 ≤ j % 4096
      · rw [if_pos hj, show (link1 β l u).wt b j = _ from if_pos hj]
      · rw [if_neg hj, show (link1 β l u).wt b j = 0 from if_neg hj, mul_zero]
    · rw [eqv_spread pj (mem_range.1 hy)]
      ring
  · beta_reduce
    rw [← sum_eqv_pow, sum_mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by
      rw [show (link3 (algebraMap K E x) l n u).wt b j =
        wordWeight (fun i => u ^ 2 ^ i) j * algebraMap K E x ^ b from rfl]
      ring
  · beta_reduce
    rw [(link_all.2.2.1 E _ _).2, sum_comm]
    unfold Circ.Slot.Each.ext
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by
      rw [show (link3 (algebraMap K E x) l n u).wt b j =
        wordWeight (fun i => u ^ 2 ^ i) j * algebraMap K E x ^ b from rfl, eqN_eqv, eqN_eqv]
      ring

end Aggregate.Iop.Inner.Any.Fr
