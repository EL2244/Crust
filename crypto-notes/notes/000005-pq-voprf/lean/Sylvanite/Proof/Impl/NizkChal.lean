import Sylvanite.Proof.Impl.NizkDecsBase
import Sylvanite.Proof.Impl.NizkKAcc
import Sylvanite.Gen.NizkA
/-! The sumcheck challenge. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq} {B : ℕ}

theorem all_zero_spec (v : Slice U64) :
    nizk_a.all_zero v ⦃ b => b = true ↔ ∀ i < v.val.length, v.val[i]!.val = 0 ⦄ := by
  unfold nizk_a.all_zero nizk_a.all_zero_loop
  have : loop (fun (x : U64 × Usize) => nizk_a.all_zero_loop.body v x.1 x.2) (0#u64, 0#usize)
      ⦃ s => s.val = 0 ↔ ∀ i < v.val.length, v.val[i]!.val = 0 ⦄ := by
    apply loop.spec_decr_nat (fun (x : U64 × Usize) => v.val.length - x.2.val)
      (fun x => x.2.val ≤ v.val.length ∧ (x.1.val = 0 ↔ ∀ i < x.2.val, v.val[i]!.val = 0))
    · rintro ⟨s, i⟩ ⟨a1, a2⟩
      dsimp only at a1 a2 ⊢
      unfold nizk_a.all_zero_loop.body
      dsimp only
      split
      · have hi : i.val < v.val.length := by scalar_tac
        step with idx_spec as ⟨x, ex⟩
        simp only [lift, bind_tc_ok]
        step as ⟨i1, e1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, a2, e1, Nat.forall_lt_succ_right, ex]
      · have : i.val = v.val.length := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ a2
    · simp
  step with this as ⟨s, hs⟩
  rw [← hs, decide_eq_true_iff]
  exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

variable [Fact q.Prime]

theorem kco_symm {e : ℕ} [NeZero e] {β : ZMod q} (f : Fin e → ZMod q) (i : ℕ) :
    kco ((Kx.basis e β).equivFun.symm f) i = ext0 f i := by
  unfold kco ext0; split
  · rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  · rfl

/-- The sumcheck challenge: the decoded value, unless decoding fails or gives 0 or 1. -/
theorem challenge_spec (hz : Zq.WF z q) (p : nizk_a.ParamsA) [NeZero p.e.val] (hp : ParamsA.WF q p B)
    (round : Usize) (hr : round.val < 2 ^ 32) (h : Array U64 num(digestWords)#usize) :
    nizk_a.challenge z p round h ⦃ r =>
      let d := (Raw.unif q z.bits.val p.e.val (rawChal (Decs.dom p.decs) B round.val (digestV h))).map
        (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm
      match r with
      | none => ∀ c, d = some c → c = 0 ∨ c = 1
      | some v => ∃ c, d = some c ∧ c ≠ 0 ∧ c ≠ 1 ∧ IsK v.val c ⦄ := by
  unfold nizk_a.challenge
  have he := hp.ext.pos
  have hk : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  step with dtag_spec hp.decs as ⟨t, ht⟩
  rw [hk] at ht
  step with uniform_chal_spec hz t h p.e ht hr hp.blocks.2 hp.decs.blocks.2.2 as ⟨o, ho⟩
  generalize Raw.unif q z.bits.val p.e.val (rawChal (Decs.dom p.decs) B round.val (digestV h)) = d at ho
  cases ho with
  | none => simp
  | @some r f hf =>
    have hl := hf.len
    have hK : IsK r.val ((Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm f) :=
      hf.congr fun i _ => (kco_symm f i).symm
    generalize hc : (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm f = c at hK
    have key : (c = 0 ∨ c = 1) ↔ r.val[0]!.val ≤ 1 ∧ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := by
      have h2 : 1 < q := (Fact.out : q.Prime).one_lt
      have val : ∀ i < p.e.val, ∀ a < q, kco c i = (a : ℕ) ↔ r.val[i]!.val = a := fun i hi a ha => by
        obtain ⟨b1, b2⟩ := IsVec.get hK hi
        rw [← b2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt ha]
      have alg : ∀ a < q, c = algebraMap (ZMod q) _ (a : ℕ) ↔
          r.val[0]!.val = a ∧ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := fun a ha => by
        constructor
        · intro e
          refine ⟨(val 0 he a ha).1 (by rw [e, kco_algebraMap]; simp), fun i h1 hi =>
            (val i hi 0 (by omega)).1 (by rw [e, kco_algebraMap, if_neg (by omega)]; simp)⟩
        · rintro ⟨e0, e1⟩
          refine kco_ext fun i hi => ?_
          rw [kco_algebraMap]; split_ifs with h0
          · subst h0; exact (val 0 he a ha).2 e0
          · simpa using (val i hi 0 (by omega)).2 (e1 i (by omega) hi)
      have a0 := alg 0 (by omega)
      have a1 := alg 1 h2
      simp only [Nat.cast_zero, map_zero, Nat.cast_one, map_one] at a0 a1
      rw [a0, a1, ← or_and_right]
      exact and_congr_left' (by omega)
    dsimp only
    step with vidx_spec as ⟨x, ex⟩
    have hx : x ≤ 1#u64 ↔ r.val[0]!.val ≤ 1 := by
      rw [show r.val[0]! = x from ex.symm]; constructor <;> intro <;> scalar_tac
    step with vrange_spec as ⟨s, es⟩
    step with all_zero_spec as ⟨b, hb⟩
    have : b = true ↔ ∀ i, 1 ≤ i → i < p.e.val → r.val[i]!.val = 0 := by
      rw [hb, es, length_slice _ (by omega)]
      constructor
      · intro h i h1 h2
        have := h (i - 1) (by omega)
        rwa [get_slice _ (by omega), show 1 + (i - 1) = i by omega] at this
      · intro h i hi
        rw [get_slice _ hi]; exact h _ (by omega) (by omega)
    simp only [sylvanite_ct.public_bool, bind_tc_ok, Bool.and_eq_true, decide_eq_true_eq, hx, this,
      ← key]
    split
    · simp only [WP.spec_ok, Option.map_some, hc]
      rintro _ ⟨rfl⟩; assumption
    · rename_i n
      simp only [WP.spec_ok, Option.map_some, hc]
      exact ⟨c, rfl, fun h => n (.inl h), fun h => n (.inr h), hK⟩

end Sylvanite.Impl
