import Faest.Proof.IdealBase
import Faest.Proof.OwPrpMath
/-! The keys of `keyGen` as a list, and runs against the cipher alone. -/
namespace Faest.Ideal.Ow
open Prog hiding pure bind
open Enum

def keyList (l : Nat) : List (BitVec l) :=
  (elems : List (Fin 3 × BitVec (l - 2))).map fun p => BitVec.ofNat l (4 * p.2.toNat + p.1.val)

theorem pow_split {l : Nat} (hl : 2 ≤ l) : 2 ^ l = 4 * 2 ^ (l - 2) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hl
  rw [hn, Nat.pow_add, Nat.add_sub_cancel_left]

theorem keyList_nodup {l : Nat} (hl : 2 ≤ l) : (keyList l).Nodup := by
  have hp := pow_split hl
  refine nodup_map_of_inj nodup fun a b hab => ?_
  have := congrArg BitVec.toNat hab
  have ha := a.2.isLt; have hb := b.2.isLt; have := a.1.isLt; have := b.1.isLt
  simp only [BitVec.toNat_ofNat] at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at *
  exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega))

theorem keyList_card (l : Nat) : (keyList l).length = card (Fin 3 × BitVec (l - 2)) := List.length_map _

theorem keyList_length {l : Nat} (hl : 2 ≤ l) : ((keyList l).length : Rat) = 3 / 4 * 2 ^ l := by
  have h := congrArg (Nat.cast : Nat → Rat) (pow_split hl)
  rw [keyList_card, card_prod, card_fin, card_bitVec]
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at *
  grind

theorem keyGen_eq (C : Ctx) (g : C.Key × PK C.P → Rat) : (C.keyGen (S := Sig.empty)).expect g =
    avg fun x : BitVec C.P.nx => lsum (keyList C.P.lam) (fun k => g (k, ⟨x, C.owf x k⟩)) / (keyList C.P.lam).length := by
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure]
  rw [← avg_prod (fun p : Fin 3 × BitVec (C.P.lam - 2) => avg fun x : BitVec C.P.nx =>
    g (BitVec.ofNat C.P.lam (4 * p.2.toNat + p.1.val), ⟨x, C.owf x (BitVec.ofNat C.P.lam (4 * p.2.toNat + p.1.val))⟩)), avg_comm]
  refine avg_congr fun x => ?_
  rw [keyList_card, keyList, lsum_map]; rfl

variable {κ n : Nat} {α : Type}

abbrev Pr (κ n : Nat) (α : Type) := Prog (Sig.empty.cipher κ n) α

/-- Induction on programs that call only the cipher. -/
theorem Pr.ind {M : Pr κ n α → Prop} (h1 : ∀ a, M (.pure a)) (h2 : ∀ j k, (∀ i, M (k i)) → M (.unif j k))
    (h3 : ∀ (c : CipherQ κ n) (k : BitVec n → Pr κ n α), (∀ a, M (k a)) → M (.query (.inr c) k)) (P : Pr κ n α) : M P := by
  induction P with
  | pure a => exact h1 a
  | unif j k ih => exact h2 j k ih
  | query q k ih =>
    cases q with
    | inl e => exact nomatch e
    | inr c => exact h3 c k ih

theorem given_query (c : CipherQ κ n) (k : BitVec n → Pr κ n α) (E) :
    (Prog.query (S := Sig.empty.cipher κ n) (.inr c) k).given E = (k (E.answer c)).given E := rfl

theorem callsAt_query {c : CipherQ κ n} {k : BitVec n → Pr κ n α} {x r}
    (h : (Prog.query (S := Sig.empty.cipher κ n) (.inr c) k).CallsAt x r) :
    ∃ r', (c.key = x ∧ r = r' + 1 ∨ c.key ≠ x ∧ r = r') ∧ ∀ a, (k a).CallsAt x r' := by
  obtain ⟨h1, h2⟩ := atMost_query.1 h
  by_cases e : c.key = x
  · simp only [Sum.elim_inr, e, beq_self_eq_true, ite_true, forall_const] at h1 h2
    exact ⟨r - 1, .inl ⟨e, by omega⟩, h2⟩
  · simp only [Sum.elim_inr, beq_iff_eq, e, ite_false] at h2
    exact ⟨r, .inr ⟨e, rfl⟩, h2⟩

theorem given_unif_expect (j) (k : Fin (j + 1) → Pr κ n α) (E f) :
    ((Prog.unif j k).given E).expect f = avg fun i => ((k i).given E).expect f := expect_unif _ _ _

end Faest.Ideal.Ow
