import Refine.RangeKeys.Proof.Valid
import Refine.RangeKeys.Proof.Combines
import Refine.RangeKeys.Proof.Card
import Refine.RangeKeys.Proof.Bodies
/-! # Cards and signatures from the coordinator pass the verifier's calls -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (terms RealH IsReal byteList)
open Refine.Nilas.Signs (le_len le_one terms_length byteList_length vals_byteList)

theorem cut_mid {α : Type} (a b c : List α) {m n : ℕ} (hm : a.length = m) (hn : b.length = n) : cut (a ++ (b ++ c)) m n = b := by
  rw [cut, List.drop_left' hm, List.take_left' hn]
theorem cut_after {α : Type} (p y : List α) {k : ℕ} (hp : p.length = k) (a m : ℕ) : cut (p ++ y) (k + a) m = cut y a m := by
  rw [cut, cut, ← List.drop_drop, List.drop_left' hp]
theorem readTerms_at (p y : Bytes) (τ : Nilas.Terms) (h1 : τ.notBefore < 2 ^ 64) (h2 : τ.notAfter < 2 ^ 64)
    (h3 : τ.free.length ≤ 255) : readTerms (p ++ (τ.bytes ++ y)) p.length = .ok (τ, p.length + 17 + τ.free.length) := by
  have n8 {k : ℕ} (h : k < 2 ^ 64) : number (Nilas.le 8 k) = k := by
    simpa [List.take_of_length_le (le_len 8 k).le] using Refine.Nilas.Signs.number_le8 h []
  have e : p ++ (τ.bytes ++ y) = p ++ (Nilas.le 8 τ.notBefore ++ (Nilas.le 8 τ.notAfter ++
      (Nilas.le 1 τ.free.length ++ (τ.free ++ y)))) := by simp only [Nilas.Terms.bytes, List.append_assoc]
  have at16 : (p ++ (τ.bytes ++ y))[p.length + 16]!.val = τ.free.length := by
    rw [e, ← List.append_assoc, ← List.append_assoc, le_one (by omega : τ.free.length < 256),
      List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  have len : (p ++ (τ.bytes ++ y)).length = p.length + (17 + τ.free.length + y.length) := by simp [terms_length]
  unfold readTerms
  dsimp only
  rw [at16, if_neg (by rw [len]; omega), e, cut_mid _ _ _ rfl (le_len ..), n8 h1, cut_after _ _ rfl,
    cut_mid _ _ _ (le_len ..) (le_len ..), n8 h2, cut_after _ _ rfl, show 17 = 8 + (8 + 1) from rfl, cut_after _ _ (le_len ..),
    cut_after _ _ (le_len ..), cut_mid _ _ _ (le_len ..) (by omega)]

theorem cardPasses : CardPasses := fun O g x vouches c => by
  intro τ hg ex lp hρ hE hA e
  unfold Key.card at e
  dsimp only at e
  generalize hS : List.take (g.f + 1) _ = S at e
  split at e
  · cases e
  rename_i hl
  obtain rfl := Except.ok.inj e
  have sub : S.Sublist g.parties := hS ▸ (List.take_sublist ..).trans List.filter_sublist
  have lS : S.length = g.f + 1 := le_antisymm (hS ▸ List.length_take_le ..) (by omega)
  have sg : ∀ l ∈ S, g.Signed O l "range-keys/vouch" (statement g x.pk τ) vouches[l - 1]! := fun l h =>
    (of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take (hS ▸ h))).2).2
  have rng : ∀ l ∈ S, 1 ≤ l ∧ l ≤ g.n := fun l h => by
    have := List.mem_range'_1.1 (sub.subset h); omega
  have n128 : g.n ≤ 128 := hg.1.2.2.1
  have last : g.L.last < 2 ^ 64 := hg.1.2.2.2.1
  have ris : g.Rising S := ⟨(List.pairwise_lt_range' ..).sublist sub, rng⟩
  have lv : ∀ l ∈ S, vouches[l - 1]!.length = g.sigLen := fun l h => ex _ _ _ (sg l h)
  have rt := readTerms_at x.pk (byteList S ++ S.flatMap fun l => vouches[l - 1]!) τ (by have := hA.1; have := hA.2.1; omega)
    (by have := hA.2.1; omega) hA.2.2
  rw [lp] at rt
  have front : (x.pk ++ τ.bytes).length = 1952 + 17 + τ.free.length := by rw [List.length_append, lp, terms_length]; omega
  have lB : (byteList S).length = g.f + 1 := by rw [byteList_length, lS]
  have lF : (S.flatMap fun l => vouches[l - 1]!).length = g.sigLen * (g.f + 1) := by rw [flatMap_const _ _ lv, lS]
  have nums : numbers (cut (x.pk ++ τ.bytes ++ byteList S ++ S.flatMap fun l => vouches[l - 1]!) (1952 + 17 + τ.free.length)
      (g.f + 1)) = S := by
    rw [List.append_assoc, cut_mid _ _ _ front lB]; exact vals_byteList fun j h => by have := rng j h; omega
  have pk : (x.pk ++ τ.bytes ++ byteList S ++ S.flatMap fun l => vouches[l - 1]!).take 1952 = x.pk := by
    rw [List.append_assoc, List.append_assoc, List.take_left' lp]
  have ρ : (x.pk ++ τ.bytes ++ byteList S ++ S.flatMap fun l => vouches[l - 1]!).take 32 = List.ofFn g.a.1 := by
    rw [← hρ, ← pk, List.take_take, pk]; rfl
  unfold checkCard
  rw [if_neg (by simp only [List.length_append, lp]; omega)]
  rw [← List.append_assoc, ← List.append_assoc] at rt
  show (readTerms (x.pk ++ τ.bytes ++ byteList S ++ S.flatMap fun l => vouches[l - 1]!) 1952 >>= _) = _
  rw [rt]
  show ite _ _ _ = _
  rw [nums, pk, if_neg (not_or.2 ⟨not_not.2 (by rw [List.length_append, List.length_append, front, lB, lF]; ring), not_not.2 ris⟩),
    if_neg (not_not.2 hA), if_neg (not_not.2 ρ), if_pos ⟨fun j hj => by
      rw [cut_after _ _ (by rw [List.length_append, front, lB]), cut_blocks _ _ lv (by omega)]
      exact sg _ (by rw [getElem!_pos S j (by omega)]; exact List.getElem_mem _), hE⟩]

theorem key_facts {g : Group} {x : coordinator.Key} (h : KeyGood g x) : (keyOf x).pk.length = 1952 ∧ Expands (keyOf x).pk := by
  obtain ⟨-, -, -, -, -, hs, hp, ⟨A, hA, -⟩, -⟩ := h
  have e := Option.isSome_of_mem hA
  clear hA
  rw [hs] at hp e
  exact ⟨by rw [hp]; decide, e⟩

theorem outputs : Outputs := fun {X} O g grp x hU hx on => by
  have hg : (coOpenedOf x.counted.opened).group = g.mark := on
  refine ⟨fun rs c ex hA e => ?_, fun v ctx M t req u rs seed σ l k now hH hM e1 e2 e3 hk hpk d1 d2 => ?_⟩
  · have a := (coordinates O g grp hU rs (Std.Array.repeat 64#usize 0#u8)).2.2.2.2.2.2.2 x fun _ => hx
    rw [e] at a
    replace a := ((spec_ok _).1 a).1
    simp only [Opened.gate, hg, if_true] at a
    have p := cardPasses O g (keyOf x) _ _ hU.group.ok ex (key_facts hx).1 hx.2.2.2.2.1 (key_facts hx).2 hA a
    have lc : c.val.length < 2 ^ 61 := by
      unfold checkCard at p
      split at p
      · cases p
      rcases h1 : readTerms (bytes c.val) 1952 with k | ⟨τ, b⟩ <;> rw [h1] at p
      · cases p
      change ite _ _ _ = _ at p
      split at p
      · cases p
      rename_i hn
      have hl := not_not.1 (not_or.1 hn).1
      unfold readTerms at h1
      dsimp only at h1
      split at h1 <;> cases h1
      have := ((bytes c.val)[1952 + 16]!).isLt
      have n128 : g.n ≤ 128 := hU.group.ok.1.2.2.1
      have f : g.f + 1 ≤ 128 := by unfold Group.f; omega
      have s : 1 + g.sigLen ≤ 4628 := by unfold Group.sigLen; split <;> omega
      have := Nat.mul_le_mul f s
      rw [bytes_length] at hl
      omega
    refine spec_mono ((cards O g).1 grp hU c.deref (by rw [deref_val]; exact lc)) fun r hr => ?_
    rw [deref_val, p] at hr
    rcases r with k | k
    · obtain ⟨h1, h2⟩ := hr
      obtain ⟨q1, q2⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact ⟨k, rfl, h2, q1.symm, q2.symm⟩
    · cases hr
  · obtain ⟨c1, c2, -⟩ := combines O g grp hU x fun _ => hx
    have a1 := c1 v ctx M hM
    rw [e1] at a1
    replace a1 := (spec_ok _).1 a1
    simp only [Gives, Opened.gate, hg, if_true] at a1
    obtain ⟨a1, g1⟩ := a1
    have path : AttemptGood g u ∧ Relation.ReflTransGen (fun a b => ∃ rs s, b = ((keyOf x).open O g a rs s).2)
        (attemptOf g.b t) (attemptOf g.b u) := by
      clear e3
      induction e2 with
      | refl => exact ⟨g1, .refl⟩
      | tail _ s ih =>
        obtain ⟨rs', seed', r, e⟩ := s
        have a2 := (c2 _ rs' seed' ih.1).1
        rw [e] at a2
        obtain ⟨-, a2, g2⟩ := (spec_ok _).1 a2
        rw [if_pos hg] at a2
        exact ⟨g2, ih.2.tail ⟨_, _, a2⟩⟩
    have a3 := (c2 u rs seed path.1).2
    rw [e3] at a3
    replace a3 := (spec_ok _).1 a3
    simp only [Gives, Opened.gate, hg, if_true, outcomeOf] at a3
    have V := valid O g (keyOf x) _ _ _ _ _ _ _ _ _ _ hH (key_facts hx).1 a1 path.2 a3.1
    refine spec_mono ((cards O g).2 k now ctx M σ.deref hk) fun b hb => hb.2 ⟨d1, d2, ?_⟩
    rw [hpk, deref_val]; exact V

theorem standardsMeet : StandardsMeet := fun O g h hg => by
  refine ⟨h.h, fun k m σ hv => ?_⟩
  obtain ⟨-, l65, l87⟩ := Fips204.lengths
  simp only [Prod.mk.injEq] at l65 l87
  unfold Group.sigLen
  rcases hg.2.2.2.1 with e | e <;> rw [e] at hv ⊢
  · exact (Refine.Mldsa.Verifier.verifyMu_needs ((h.verify .MlDsa65 k m σ).1 hv).2).2.1.trans l65.2.2
  · exact (Refine.Mldsa.Verifier.verifyMu_needs ((h.verify .MlDsa87 k m σ).1 hv).2).2.1.trans l87.2.2

end Refine.RangeKeys
