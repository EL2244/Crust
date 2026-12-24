import Refine.Serac.Proof.Honest.Points
/-! # The reply to the top holds W -/
noncomputable section
namespace Refine.Serac.Proof.Honest.Tru
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE slotOf slotF byPlace scaledF)
open Refine.NunatakCores.Proof.Honest (mem_listed sum_listed two two_xor two_inj fold_bits pr_sum of_weight of_lane)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms (entry)
open Common (Bytes Vec scale)
open Fips204 (Rq ntt intt multiplyNTT)
variable {g : key.Group} {S O : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding} {v : Values}

/-- The true bits on the block x. -/
def bitsOn (p : profile.Profile) (top : ℕ) (x : Part) : ℕ := Nat.ofBits fun i : Fin (4 * stages p * x.2.1) =>
  top.testBit (1536 * (i.val / x.2.1 / stages p) + (i.val / x.2.1 % stages p * block p.cores + x.1 + i.val % x.2.1))

theorem pr_bit {m : ℕ} (dg : Degree m) (b : Bool) : pr m (b.toNat : K) = b := by
  cases b
  · simpa using NunatakCores.Proof.Sign.pr_zero dg
  · have := NunatakCores.Proof.Sign.pr_of (a := 1) dg (by rcases dg with rfl | rfl | rfl <;> norm_num)
    rw [show inE m 1 = 1 by simp [inE, digits, Finset.sum_filter]] at this
    simpa using this

theorem topBits_at (s : key.Share) (a : attempts.Attempt) (x : Part) {p : profile.Profile} (e : s.group.profile = p) :
    topBits s a x < 2 ^ (4 * stages p * x.2.1) ∧ ∀ i < 4 * stages p * x.2.1, (topBits s a x).testBit i =
      let l := i / x.2.1 % stages p * block p.cores + x.1 + i % x.2.1
      pr (deg p.cores) (weight (pointE (deg p.cores)) (NunatakCores.slotE p.cores (slotOf p.cores (block p.cores) (l % block p.cores))) x.2.2
        s.me.val * lane (deg p.cores) 24 (a.w.val[i / x.2.1 / stages p]!).val l) := by
  subst e
  exact ⟨Nat.ofBits_lt_two_pow _, fun i hi => Nat.testBit_ofBits_lt _ _ hi⟩

theorem xor_true (t : Team g S sh layer) (hs : Shared g S sh h v O) {x : Part} (hx : x ∈ blocks g.profile S) :
    xorOver S x.2.2 (fun j => topBits (sh j) (h j).a x) = bitsOn g.profile v.top x := by
  set p := g.profile with hp
  have row : Row p := t.row
  obtain ⟨sub, lt, card⟩ := (inBounds_holds p S row t.signers).2.2.2.1 x hx
  obtain ⟨dg, big⟩ := row.cores.degree
  have be := row.cores.block_eq
  have within := blocks_within row x hx
  have size := blocks_size row x hx
  have st : stages p = p.cores.stages.val := rfl
  have sz := row.fields
  refine Nat.eq_of_testBit_eq fun i => two_inj ?_
  unfold xorOver
  rw [fold_bits (fun j => topBits (sh j) (h j).a x) i _ 0, Nat.zero_testBit, show two false = 0 from rfl, zero_add,
    sum_filter_listed S x.2.2 sub (fun j => two ((topBits (sh j) (h j).a x).testBit i))]
  by_cases hi : i < 4 * stages p * x.2.1
  · set e := i / x.2.1 / stages p with he
    set l := i / x.2.1 % stages p * block p.cores + x.1 + i % x.2.1 with hl
    have q1 : i / x.2.1 < 4 * stages p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have e4 : e < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact q1)
    have m1 : i % x.2.1 < x.2.1 := Nat.mod_lt _ (by omega)
    have m2 : i / x.2.1 % stages p + 1 ≤ stages p := Nat.mod_lt _ (by omega)
    have l1 : l < 1536 := by
      have := Nat.mul_le_mul_right (block p.cores) m2
      rw [Nat.succ_mul, st, be.1, ← st] at this
      omega
    have lies := hs.top (1536 * e + l) (by omega)
    simp only [show (1536 * e + l) % 1536 = l by omega, show (1536 * e + l) / 1536 = e by omega] at lies
    set z := NunatakCores.slotE p.cores (slotOf p.cores (block p.cores) (l % block p.cores))
    have slot : NunatakCores.Proof.Sign.Of (deg p.cores) z := by
      have := row.cores.slotOf_lt (n := block p.cores) (.inr rfl) (l % block p.cores)
      unfold z NunatakCores.slotE
      split
      · exact NunatakCores.Proof.Sign.of_zero _
      · exact ⟨_, by omega, rfl⟩
    have val : ∑ j ∈ members x.2.2, weight (pointE (deg p.cores)) z x.2.2 j * lane (deg p.cores) 24 ((h j).a.w.val[e]!).val l = _ :=
      rebuildK row lt (Lies.mono lies le_rfl sub) (show f p < _ by omega)
    have each : ∀ j ∈ members x.2.2, two ((topBits (sh j) (h j).a x).testBit i) =
        two (pr (deg p.cores) (weight (pointE (deg p.cores)) z x.2.2 j * lane (deg p.cores) 24 ((h j).a.w.val[e]!).val l)) := fun j hj => by
      rw [(topBits_at (sh j) (h j).a x (p := p) (by rw [t.group (sub hj)])).2 i hi, t.me (sub hj)]
    rw [Finset.sum_congr rfl each, ← (pr_sum dg _ _ fun j hj => NunatakCores.Proof.Honest.Of.mul dg
      (of_weight dg slot (fun l hl => by have := below lt hl; unfold N at this; omega) hj) (of_lane ..)).2, val, pr_bit dg, bitsOn,
      Nat.testBit_ofBits_lt _ _ hi]
  · have off : ∀ n, n < 2 ^ (4 * stages p * x.2.1) → two (n.testBit i) = 0 := fun n hn => by
      rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))]; rfl
    rw [off (bitsOn p v.top x) (Nat.ofBits_lt_two_pow _)]
    exact Finset.sum_eq_zero fun j hj => off _ (topBits_at (sh j) (h j).a x (by rw [t.group (sub hj)])).1

theorem tops_flat (p : profile.Profile) (B : Part → ℕ) (hB : ∀ x, B x < 2 ^ (4 * stages p * x.2.1)) :
    ∀ L : List Part, tops p L (L.flatMap fun x => le (topBytes p x) (B x)) = some (L.map B)
  | [] => rfl
  | x :: L => by
    have len : (le (topBytes p x) (B x)).length = topBytes p x := le_length ..
    have num : number (le (topBytes p x) (B x)) = B x := by
      rw [number_le, show 256 = 2 ^ 8 from rfl, ← pow_mul]
      exact Nat.mod_eq_of_lt ((hB x).trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold topBytes; omega)))
    rw [List.flatMap_cons, tops, List.take_left' len, List.drop_left' len, tops_flat p B hB L, unpackBits, if_pos ⟨len, by rw [num]; exact hB x⟩, num]
    rfl

theorem topOf_true {p : profile.Profile} (row : Row p) (S : ℕ) {top : ℕ} (ht : top < 2 ^ 6144) :
    topOf p (blocks p S) ((blocks p S).map (bitsOn p top)) = top := by
  have be := row.cores.block_eq
  have st : stages p = p.cores.stages.val := rfl
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 6144
  swap
  · have big : ∀ n, n < 2 ^ 6144 → n.testBit i = false := fun n hn =>
      Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hi)))
    rw [big _ ht, topOf, big _ (Nat.ofBits_lt_two_pow _)]
  rw [topOf, Nat.testBit_ofBits_lt _ _ hi]
  dsimp only
  obtain ⟨m, h1, h2⟩ := Terms.Proof.blockAt_mem row S i
  have hb : (blocks p S).findIdx (fun x => decide (i % block p.cores < x.1 + x.2.1)) < (blocks p S).length :=
    List.findIdx_lt_length_of_exists ⟨_, m, by simpa using h2⟩
  have eb : (blocks p S)[(blocks p S).findIdx (fun x => decide (i % block p.cores < x.1 + x.2.1))] = Terms.blockAt p S i := by
    rw [Terms.blockAt, List.find?_eq_getElem?_findIdx, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [getElem!_pos (blocks p S) _ hb, getElem!_pos (List.map _ _) _ (by simpa using hb), List.getElem_map, eb]
  generalize Terms.blockAt p S i = x at *
  set n := block p.cores
  set k := i % n - x.1 with hk
  have kl : k < x.2.1 := by omega
  have q1 : i / n < 4 * stages p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.mul_assoc, st, be.1]; omega)
  have d1 : (i / n * x.2.1 + k) / x.2.1 = i / n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt kl, Nat.zero_add]
  have d2 : (i / n * x.2.1 + k) % x.2.1 = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kl]
  have lt : i / n * x.2.1 + k < 4 * stages p * x.2.1 := by
    have := Nat.mul_le_mul_right x.2.1 (Nat.succ_le_of_lt q1)
    rw [Nat.succ_mul] at this
    omega
  rw [bitsOn, Nat.testBit_ofBits_lt _ _ lt]
  dsimp only
  rw [d1, d2]
  congr 1
  have a := Nat.div_add_mod (i / n) (stages p)
  have b := Nat.div_add_mod i n
  have c : 1536 * (i / n / stages p) + i / n % stages p * n = n * (i / n) := by
    conv_rhs => rw [← a]
    rw [← be.1, ← st]; ring
  show 1536 * (i / n / stages p) + (i / n % stages p * n + x.1 + k) = i
  clear ht
  omega

theorem top_true (t : Team g S sh layer) (hs : Shared g S sh h v O) (d : Bytes) :
    ∃ bits, tops g.profile (blocks g.profile S) (topReply g.profile S ((listed S).map fun j => topMessage (sh j) (layer j) S d (h j).a)) =
      some bits ∧ topOf g.profile (blocks g.profile S) bits = v.top := by
  refine ⟨_, ?_, topOf_true t.row S hs.sizes.1⟩
  rw [top_cancels t d (fun j => (h j).a) _ (by simp [Rising]), List.flatMap_congr fun x hx => by rw [xor_true t hs hx]]
  exact tops_flat _ _ (fun _ => Nat.ofBits_lt_two_pow _) _

end Refine.Serac.Proof.Honest.Tru
