import NistP.Protocol.SchnorrFast
import NistP.Protocol.BatchColumns

/-!
# The batch verifier: soundness in one statement, and the computation by columns

The hash value from which the weights come is taken as uniform, while all other hash values stay as
they are. This is what a random oracle gives on an input that was not hashed before. The chance that
it was, about `q / 2^256` after `q` calls for 32 uniform and secret bytes `rnd`, is not part of this
bound; `NistP.Protocol.SchnorrBatchOracle` adds it. The bound is for one batch. If `rnd` is known or used again, a signer can try `q` lists of
signatures and passes with a chance of about `q / 2^127`. And 127 bits are below the security level
of either curve.
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr Vartime
variable {C : Curve} {S : Suite}

/-- The suite whose hash function answers `out` in role 3, that of the weights, and is unchanged in
the other roles. -/
def withWeightHash (S : Suite) (out : Bytes) : Suite :=
  { S with xof := fun x len => if x[S.label.length + 1]? = some 3 then out else S.xof x len }

theorem hash_withWeightHash (out : Bytes) (role : UInt8) (ctx data : Bytes) (len : ℕ) :
    Exec.Schnorr.hash (withWeightHash S out) role ctx data len =
      if role = 3 then out else Exec.Schnorr.hash S role ctx data len := by
  simp [Exec.Schnorr.hash, withWeightHash, hashInput]

theorem parseAll_withWeightHash (out ctx : Bytes) (items : List Item) :
    parseAll C.toParams (withWeightHash S out) ctx items = parseAll C.toParams S ctx items := by
  induction items with
  | nil => rfl
  | cons i is ih =>
    have : parse C.toParams (withWeightHash S out) i.pk ctx i.m i.sig =
        parse C.toParams S i.pk ctx i.m i.sig := by
      simp [parse, challenge, hash_withWeightHash]
    rw [parseAll, parseAll, ih, this]

/-- STATUS: If a list has a signature that is not valid, the batch verifier accepts for at most a share
`2^-127` of the possible values of the hash from which it takes the weights. -/
theorem verifyBatch_sound {ctx : Bytes} {items : List Item}
    (hbad : ∃ i ∈ items, ¬ Valid C S i.pk ctx i.m i.sig) (rnd : Bytes) :
    share (fun z : Fin items.length → Fin (2 ^ 128) =>
      verifyBatch C.toParams (withWeightHash S (List.ofFn fun i => beBytes 16 (z i)).flatten) rnd ctx
        items = true) ≤ 1 / 2 ^ 127 := by
  cases h : parseAll C.toParams S ctx items with
  | none => simp [verifyBatch, parseAll_withWeightHash, h, share]
  | some ts =>
    have hl : items.length = ts.length := (parseAll_iff.1 h).length_eq
    have hs := batchEquation_sound h hbad
    have e (z : Fin items.length → Fin (2 ^ 128)) : verifyBatch C.toParams
        (withWeightHash S (List.ofFn fun i => beBytes 16 (z i)).flatten) rnd ctx items =
        batchEquation C.toParams (List.ofFn fun i => weight S i (z i)) ts := by
      simp only [verifyBatch, parseAll_withWeightHash, h]
      rw [weights_eq (z := z) (by rw [hash_withWeightHash, ite_eq_left rfl])]
      rfl
    simp only [e]
    revert hs
    generalize ts.length = l at hl
    subst hl
    exact id

/-! ## By columns -/

/-- The point with the given coordinates. -/
noncomputable def pointOf (C : Curve) (A : ℕ × ℕ) : C.Point := (C.ofExec (some A)).getD 0

theorem batchEquation_iff_sum {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) (u : Fin ts.length → ℕ) :
    batchEquation C.toParams (List.ofFn u) ts = true ↔
      ∑ i, (u i : C.S) • defect (C := C) ts[i] = 0 := by
  rw [batchEquation_iff h, ← List.sum_ofFn]
  apply iff_of_eq
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- STATUS: On parsed signatures, let the state of columns be made from `s = Σ w_i s_i mod n` and
`e_i = w_i c_i mod n`, for a suite with shifts `w part (i mod q)` and `part q` at most the number of columns.
Its value is the point at infinity exactly if the batch equation holds. -/
theorem columns_iff_batchEquation {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) {w N part q : ℕ} (hp : 1 ≤ part) (hq : 1 ≤ q)
    (hN : part * q ≤ N) (hS : ∀ i, S.shift i = w * part * (i % q)) (z : Fin ts.length → ℕ) :
    columnsValue w N (finalColumns C.n w N part q
      ((∑ i : Fin ts.length, weight S i (z i) * ts[i].s) % C.n) C.G z
      (fun i => weight S i (z i) * ts[i].c % C.n) (fun i => pointOf C ts[i].R)
      (fun i => pointOf C ts[i].A)) = 0 ↔
    batchEquation C.toParams (List.ofFn fun i => weight S i (z i)) ts = true := by
  have hn := C.n_prime.pos
  have hodd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  rw [columnsValue_final C.primeExponent hodd hp hq hN (Nat.mod_lt _ hn) _ _
    (fun _ => Nat.mod_lt _ hn), batchEquation_iff_sum h, ← neg_eq_zero]
  apply iff_of_eq
  congr 1
  simp only [← hS, ← intCast_smul, Int.cast_natCast, ZMod.natCast_mod, defect, pointOf, smul_sub,
    Finset.sum_sub_distrib, neg_add, neg_neg, ← sub_eq_add_neg, weight]
  congr 1
  · rw [Nat.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, mul_smul]
  · exact Finset.sum_congr rfl fun i _ => by rw [smul_add, Nat.cast_mul (_ * _), mul_smul]

/-- STATUS: A verifier that answers by the batch equation where a fast computation decides it, and else
checks the signatures one by one, accepts all lists of valid signatures and accepts only if the batch
equation holds.

The same is proved for the model of the method in `NistP.Protocol.BatchApi` (`verifyByColumns_spec`). -/
theorem decided_or_single {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts) (zs : List ℕ) {fast : Option Bool}
    (hfast : ∀ b, fast = some b → b = batchEquation C.toParams zs ts) :
    let accept := fast.getD (items.all fun i => verify C.toParams S i.pk ctx i.m i.sig)
    ((∀ i ∈ items, Valid C S i.pk ctx i.m i.sig) → accept = true) ∧
      (accept = true → batchEquation C.toParams zs ts = true) := by
  have key (hv : ∀ i ∈ items, Valid C S i.pk ctx i.m i.sig) :
      batchEquation C.toParams zs ts = true := by
    refine (batchEquation_iff h _).2 (List.sum_eq_zero fun P hP => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hP
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (List.of_mem_zip hx).2
    have hf := parseAll_iff.1 h
    have hj' : j < items.length := hf.length_eq ▸ hj
    obtain ⟨t, ht, h0⟩ := valid_iff_defect.1 (hv _ (List.getElem_mem hj'))
    have := hf.get hj' hj
    simp only [List.get_eq_getElem] at this
    rw [ht, e] at this
    cases this
    rw [h0, smul_zero]
  cases fast with
  | none =>
    simp only [Option.getD_none, List.all_eq_true, verify_iff]
    exact ⟨id, key⟩
  | some b =>
    simp only [Option.getD_some, hfast b rfl]
    exact ⟨key, id⟩

/-- The shifts of the suite are those of 130 columns of one bit for a weight. -/
example : ∀ i, suite521.shift i = 1 * 130 * (i % 4) := fun _ => rfl

end NistP.Curve.Schnorr
