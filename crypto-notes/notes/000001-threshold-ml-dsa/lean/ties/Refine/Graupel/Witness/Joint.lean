import Refine.Graupel.Witness.Deploy
import Graupel.Witness.Correct
/-! # A deployment whose evaluator is correct

For each evaluator of the model there is a circuit that returns its ciphertexts as words. The engine assembled from
this circuit computes the same blocks. -/
noncomputable section
namespace Refine.Graupel.Witness.Joint
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result

/-- A ciphertext as words. -/
def words (ct : Ciphertext) : graupel_fhe.opening.Ciphertext := ⟨⟨(slots_of ct.1).choose⟩, ⟨(slots_of ct.2).choose⟩⟩
theorem words_hold (ct : Ciphertext) : HoldsCiphertext (words ct) ct := ⟨(slots_of _).choose_spec, (slots_of _).choose_spec⟩
theorem words_range (ct : Ciphertext) : InRange (words ct) := ⟨(words_hold ct).1.reduced, (words_hold ct).2.reduced⟩
theorem nonces_reduced {v : List U32} {ct : Fin 8 → Ciphertext} (h : HoldsNonces v ct) : Reduced 4 61440 v := by
  refine ⟨h.1, fun k hk => ?_⟩
  rw [h.1] at hk
  have part {m : ℕ} {y : Fin 4 → RQ} (hm : k / (6 * 61440) = m)
      (hy : MainSlots ((v.drop (m * (6 * 61440))).take (6 * 61440)) y) : v[k]!.val < prime (k / 61440 % 6) := by
    have e := hy.2 (k / 61440 % 6) (by omega) (k % 61440 / 15360) (by omega) (k % 15360) (by omega)
    rw [chunk_at (by omega), show m * (6 * 61440) + (61440 * (k / 61440 % 6) + 15360 * (k % 61440 / 15360) + k % 15360) = k
      by omega] at e
    have : NeZero (prime (k / 61440 % 6)) := ⟨(prime_pos _).ne'⟩
    rw [e]; exact ZMod.val_lt _
  by_cases hk' : k / (6 * 61440) % 2 = 0
  · exact part (m := 2 * (k / (6 * 61440) / 2)) (by omega) (h.2 ⟨k / (6 * 61440) / 2, by omega⟩).1
  · exact part (m := 2 * (k / (6 * 61440) / 2) + 1) (by omega) (h.2 ⟨k / (6 * 61440) / 2, by omega⟩).2
/-- The cells that are refused at a range name the range. -/
def cells (g : Fin 32) : List Bool := List.ofFn fun cell : Fin 32 => !window (128 * cell) g
theorem cells_inj : ∀ g g', cells g = cells g' → g = g' := by decide +kernel
theorem exists_ints (N : Usize) (x : Fin N.val → ℤ) (h : ∀ i, |x i| ≤ 12) : ∃ a : Std.Array I64 N, IntsAre a.val x := by
  refine ⟨.from (List.ofFn fun i => (⟨BitVec.ofInt 64 (x i)⟩ : I64)) (by simp), ?_⟩
  simp only [IntsAre, Array.from_val, ints, List.map_ofFn]
  refine congrArg _ (funext fun i => ?_)
  have := abs_le.1 (h i)
  show (BitVec.ofInt 64 (x i)).toInt = x i
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem ints_eq {N : Usize} {a : Std.Array I64 N} {x : Fin N.val → ℤ} (h : IntsAre a.val x) :
    (fun i : Fin N.val => (a.val[i.val]!).val) = x := funext fun i => by
  have hi : i.val < a.val.length := by rw [h.length]; exact i.2
  have := congrArg (·[i.val]?) h
  simpa [ints, hi] using this

variable (E : Evaluator)
/-- The circuit that returns what E gives. Its statistic leaves out the offset that the engine adds. -/
def circuit : assembled.Circuit Table E.Block (E.Block × ℕ) where
  evaluate T v := ok (E.eval T (reading fun n => (v.val[n.val]!.val : ZP)))
  bounds _ β := ok (if E.passes β then zeroBounds else alloc.vec.Vec.new _)
  digest _ β := ok (arr 64#usize (fix 64 (Fips204.Keccak.sha3 64 (nonceBytes (E.ctNonce β)))))
  nonces _ β := ok (nonces_of (E.ctNonce β)).choose.slice
  attempt _ β n := ok ((β, n.val), β)
  statistic T a x _ := let ct := E.ctValue T a.1 (.ofNat 7 a.2) fun i => (x.val[i.val]!).val; ok (words (ct.1 - offset, ct.2))
  reject_bit T a x := ok (words (E.ctReject T a.1 (.ofNat 7 a.2) (the 0 fun g => x.val = cells g)))
def returns : Returns (circuit E) id reading where
  Taken _ _ := True
  Part _ := True
  evaluate := by intros; exact (spec_ok _).2 trivial
  bounds _ _ := ⟨_, fun _ => rfl⟩
  digest _ _ := ⟨_, fun _ => rfl⟩
  nonces β _ := ⟨_, nonces_reduced (nonces_of (E.ctNonce β)).choose_spec, fun _ => rfl⟩
  attempt := by intros; exact (spec_ok _).2 ⟨trivial, trivial⟩
  statistic := by intros; exact (spec_ok _).2 (words_range _)
  reject_bit := by intros; exact (spec_ok _).2 (words_range _)
/-- The evaluator of that circuit. -/
abbrev copy : Evaluator := evaluatorOf (circuit E) id reading

theorem eval_eq (T : Table) (α : Streams) : (copy E).eval T α = some (E.eval T α) := by
  have key (v : Slice U16) (hv : nats v.val = vals (reading.symm α)) : (circuit E).evaluate T v = ok (E.eval T α) := by
    have : (fun n : Fin (8 * 8 * 48 * 512) => (v.val[n.val]!.val : ZP)) = reading.symm α := funext fun n => by
      have hl : v.val.length = 8 * 8 * 48 * 512 := by rw [← Rust.nats_length v.val, hv, vals, List.length_ofFn]
      have hn : n.val < v.val.length := by rw [hl]; exact n.2
      have e := congrArg (·[n.val]?) hv
      simp only [nats, vals, List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, List.getElem?_ofFn, n.2,
        _root_.dite_true, Option.some.injEq, Fin.eta] at e
      rw [getElem!_pos v.val n.val hn, e, ZMod.natCast_zmod_val]
    simp only [circuit, this, Equiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := exists_words reading α
  refine the_eq ⟨v, _, hv, key v hv, rfl⟩ ?_
  rintro _ ⟨v', b, hv', e, rfl⟩
  exact congrArg some (ok_inj e (key v' hv'))
theorem passes_iff (β : E.Block) : (copy E).passes (some β) ↔ E.passes β := by
  constructor
  · rintro ⟨b, y, e, hy, hp⟩
    obtain rfl : β = b := Option.some.inj e
    by_contra hn
    have := ok_inj (hy ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩) rfl
    rw [if_neg hn] at this
    subst this
    exact absurd hp.1 (by simp)
  · intro h
    exact ⟨β, zeroBounds, rfl, fun _ => congrArg ok (if_pos h), by rw [zeroBounds, bytes_vec]; exact zeros_pass⟩
theorem nonce_eq (β : E.Block) : (copy E).ctNonce (some β) = E.ctNonce β := by
  refine the_eq ⟨β, _, rfl, fun _ => rfl, (nonces_of (E.ctNonce β)).choose_spec⟩ ?_
  rintro ct ⟨b, v, e, hv, h⟩
  obtain rfl : β = b := Option.some.inj e
  obtain rfl := ok_inj (hv ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩) rfl
  exact h.unique (nonces_of (E.ctNonce β)).choose_spec
theorem exists_size (k : ℕ) (h : k < 7) : ∃ n : Usize, n.val = k :=
  ⟨⟨BitVec.ofNat _ k⟩, usize_mk_val k (fits (by omega))⟩
theorem after (T : Table) (β : E.Block) : ∀ k < 7, After (circuit E) id T β k β
  | 0, _ => rfl
  | k + 1, h => let ⟨n, hn⟩ := exists_size k (by omega); ⟨β, _, n, hn, after T β k (by omega), rfl⟩
theorem part (T : Table) (β : E.Block) (k : Fin 7) : PartOf (circuit E) id T β k (β, k.val) :=
  let ⟨n, hn⟩ := exists_size k k.2; ⟨β, β, n, hn, after E T β k k.2, by rw [← hn]; rfl⟩
theorem ofNat_seven (k : Fin 7) : Fin.ofNat 7 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.2)
theorem value_eq (T : Table) (β : E.Block) (k : Fin 7) (γ : Challenge) (h : GoodChallenge γ) :
    (copy E).ctValue T (some β) k γ = E.ctValue T β k γ := by
  have key (x : Std.Array I64 256#usize) (w) (hx : IntsAre x.val γ) : (circuit E).statistic T (β, k.val) x w =
      ok (words ((E.ctValue T β k γ).1 - offset, (E.ctValue T β k γ).2)) := by
    simp only [circuit, ofNat_seven]
    rw [show (fun i : Fin 256 => (x.val[i.val]!).val) = γ from ints_eq (N := 256#usize) hx]
  obtain ⟨⟨o, ho⟩, -, small, -⟩ := h
  obtain ⟨x, hx⟩ := exists_ints 256#usize γ fun i => ho ▸ (sampleInBall_small o i).trans (by norm_num)
  obtain ⟨w, hw⟩ := exists_ints 128#usize (autocorrelation γ) fun i => by
    by_cases e : i = (0 : Fin 128)
    · rw [e, autocorrelation, if_pos rfl]; norm_num
    · exact small i e
  refine the_eq ⟨β, _, x, w, _, _, rfl, part E T β k, hx, hw, key x w hx, words_hold _, by simp⟩ ?_
  rintro _ ⟨b, a, x', w', y, z, e, ha, hx', -, hy, hz, rfl⟩
  obtain rfl : β = b := Option.some.inj e
  obtain rfl := ha.unique (part E T β k)
  obtain rfl := ok_inj hy (key x' w' hx')
  rw [hz.unique (words_hold _)]; simp
theorem reject_eq (T : Table) (β : E.Block) (k : Fin 7) (g : Fin 32) :
    (copy E).ctReject T (some β) k g = E.ctReject T β k g := by
  have key (x : Std.Array Bool 32#usize) (hx : x.val = cells g) :
      (circuit E).reject_bit T (β, k.val) x = ok (words (E.ctReject T β k g)) := by
    simp only [circuit, ofNat_seven]
    rw [the_eq (p := fun g => x.val = cells g) hx fun g' h => cells_inj _ _ (h.symm.trans hx)]
  have hx : (Std.Array.from (cells g) (by simp [cells]) : Std.Array Bool 32#usize).val = cells g := Array.from_val ..
  refine the_eq ⟨β, _, _, _, rfl, part E T β k, hx, key _ hx, words_hold _⟩ ?_
  rintro ct ⟨b, a, x, y, e, ha, hx', hy, h⟩
  obtain rfl : β = b := Option.some.inj e
  obtain rfl := ha.unique (part E T β k)
  obtain rfl := ok_inj hy (key x hx')
  exact h.unique (words_hold _)
theorem right {κ : _root_.Graupel.Keys} (alike : E.Alike) (h : E.Right κ) : (copy E).Right κ where
  nonce α k p := by
    rw [eval_eq, passes_iff] at p
    rw [eval_eq, nonce_eq]; exact h.nonce α k p
  test α k c i p good := by
    rw [eval_eq, passes_iff] at p
    have same : (copy E).Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    simp only [same.value, same.reject, eval_eq, value_eq E _ _ _ _ good, reject_eq]
    simpa only [alike.value, alike.reject] using h.test α k c i p good
  product := (show (copy E).Alike from ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩).products κ
end Joint

theorem deploysCorrect : DeploysCorrect := by
  obtain ⟨E, -, alike, passes, correct⟩ := _root_.Graupel.Evaluator.witnesses.2.1
  refine ⟨deploymentOf (Joint.circuit E) id reading (Joint.returns E) 2 3 (by decide), rfl, rfl, hashOf_standard _ _ _, rfl, fun _ h => if_pos h,
    ⟨_, _, _, _, HEq.rfl⟩, le_trans (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (Joint.right E alike r)) correct, fun T => ?_, ?_⟩
  · obtain ⟨α, h⟩ := passes T
    exact ⟨α, show (Joint.copy E).passes ((Joint.copy E).eval T α) by rwa [Joint.eval_eq, Joint.passes_iff]⟩
  · rintro (_ | β) hp
    · obtain ⟨b, y, e, -⟩ := hp; cases e
    · show hashOf (Joint.circuit E) id reading (.block (some β)) = _
      simp only [hashOf, Hash.hashInput]
      refine (Refine.GraupelFhe.the_eq ⟨β, _, rfl, fun _ => rfl, rfl⟩ ?_).trans ?_
      · rintro d ⟨b, y, e, h, rfl⟩
        cases e
        exact congrArg dig (Refine.GraupelFhe.ok_inj (h ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩) rfl)
      · show dig _ = Rust.fix 64 (Fips204.Keccak.sha3 64 (nonceBytes ((Joint.copy E).ctNonce (some β))))
        rw [Joint.nonce_eq]
        exact Rust.fixed_arr 64#usize (Rust.fix 64 (Fips204.Keccak.sha3 64 (nonceBytes (E.ctNonce β))))
end Refine.Graupel.Witness
