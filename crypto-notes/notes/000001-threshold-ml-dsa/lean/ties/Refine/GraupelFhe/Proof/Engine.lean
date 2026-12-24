import Refine.GraupelFhe.Statement.Engine
import Refine.GraupelFhe.Proof.Onto
import Refine.GraupelFhe.Proof.Lock
import Refine.GraupelFhe.Proof.Nonce
import Rust.Graupel.Funs.Assembled
/-! # The evaluator that a circuit defines -/
noncomputable section
namespace Refine.GraupelFhe
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.Graupel Result

theorem the_eq {α : Type} {d x : α} {p : α → Prop} (hx : p x) (hu : ∀ y, p y → y = x) : the d p = x := by
  rw [the, dif_pos ⟨x, hx⟩]; exact hu _ (Exists.choose_spec _)

theorem nats_inj {ty : UScalarTy} {a b : Slice (UScalar ty)} (h : nats a.val = nats b.val) : a = b :=
  (Slice.eq_iff a b).2 (List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h)
theorem ints_inj {N : Usize} {a b : Array I64 N} {x : Fin N.val → ℤ} (ha : IntsAre a.val x) (hb : IntsAre b.val x) : a = b :=
  (Array.eq_iff a b).2 (List.map_injective_iff.2 (fun _ _ e => IScalar.eq_of_val_eq e) (ha.trans hb.symm))
theorem HoldsCiphertext.unique {c : graupel_fhe.opening.Ciphertext} {x y : Ciphertext} (hx : HoldsCiphertext c x)
    (hy : HoldsCiphertext c y) : x = y := Prod.ext (hx.1.unique hy.1) (hx.2.unique hy.2)
theorem InRange.holds {c : graupel_fhe.opening.Ciphertext} (h : InRange c) : ∃ x, HoldsCiphertext c x :=
  let ⟨x, hx⟩ := exists_slots h.1; let ⟨y, hy⟩ := exists_slots h.2; ⟨(x, y), hx, hy⟩

theorem ok_inj {α : Type} {r : Result α} {a b : α} (ha : r = ok a) (hb : r = ok b) : a = b := by
  simpa using ha.symm.trans hb

variable {C Blk Att : Type} (J : assembled.Circuit C Blk Att) (c : Table → C) (σ : Reading)

variable {J c} in
theorem After.unique {T β k b b'} (h : After J c T β k b) (h' : After J c T β k b') : b = b' := by
  induction k generalizing b b' with
  | zero => exact h.trans h'.symm
  | succ k ih =>
    obtain ⟨x, a, n, e1, e2, e3⟩ := h
    obtain ⟨x', a', n', f1, f2, f3⟩ := h'
    obtain rfl := ih e2 f2
    obtain rfl : n = n' := UScalar.eq_of_val_eq (e1.trans f1.symm)
    exact congrArg Prod.snd (ok_inj e3 f3)
variable {J c} in
theorem PartOf.unique {T β k a a'} (h : PartOf J c T β k a) (h' : PartOf J c T β k a') : a = a' := by
  obtain ⟨x, b, n, e1, e2, e3⟩ := h
  obtain ⟨x', b', n', f1, f2, f3⟩ := h'
  obtain rfl := e2.unique f2
  obtain rfl : n = n' := UScalar.eq_of_val_eq (e1.trans f1.symm)
  exact congrArg Prod.fst (ok_inj e3 f3)

theorem floor_near (k m : ℕ) (x : ZQ) :
    |((⌊(2 : ℝ) ^ k * (m * (x.val / Q))⌋ : ℤ) : ℝ) - 2 ^ k * (m * (x.val / Q + (0 : ℤ)))| ≤ 2 := by
  have h1 := Int.floor_le ((2 : ℝ) ^ k * (m * (x.val / Q)))
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * (m * (x.val / Q)))
  rw [Int.cast_zero, add_zero, abs_le]
  constructor <;> linarith

theorem near : Near := fun k m x => by
  unfold scaledOf
  split_ifs with h
  · obtain ⟨d, rfl, h⟩ := h
    exact centre_near d m h x
  · exact ⟨0, floor_near k m x⟩

def law (R : Returns J c σ) (H : HashInput (evaluator J c σ near) → Digest) (hH : ∀ β, H (.block β) = digestOf J c β) (T : Table)
    (e : assembled.Assembled C) (hc : e.circuit = c T) (hn : IsReader e.reader) (hl : IsLock e.lock T) (hr : IsRing e.ring) :
    Law (assembled.Assembled.Insts.GraupelEngineEngine J) e (evaluator J c σ near) σ H T where
  Holds b β k := ∃ b0, β = some b0 ∧ R.Taken b0 0 ∧ After J c T b0 k b ∧ R.Taken b k
  Part a β k := ∃ b0, β = some b0 ∧ PartOf J c T b0 k a ∧ R.Part a
  evaluate v α hv := by
    obtain ⟨b, e1, hb⟩ := spec_imp_exists (R.evaluate T v α hv)
    show J.evaluate e.circuit v ⦃ _ ⦄
    rw [hc, e1, spec_ok]
    refine ⟨b, the_eq ⟨v, b, hv, e1, rfl⟩ ?_, hb, rfl, hb⟩
    rintro _ ⟨v', b', hv', e2, rfl⟩
    obtain rfl := nats_inj (hv.trans hv'.symm)
    rw [ok_inj e1 e2]
  bounds := by
    rintro b _ ⟨b0, rfl, h0, rfl, -⟩
    obtain ⟨y, hy⟩ := R.bounds b h0
    show J.bounds e.circuit b ⦃ _ ⦄
    rw [hc, hy, spec_ok]
    refine ⟨fun h => ⟨b, y, rfl, hy, h⟩, ?_⟩
    rintro ⟨b', y', e1, hy', h⟩
    obtain rfl := Option.some.inj e1
    rwa [ok_inj (hy T) (hy' T)]
  digest := by
    rintro b _ ⟨b0, rfl, h0, rfl, -⟩
    obtain ⟨y, hy⟩ := R.digest b h0
    show J.digest e.circuit b ⦃ _ ⦄
    rw [hc, hy, spec_ok]
    refine ((hH (some b)).trans (the_eq ⟨b, y, rfl, hy, rfl⟩ ?_)).symm
    rintro _ ⟨b', y', e1, hy', rfl⟩
    obtain rfl := Option.some.inj e1
    rw [ok_inj (hy T) (hy' T)]
  nonce_shares := by
    rintro b _ share x first ⟨b0, rfl, h0, rfl, -⟩ hx
    obtain ⟨v, h1, hv⟩ := R.nonces b h0
    obtain ⟨ct, hct⟩ := exists_nonces h1
    have e1 : (evaluator J c σ near).ctNonce (some b) = ct := the_eq ⟨b, v, rfl, hv, hct⟩ (by
      rintro ct' ⟨b', v', e1, hv', h⟩
      obtain rfl := Option.some.inj e1
      obtain rfl := ok_inj (hv T) (hv' T)
      exact h.unique hct)
    show assembled.Assembled.Insts.GraupelEngineEngine.nonce_shares J e b share first ⦃ _ ⦄
    unfold assembled.Assembled.Insts.GraupelEngineEngine.nonce_shares
    rw [hc, hv, bind_tc_ok, e1]
    step with NonceReader.shares_spec e.reader v share first ct x hn hct hx as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine spec_mono (Ring.residue_fractions_spec hr _ _ _ (by rw [deref_val, hw]; exact hz)) fun out h => ⟨h.1, fun k hk => ?_⟩
    rw [h.2 k hk, nonceAt]
    rw [show (Fin.ofNat (5 * 256 + 6 * 256) k) = Fin.ofNat _ (k % 2816) from Fin.ext (by simp)]
  attempt := by
    rintro b _ n k hk ⟨b0, rfl, h0, h1, h2⟩
    obtain ⟨⟨a, b'⟩, e1, h3, h4⟩ := spec_imp_exists (R.attempt T b n (by omega) (hk ▸ h2))
    show J.attempt e.circuit b n ⦃ _ ⦄
    rw [hc, e1, spec_ok]
    exact ⟨⟨b0, rfl, ⟨b, b', n, hk, h1, e1⟩, h3⟩, b0, rfl, h0, ⟨b, a, n, hk, h1, e1⟩, hk ▸ h4⟩
  statistic := by
    rintro a _ k x w γ ⟨b0, rfl, h1, h2⟩ hγ hx hw
    obtain ⟨y, e1, hy⟩ := spec_imp_exists (R.statistic T a x w γ h2 hγ hx hw)
    obtain ⟨z, hz⟩ := hy.holds
    have e2 : (evaluator J c σ near).ctValue T (some b0) k γ = (z.1 + offset, z.2) :=
      the_eq ⟨b0, a, x, w, y, z, rfl, h1, hx, hw, e1, hz, rfl⟩ (by
        rintro _ ⟨b', a', x', w', y', z', e3, h1', hx', hw', e1', hz', rfl⟩
        obtain rfl := Option.some.inj e3
        obtain rfl := h1.unique h1'
        obtain rfl := ints_inj (N := 256#usize) hx hx'
        obtain rfl := ints_inj (N := 128#usize) hw hw'
        obtain rfl := ok_inj e1 e1'
        rw [hz.unique hz'])
    have p4 : gate.P4 ⦃ r => r.val = P4 ⦄ := by
      unfold gate.P4 gate.P; step*
      show _ = 769 ^ 4
      omega
    show assembled.Assembled.Insts.GraupelEngineEngine.statistic J e a x w ⦃ _ ⦄
    unfold assembled.Assembled.Insts.GraupelEngineEngine.statistic
    rw [hc, e1, bind_tc_ok, e2]
    have m1 : graupel_fhe.generator.MASK_OFFSET.val = 349665143377 := by simp [graupel_fhe.generator.MASK_OFFSET]
    have m2 : gate.EXPONENTIAL_OFFSET.val = 7661000000 := by simp [gate.EXPONENTIAL_OFFSET]
    step as ⟨i, hi⟩
    step with p4 as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with p4 as ⟨i3, h3⟩
    refine spec_mono (Ring.add_constant_spec hr y i2 i3 z.1 (by rw [h3]; norm_num) (by rw [h3]; decide +kernel) hz.1) fun out h => ?_
    rw [h3, h2, h1, hi, m1, m2] at h
    exact ⟨h.1, h.2 ▸ hz.2⟩
  reject_bit := by
    rintro a _ k x g ⟨b0, rfl, h1, h2⟩ hx
    obtain ⟨y, e1, hy⟩ := spec_imp_exists (R.reject_bit T a x h2)
    obtain ⟨z, hz⟩ := hy.holds
    show J.reject_bit e.circuit a x ⦃ _ ⦄
    rw [hc, e1, spec_ok]
    have e2 : (evaluator J c σ near).ctReject T (some b0) k g = z := the_eq ⟨b0, a, x, y, rfl, h1, hx, e1, hz⟩ (by
      rintro z' ⟨b', a', x', y', e3, h1', hx', e1', hz'⟩
      obtain rfl := Option.some.inj e3
      obtain rfl := h1.unique h1'
      obtain rfl : x = x' := (Array.eq_iff _ _).2 (hx.trans hx'.symm)
      obtain rfl := ok_inj e1 e1'
      exact hz'.unique hz)
    exact e2 ▸ hz
  alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  lock_products x y δ ρ first hx hy :=
    spec_mono (Lock.products_spec e.lock T x y first δ ρ hl hx hy) fun z h j c hc => by
      obtain ⟨c', e1, h1, -⟩ := h j
      obtain rfl := Option.some.inj (e1.symm.trans hc)
      exact h1
  scaled d m x h := if_pos ⟨d, rfl, h⟩

theorem assembles : Assembles := fun J c σ R => ⟨near, fun H hH T l hl => by
  unfold assembled.Assembled.new
  obtain ⟨n, e1, -⟩ := spec_imp_exists NonceReader.new_spec
  obtain ⟨r, e2, hr⟩ := spec_imp_exists Ring.new_spec
  rw [e1, bind_tc_ok, e2, bind_tc_ok, spec_ok]
  exact ⟨law J c σ R H hH T _ rfl e1 hl hr⟩⟩

end Refine.GraupelFhe
