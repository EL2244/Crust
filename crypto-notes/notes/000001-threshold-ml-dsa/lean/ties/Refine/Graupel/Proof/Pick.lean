import Refine.Graupel.Proof.Wire
import Refine.Graupel.Proof.Rank
import Refine.Mldsa.Proof.Ntt
import Graupel.Proof.Literals.Cosine
/-! # The public key, and the choice of the challenge -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting)
@[step] theorem decode_spec (x : Str 1952#usize) (h : bytes x.val = C.p.table.pk.encode) :
    @fips.PublicKey.decode C.X x ⦃ k => C.HoldsKey k ⦄ :=
  decode_holds C x h
@[step] theorem mu_spec (k : fips.PublicKey) (x : Slice U8) (hk : C.HoldsKey k) (h : x.length + 64 ≤ Usize.max) :
    @fips.PublicKey.mu C.X k x ⦃ μ =>
      bytes μ.val = take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ bytes x.val))) ⦄ :=
  mu_holds C k x hk h
@[step] theorem times_a_spec (k : fips.PublicKey) (y : Slice U64) (v : Vec 5 Fq) (hk : C.HoldsKey k)
    (hy : nats y.val = vals v) : fips.PublicKey.times_a k y ⦃ w => nats w.val.val = vals (C.p.table.A.app v) ⦄ :=
  times_a_holds C k y v hk hy
@[step] theorem round_w_spec (w : U64) (h : w.val < q) :
    pick.round_w w ⦃ r => r.val = (2 ^ 15 * w.val + q) / (2 * q) % 2 ^ 14 ⦄ :=
  Picking.round_w_holds w h
@[step] theorem offsets_new_spec (k : fips.PublicKey) (hk : C.HoldsKey k) : pick.Offsets.new k ⦃ o => C.HoldsOffsets o ⦄ :=
  Picking.offsets_new_holds C k hk
@[step] theorem autocorrelation_spec (c : Array I64 256#usize) (γ : Challenge) (hc : IntsAre c.val γ) (h : ∀ i, |γ i| ≤ 1) :
    pick.autocorrelation c ⦃ e => IntsAre e.val (autocorrelation γ) ⦄ :=
  spec_mono (autocorrelation_holds c γ hc h) fun _ h => h.1
theorem sampleInBall_small (o : Out) (i : Fin 256) : |sampleInBall o i| ≤ 1 :=
  ball_small o i
@[step] theorem admissible_spec (c : Array I64 256#usize) (o : Out) (hc : IntsAre c.val (sampleInBall o)) :
    pick.admissible c ⦃ b => (b ↔ GoodChallenge (sampleInBall o)) ⦄ :=
  admissible_holds c o hc
/-- The low 14 bits of each word count. -/
@[step] theorem pick_spec (offsets : pick.Offsets) (μ : Str 64#usize) (w : Slice U16) (w' : Rounded)
    (ho : C.HoldsOffsets offsets) (hw : (nats w.val).map (· % 2 ^ 14) = vals w') :
    @pick.pick C.X offsets μ w ⦃ r => match r, chosen C.O C.p.table.A (bytes μ.val) w' with
      | some x, some j => C.HoldsPick x (bytes μ.val) w' j
      | none, none => True
      | _, _ => False ⦄ :=
  Picking.pick_holds C offsets μ w w' ho hw
@[step] theorem shift_spec (x : pick.Pick) (k : Fin 8192) (h : x.offset.val = k.val) :
    pick.Pick.shift x ⦃ y => IntsAre y.val (shift k) ⦄ :=
  Picking.shift_holds x k h
end Refine.Graupel
