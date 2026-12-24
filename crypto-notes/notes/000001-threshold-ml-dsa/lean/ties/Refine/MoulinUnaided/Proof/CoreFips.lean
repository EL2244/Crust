import Refine.MoulinUnaided.Statement.Online
import Refine.MoulinUnaided.Proof.Picked
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Proof.SigBytes
import Refine.MoulinCore.Proof.Fips.Sign
import Refine.MoulinCore.Proof.Pick.Join
import Refine.MoulinCore.Proof.Pick.Table
import Refine.MoulinCore.Proof.Statistic.Cells
import Refine.MoulinCore.Proof.Statistic.Factors
import Refine.MoulinUnaided.Proof.Roots
import Refine.MoulinUnaided.Proof.CoreExpand
/-! # The calls of the online steps into moulin-core's signing layer, in the readings of the statement -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_core Finset

/-- The value holds the transform of c. -/
def ChallengeIs (ch : fips.Challenge) (c : Poly) : Prop :=
  Below q ch.val fun i : Fin 256 => ∑ u, (c u : Fq) * root i ^ u.val
/-- The factor of v on slot k of u. -/
def onCross (c : Poly) (k : Fin 256) : Fp := -12 * (256 : Fp)⁻¹ * slot (fun i => (c i : Fp)) k.rev
/-- The factors that statistic::factors gives, for the slots d of the loaded key. -/
def slotFactor (ρ : Row) (c : Poly) (d : Fin 2816 → Fp) (n : Fin 3201) : Fp :=
  if h : n.val < 2816 then
    onCross c ⟨n % 256, by omega⟩ * (if n.val < 1280 then ρ.g₁ else ρ.g₂ : ℕ) * d ⟨256 * (n / 256) + (255 - n % 256), by omega⟩
  else if h : n.val < 3072 then onCross c ⟨n - 2816, by omega⟩
  else if h : n.val < 3200 then (-12 * c.mul c.conj ⟨n - 3072, by omega⟩ * (if n.val = 3072 then 1 else 2) : ℤ) else 1

/-! ## The readings here and in Refine.MoulinCore -/
theorem root_eq (i : Fin 256) : Shared.Games.Rust.Ntt.root i = root i := by
  have : ∀ i : Fin 256, Shared.Games.Rust.Ntt.brv i = Fips204.bitRev8 i := by decide +kernel
  rw [Shared.Games.Rust.Ntt.root, root, this]
theorem div_pair {n m : ℕ} (j : Fin n) (k : Fin m) : (finProdFinEquiv (j, k)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k))
theorem mod_pair {n m : ℕ} (j : Fin n) (k : Fin m) : (finProdFinEquiv (j, k)).modNat = k :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, k))
theorem matrix_iff {m rho A} : MatrixIs m rho A ↔ Refine.Moulin.MatrixIs m rho A := by
  have e : (flat (flat fun r c (i : Fin 256) => ∑ u, A r c u * root i ^ u.val)) = Refine.Moulin.Fips.nttVec (Refine.Moulin.Fips.flat A) :=
    funext fun c => by
      simp only [flat, Refine.Moulin.Fips.nttVec, Shared.Games.Rust.Ntt.ntt_form, Shared.Games.Rust.Ntt.elt, Refine.Moulin.Fips.flat, div_pair, mod_pair, root_eq]
  rw [MatrixIs, e]; rfl
theorem challenge_iff {ch c} : ChallengeIs ch c ↔ Refine.Moulin.Fips.ChallengeIs ch c := by
  have e : (fun i : Fin 256 => ∑ u, (c u : Fq) * root i ^ u.val) = Shared.Games.Rust.Ntt.ntt fun k => (c k : Fq) :=
    funext fun c => by simp only [Shared.Games.Rust.Ntt.ntt_form, root_eq]
  rw [ChallengeIs, e]; rfl
/-- The row of a size, with the fields that the statistic and the pick read. -/
def rowOf (k : Size) : Moulin.Proof.Row := ⟨k.row.g₁, k.row.g₂, 0, 0, 0, 0, k.row.lo, k.row.hi, 122, (0, 0), (0, 0)⟩
theorem bound_ok {α β} {x : Result α} {f : α → Result β} {b} (h : (x >>= f) = ok b) : ∃ a, f a = ok b := by
  cases x with
  | ret a => exact ⟨a, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h
theorem row_is {p k} (h : ParamsAre p k) : Refine.Moulin.Gate.RowIs p (rowOf k) := by
  cases k
  · unfold ParamsAre params.FIPS_SMALL at h
    obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  · unfold ParamsAre params.FIPS_LARGE at h
    obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h; obtain ⟨_, h⟩ := bound_ok h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
/-- The coefficients whose slots are d. -/
def unslot (d : Fin 2816 → Fp) (n : ℕ) : Fp :=
  coefficients (fun k : Fin 256 => Moulin.Engine.nth d (256 * (n / 256) + k)) (.ofNat 256 n)
theorem slot_unslot (d : Fin 2816 → Fp) (b k : ℕ) (h : 256 * b + k % 256 < 2816) :
    MoulinMajority.slot (unslot d) b k = d ⟨256 * b + k % 256, h⟩ := by
  have : (fun i : Fin 256 => unslot d (256 * b + i)) = coefficients fun k : Fin 256 => Moulin.Engine.nth d (256 * b + k) := funext fun i => by
    have := i.2
    rw [unslot, show (256 * b + i.val) / 256 = b by omega]
    exact congrArg _ (Fin.ext (by simp))
  rw [MoulinMajority.slot, this]
  refine (congrFun (slot_coefficients _) _).trans ?_
  rw [Moulin.Engine.nth, dif_pos (by exact h)]; rfl
theorem cross_eq (c : Poly) (k : Fin 256) : Refine.Moulin.Gate.onCross c k = onCross c k := by
  have := k.2
  rw [Refine.Moulin.Gate.onCross, onCross, MoulinMajority.slot, show Fin.ofNat 256 (255 - k.val) = k.rev from Fin.ext (by simp; omega)]
  congr 2
  exact funext fun i => by rw [Moulin.Engine.nth, dif_pos (by omega)]; simp
theorem factor_eq (k : Size) (c : Poly) (d : Fin 2816 → Fp) (n : Fin 3201) :
    Refine.Moulin.Gate.factor (rowOf k) c (unslot d) n = slotFactor k.row c d n := by
  have hn := n.2
  rw [Refine.Moulin.Gate.factor, slotFactor]
  by_cases h1 : n.val < 2816
  · rw [if_pos h1, dif_pos h1, ← cross_eq, slot_unslot _ _ _ (by omega), MoulinMajority.scaleOf]
    have e : (⟨256 * (n.val / 256) + (255 - n.val % 256) % 256, by omega⟩ : Fin 2816) =
      ⟨256 * (n.val / 256) + (255 - n.val % 256), by omega⟩ := Fin.ext (by simp only; omega)
    rw [e]
    by_cases h2 : n.val < 1280
    · rw [if_pos (by omega), if_pos h2]; rfl
    · rw [if_neg (by omega), if_neg h2]; rfl
  rw [if_neg h1, dif_neg h1]
  by_cases h2 : n.val < 3072
  · rw [if_pos h2, dif_pos h2]; exact cross_eq c ⟨n - 2816, by omega⟩
  rw [if_neg h2, dif_neg h2]
  by_cases h3 : n.val < 3200
  · rw [if_pos h3, dif_pos h3, Refine.Moulin.Gate.onGram, Moulin.Engine.nth, dif_pos (by omega), mul_right_comm]
    by_cases h4 : n.val = 3072
    · rw [if_pos (by omega), if_pos h4]; rfl
    · rw [if_neg (by omega), if_neg h4]; rfl
  rw [if_neg h3, dif_neg h3]
theorem ball_same : Common.sampleInBall = sampleInBall := by
  first
  | with_reducible rfl
  | refine funext fun o => funext fun k => ?_
    unfold Common.sampleInBall sampleInBall
    exact congrArg (fun f => (List.foldl f (fun _ : ℕ => (0 : ℤ), 207) ((List.ofFn o).drop 8)).1 k)
      (funext fun ⟨c, i⟩ => funext fun j => rfl)
section Verifier
variable (H : Bytes → Out) (rho : Rho) (A : Mat) (t1 : Vec 6 (Fin 1024)) (ct : Bytes) (x : Vec 5 Fq)
theorem use_same : Common.useHint = useHint := rfl
theorem near_eq : Refine.Moulin.Fips.nearOf H ⟨rho, A, t1⟩ ct x = recomputed ⟨rho, A, t1⟩ (sampleInBall (H ct)) x := by
  unfold Refine.Moulin.Fips.nearOf recomputed scaleUp; rw [ball_same] <;> rfl
theorem hinted_eq (v) : Refine.Moulin.Fips.hintedSig H ⟨rho, A, t1⟩ ct x v =
    ⟨ct, x, hintsFor ⟨rho, A, t1⟩ (sampleInBall (H ct)) x v⟩ :=
  congrArg (Common.Sig.mk _ _) (funext fun i => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hintsFor, decide_eq_true_iff, near_eq, use_same, highBits_form])
theorem accepts_iff (mu h) : Refine.Moulin.Fips.Accepts H ⟨rho, A, t1⟩ mu ⟨ct, x, h⟩ ↔ size (centred x) < 524288 - 196 ∧
    ct = take 48 (H (mu ++ w1Encode fun i => useHint (h i)
      ((A.app x - scale (sampleInBall (H ct)) fun i => ((t1 i).val * 2 ^ 13 : Fq)) i))) := by
  unfold Refine.Moulin.Fips.Accepts
  dsimp only
  rw [near_eq, use_same]; rfl
theorem sig_encode_eq (h) (z : size (centred x) < 524288) (w : #{i | h i = true} ≤ 55) :
    Refine.Moulin.sigEncode ⟨ct, x, h⟩ = sigBytes ⟨ct, x, h⟩ := by
  rewrite [Refine.Moulin.sigEncode, sigBytes, Standard.polys, Standard.polys]; with_reducible rfl
end Verifier
theorem rot_unit (g : ZMod 512) (j : Fin 5) (i : Fin (5 * 256)) : rot g (unitAt j) i =
    if i.divNat = j then (if g.val = i.modNat then 1 else if g.val = i.modNat + 256 then -1 else 0 : ℤ) else 0 := by
  rw [rot, scale, ringMul, sum_eq_single 0]
  · rw [if_pos (Fin.zero_le _), sub_zero, unitAt]
    by_cases h : i.divNat = j
    · rw [if_pos h, if_pos (show finProdFinEquiv (i.divNat, (0 : Fin 256)) = finProdFinEquiv (j, 0) by rw [h]), mul_one]
    · rw [if_neg fun e => h (congrArg Prod.fst (finProdFinEquiv.injective e)), if_neg h, mul_zero, Int.cast_zero]
  · intro e _ he; simp [unitAt, he]
  · simp
theorem offset_eq (k : Fin 8192) : Refine.Moulin.Steer.shiftInt k = centred (offsetVec k) := by
  have e : offsetVec k = modq (Refine.Moulin.Steer.shiftInt k) := funext fun p => by
    have := k.isLt
    have := p.isLt
    have a : p.divNat.val = p.val / 256 := rfl
    have b : p.modNat.val = p.val % 256 := rfl
    have c : (0 : Fin 5).val = 0 := rfl
    have d : (1 : Fin 5).val = 1 := rfl
    rw [offsetVec, Pi.add_apply, rot_unit, rot_unit, ZMod.val_natCast, ZMod.val_natCast, modq, Refine.Moulin.Steer.shiftInt]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp
  rw [e]
  refine funext fun p => ?_
  rw [centred, modq, Refine.Moulin.Steer.shiftInt]
  split_ifs <;> decide

variable [X : moulin_unaided.Ext]
theorem phase_spec {w : U32} {x : Fq} (h : Word w x) :
    lift.phase w ⦃ r => r.val = (2 ^ 15 * x.val + q) / (2 * q) % 2 ^ 14 ⦄ :=
  spec_mono (Refine.Moulin.Steer.phase_spec h) fun _ e => e.trans (ZMod.val_natCast _ _)
theorem times_spec {m rho A} (hm : MatrixIs m rho A) {v : Slice U32} {x : Vec 5 Fq} (hv : Below q v.val x) :
    fips.Matrix.times m v ⦃ r => Below q r.val (A.app x) ⦄ := Refine.Moulin.Fips.times_spec (matrix_iff.1 hm) hv
theorem challenge_of {a : Array I64 256#usize} {c : Poly} (h : IntsAre a.val c) :
    fips.Challenge.of a ⦃ r => ChallengeIs r c ⦄ := spec_mono (Refine.Moulin.Fips.of_spec h) fun _ => challenge_iff.2
theorem challenge_times {n ch c} (h : ChallengeIs ch c) {v : Slice U32} {x : Vec n Fq} (hv : Below q v.val x) :
    fips.Challenge.times ch v ⦃ r => Below q r.val (scale c x) ⦄ :=
  Refine.Moulin.Fips.challenge_times_spec (challenge_iff.1 h) hv
theorem admitted_spec {p k} (h : ParamsAre p k) {v : U64} {x : Fp} (hv : Word v x) :
    statistic.admitted p v ⦃ a => ∀ j < 120, (a.val[j]! = true ↔ Admitted k.row x j) ⦄ :=
  Refine.Moulin.Gate.admitted_spec (row_is h) hv
theorem factors_spec {p k} (h : ParamsAre p k) {c cc : Array I64 256#usize} {y : Poly} (hc : IntsAre c.val y)
    (small : ∀ i, |y i| ≤ 1) (hcc : IntsAre cc.val (y.mul y.conj)) {s : Slice U64} {d : Fin 2816 → Fp}
    (hd : Below P s.val d) : statistic.factors p c cc s ⦃ v => Below P v.val (slotFactor k.row y d) ⦄ := by
  have e : (fun n : Fin 2816 => MoulinMajority.slot (unslot d) (n / 256) (n % 256)) = d := funext fun n => by
    have := n.2
    rw [slot_unslot _ _ _ (by omega)]; exact congrArg _ (Fin.ext (by simp only; omega))
  refine spec_mono (Refine.Moulin.Gate.factors_spec (d := unslot d) (row_is h) hc small hcc (e.symm ▸ hd)) fun v hv => ?_
  rw [← funext (factor_eq k y d)]; exact hv
theorem offset_spec {p : pick.Pick} {k : Fin 8192} (h : p.offset.val = k.val) :
    pick.Pick.impl.offset p ⦃ o => IntsAre o.val (centred (offsetVec k)) ⦄ :=
  offset_eq k ▸ Refine.Moulin.Steer.shift_spec p k h
theorem Reads.eq {H} (h : Reads H) : H = X.toMoulinMPC.H := funext fun y => funext (h y)
theorem pick_spec {H} (hH : Reads H) {m rho A t} (hm : MatrixIs m rho A) (ht : pick.OffsetTable.new m = ok t)
    {margin : I32} (hn : margin.val = 122) (mu : Array U8 64#usize) {x : Slice U16} {w : Digits}
    (hx : Below (2 ^ 14) x.val w) :
    pick.pick t margin mu x ⦃ o => ∃ y, Gives H (Moulin.pick call A (bytes mu.val) w) y ∧
      Option.Rel (fun r y => PickIs r A w y) o y ⦄ := by
  obtain ⟨t', e, tab⟩ := spec_imp_exists (Refine.Moulin.Steer.new_spec (matrix_iff.1 hm))
  obtain rfl : t' = t := Result.ok_injective (e.symm.trans ht)
  obtain rfl := hH.eq
  refine spec_mono (Refine.Moulin.Steer.steer_spec (r := rowOf .small) tab rfl hn mu x (Refine.Moulin.Steer.phased_of_below hx))
    fun o ho => ⟨_, gives_pick .., ?_⟩
  have moved : Moulin.Proof.moved = offsetBy := rfl
  have scored : Moulin.Proof.score (rowOf .small) = score := rfl
  have least : Moulin.Proof.least (rowOf .small) A w = ranked A w := funext fun j => by
    unfold Moulin.Proof.least ranked; rw [moved, scored]
  have points : Moulin.Proof.points (rowOf .small) A (bytes mu.val) w = hashPoint A (bytes mu.val) w := funext fun j => by
    unfold Moulin.Proof.points hashPoint; rw [moved, least]; rfl
  have filter : Moulin.Proof.Filter = Moulin.Filter := rfl
  have first : Moulin.Proof.first = firstPassing := funext fun c => by unfold Moulin.Proof.first firstPassing; rw [filter]
  have ball := ball_same
  have cut : Common.take = take := rfl
  unfold Refine.Moulin.Steer.steerOf Refine.Moulin.Steer.chalAt Refine.Moulin.Steer.tildeAt at ho
  rw [points, least, first, ball, cut] at ho
  generalize firstPassing _ = j at ho ⊢
  cases j <;> cases ho
  · exact .none
  · exact .some ‹_›
theorem expand_spec {rho A} (h : Expands rho A) : fips.Matrix.expand (arr 32#usize rho) ⦃ m => MatrixIs m rho A ⦄ :=
  expand_gives h
theorem key_new {m} {pk : PK} (hm : MatrixIs m pk.rho pk.A) {v : alloc.vec.Vec U32} {t : Vec 6 Fq} (hv : Below q v.val t)
    (ht : high t = pk.t1) : fips.PublicKey.new m v ⦃ k => KeyIs k pk ⦄ := by
  obtain ⟨rho, A, t1⟩ := pk
  obtain rfl : high t = t1 := ht
  exact spec_mono (Refine.Moulin.Fips.new_spec (matrix_iff.1 hm) hv) fun k h => ⟨matrix_iff.2 h.1, h.2.2, t, h.2.1, rfl⟩
theorem mu_spec {H} (hH : Reads H) {k pk} (hk : KeyIs k pk) (s : Slice U8) :
    fips.PublicKey.mu k s ⦃ r => Gives H (digest call pk (bytes s.val)) (bytes r.val) ⦄ := by
  obtain rfl := hH.eq
  obtain ⟨rho, A, t1⟩ := pk
  obtain ⟨hm, hb, T, hT, rfl⟩ := hk
  refine spec_mono (Refine.Moulin.Fips.mu_spec ⟨matrix_iff.1 hm, hT, hb⟩ s) fun r hr => ?_
  rw [hr]
  exact (Gives.call _).bind ((Gives.call _).bind (.pure _))
/-- The signature with the hints that w₁ asks for, if the stock verifier accepts it. -/
theorem signature_spec {H} (hH : Reads H) {k pk} (hk : KeyIs k pk) {msg} {mu : Array U8 64#usize}
    (hmu : Gives H (digest call pk msg) (bytes mu.val)) (ct : Array U8 48#usize)
    {z w1 : Slice I64} {x : Vec 5 Fq} {v : Vec 6 (ZMod 16)} (hz : IntsAre z.val (centred x))
    (hw : IntsAre w1.val fun i => (v i).val) :
    fips.PublicKey.signature k mu ct z w1 ⦃ r =>
      let σ : Sig := ⟨bytes ct.val, x, hintsFor pk (sampleInBall (H (bytes ct.val))) x v⟩
      ∃ ok, Gives H (accepts call 55 pk msg σ) ok ∧
        r.map (fun b => bytes b.val) = open Classical in if ok then some (sigBytes σ) else none ⦄ := by
  obtain rfl := hH.eq
  obtain ⟨rho, A, t1⟩ := pk
  obtain ⟨hm, hb, T, hT, rfl⟩ := hk
  have back : modq (centred x) = x := funext fun i => ZMod.coe_valMinAbs _
  have near (i) : |centred x i| ≤ 4190208 := by
    have := ZMod.natAbs_valMinAbs_le (x i)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  refine spec_mono (Refine.Moulin.Fips.signature_spec ⟨matrix_iff.1 hm, hT, hb⟩ mu ct hz near hw) fun r hr => ?_
  intro σ
  have re : Gives X.toMoulinMPC.H (recompute call ⟨rho, A, high T⟩ msg σ) _ := hmu.bind ((Gives.call _).bind (.pure _))
  have ve : Gives X.toMoulinMPC.H (verify call ⟨rho, A, high T⟩ msg σ) _ := re.bind ((Gives.call _).bind (.pure _))
  refine ⟨_, ve.bind (.pure _), ?_⟩
  rw [show Common.modq (centred x) = x from back] at hr
  rw [show Common.high T = high T from rfl, hinted_eq] at hr
  dsimp only at hr
  simp only [accepts_iff] at hr
  rw [hr]
  simp only [σ, weight]
  generalize hintsFor _ _ _ _ = h
  split_ifs with c1 c2 c2
  · exact congrArg some (sig_encode_eq _ _ _ (c1.2.1.trans (by norm_num)) c2.2)
  · exact absurd ⟨c1.2, by convert c1.1⟩ c2
  · exact absurd ⟨by convert c2.2, c2.1⟩ c1
  · rfl
end Refine.MoulinUnaided
