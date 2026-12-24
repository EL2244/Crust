import Refine.Nilas.Witness.SignsParts
import Refine.Nilas.Proof.Game.Back
import Refine.RangeKeys.Proof.Honest.Published
import Nilas.Witness.NetworkParts
/-! # A run on the translated calls that ends in a signature

Two parties with threshold two make a published key: the first draws its secret and the second draws 0. One nonce cancels the shift
of the steering, so that w₁ is 0 and z is c s₁. The identity keys have the lengths of ML-DSA-87 and bind nothing. -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Result Common Rust nilas Refine.Nilas.Witness Classical

open Refine.RangeKeys.Honest (Published)
def streamOf (D : Code.Fresh) (i : ℕ) : Fin 256 := (List.ofFn D).getD i 0
def streams (ρ : Bytes) (D : Code.Fresh) (l x : Bytes) : ℕ → Fin 256 :=
  if l = label "nilas/rho" then (ρ.getD · 0)
  else if l = label "nilas/draw-share" then (if x.head? = some 1 then streamOf D else plain)
  else if l = label "nilas/draw-nonce" then (if x.head? = some 1 then marked else plain) else 0
def oraclesAt (ρ : Bytes) (D : Code.Fresh) : Oracles := { realOracles ρ with
  g := streams ρ D
  sign := fun _ _ _ _ => some (.replicate 4627 0)
  verify := fun s pk m σ => s ≠ 0 ∨ Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk m σ = some true }
theorem seed_at {ρ : Bytes} (h : ρ.length = 32) (D) : List.ofFn (aOf (oraclesAt ρ D)).1 = ρ := by
  have e : (oraclesAt ρ D).g (label "nilas/rho") (List.ofFn (oraclesAt ρ D).domain) = (ρ.getD · 0) := by
    rw [show (oraclesAt ρ D).g = streams ρ D from rfl, streams, if_pos rfl]
  have : (aOf (oraclesAt ρ D)).1 = fix 32 ρ := by rw [aOf, e]; exact fix_ofFn (n := 32) _
  rw [this, ofFn_fix 32 ρ h]
theorem verify_at (ρ D s pk m σ) : (oraclesAt ρ D).verify s pk m σ = true ↔
    s ≠ 0 ∨ Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk m σ = some true := decide_eq_true_iff
variable (K : Published) (D : Code.Fresh)
def oracles : Oracles := oraclesAt (List.ofFn K.a.1) D
theorem real65 : Real65 (oracles K D) := ⟨fun _ _ => rfl, realA (List.ofFn K.a.1), by
  obtain ⟨A, hA, -⟩ := K.expands
  rw [ExpandsA, oracles, seed_at List.length_ofFn, show Fips204.expandA _ _ _ _ = _ from hA]; rfl, fun _ _ _ => by rw [oracles, verify_at]; simp⟩
theorem a_eq : aOf (oracles K D) = K.a := by
  have e : (aOf (oracles K D)).1 = K.a.1 := List.ofFn_injective (seed_at List.length_ofFn D)
  obtain ⟨A, hA, eA⟩ := K.expands
  refine Prod.ext e (Eq.trans ?_ eA.symm)
  funext r c k
  exact (real65 K D).2.1 _ A (by rw [show fix 32 _ = K.a.1 from e]; exact hA) r c k
theorem g_eq : (oracles K D).g = streams (List.ofFn K.a.1) D := rfl
theorem runs : Runs (calls (oracles K D)) (oracles K D) := by
  have big := max_ge
  exact calls_run _ ⟨nofun, fun _ _ _ _ σ c => by rw [← Option.some.inj c, List.length_replicate]; omega⟩
def keyAt (i : ℕ) : Bytes := .replicate 2592 (pick 0 1 i)
def listBytes : Bytes := encodeList 87 ⟨2, 2, 0, [keyAt 1, keyAt 2]⟩
theorem list_facts : listBytes.length = 5195 ∧ ListGood listBytes ∧ listOf listBytes = (⟨2, 2, 0, [keyAt 1, keyAt 2]⟩, 87) := by
  obtain ⟨l, wf, e⟩ := listOf_encode (L := ⟨2, 2, 0, [keyAt 1, keyAt 2]⟩) (.inr rfl) ⟨le_rfl, le_rfl, by decide, by decide, rfl⟩
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rw [keyAt, List.length_replicate] <;> rfl
  exact ⟨l, ⟨wf, by rw [listBytes, e]; exact two_keys 2591⟩, e⟩
def twoList : Slice U8 := .from (unbytes listBytes) (by have := max_ge; rw [unbytes_length, list_facts.1]; omega)
theorem list_keys (i : ℕ) (h : i = 1 ∨ i = 2) : (listOf listBytes).1.key i = some (keyAt i) := by
  rw [list_facts.2.2]
  obtain rfl | rfl := h <;> rfl
def none8 : Slice U8 := .from [] (by simp)
def inputs : Inputs where
  id i := ⟨.MlDsa87, vecOf (keyAt i.val), vecOf []⟩
  seed i := arr 64#usize fun _ => byte i
  lasting _ := arr 64#usize 0
  fresh i := arr 64#usize fun _ => byte i
  rnd _ := arr 32#usize 0
  S := pairSet
  salt := arr 32#usize 0
  salt' := arr 32#usize 0
  τ := plainTerms
  ctx := none8
  M := none8
theorem honest : Honest (oracles K D) listBytes inputs := by
  have big := max_ge
  have e : nats inputs.S.val = [1, 2] := pairSet_val
  refine ⟨list_facts.2.1, by rw [← nats_length, e, list_facts.2.2]; rfl, by rw [e, list_facts.2.2]; exact ⟨by simp, both ⟨le_rfl, one_le_two⟩ ⟨one_le_two, le_rfl⟩⟩,
    by rw [show terms inputs.τ = _ from terms_plain]; exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩, by show none8.val.length ≤ _; simp [none8],
    by
      show none8.val.length + none8.val.length + _ ≤ _
      simp only [none8, Slice.from_val, List.length_nil]; omega, fun i hi => ⟨by rw [list_facts.2.2]; rfl, ?_, fun m rnd σ h => ?_⟩⟩
  · rw [list_keys _ (by simpa [e] using mem_nats hi)]
    rw [show (inputs.id i).public = vecOf (keyAt i.val) by unfold inputs; dsimp only,
      vecOf_bytes (by rw [keyAt, List.length_replicate]; omega)]
  · rw [← Option.some.inj h]
    exact ⟨List.length_replicate .., (verify_at ..).2 (.inl (by decide : (87 : ℕ) ≠ 0))⟩

theorem first_weight {w : Std.Array I32 6#usize} {l : List ℤ} (h : inUse w = 1 :: l) : weights w 0 = 1 ∧ 0 < used (weights w) := by
  have one : weights w 0 = 1 := by
    obtain ⟨a, r, e⟩ := List.exists_cons_of_length_pos (l := w.val) (by simp)
    rw [inUse, e, List.map_cons, List.takeWhile_cons] at h
    split at h
    · simpa [weights, e] using (List.cons.inj h).1
    · cases h
  exact ⟨one, by simp [used, List.ofFn_succ, List.takeWhile_cons, one]⟩
/-! ## Bytes that give a secret with values up to 4 -/
def wordOf (v : ℤ) : Fin 16 → Fin 256 := fun i =>
  .ofNat 256 ((2 * ShortLived.Draw.thresholds.getD v.natAbs 0 + if v < 0 then 1 else 0) / 256 ^ i.val)
theorem word_gives : ∀ v ∈ [-4, -3, -2, -1, 0, 1, 2, 3, 4], ShortLived.Draw.signed (ShortLived.Draw.num (wordOf v)) = v := by
  decide +kernel
theorem four_value (ws : List ℕ) {v : ℤ} (hv : v.natAbs ≤ 4) : v ∈ (ShortLived.Draw.value (1 :: ws)).support := by
  have b (x : ℤ) (h : x.natAbs ≤ 4) : x ∈ ShortLived.Draw.base.support := (PMF.mem_support_map_iff ..).2
    ⟨wordOf x, PMF.mem_support_uniformOfFintype _, word_gives x (by simp only [List.mem_cons, List.not_mem_nil]; omega)⟩
  suffices h : ∀ p : PMF ℤ, v ∈ p.support →
      v ∈ (ws.foldl (fun p (w : ℕ) => do let x ← p; let a ← ShortLived.Draw.base; pure (x + w * a)) p).support from
    h _ ((PMF.mem_support_bind_iff ..).2 ⟨0, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_bind_iff ..).2
      ⟨v, b v hv, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
  induction ws with
  | nil => exact fun _ h => h
  | cons w ws ih =>
    exact fun p h => ih _ ((PMF.mem_support_bind_iff ..).2 ⟨v, h, (PMF.mem_support_bind_iff ..).2
      ⟨0, b 0 (by simp), (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
/-- The setting at threshold two, of which only the row is read. -/
def two : Code.Setting := ⟨2, ShortLived.rows[0], ⟨fun _ => pure none, fun _ _ _ => pure none, fun _ _ _ => pure True⟩, .MlDsa87⟩
theorem some_bytes {w} (hw : RowIs w ShortLived.rows[0]) : ∃ D, two.shareFrom D = (K.s, 0) := by
  have e : ∀ n l (v : Fin n → ℤ), size v ≤ 4 → v ∈ (each n fun _ => ShortLived.Draw.value (1 :: l)).support := fun n l v h => by
    rw [PMF.mem_support_iff, each_apply]
    exact Finset.prod_ne_zero_iff.2 fun i _ => four_value l (size_le_iff.1 h i)
  have : (K.s, (0 : Seed)) ∈ ((unif Code.Fresh).map two.shareFrom).support := by
    rw [Code.shareFrom_law (Y := two) rfl hw]
    exact (PMF.mem_support_bind_iff ..).2 ⟨K.s, (PMF.mem_support_bind_iff ..).2 ⟨_, e _ _ _ K.short.1,
      (PMF.mem_support_bind_iff ..).2 ⟨_, e _ _ _ K.short.2, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩,
      (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩⟩
  obtain ⟨D, -, h⟩ := (PMF.mem_support_map_iff ..).1 this
  exact ⟨D, h⟩
variable (grp : list.Group)
theorem share_stream (i : U8) (y : Bytes) : (oracles K D).g (label "nilas/draw-share") (bytes (inputs.seed i).val ++ y) =
    if byte i = 1 then streamOf D else plain := by
  rw [g_eq, streams, if_neg (by decide), if_pos rfl, bytes64, show Rust.fixed 64 (inputs.seed i).val = fun _ => byte i from
    fixed_arr 64#usize _, List.ofFn_succ]
  simp
theorem share_two : (shareAt (oracles K D) grp inputs 2).1 = 0 := by
  simp only [shareAt, shareDraw, List.append_assoc, share_stream]
  rw [if_neg (by decide)]
  exact Prod.ext (drawn_zero (fun _ _ => rfl) (by omega)) (drawn_zero (fun _ _ => rfl) le_rfl)
theorem share_one (hr : RowFor grp.row 2) (hD : two.shareFrom D = (K.s, 0)) : (shareAt (oracles K D) grp inputs 1).1 = K.s := by
  refine Eq.trans ?_ ((congrArg Prod.fst (((Code.drawsBack two rfl).2.2 (oracles K D) 0 D _ hr).1 [] 0 0)).trans (congrArg Prod.fst hD))
  have e (x : Bytes) : (Code.drawing (oracles K D) 0 D).g (label "nilas/draw-share") (List.ofFn (0 : Dig) ++ x) =
      streamOf D := by
    unfold Code.drawing streamOf
    dsimp only
    rw [if_pos ⟨.inl rfl, List.prefix_append ..⟩]
  rw [shareAt, shareDraw, shareDraw, List.append_assoc, List.append_assoc, share_stream, if_pos (by decide), List.append_assoc,
    List.append_assoc, e]
theorem nonce_stream (i : U8) (y : Bytes) : (oracles K D).g (label "nilas/draw-nonce") (bytes (inputs.fresh i).val ++ y) =
    if byte i = 1 then marked else plain := by
  rw [g_eq, streams, if_neg (by decide), if_neg (by decide), if_pos rfl, bytes64, show Rust.fixed 64 (inputs.fresh i).val = fun _ => byte i from fixed_arr 64#usize _, List.ofFn_succ]
  simp
theorem nonce_one {l} (h : inUse grp.row.y1 = 1 :: l) (w) (kid : Dig) :
    (nonceAt (oracles K D) grp inputs.toRound w kid 1).1 = (-Nilas.unit 0, 0) := by
  obtain ⟨h0, hu⟩ := first_weight h
  simp only [nonceAt, nonceDraw, List.append_assoc, nonce_stream]
  rw [if_pos (by decide)]
  exact Prod.ext (drawn_marked h0 hu (by omega)) (drawn_zero (fun j _ => if_neg (by omega)) le_rfl)
theorem nonce_two (w) (kid : Dig) : (nonceAt (oracles K D) grp inputs.toRound w kid 2).1 = 0 := by
  simp only [nonceAt, nonceDraw, List.append_assoc, nonce_stream]
  rw [if_neg (by decide)]
  exact Prod.ext (drawn_zero (fun _ _ => rfl) (by omega)) (drawn_zero (fun _ _ => rfl) le_rfl)

theorem turns (set b kid) : ans (oracles K D) set b (.turn kid) = 0 := by
  rw [ans, g_eq, streams, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  funext j; simp [words]
theorem sum_two {R : Type} [CommRing R] (a b : Vec 6 R) : Nilas.turned 0 [a, b] = a + b := by
  simp [Nilas.turned, Nilas.turn, List.zipIdx, rot_zero]
/-- A short first share, no turns, and the nonce -1 in the first place give a quiet session with w₁ = 0. -/
theorem quiet_key {A : Mat} {q : Nilas.Asked 9} {s y : ℕ → Common.Pair} {bits : ℕ} (hb : 9 ≤ bits) {o} (hc : q.c = sampleInBall o)
    (hg : q.g = 0) (s1 : size (s 1).1 ≤ 4 ∧ size (s 1).2 ≤ 4) (s2 : s 2 = 0) (y1 : y 1 = (-Nilas.unit 0, 0)) (y2 : y 2 = 0)
    (ho : q.opened = [1, 2].map fun i => ShortLived.enc 9 (image A (y i)))
    (hκ : q.kappa = ShortLived.pick 46818 A (ShortLived.dec (Nilas.turned q.g q.opened)))
    (hw : q.w1 = ShortLived.steered 46818 A (ShortLived.dec (Nilas.turned q.g q.opened))) (ball : q.w1 = 0 → FullBall q.ct) :
    Quiet A 0 [1, 2] q s y bits := by
  have z {n : ℕ} (g : ZMod 512) : rot g (0 : Vec n ℤ) = 0 := scale_zero _
  have c0 : Nilas.Network.cancel 0 = (-Nilas.unit 0, 0) := by simp [Nilas.Network.cancel, Nilas.turn, rot_zero]
  have calm := Nilas.Network.quiet (b := 9) (R := 46818) le_rfl (by norm_num) A o 0 0 (i := 1) (S := [2]) (by simp) (by simp) s (by
    simp only [Nilas.Network.Short, Nilas.Network.secret, Nilas.turn, List.zipIdx, List.map, List.sum_cons, List.sum_nil, s2,
      Prod.fst_zero, Prod.snd_zero, z, add_zero, size_rot]
    omega)
  have round := Nilas.rounding 9 0 [image A (y 1), image A (y 2)]
  rw [Quiet, hκ, hw, hc, hg, ho]
  rw [hg, ho] at hw
  simp only [Nilas.noise, Nilas.responses, List.zipIdx, List.map, y1, y2, c0, if_true, OfNat.ofNat_ne_one, if_false] at calm round hw ⊢
  refine ⟨calm.1, calm.2.1, calm.2.2, fun x hx => ?_, ball ?_⟩
  · have p : 2 ^ 8 ≤ 2 ^ (bits - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have u := size_scale_challenge_int o ((size_rot (Nilas.turn 0 0) _).trans_le s1.1)
    have v : size (rot (Nilas.turn 0 0) (-Nilas.unit 0)) ≤ 1 := by rw [size_rot, size_neg_eq]; exact Nilas.Network.size_unit 0
    rcases List.mem_pair.1 hx with rfl | rfl
    · exact ((size_add_le _ _).trans (add_le_add v u)).trans_lt (by omega)
    · simp [Nilas.response, s2, z, scale_zero, size_zero]
  · have i1 : image A (-Nilas.unit 0, 0) = -ShortLived.column A := by
      rw [image, modq_neg, app_neg, Nilas.app_unit, modq_zero, add_zero, Fin.val_zero, Nat.cast_zero, rot_zero]
    rw [i1, image_zero] at round hw
    rw [sum_two (-ShortLived.column A), add_zero, sub_neg_eq_add] at round
    generalize ShortLived.dec _ = W at round hw
    have small : size (centred (W + ShortLived.column A)) ≤ 20000 := by
      have : (Common.q : ℕ) = 8380417 := rfl
      simp only [List.length_cons, List.length_nil, this] at round; omega
    rw [hw, ShortLived.steered, pick_small small, Fin.val_zero, Nat.cast_zero, rot_zero, highBits_small small]
theorem quiet (hr : RowFor grp.row 2) (hD : two.shareFrom D = (K.s, 0)) {P : Nilas.Params} (hb : P.b = grp.row.w_bits.val)
    (hR : P.R = grp.row.radius.val) (set) (k : Nilas.KeyState) (w q) : let r := ans (oracles K D) set P.b (.turn k.kid)
    k.S = nats inputs.S.val →
    k.t = Nilas.turned r (k.S.map fun i => image (aOf (oracles K D)).2 (shareAt (oracles K D) grp inputs i).1) →
    Fixes (oracles K D) P k (Nilas.formatted (bytes inputs.ctx.val) (bytes inputs.M.val))
      (fun i => (nonceAt (oracles K D) grp inputs.toRound w k.kid i).1) q →
    Quiet (aOf (oracles K D)).2 r k.S q (fun i => (shareAt (oracles K D) grp inputs i).1)
      (fun i => (nonceAt (oracles K D) grp inputs.toRound w k.kid i).1) grp.row.z_bits.val := by
  intro r hS ht h
  have one := share_one K D grp hr hD
  obtain ⟨m, hm, ⟨-, -, -, y1, -, b, -, -, R⟩, more⟩ := hr
  obtain rfl : ShortLived.rows[0] = m := Option.some.inj hm
  obtain ⟨T, cap, B, b', R', sh, no⟩ := P
  obtain rfl : b' = 9 := hb.trans b
  obtain rfl : R' = 46818 := hR.trans R
  obtain ⟨hq, ⟨x, hg⟩, hc, ho, hκ, hw⟩ := h
  rw [show r = 0 from turns ..] at ht ⊢
  rw [hS.trans pairSet_val] at ho ht ⊢
  simp only [List.map, one, share_two, image_zero, sum_two, add_zero] at ht
  refine quiet_key ((by decide : ∀ z ∈ furtherTable, 9 ≤ z.2.getD 0 0) _ more) hc ?_ (one ▸ K.short) (share_two ..)
    (nonce_one K D grp y1 w _) (nonce_two K D grp w _) ho hκ hw fun w0 => ?_
  · rw [hg, g_eq, streams, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    funext j; simp [words]
  · have hi : w1Encode 0 = .replicate 768 0 := by
      rw [w1Encode_form, show (fun i => ((0 : Vec 6 (ZMod 16)) i).val) = fun _ => 0 from funext fun _ => ZMod.val_zero, bitPack_zero]
    rw [Hashes, ht, w0, hi, a_eq, take_real (real65 K D).1 _ (by norm_num), take_real (real65 K D).1 _ (by norm_num),
      take_real (real65 K D).1 _ (by norm_num), show Nilas.formatted (bytes inputs.ctx.val) (bytes inputs.M.val) = [0, 0] by
        show Nilas.formatted (bytes none8.val) (bytes none8.val) = _
        simp [none8, Nilas.formatted]] at hq
    rw [hq]; exact K.ball
theorem keyed (hr : RowFor grp.row 2) (hD : two.shareFrom D = (K.s, 0)) : Keyed (oracles K D) grp inputs := fun set kid c => by
  have e : inputs.S.val.map (fun j => image (aOf (oracles K D)).2 (shareDraw (oracles K D) grp.row (bytes (inputs.seed j).val)
      (bytes (inputs.lasting j).val) (Rust.fixed 64 grp.list.hash.val) j.val).1) =
      (nats inputs.S.val).map fun i => image (aOf (oracles K D)).2 (shareAt (oracles K D) grp inputs i).1 := by
    simp only [nats, List.map_map, Function.comp_def, shareAt, up_val]
  rw [e, turns, show nats inputs.S.val = [1, 2] from pairSet_val] at c
  simp only [List.map, share_one K D grp hr hD, share_two, image_zero, sum_two, add_zero, a_eq] at c
  obtain ⟨i, h⟩ := K.far
  have : scaleUp (0 : Vec 6 (Fin 1024)) = 0 := funext fun i => by simp [scaleUp]
  simp [c, this, scale_zero] at h
end Refine.Nilas.Signs

namespace Refine.Nilas
open Signs Witness Rust
/-- A run with the real `H`, ExpandA and Verify passes each call of the crate and ends in a signature that the verifier takes. -/
theorem signsLive : SignsLive := by
  obtain ⟨K⟩ := Refine.RangeKeys.Honest.published
  have e : bytes twoList.val = listBytes := by rw [twoList, Aeneas.Std.Slice.from_val, bytes_unbytes]
  have group (D) := group_of (runs K D) (x := twoList) (e ▸ list_facts.2.1)
  rw [e, list_facts.2.2] at group
  obtain ⟨_, -, ⟨m, hm, row, -⟩, -⟩ := group 0
  obtain rfl : ShortLived.rows[0] = m := Option.some.inj hm
  obtain ⟨D, hD⟩ := some_bytes K row
  obtain ⟨wf, h1, h2, h3, h4, h5, h6⟩ := honest K D
  obtain ⟨grp, eg, hr, hg, c, b⟩ := group D
  rw [list_facts.2.2] at h1 h2 h3 h6
  exact ⟨oracles K D, _, twoList, inputs, runs K D, real65 K D, e ▸ honest K D, grp, eg, played (runs K D) (real65 K D) rfl hg
    (by simpa only [list_facts.2.2] using wf.2) c b h1 h2 h3 h4 h5 h6 (A := True) (fun _ _ h a => ⟨a trivial, h (a trivial)⟩)
    (fun _ _ _ _ _ => rfl) fun _ => quiet K D grp hr hD rfl rfl _, keyed K D grp hr hD⟩
end Refine.Nilas
