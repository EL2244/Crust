import Refine.RimeOpen.Witness.Keys
import Refine.RimeOpen.Proof.ModelSign
import Refine.RimeOpen.Proof.JudgeModel
/-! # A session of the open form in the model, at toy functions

Each attempt has a pick. Each signer responds at the first live attempt, and abstains or excuses itself at the others. -/
noncomputable section
namespace Rime.Tie.OpenTie.Witness
attribute [local instance] plainForm
open Classical Common Finset Rime.Encoding Rime.Open
open Rime.Tie.Witness (stream challenge ball_stream choose_some challenge_passes)
attribute [local irreducible] keyCheck gaussianSample cells choose Wide.intt floorOn
variable {ℓ : Line} {a b : Place → ℤ} {r x : ℤ} {h w v : ℕ} (toy : Toy ℓ a b r x h w v)

theorem matrix_zero (rho) : (oracles toy).matrix rho = 0 := by
  funext r s k
  have : Wide.rej (Stream.cut (fun _ => 0) 0 1344) = 0 := funext fun k => by
    simp only [Wide.rej_form]
    cases (Wide.taken _)[k.val]? <;> simp [Wide.triple, Wide.byte, Stream.cut]
  show Wide.intt (Wide.rej (Stream.cut (fun _ => 0) 0 1344)) k = 0
  rw [this]; simp [Wide.intt_form]
theorem ball (y : Out) : sampleInBall (hashAt (oracles toy) (take 48 y)) = challenge := by
  show sampleInBall (Stream.cut (if (take 48 y).length = 104 then fun _ => (take 48 y).getD 72 0 else stream) 0 256) = _
  rw [if_neg (by rw [length_take48]; decide)]; exact ball_stream
theorem steered (A t mu W) : ∃ j, steerAt (hashAt (oracles toy)) A t ℓ.hidden mu W =
    some (pickOf (hashAt (oracles toy)) mu ((cells A ℓ.hidden W).w1 j)) := by
  obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (choose_some ℓ.hidden t (cells A ℓ.hidden W))
  exact ⟨j, by simp only [steerAt, chosen, ball, e, Option.map_some]⟩
variable {g : Group (G (fns ℓ) (caps toy))} (hA : g.A = 0) (hI : g.img = 0) (y : Held (G (fns ℓ) (caps toy))) (k : Token ℓ ((fns ℓ).world (caps toy)))
theorem picked (S c sd m) : ∃ p, pickAt (oracles toy) g S c sd m = some p ∧ p.c = challenge :=
  let ⟨_, e⟩ := steered toy g.A g.key c.mu (sumAt (oracles toy) g S c sd m); ⟨_, e, by rw [pickOf, ball]⟩
theorem nonce_of (i : Fin ℓ.n) (S z) : nonceOf (W := (fns ℓ).world (caps toy)) (placeOf ℓ i S) z =
    some (fun _ => a (placeOf ℓ i S), fun _ => b (placeOf ℓ i S)) := (toy.spot _).nonce
theorem drawn (j) : (valuesAt (oracles toy) g y k).nonce j = some (fun _ => a (placeOf ℓ y.i k.S.1), fun _ => b (placeOf ℓ y.i k.S.1)) :=
  nonce_of toy ..
theorem blurred : ∃ d, (valuesAt (oracles toy) g y k).dv = some d ∧ ∀ j, dither d j = x :=
  let ⟨_, _, e, s⟩ := toy.blur; ⟨_, e, fun _ => s⟩
/-- The high part of each nonce. -/
def top (h : ℕ) : High := fun _ => .ofNat 1024 h
include toy hA in
theorem high_of (i : Fin ℓ.n) (S) : encodeHigh (Common.image g.A (fun _ => a (placeOf ℓ i S), fun _ => b (placeOf ℓ i S))) = top h :=
    funext fun p => by
  have (a b : ℤ) : Common.image g.A (fun _ => a, fun _ => b) p = (b : Fq) := by simp [Common.image, hA, Mat.app, ringMul, modq]
  rw [encodeHigh, this, placeOf, (toy.spot _).high]; rfl
include hA in
theorem high_at (j) : (valuesAt (oracles toy) g y k).high g.A j = top h := by rw [Values.high, drawn]; exact high_of toy hA ..
include toy in
theorem unwrap_top : unwrap ((top h).wrap : Wrap ℓ.t) = some (top h) := by
  have e (i) : (((top h).wrap : Wrap ℓ.t) i).val = h := by
    simp only [High.wrap, top, Fin.val_ofNat, Nat.mod_eq_of_lt toy.high.1]; exact ZMod.val_cast_of_lt toy.high.2
  simp only [unwrap, e, toy.high.1, implies_true, if_true]; rfl
include toy hA hI in
theorem residue (i S) (c : Challenge) (a : ℤ) : centred (g.A.app (modq fun _ => a) - scale c (rowImage g i S) - decodeHigh (top h)) = fun _ => r := by
  have : rowImage g i S = 0 := by simp [rowImage, hI]
  funext p
  rw [this, hA]
  refine Eq.trans ?_ toy.res
  simp [centred, Mat.app, scale, ringMul, decodeHigh, top, Nat.mod_eq_of_lt toy.high.1]
variable (hy : ∀ S, shareOf y.E y.i S = 0) (c : Content ℓ) (hc : c.pick = 0)
variable (g) in
/-- The coin that the session fixes, and the outcome of attempt m. -/
def coinAt (m : Fin ℓ.K) : ℕ :=
  Rime.le (xor ((valuesAt (oracles toy) g y k).cell (live ℓ.K c.pick m)).2.2 (hs (oracles toy) (.floor c.ct y.i (live ℓ.K c.pick m))))
variable (g) in
def outAt (m : Fin ℓ.K) : Outcome := if m.val = 0 then .answer fun _ => a (placeOf ℓ y.i k.S.1) else
  if coinAt toy g y k c m < (placeOf ℓ y.i k.S.1).Phi then .mark else .excuse ((valuesAt (oracles toy) g y k).seed (live ℓ.K c.pick m)).2
include hA hI hy hc in
theorem result {p : Fin ℓ.K → Option Pick} {m z} (e : p m = some z) : resultAt (oracles toy) g y k.S c (valuesAt (oracles toy) g y k) p m =
    (outAt toy g y k c m, if m.val = 0 then (fun _ => r : Vec 6 ℤ) else 0) := by
  have z0 {n : ℕ} (c : Challenge) : scale c (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
  obtain ⟨d, ed, hd⟩ := blurred toy (g := g) y k
  have lt := (live ℓ.K 0 m).isLt
  have few := toy.few
  have coin : Rime.le ((fns ℓ).F.use y.rootKey (.coins (valuesAt (oracles toy) g y k).tau) (.ofNat _ (live ℓ.K c.pick m))) =
      if m.val = 0 then 0 else 2 ^ 64 - 1 := by
    rw [hc]
    show Rime.le (fun _ : Fin 8 => if 5 = 5 ∧ (live ℓ.K 0 m).val % 160 = 4 then (0 : Fin 256) else 255) = _
    simp only [Nat.mod_eq_of_lt (show (live ℓ.K 0 m).val < 160 by omega), true_and, toy.first]; split <;> decide +kernel
  simp only [resultAt, e, Option.elim_some, coin, outcome, hy, drawn, ed, Option.getD_some, hd, floorRule, cross, energy, Prod.fst_zero,
    Prod.snd_zero, z0, dot, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, high_at toy hA, residue toy hA hI, outAt]
  have sp : Spot ℓ (placeOf ℓ y.i k.S.1) (a (placeOf ℓ y.i k.S.1)) (b (placeOf ℓ y.i k.S.1)) r x h := toy.spot _
  by_cases m0 : m.val = 0
  · simp only [m0, if_true, sp.yes, sp.short]
  · simp only [m0, if_false, sp.no]
    by_cases u : coinAt toy g y k c m < (placeOf ℓ y.i k.S.1).Phi
    · rw [if_pos u, if_pos (by exact u)]
    · rw [if_neg u, if_neg (by exact u)]
theorem only_first {K : ℕ} {α : Type} (hK : 0 < K) (f : Fin K → Option α) (z : α) (e : ∀ m, f m = if m.val = 0 then some z else none) :
    (List.finRange K).filterMap f = [z] := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  rw [List.finRange_succ, List.filterMap_cons, e, if_pos (by rfl)]
  exact congrArg _ (List.filterMap_eq_nil_iff.2 fun m hm => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm; rw [e, if_neg (by simp)])
include hA hI hy hc in
/-- Sign passes all its tests. -/
theorem signs (sd sig) (op : Opens (oracles toy) g k.S c sd) (vs : ∀ j, (g.vs j).isSome) :
    (step (oracles toy) g y () (.sign k.u sd sig) (ofToken k (some c))).1 = some (outAt toy g y k c) := by
  have pk := picked toy (g := g) k.S c sd
  choose p ep cp using pk
  have sums : sumTest (placeOf ℓ y.i k.S.1) (answersAt (oracles toy) g y k.S c (valuesAt (oracles toy) g y k)
      (pickAt (oracles toy) g k.S c sd) ℓ.K) = true := by
    rw [answersAt, List.take_of_length_le (by simp), only_first toy.few.1 _ (challenge, fun _ => a (placeOf ℓ y.i k.S.1), fun _ => r) fun m => ?_]
    · exact (toy.spot _).sums
    rw [result toy hA hI y k hy c hc (ep m), ep, outAt]
    split
    · rw [← cp m]; rfl
    · split <;> rfl
  rw [step_sign, if_pos ⟨op, fun j _ => (Option.isSome_iff_exists.1 (vs j)).imp fun _ e => ⟨e, rfl⟩, ⟨⟨0, toy.few.1⟩, by rw [ep]; rfl⟩, sums⟩]
  exact congrArg some (funext fun m => by rw [result toy hA hI y k hy c hc (ep m)])

/-! ## The judge's tests -/
variable (g) in
/-- The padded high parts that Commit sends. -/
def padded (j : Index ℓ) : Wrap ℓ.t := ((valuesAt (oracles toy) g y k).high g.A j).wrap + (valuesAt (oracles toy) g y k).pad j
include hA in
theorem less_pad (j) : lessPad (oracles toy) g y.i k.S (padded toy g y k) (valuesAt (oracles toy) g y k).sd j = (top h).wrap := by
  rw [lessPad, padded, high_at toy hA]; exact add_sub_cancel_right ..
include hA in
theorem reveal_ok (tau ct) (vs : (g.vs y.i).isSome) (four : (audited ℓ.K 0).length = 4) : let u := valuesAt (oracles toy) g y k
    RevealOk (oracles toy) g y.i k.S tau u.cm (padded toy g y k) (digests u.cell) 0 ct (u.sd, (audited ℓ.K 0).map fun j => (u.seed j).1, 0) := by
  intro u
  refine ⟨by rw [List.length_map, four], rfl, fun j => by rw [less_pad toy hA, unwrap_top toy]; rfl,
    (Option.isSome_iff_exists.1 vs).imp fun _ e => ⟨e, rfl⟩, fun p hp => ?_⟩
  rw [zip_map] at hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨rfl, _, nonce_of toy .., by rw [high_of toy hA, less_pad toy hA]⟩
include hA hI in
theorem sign_ok {p : Fin ℓ.K → Option Pick} (hp : ∀ m, ∃ z, p m = some z ∧ z.c = challenge) : let u := valuesAt (oracles toy) g y k
    SignOk (oracles toy) g y.i k.S (digests u.cell) c.ct c.pick (lessPad (oracles toy) g y.i k.S (padded toy g y k) u.sd) p (outAt toy g y k c) := by
  intro u
  choose z ez cz using hp
  have res (m j) (a : ℤ) : resOf g y.i k.S (lessPad (oracles toy) g y.i k.S (padded toy g y k) u.sd j) (z m) (fun _ => a) = fun _ => r := by
    rw [resOf, less_pad toy hA, unwrap_top toy]; exact residue toy hA hI ..
  refine ⟨fun m => ?_, ?_⟩
  · rw [ez, outAt]; split
    · rw [AttemptOk, res]; exact (toy.spot _).short
    · split
      · trivial
      · rename_i n; exact ⟨rfl, not_lt.1 n⟩
  · rw [only_first toy.few.1 _ (challenge, fun _ => a (placeOf ℓ y.i k.S.1), fun _ => r) fun m => ?_]
    · exact (toy.spot _).sums
    rw [ez, outAt]; split
    · rw [answerAt, res, cz]
    · split <;> rfl

/-! ## The signature -/
include toy in
theorem cells_zero (j : Fin 8) : ∃ near : List (Fin (6 * 256)), near.length ≤ 3 ∧ ∀ p,
    (cells 0 ℓ.hidden fun _ => (w : Fq)).w1 j p = 0 ∨ p ∈ near ∧ (cells 0 ℓ.hidden fun _ => (w : Fq)).w1 j p = 15 := by
  have e (κ p) : Steer.cellV (phases 0 fun _ => (w : Fq)) κ p = v := by
    have t (e p) : turn (fun _ => 0) e p = 0 := by simp [turn]
    have p0 : phase (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [phase]; decide +kernel
    simp only [Steer.cellV, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, p0, t, add_zero]
    exact toy.cell
  have := toy.low
  rw [Steer.cells_eq 0 _ _ (fun _ => 0) (fun _ => 8 * ((v : ℤ) - 2048)) (fun p => by rw [e]; omega) fun p => by rw [e]; omega]
  refine ⟨nearest fun _ => 8 * ((v : ℤ) - 2048), List.length_take_le .., fun p => ?_⟩
  simp only [flip]
  split
  · rename_i h
    obtain ⟨e, -, he⟩ := h
    exact .inr ⟨List.mem_of_getElem? he, by rw [if_neg (by omega)]; decide⟩
  · exact .inl (by simp)
include toy in
theorem combines (j : Fin 8) (ct c s) (z : ℤ) (hz : z.natAbs < 500000) : (combine 0 0 ((cells 0 ℓ.hidden fun _ => (w : Fq)).w1 j) ct c
    (modq (fun _ => z) + shiftOf s)).isSome := by
  have size (y : ℤ) (hy : y.natAbs ≤ 1) : ((z : Fq) + y).valMinAbs.natAbs ≤ 500000 :=
    (ZMod.natAbs_min_of_le_div_two q _ (z + y) (by rw [ZMod.coe_valMinAbs]; push_cast; rfl) (ZMod.natAbs_valMinAbs_le _)).trans
      ((Int.natAbs_add_le ..).trans (by omega))
  have small (y : Fq) (hy : y = 0 ∨ y = 1 ∨ y = -1) : ((z : Fq) + y).valMinAbs.natAbs ≤ 500000 := by
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, u.natAbs ≤ 1 ∧ (u : Fq) = y := by
      rcases hy with rfl | rfl | rfl
      exacts [⟨0, zero_le_one, Int.cast_zero⟩, ⟨1, le_rfl, Int.cast_one⟩, ⟨-1, le_rfl, by rw [Int.cast_neg, Int.cast_one]⟩]
    exact size u hu
  obtain ⟨near, l, h⟩ := cells_zero toy j
  generalize (cells 0 ℓ.hidden fun _ => (w : Fq)).w1 j = u at h
  have r : (Mat.app 0 (modq (fun _ => z) + shiftOf s) - scale c fun i => ((high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := by
    have : (fun i => ((high (0 : Vec 6 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by
      show (((Fin.ofNat 1024 ((((0 : Fq).val : ℤ) - modpm (0 : Fq).val 8192) / 8192).toNat).val : ℕ) * 2 ^ 13 : Fq) = 0
      decide +kernel
    rw [this]; funext i; simp [Mat.app, scale, ringMul]
  have u0 : useHint false 0 = 0 := by decide +kernel
  have u1 : useHint true 0 = 15 := by decide +kernel
  simp only [combine, r, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, u0]
  rw [if_pos]; · rfl
  refine ⟨lt_of_le_of_lt (Finset.sup_le (a := 500000) fun p _ => small _ ?_) (by decide), fun p => ?_, ?_⟩
  · simp only [shiftOf]; split_ifs <;> simp
  · obtain e | ⟨-, e⟩ := h p <;> rw [e]
    · simpa using u0
    · rw [decide_eq_true (by decide)]; exact u1
  · refine (card_le_card (t := near.toFinset) fun p hp => ?_).trans ((List.toFinset_card_le _).trans (by omega))
    obtain e | ⟨e, -⟩ := h p
    · simp [e] at hp
    · exact List.mem_toFinset.2 e
open Fips204 (ml65) in
/-- FIPS 204's Verify accepts what Combine gives on a pick, where ExpandA ends within the bound of mldsa. -/
theorem verified {φ : Fns} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) (g : Group (G φ κ)) (hA : g.A = O.matrix g.rho) (ctx msg : Bytes)
    (hc : ctx.length < 256) (full : (Fips204.expandA ml65 (xof O) Refine.Mldsa.used g.rho.bytes).isSome) (W j z)
    (ad : admissible (pickOf (hashAt O) (muAt O g ctx msg) ((cells g.A ℓ.hidden W).w1 j)).c) :
    let p := pickOf (hashAt O) (muAt O g ctx msg) ((cells g.A ℓ.hidden W).w1 j)
    (combine g.A g.key ((cells g.A ℓ.hidden W).w1 j) p.ctilde p.c (z + shiftOf (cells g.A ℓ.hidden W).shift)).isSome →
      (signatureAt O g (muAt O g ctx msg) ctx msg W p z).isSome := by
  intro p some'
  have out : hashAt O = (xof O).out := funext fun y => funext fun i => by show O.shake256 y (0 + i) = _; rw [Nat.zero_add]; rfl
  have mu : muAt O g ctx msg = (xof O).h ((xof O).h g.pk.encode 64 ++ format ctx msg) 64 := by
    simp only [muAt, out, Fips204.take_out _ (show 64 ≤ 256 by decide)]
  have e1 : p.ctilde = take 48 ((xof O).out (muAt O g ctx msg ++ w1Encode ((cells g.A ℓ.hidden W).w1 j))) := by rw [← out]; rfl
  have e2 : p.c = sampleInBall ((xof O).out p.ctilde) := by rw [e1, ← out]; simp only [p, pickOf]
  have e3 : p.point = muAt O g ctx msg ++ w1Encode ((cells g.A ℓ.hidden W).w1 j) := rfl
  change admissible p.c = true at ad
  clear_value p
  unfold signatureAt
  generalize cells g.A ℓ.hidden W = C at *
  obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true e3⟩ :
    ((List.finRange 8).find? fun j => decide (p.point = muAt O g ctx msg ++ w1Encode (C.w1 j))).isSome)
  have := List.find?_some e
  rw [decide_eq_true_eq] at this
  dsimp only
  rw [e, Option.bind_some, w1Encode_injective (List.append_cancel_left (this.symm.trans e3))]
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 full
  obtain ⟨c, e, ec⟩ := Combine.ball_in (xof O) p.ctilde (e2 ▸ ad)
  have rho : (Fips204.pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
    rw [← Fips204.rho_toPK g.pk.length_encode B, Combine.toPK_encode g.pk ((Combine.matrix_out O _ hB).trans hA.symm)]; rfl
  have on := Combine.on_combine g.pk g.key rfl ((Combine.matrix_out O _ hB).trans hA.symm) c p.ctilde (z + shiftOf C.shift) (C.w1 j)
  rw [ec, ← e2] at on
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 some'
  rw [show g.pk.A = g.A from rfl, hs, Option.map_some] at on
  rw [hs, Option.map_some]
  have := Fips204.assembleSound ml65 (.inr (.inl rfl)) (xof O) Refine.Mldsa.used g.pk.encode (muAt O g ctx msg) _ (polys (z + shiftOf C.shift))
    (polys fun i => ((C.w1 j i).val : ℤ)) _ g.pk.length_encode (by rw [Combine.w1Encode_polys, e1]; exact Fips204.take_out (m := 48) _ (by omega))
    ((Combine.assemble_on (rho ▸ hB) e).trans on)
  refine Option.isSome_iff_exists.2 ⟨_, Option.filter_some_pos (decide_eq_true ?_)⟩
  rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, show Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++
    ctx ++ msg = format ctx msg by simp [Fips204.integerToBytes, format], ← mu, this]; rfl
include hA hI in
/-- The sum of t responses at an attempt that opens to w gives a signature. -/
theorem signature {p} (e : steerAt (hashAt (oracles toy)) g.A g.key ℓ.hidden (muAt (oracles toy) g [] []) (fun _ => (w : Fq)) = some p)
    (z : ℤ) (hz : z.natAbs < 500000) :
    (signatureAt (oracles toy) g (muAt (oracles toy) g [] []) [] [] (fun _ => (w : Fq)) p (modq fun _ => z)).isSome := by
  have ex : (Fips204.expandA Fips204.ml65 (xof (oracles toy)) Refine.Mldsa.used g.rho.bytes).isSome := by
    have : ∀ y, Fips204.rejNTTPoly (xof (oracles toy)) Refine.Mldsa.used y = some (.replicate _ 0) := fun y => by
      show Fips204.first256 ((List.range 336).filterMap fun _ => Fips204.coeffFromThreeBytes 0 0 0) = _
      decide +kernel
    simp [Fips204.expandA, Fips204.every, this]
  have key : g.key = 0 := sum_eq_zero fun C _ => congrFun hI C
  obtain ⟨j, e'⟩ := steered toy g.A g.key (muAt (oracles toy) g [] []) fun _ => (w : Fq)
  obtain rfl := Option.some.inj (e'.symm.trans e)
  refine verified _ g (hA.trans (matrix_zero toy _).symm) [] [] (by decide) ex _ j _ (by rw [pickOf, ball]; exact challenge_passes) ?_
  rw [key, hA]; exact combines toy _ _ _ _ z hz
include toy in
/-- The responses of at most five signers sum to a short constant. -/
theorem summed (S : Finset (Fin ℓ.n)) (f : Fin ℓ.n → Fin ℓ.n) (S' : Finset (Fin ℓ.n)) : ∃ z : ℤ, z.natAbs < 500000 ∧
    ∑ j ∈ S, modq (n := 5) (fun _ => a (placeOf ℓ (f j) S')) = modq fun _ => z := by
  refine ⟨∑ j ∈ S, a (placeOf ℓ (f j) S'), ?_, funext fun _ => by simp [modq]⟩
  have := (Int.natAbs_sum_le S _).trans (sum_le_card_nsmul S (fun j => (a (placeOf ℓ (f j) S')).natAbs) 99999 fun j _ =>
    Nat.le_of_lt_succ (toy.spot _).size)
  have c := (card_le_univ S).trans ((Fintype.card_fin _).le.trans toy.small.2)
  rw [smul_eq_mul] at this; omega
include hA in
/-- The padded high parts of the signers, less their pads, open to w. -/
theorem opened (S : SignerSet (G (fns ℓ) (caps toy))) (y : Fin ℓ.n → Held (G (fns ℓ) (caps toy))) (k : Fin ℓ.n → Token ℓ ((fns ℓ).world (caps toy))) (m) :
    dec ℓ.t (∑ j ∈ S.1, padded toy g (y j) (k j) m - ∑ j ∈ S.1, (valuesAt (oracles toy) g (y j) (k j)).pad m) = fun _ => (w : Fq) := by
  simp only [padded, high_at toy hA, sum_add_distrib, add_sub_cancel_right, sum_const, show S.1.card = ℓ.t from S.2]
  funext p
  refine Eq.trans ?_ toy.opened
  simp only [dec, Pi.smul_apply, High.wrap, top, Fin.val_ofNat, Nat.mod_eq_of_lt toy.high.1]
end Rime.Tie.OpenTie.Witness
