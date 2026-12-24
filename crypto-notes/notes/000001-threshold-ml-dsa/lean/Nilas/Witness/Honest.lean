import Nilas.Proof.Correct
import Nilas.Witness.Vouches
import ShortLived.Proof.Ledger
/-! # The claims on correctness join up, and their parts are needed

`honestRun` runs all steps of a key generation and a first session, from the offers to the verifier of the game. Its shares
and nonces are zero, so the noise is zero and no hint is needed, for every matrix and all fixed hash functions. It shows
that the outputs of `HonestKey` and `HonestSession` can meet the premises of `SessionSigns` and `CertificatePasses`.
Two small sessions reach the other ends of `combine`: a long response is named while the other signer is kept, and a
high part that no hint reaches ends it with nobody named (that session is made up, and no step forms it). The controls
show that the shift is needed in the equation, that rounding need not commute with negation for an even modulus, that the
coordinator must test `z`, and that open Reveals alone can fill a budget. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function

theorem turned_zero {S ι : Type} [CommRing S] (g : Fin 128 → ZMod 512) (l : List ι) :
    turned g (l.map fun _ => (0 : Vec 6 S)) = 0 := by
  rw [turned_map]
  exact List.sum_eq_zero fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact scale_zero _
theorem enc_zero (b : ℕ) : enc b 0 = 0 := funext fun i => by
  rw [enc_apply, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add, Nat.div_eq_of_lt (by norm_num), Nat.cast_zero, Pi.zero_apply]
theorem dec_zero (b : ℕ) : ShortLived.dec (0 : Pad b) = 0 := funext fun i => by
  have : 0 < 2 ^ b := by positivity
  rw [dec_apply, Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add, Nat.div_eq_of_lt (by omega), Nat.cast_zero, Pi.zero_apply]
theorem low_zero : low 0 = 0 := funext fun i => by simp [low_form, modpm]

/-- All steps pass, each party answers, and the verifier of the game takes the certificate and the signature. -/
def WholeRun (P : Params) (I : SigScheme Bytes fun _ => Out) (O : Oracles I.PK P.b) (a : Rho × Mat) (Bd : Bounds)
    (L : Committee I.PK) (S : List ℕ) (who : ℕ → ℕ) (op op' : ℕ → Seed) (salt salt' : Salt) (terms : Terms) (ctx M : Bytes)
    (vouch : Bytes → ℕ → I.Sig) : Prop :=
    ∃ (offers : ℕ → Dig × Vec 6 Fq) (cm : ℕ → Dig × Pad P.b) (z : ℕ × ℕ → Vec 5 ℤ) (r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → Run I.PK P.b)
      (o : Opening) (ds ds' : List Dig) (sum : Vec 6 Fq) (sum' : Pad P.b) (k : KeyState) (e : Session P.b) (q : Asked P.b)
      (c : Certificate I.Sig) (σ : Sig),
      (∀ i ∈ S, Gives O (offer P a (who i) L i 0 (op i)) (r₀ i, offers i)) ∧
      Opening.new P O L S (S.map offers) salt terms = .ok (o, S, ds, salt, sum) ∧
      (∀ i ∈ S, Gives O («open» P S ds salt sum terms (r₀ i)) (.ok (op i), r₁ i)) ∧
      o.finish P O L (S.map op) = .ok (k, S.map op) ∧
      (∀ i ∈ S, Gives O (finish P a (S.map op) (r₁ i)) (.ok (k.vouchString O a L), r₂ i)) ∧
      k.certificate P O a L (fun key m σ => Passes O (I.verify key m σ)) (S.map (vouch (k.vouchString O a L))) = .ok c ∧
      (∀ i ∈ S, Gives O (commit P a 0 (op' i) (r₂ i)) (.ok (cm i), r₃ i)) ∧
      k.reveal P O a (S.map cm) salt' ctx M = .ok (e, salt', ds', sum') ∧
      (∀ i ∈ S, Gives O (reveal P a 0 salt' ds' sum' ctx M (r₃ i)) (.ok (op' i), r₄ i)) ∧
      Session.answer P O a k e (S.map op') = .ok (q, S.map op') ∧
      (∀ x ∈ S.zipIdx, Gives O (answer P a 0 (S.map op') (r₄ x.1)) (.ok (z x), r₅ x.1)) ∧
      (k.combine P a Bd q (S.zipIdx.map z)).2 = .ok (some σ) ∧
      Gives O (verifier P I a ⟨L, c, terms.notAfter, ctx, M, [σ]⟩) True
theorem honestRun (P : Params) (I : SigScheme Bytes fun _ => Out) (O : Oracles I.PK P.b) (a : Rho × Mat) (Bd : Bounds)
    (L : Committee I.PK) (S : List ℕ) (who : ℕ → ℕ) (op op' : ℕ → Seed) (salt salt' : Salt) (terms : Terms) (ctx M : Bytes)
    (vouch : Bytes → ℕ → I.Sig) (hL : L.Ok) (ht : L.t = P.T) (hS : S.length = P.T) (hR : Rising L S) (hT : terms.Fit L)
    (hc : ctx.length ≤ 255) (hcap : 0 < P.cap) (hB : 2402 ≤ P.B)
    (hv : ∀ m, ∀ i ∈ S, ∃ key ∈ L.key i, Passes O (I.verify key m (vouch m i))) :
    WholeRun P I O a Bd L S who op op' salt salt' terms ctx M vouch := by
  let X (i : ℕ) : Dig × Vec 6 Fq := O (.share (O (.list L)) i (op i))
  let r₀ (i : ℕ) : Run I.PK P.b :=
    ⟨who i, L, O (.list L), i, 0, op i, (X i).1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩
  let offers (i : ℕ) := ((X i).1, Common.image a.2 0 + (X i).2)
  have h₀ : ∀ i ∈ S, Gives O (offer P a (who i) L i 0 (op i)) (r₀ i, offers i) := fun _ _ => rfl
  obtain ⟨o, ds, sum, k, r₁, r₂, h1, h2, h3, h4, rfl, rfl, hl, hkt, -⟩ :=
    honestKey _ P O a L S who (fun _ => 0) op salt terms r₀ offers hS hR hT h₀
  obtain ⟨cm, e, ds', sum', q, r₃, r₄, r₅, h5, h6, h7, h8, h9, hop, hκ, hw⟩ :=
    honestSession _ P O a k (fun _ => 0) (fun _ => 0) op' salt' ctx M r₂ hS (hR.1.imp ne_of_lt) hc fun i hi => by
      obtain ⟨-, hh, e1, e2, e3, -⟩ := h4 i hi
      exact ⟨hh, e1 ▸ hcap, e2 ▸ hcap, by omega⟩
  have hq : q.c = sampleInBall (hashOf O q.ct) := by
    simp only [Session.answer] at h8
    split_ifs at h8
    split at h8
    · cases h8
    · cases h8; dsimp only
  have hch : ∀ j, charge q.c j ≤ P.B * 2 ^ 32 := fun j =>
    (hq ▸ (chargeBounds _ j).2).trans (Nat.mul_le_mul_right _ hB)
  obtain ⟨c, hc'⟩ := (certificatePasses P I O a L k (k.S.map (vouch (k.vouchString O a L)))).1 (List.length_map _) fun x hx => by
    rw [zip_map_self] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hv _ i hi
  have hW : ShortLived.dec (turned q.g q.opened) = 0 := by simp only [hop, image_zero, enc_zero, turned_zero, dec_zero]
  have hE : noise a.2 q.c q.g (O (.turn k.kid)) k.S (fun _ => 0) (fun _ => 0) (ShortLived.dec (turned q.g q.opened)) = 0 := by
    simp only [noise, hW, image_zero, Prod.snd_zero, modq_zero, turned_zero, low_zero, scale_zero, sub_zero, add_zero]
  have hz : (responses q.g (O (.turn k.kid)) q.c k.S (fun _ => 0) fun _ => 0).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp only [response, Prod.fst_zero, rot, scale_zero, add_zero]
  obtain ⟨σ, hσ, hp⟩ := sessionSigns _ P O a Bd k _ salt' ctx M e _ _ _ q (fun _ => 0) (fun _ => 0) k.ledger h6 h8 hkt hκ hw
    (fun j => by rw [hl]; simpa using hch j) (by rw [hE, centred_zero]; exact (size_lt_iff (by norm_num)).2 fun _ => by simp)
    (by
      rw [hz, zero_add]
      exact (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun i => by simp only [unit]; split_ifs <;> norm_num))
    (by rw [hE, sub_zero, hw, steered, ← hκ]; simp [weight, hintsFor])
  refine ⟨offers, cm, fun x => response q.g (O (.turn k.kid)) q.c 0 0 x.2, r₀, r₁, r₂, r₃, r₄, r₅, o, ds, ds', sum, sum', k, e, q, c, σ,
    h₀, h1, h2, h3, fun i hi => (h4 i hi).1, hc', h5, h6, fun i hi => ?_, h8, fun x hx => ?_, hσ, ?_⟩
  · have := h7 i hi
    rwa [(h4 i hi).2.2.1] at this
  · obtain ⟨-, -, e1, e2, e3, e4⟩ := h4 x.1 (List.fst_mem_of_mem_zipIdx hx)
    have := (h9 x hx).1
    rwa [e1, if_pos fun j => by rw [e2, e3, e4]; simpa using hch j] at this
  · exact (certificatePasses P I O a L k _).2 c _ ctx M [σ] hc' hL ht hS hR hT hT.1 le_rfl hc fun _ h => List.mem_singleton.1 h ▸ hp

/-- The premises can be met: two signers of three, at each row, under an identity scheme that takes every vouch. -/
theorem honestRunAtRows : ∀ w ∈ rows, ∀ (O : Oracles Unit w.b) (a : Rho × Mat) (Bd : Bounds) (op op' : ℕ → Seed) (salt salt' : Salt)
    (M : Bytes), WholeRun (rowParams w 2) Witness.lax O a Bd ⟨2, 3, 0, [(), (), ()]⟩ [1, 3] id op op' salt salt' ⟨0, 0, []⟩ [] M
      fun _ _ => () := fun w hw O a Bd op op' salt salt' M => by
  have : 0 < w.cap ∧ 2402 ≤ w.B := (by unfold rows; decide : ∀ w ∈ rows, 0 < w.cap ∧ 2402 ≤ w.B) w hw
  refine honestRun (rowParams w 2) Witness.lax O a Bd ⟨2, 3, 0, [(), (), ()]⟩ [1, 3] id op op' salt salt' ⟨0, 0, []⟩ [] M _
    (by simp [Committee.Ok]) rfl rfl (by simp [Rising]) (by simp [Terms.Fit]) (by simp) this.1 this.2 fun m i hi => ⟨(), ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

/-! ## The other ends of a session -/
theorem plausible_zero (Bd : Bounds) (c : Fin 256 → ℤ) : Plausible Bd c 0 0 := by
  have h (n : ℕ) (i : Fin n) : part (0 : Vec n ℤ) i = 0 := rfl
  simp [Plausible, h, above, energy, sizeAtRoot]
theorem gap_zero (A : Mat) (b : ℕ) (g : ZMod 512) (c : Fin 256 → ℤ) : gap A (ShortLived.dec (0 : Pad b)) g c 0 0 = 0 := by
  simp only [gap, dec_zero, rot, scale_zero, modq_zero, app_zero, add_zero, sub_zero, centred_zero]
/-- Signer 1 has a zero share, nonce and response, and signer 2 sends a long response. Signer 2 is named. -/
theorem longIsNamed (P : Params) (a : Rho × Mat) (Bd : Bounds) (k : KeyState) (q : Asked P.b) (t : Vec 6 Fq) (x : Pad P.b)
    (hS : k.S = [1, 2]) (hs : k.shares = [0, t]) (ho : q.opened = [0, x]) (hz : Bd.zSup < 524092)
    (hb : ∀ ζ, k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32) :
    (k.combine P a Bd q [0, fun _ => 524092]).2 = .error (blame 2 .response) := by
  have long : ¬ size (centred (modq (([0, fun _ => 524092] : List (Vec 5 ℤ)).sum + unit q.kappa))) < 524288 - 196 := by
    have hi : (([0, fun _ => 524092] : List (Vec 5 ℤ)).sum + unit q.kappa) (finProdFinEquiv ((1 : Fin 5), (0 : Fin 256))) = 524092 := by
      simp [unit]
    rw [centred_modq _ (size_le_iff.2 fun i => by simp only [List.sum_cons, List.sum_nil, Pi.add_apply, Pi.zero_apply, unit]; split_ifs <;> norm_num), not_lt]
    exact le_trans (by rw [hi]; rfl) (natAbs_le_size _ (finProdFinEquiv ((1 : Fin 5), (0 : Fin 256))))
  have bad (e : Vec 6 ℤ) : ¬ Plausible Bd q.c (fun _ => 524092) e := fun h => by
    have := (h.1 0).1
    rw [above, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ 0) hz
  simp only [KeyState.combine]
  rw [if_neg (by simp [hS]), if_neg (not_not.2 hb), if_neg fun h => long h.2.1]
  simp [firstBad, hS, hs, ho, List.find?, gap_zero, plausible_zero, bad]
/-- One signer with zero values, under a zero matrix and key, and a high part that no hint reaches. Nobody is named. -/
theorem failsUnnamed (P : Params) (rho : Rho) (Bd : Bounds) (k : KeyState) (q : Asked P.b) (hS : k.S = [1]) (hs : k.shares = [0])
    (ht : k.t = 0) (ho : q.opened = [0]) (hw : q.w1 = fun _ => 8) (hb : ∀ ζ, k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32) :
    (k.combine P (rho, 0) Bd q [0]).2 = .ok none := by
  have h0 : scaleUp (high 0) = 0 := by simpa only [low_zero, modq_zero, add_zero] using scaleUp_high_add_low 0
  have hA (v : Vec 5 Fq) : Mat.app 0 v = 0 := funext fun c => by simp [Mat.app, ringMul]
  have far (h : Bool) : useHint h 0 ≠ 8 := by cases h <;> simp [useHint_form, decompose_form, modpm] <;> decide
  simp only [KeyState.combine]
  rw [if_neg (by simp [hS]), if_neg (not_not.2 hb), if_neg fun h => far _ (by
    simpa only [ht, h0, hA, scale_zero, sub_zero, hw, Pi.zero_apply] using h.1 0)]
  simp [firstBad, hS, hs, ho, List.find?, gap_zero, plausible_zero]

/-! ## Controls -/
/-- Without the shift `X^κ A₁` on the right, the equation of a session is false. -/
theorem shift_needed : ¬ ∀ (A : Mat) (c : Fin 256 → ℤ) (κ : Fin 16) (g r : Fin 128 → ZMod 512) (S : List ℕ) (s y : ℕ → Pair)
    (W : Vec 6 Fq), A.app (modq ((responses g r c S s y).sum + unit κ)) -
      scale c (scaleUp (high (turned r (S.map fun i => Common.image A (s i))))) = W - noise A c g r S s y W := fun h => by
  have h1 := (h (fun _ _ _ => 1) 0 0 0 0 [] 0 0 0).symm.trans (honestSum (fun _ _ _ => 1) 0 0 0 0 [] 0 0 0)
  rw [sub_left_inj, zero_add, Fin.val_zero, Nat.cast_zero, rot_zero] at h1
  exact absurd (congrFun h1 0) (by simp only [column, Pi.zero_apply]; decide)
/-- With the even modulus 4 and one bit, the roundings of 1 and of -1 = 3 do not add up to 0 modulo 2. -/
theorem odd_needed : ((2 * 2 * 1 + 4) / (2 * 4) + (2 * 2 * 3 + 4) / (2 * 4)) % 2 ≠ 0 := by decide
/-- In the last row, six other Reveals with no answer make a party with an empty ledger refuse every challenge. -/
theorem reserve_refuses : ∀ w ∈ rows.getLast?, ∀ c : Fin 256 → ℤ, ¬ ∀ ζ, 0 + worst * 6 + charge c ζ ≤ w.B * 2 ^ 32 := by
  intro w hw c h
  obtain rfl := Option.some.inj (show some _ = some w from hw)
  have := h 0
  change 0 + 2402 * 2 ^ 32 * 6 + charge c 0 ≤ 13600 * 2 ^ 32 at this
  omega
/-- A response vector at the bound on `z` fails the verifier under any key and hash, so the coordinator's test of `z` is needed. -/
theorem bound_needed (g : Bytes → Out) (k : PK) (m ct : Bytes) (h : Vec 6 Bool) :
    fixed g (accepts call 55 k m ⟨ct, modq fun _ => 524092, h⟩ : Prog Bytes (fun _ => Out) Prop) = .pure False := by
  rw [fixed_accepts]
  refine congrArg PMF.pure (eq_false fun x => absurd x.1.1 (not_lt.2 ?_))
  rw [centred_modq _ (size_le_iff.2 fun _ => by norm_num)]
  exact natAbs_le_size (fun _ : Fin (5 * 256) => (524092 : ℤ)) 0
end Nilas
