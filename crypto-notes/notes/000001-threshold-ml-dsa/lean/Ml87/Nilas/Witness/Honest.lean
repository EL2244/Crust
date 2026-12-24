import Ml87.Nilas.Proof.Correct
import Ml87.Nilas.Witness.Vouches
import Ml87.ShortLived.Proof.Ledger
-- A copy of `Nilas.Witness.Honest` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The claims on correctness join up

`honestRun` runs all steps of a key generation and a first session, from the offers to the verifier of the game. Its shares
and nonces are zero, so the noise is zero and no hint is needed, for every matrix and all fixed hash functions. It shows
that the outputs of `HonestKey` and `HonestSession` can meet the premises of `SessionSigns` and `CertificatePasses`. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function

theorem turned_zero {S ι : Type} [CommRing S] (g : Fin 128 → ZMod 512) (l : List ι) :
    turned g (l.map fun _ => (0 : Vec 8 S)) = 0 := by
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
    ∃ (offers : ℕ → Dig × Vec 8 Fq) (cm : ℕ → Dig × Pad P.b) (z : ℕ × ℕ → Vec 7 ℤ) (r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → Run I.PK P.b)
      (o : Opening) (ds ds' : List Dig) (sum : Vec 8 Fq) (sum' : Pad P.b) (k : KeyState) (e : Session P.b) (q : Asked P.b)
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
    (hc : ctx.length ≤ 255) (hcap : 0 < P.cap) (hB : 3602 ≤ P.B)
    (hv : ∀ m, ∀ i ∈ S, ∃ key ∈ L.key i, Passes O (I.verify key m (vouch m i))) :
    WholeRun P I O a Bd L S who op op' salt salt' terms ctx M vouch := by
  let X (i : ℕ) : Dig × Vec 8 Fq := O (.share (O (.list L)) i (op i))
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
  have : 0 < w.cap ∧ 3602 ≤ w.B := (by unfold rows; decide : ∀ w ∈ rows, 0 < w.cap ∧ 3602 ≤ w.B) w hw
  refine honestRun (rowParams w 2) Witness.lax O a Bd ⟨2, 3, 0, [(), (), ()]⟩ [1, 3] id op op' salt salt' ⟨0, 0, []⟩ [] M _
    (by simp [Committee.Ok]) rfl rfl (by simp [Rising]) (by simp [Terms.Fit]) (by simp) this.1 this.2 fun m i hi => ⟨(), ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

end Nilas
