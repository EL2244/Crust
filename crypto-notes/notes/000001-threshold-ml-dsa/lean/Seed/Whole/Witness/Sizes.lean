import Seed.Whole.Statement
import Seed.Witness.SessionHashed
import Seed.Witness.SessionSeeded
/-! # The sizes can be met, and 25 parties play the game to a final table -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Session Seed.Session.Real Seed.Witness.Session
variable (S : Type) {U V : Type} [Fintype S] [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop)

local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
/-- Values of 64 bytes. -/
abbrev Long := Fin (2 ^ 512)
/-- The setup of the specification in each attempt. -/
def many : Setup Zp S U V Zp :=
  { text row keyed with committee := fun _ => pts 25, party := fun _ j => j, f := fun _ => 8, T := fun _ => 17 }
/-- A KEM whose ciphertext is its key, and a scheme whose public key is its seed. -/
def kemOn (L K : Type) : Kem L K Unit Unit K K := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c⟩
def sigOn (K M : Type) : Sig K K K M Unit (Option (K × M)) :=
  ⟨fun s => (s, s), fun s m _ => some (s, m), fun v m g => g = some (v, m)⟩
theorem toys (L K M : Type) [Fintype L] [Fintype K] [Nonempty K] :
    (kemOn L K).fails = 0 ∧ (sigOn K M).meets (sigOn K M) = 1 / Fintype.card K := by
  refine ⟨by simp [Kem.fails, Seed.share, kemOn], ?_⟩
  have : ∀ A : Finset (K × K), (∀ d, d ∈ A ↔ d.1 = d.2) → #A = Fintype.card K := fun A h => by
    rw [show A = univ.diag from by ext; simp [h], diag_card, card_univ]
  have c : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Sig.meets, Seed.share, Fintype.card_prod, this]
  · push_cast
    field_simp
  · exact fun _ => Seed.Uq.mem_filter'.trans (and_iff_right (mem_univ _))
abbrev toyKem := kemOn Long Key
abbrev toySig := sigOn Key
/-- One process for each attempt and member. -/
def wide : Frame (many S row keyed) (S × pts 25) (kinds Key Long Key Unit Key) Key (Weights (many S row keyed) 36)
    (Fin (cols (many S row keyed))) 36 where
  attempt := (·.1)
  point := (·.2.val)
  seed _ := 0
  lasting _ := 0
  coins _ _ _ _ := 0
  base :=
    { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
      echoed := Prod.mk, slice := id, root := id, longKey := fun _ => (), kem := onSeeds toyKem
      check := fun g => hankel 36 g ∘ₗ (rowVec _).toLinearMap
      streamed := fun _ M i => pick 8 (M.erase i), low := pick
      decCoin := fun _ => decoder 8, decShown := fun _ _ => decoder 8, decCol := fun _ _ => decoder 8
      flat := fun _ _ => LinearMap.single Zp (fun _ => Fin (cols (many S row keyed)) → Zp) 0 ∘ₗ (entryVec _).toLinearMap
      unflat := fun _ _ y => (entryVec _).symm (y 0) }
theorem wide_ok : (wide S row keyed).Ok 25 3268760 (1 / 3329 ^ 21) (1 / 3329 ^ 36) where
  setup := ⟨by positivity, fun _ => text_counts row keyed true (), (text_ok row keyed).2.2⟩
  quorum _ := (text_frame_ok 1 row keyed).quorum ()
  point π := π.2.2
  exact r i j := ⟨fun _ _ _ _ c hc => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl, rfl⟩
  check := ⟨by positivity, fun d y hd => le_of_eq (by
    have := hankelUniversal Zp 36 (36 + rowLen (many S row keyed)) (rowLen (many S row keyed)) (by omega)
      (rowVec _ d) y (by simpa using hd)
    rw [ZMod.card] at this
    exact_mod_cast this)⟩
  streamed s M i hi hf := pick_spec (n := 8) (by rw [card_erase_of_mem hi]; change 8 < _ at hf; omega)
  low _ _ h := pick_spec h
  sound s _ := ⟨decoder_sound _, decoder_sound _, decoder_sound _⟩
  slots _ := (text_frame_ok 1 row keyed).slots ()
  flat s M _ y _ _ := by simp [wide]

/-- Up to 2^20 attempts of 25 parties with up to 2^15 rows meet the sizes, beside a KEM that never fails and keys that
meet with chance 2^-206 at most. -/
theorem sizes_met (hS : Fintype.card S ≤ 2 ^ 20) (hV : Fintype.card V ≤ 2 ^ 15) (M : Type) :
    Whole.Sizes (wide S row keyed) Digest Digest Key Long toyKem ∧ toyKem.fails = 0 ∧
      keysMeet (Pr := S × pts 25) (P := Zp) (fun _ => toySig M) ≤ 1 / 2 ^ 206 := by
  have n : Fintype.card (S × pts 25) ≤ 25 * 2 ^ 20 := by
    rw [Fintype.card_prod, Fintype.card_coe, card_pts le_rfl]; omega
  obtain ⟨-, a, b⟩ := digests_fit 25 8 17 1 (by norm_num) row keyed
  refine ⟨⟨wide_ok S row keyed, ⟨le_rfl, fun s i => card_le_one.2 fun π h ρ g => ?_⟩,
    fun _ κ => ((plain_kem Key).1 () κ).trans ?_, ⟨ZMod.card _, rfl⟩, ⟨by convert a <;> rfl, by convert b <;> rfl⟩,
    ⟨n, by rw [ZMod.card]; norm_num, hV⟩, ⟨Fintype.card_fin _, Fintype.card_fin _, Fintype.card_fin _⟩,
    ⟨Fintype.card_fin _, Fintype.card_fin _⟩, Fintype.card_fin _, Fintype.card_fin _⟩,
    (toys Long Key M).1, ?_⟩
  · obtain ⟨h1, h2⟩ := (Seed.Uq.mem_filter'.1 h).2
    obtain ⟨g1, g2⟩ := (Seed.Uq.mem_filter'.1 g).2
    exact Prod.ext (h1.trans g1.symm) (Subtype.ext (h2.trans g2.symm))
  · rw [Fintype.card_fin]
    push_cast
    gcongr <;> norm_num
  · have e : (toySig M).meets (toySig M) = 1 / 2 ^ 256 := by
      rw [(toys Long Key M).2, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have c : (#(univ : Finset (S × pts 25)).offDiag : ℝ) ≤ (25 * 2 ^ 20) ^ 2 := by
      rw [offDiag_card, card_univ]
      exact_mod_cast (Nat.sub_le ..).trans ((Nat.mul_le_mul n n).trans_eq (by norm_num))
    simp only [keysMeet, e, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right c (by positivity)).trans (by norm_num)

/-- At these sizes the term for forgeries and collisions is small, in the mean over H, for each adversary with 2^64 calls
that hands in no signature, so that no process passes its join. -/
theorem quiet_met (hS : Fintype.card S ≤ 2 ^ 20) (hV : Fintype.card V ≤ 2 ^ 15) {α : Type} (real : Bool)
    (𝒜 : HAdversary (wide S row keyed) Digest Key Key Unit Unit Unit (Option (Key × (Digest ⊕ Unit))) Digest α)
    (hq : 𝒜.Calls (fun _ => true) (2 ^ 64)) (h : 𝒜.Calls (Sum.elim offers fun _ => false) 0) :
    meanH (fun H => hforge (fun _ => toySig _) H real toyKem (withHash H 𝒜)) ≤ 1 / 2 ^ 205 := by
  have a := quiet_mean toyKem real (fun _ => toySig _) (Fintype.card_fin _)
    (fun _ => (card_pts le_rfl).le.trans (by norm_num)) 𝒜 hq h
  have b := (sizes_met S row keyed hS hV (Digest ⊕ Unit)).2.2
  refine a.trans ((add_le_add b le_rfl).trans (by norm_num))

/-- The process of the party at j, in the one attempt. -/
def procOf (j : Zp) : Unit × pts 25 := ((), if h : j ∈ pts 25 then ⟨j, h⟩ else ⟨_, mem_pts 0 (by norm_num)⟩)
/-- The log that hands on all posts and signatures of the parties 1 to n, fixes the table, has a vote cast and tests. -/
def player (n : ℕ) (u : U) :
    HXAdversary (wide Unit row keyed) Digest Key Key Unit Unit Unit (Option (Key × (Digest ⊕ Unit))) Key Long Digest Bool :=
  ((signedPlayer Key (wide Unit row keyed) Digest Key (Unit ⊕ Unit) procOf none () () (pts n) 1 u 0).via
    fun x => Seeded.askX (.signed x)).via fun x => call (R := Two (XCall.Reply Key Key) fun _ => Digest) (.inl x)
omit [Fintype S] [Fintype U] [Fintype V] [Nonempty V] in
theorem lift_hash {F S U V P Pr K G Col Sd Cn EK Ct VK Dg X Dp Q α : Type} [Field F] {p : Setup F S U V P} {k : ℕ}
    [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {R : Q → Type}
    (H : Signable w Dg ⊕ X → Dp) (t : Prog Q R α) :
    withHash H (t.via fun x => call (R := Two R fun _ : Signable w Dg ⊕ X => Dp) (.inl x)) = t := by
  simp only [withHash, via_via, via_call, via_self]
/-- At the sizes of the specification 25 parties, or 17 or more with the others missing, run the session to a final
table, a vote and an answered test, on every draw. -/
theorem runs (hV : Fintype.card V ≤ 2 ^ 15) {n : ℕ} (h1 : 17 ≤ n) (h2 : n ≤ 25) (u : U) (real : Bool) :
    Whole.play (fun _ => toySig _) real toyKem (player row keyed n u)
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := by
  have z := (sizes_met Unit row keyed (by simp) hV Unit).1
  obtain ⟨c⟩ := Real.exists_code (Dg := Digest) z.ok (by rw [ZMod.card]; norm_num) z.fits.1 z.fits.2
  have e : ∀ H, xPlay (hashing (fun _ => toySig _) H) real toyKem (withHash H (player row keyed n u))
      (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 := fun H => by
    have t : Team (wide Unit row keyed) procOf (pts n) () :=
      ⟨fun j hj => ⟨rfl, by simp [procOf, wide, pts_mono h2 hj]⟩, pts_mono h2, by rw [card_pts h2]; exact h1⟩
    have := signedPlayer_play (Y := Key) (O := Unit ⊕ Unit) (sig := hashing (fun _ => toySig (Digest ⊕ Unit)) H) none ()
      1 u 0 z.ok (fun _ _ => ⟨decoder_finds _, decoder_finds _, decoder_finds _⟩) t (by change 1 < 17; norm_num) c toyKem
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun π => Prod.ext rfl (by simp [procOf, wide])) real
    rw [player, lift_hash]
    exact Seeded.lift_sure _ real _ _ _ this
  simp only [Whole.play, meanH, e, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)
end Seed.Witness.Whole
