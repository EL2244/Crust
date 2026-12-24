import MoulinCores.Witness.Engine.Supply.Streams
import MoulinCores.Witness.Engine.ReadRings
import MoulinCores.Proof.Join.Figures
import SeedEngine.Keyed.Main

/-! # A deployment with small sizes has a supply that meets all premises -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame
open SeedEngine.Specified (Intake Dealing Course Follows Suffices)
open SeedEngine.Specified.Witness.Size (Coded decode flat)
open SeedEngine.Setup.Setting (Hedging wiredTerms unhedged)
open SeedEngine.Setup.Witness.Served (setup serves designs_serve exists_fit Anchored)
open GyreHelped.Links (Key Digest)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The premises of `OnSpecified` on rules and supply and those of `ErrorsAtSize` at degree 260. Some terms of the set-up fit, and a KEM and a dealer with 64
fresh bytes exist for each keyed function. -/
structure Met (K : F.Supply C C') (X : F.Rules C C') (z : Specified.Sizes) (u m : ℕ) : Prop where
  joined : Joined X z.k
  ok : K.Ok X z
  sized : (F.setting C C').Sized 260 ∧ 2 ^ 256 ≤ residues F.short.check.Λ ∧ 2 ^ 256 ≤ residues F.long.check.Λ
  numbers : z.k = Common.q ^ 11 ∧ z.apart ≤ 1 ∧ z.most ≤ 3 ∧ z.η ≤ bits 260
  refused : (F.setting C C').perStep * m * z.δ ≤ bits 129
  capped : Capped X (u + m) m
  types : Fintype.card K.setup.H ≤ 32 ∧ Fintype.card K.hash.Fresh = 2 ^ 512 ∧ K.hash.first.keys ≤ 2 ∧ Fintype.card K.setup.K = 2 ^ 256 ∧
    Fintype.card K.setup.Dg = 2 ^ 512 ∧ Fintype.card K.setup.Id ≤ 2 ^ 64
  ready : (∃ τ, K.serves.fits τ) ∧
    (∀ f, ∃ (W : K.setup.Wiring) (D : Hedging W), W.F = f ∧ W.κ.failure ≤ bits 174 ∧ Fintype.card D.Fresh = 2 ^ 512) ∧
    ∀ derive f, ∃ D : Dealing K.setup, D.derive = derive ∧ D.F = f ∧ Fintype.card D.Fresh = 2 ^ 512
/-- These are the premises of the claim on errors, so with no cipher each error is `2^-122` beside the terms of solvers and finders and the failures. -/
theorem Met.errors {K : F.Supply C C'} {X z u m} (h : Met K X z u m) (e : ErrorsAtSize) (plain : K.form.blocks = 0) (n : ℕ) :
    (∀ (W : K.setup.Wiring) (D : Hedging W) G (q q' : ℕ), W.κ.failure ≤ bits 174 → Fintype.card D.Fresh = 2 ^ 512 → q ≤ 2 ^ 128 → q' ≤ 2 ^ 128 →
      K.kemError X z u m n (2 ^ 62) D G q q' ≤
        wiredTerms (unhedged D (K.overKem X D G)) + K.kemTerms X n D G + bits 122 + Fintype.card K.setup.Id * bits 169) ∧
    ∀ (D : Dealing K.setup) G (d q : ℕ), Fintype.card D.Fresh = 2 ^ 512 → d ≤ 2 ^ 64 → q ≤ 2 ^ 128 →
      K.dealError X z u m n (2 ^ 62) D G d q ≤ K.dealTerms X n D G d + bits 122 := by
  obtain ⟨a, b, c, d, f, g⟩ := h.types
  obtain ⟨x, y, w⟩ := e p F C C' K X z 260 u m n h.joined.frame h.sized.1 (.inr rfl) h.sized.2.1 h.sized.2.2 a h.numbers.1 h.ok.link h.numbers.2.1
    h.numbers.2.2.1 h.numbers.2.2.2 h.refused h.capped b c d f
  rw [w plain] at x y
  exact ⟨fun W D G q q' h₁ h₂ h₃ h₄ => by simpa using x W D G q q' g h₁ h₂ h₃ h₄, fun D G d q h₁ h₂ h₃ => by simpa using y D G d q h₁ h₂ h₃⟩

/-- The numbers in the bound. -/
def sizes : Specified.Sizes := ⟨Common.q ^ 11, 1, 1, 3, 1 / 2 ^ 257, 1 / 2 ^ 260⟩

section Supply
variable (h : Narrow F) (R : Readers F C C')
theorem anchored (h : Narrow F) : Anchored (E := F.setting C C') ∅ := fun B => iff_of_false (fun x => notMem_empty B (h.plain.2 ▸ (x : B ∈ F.family))) (by simp)
/-- The three hashes of the set-up. -/
abbrev Hashes := ((Setup.Witness.Profile 28 × (Fin 31 → Key)) × (Fin 31 → Option Digest) → Digest) × (Key × Digest × Setup.Witness.Sets 28 → Digest) ×
  (List Digest → Digest)
/-- The set-up of the designs among 31 parties with `n` runs, for any hashes. Its terms list keys of a toy KEM. -/
abbrev setUp (n : ℕ) (H : Hashes) : Setup.Setting :=
  haveI := h.plain.1; setup (E := F.setting C C') (N := 28) (Fin.castLEEmb h.parties) R.streaming.short n Key H.1 H.2.1 H.2.2
/-- The supply, for any way to take strings and any keyed function. -/
def supply (I : Intake (F.setting C C')) (n : ℕ) (H : Hashes)
    (F₀ : haveI := h.plain.1; Key → (b : (R.split (setUp h R n H)).B) → (R.split (setUp h R n H)).Z b) : F.Supply C C' :=
  haveI := h.plain.1
  { hash := R.hashing, streams := R.streaming, intake := I, setup := setUp h R n H
    serves := serves _ n Key H.1 H.2.1 H.2.2 (anchored h) (.refl _), form := R.form _ F₀, beside j _ := (Classical.arbitrary _, Classical.arbitrary _, j) }
end Supply

theorem perStep_le (h : Narrow F) : (F.setting C C').perStep ≤ 2 ^ 14 := by
  have := h.parties
  have n : Fintype.card (F.setting C C').H = p.N := Fintype.card_fin _
  have b : (Fintype.card (F.setting C C').H - #(F.setting C C').corrupt).choose 2 ≤ Nat.choose 31 2 := Nat.choose_le_choose _ (by omega)
  have c := SeedEngine.Keyed.termCount (F.setting C C') {(F.setting C C').plus}
  rw [card_singleton, show #{B ∈ (F.setting C C').family | Disjoint B (F.setting C C').corrupt} = 0 by
    rw [show (F.setting C C').family = ∅ from h.plain.2]; rfl] at c
  rw [show Nat.choose 31 2 = 465 by decide] at b
  refine (sum_le_card_nsmul _ _ 33 fun a _ => ?_).trans ?_
  · unfold perKey; split <;> omega
  · rw [smul_eq_mul]; omega

/-- The deployment with other readings of coins and expansions. -/
def reread (D : F.Deployment) (coins : F.Coins × F.Tail → F.Coins) (expand : F.Expansion × F.Tail → F.Expansion) : F.Deployment :=
  ⟨fun o => { D.plan o with coins _ := coins, expand _ := expand }, D.read⟩
theorem reread_ok {D : F.Deployment} {k} (ok : D.Ok k) {coins expand} (a : (unif (F.Coins × F.Tail)).map coins = unif F.Coins)
    (b : (unif (F.Expansion × F.Tail)).map expand = unif F.Expansion) : (reread D coins expand).Ok k :=
  { ok with plans o h := { ok.plans o h with fair := ⟨fun _ => a, fun _ => b⟩ } }
/-- The bytes of a stream of the hash, in order. -/
def cut (tail : Coin ≃ F.Tail) : F.Tail ≃ (Fin 1 → Fin (2 ^ 22 * 1088) → Fin 256) := tail.symm.trans (Equiv.piCongrRight fun _ => flat)
/-- Each program reads its coins and expansions in turn from the bytes of the stream, by whole bytes, BelowQ and the rule for exponents, and names only
the rings in which it tests. -/
def Shaped (X : F.Rules C C') : Prop := ∃ J : Bool → Course F.Tail, (∀ i k, ∀ d ∈ (J i).rules k, ∃ a, a ≠ .wide ∧ d = rule a) ∧ ∀ o : F.Order,
  Follows (G := F.setting C C') J (o.program' (X.layout o)) ∧ (o.program = .kits → (X.layout o).rings = some {.two, .more true}) ∧
    (o.program = .nonces → (X.layout o).rings = some {.two, .more false}) ∧
    (o.program = .attempts → (X.layout o).rings = some (if o.dealers.Nonempty then {.two, .odd ()} else {.two}))

set_option exponentiation.threshold 600 in
/-- **A supply for each deployment with small sizes.** An element of `K` takes 33 bytes at degree 260, an element of a Galois ring 260 values of 3 or 6 bytes, and
an element of `F` eleven residues. The caps are `2^127` calls of `H'` and `2^113` moves. Time shows the refused strings of seeds, pads and pads of Verdict. -/
theorem met (h : Narrow F) (tail : Coin ≃ F.Tail) (mac : Word ≃ F.Mac) (D : F.Deployment) (ok : D.Ok (Common.q ^ 11))
    (sized : ∀ C C', (F.setting C C').Sized 260 ∧ ∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) (blocks : p.slots ≤ 2 ^ 10)
    (many : 2 * p.f + 1 ≤ p.N) :
    ∃ D' : F.Deployment, D'.read = D.read ∧ D'.Ok (Common.q ^ 11) ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
      Shaped (D'.rules C C') ∧ ∃ R : Readers F C C', BySpares R.seed R.refused ∧ ∀ I n H F₀, n ≤ 2 ^ 64 →
        Met (supply h R I n H F₀) (D'.rules C C') sizes (2 ^ 127) (2 ^ 113) := by
  obtain ⟨c, hc, c'⟩ := h.coins.exact
  obtain ⟨e, he, e'⟩ := h.expansion.exact
  obtain ⟨least, named⟩ := Reading.least_rings D _ ok
  let D' := reread (Reading.leastAll D) ((along c (cut tail)).read (decode rule c (n := 1) 0 [])) ((along e (cut tail)).read (decode rule e (n := 1) 0 []))
  have ok' : D'.Ok _ := reread_ok least (Specified.Proof.even _ _ _ _ (along_fits c _)) (Specified.Proof.even _ _ _ _ (along_fits e _))
  refine ⟨D', rfl, ok', fun C C' within => ?_⟩
  let J : Bool → Course F.Tail := fun b => bif b then along e (cut tail) else along c (cut tail)
  have follows (o : F.Order) : Follows (G := F.setting C C') J (o.program' ((D'.rules C C').layout o)) :=
    ⟨fun r => ⟨false, _, along_fits (c.via (Coins.at C C')) (cut tail), funext fun a =>
      (apply_ite (Coins.at C C') ..).trans (ite_congr rfl (fun _ => Equiv.apply_symm_apply ..) fun _ => rfl)⟩, fun b => ⟨true, _, along_fits e _, rfl⟩⟩
  obtain ⟨R, -, spare, seed, time, msg, ver⟩ := exists_readers (C := C) (C' := C') h tail mac
  have joined := (deploys p F _ _ ok').1 C C' within
  refine ⟨⟨J, fun i k d hd => ?_, fun o => ⟨follows o, (named o).1, (named o).2.1, (named o).2.2.1⟩⟩, R, spare, fun I n H F₀ hn => ?_⟩
  · cases i
    exacts [along_rules c _ c' hd, along_rules e _ e' hd]
  have := h.plain.1; have few := h.parties
  have enough : Suffices (D'.rules C C').profile (1 / 2 ^ 260) := by
    obtain ⟨-, s, a, b⟩ := Specified.Proof.followed (F.setting C C') (D'.rules C C').profile Bool J (1 / 2 ^ 450)
      (fun i => by cases i; exacts [along_short c _ hc (by norm_num), along_short e _ he (by norm_num)]) fun x y hy => by
        rcases x with o | _
        · obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 hy |>.imp_right Option.some.inj
          exact follows o
        · cases hy
    refine ⟨s, a.trans ?_, b⟩
    gcongr
    rw [Fintype.card_bool]; norm_num
  have d : Fintype.card Key = 2 ^ 256 ∧ Fintype.card Digest = 2 ^ 512 := by
    constructor <;> simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨joined, ⟨(designs_serve (E := F.setting C C') (N := 28) (A := ∅) (K := R.streaming.short) (Fin.castLEEmb h.parties) n Key H.1 H.2.1 H.2.2 (anchored h)
      (.refl _) ok.sizes.1 (many.trans_eq (Fintype.card_fin _).symm) (by simp)).1, rfl, R.reads seed msg ver _,
      R.timed (R.reads seed msg ver _) time msg ver, enough, R.most⟩,
    ⟨(sized C C').1, le_of_le_of_eq (by norm_num) ((sized C C').2 false).symm, le_of_le_of_eq (by norm_num) ((sized C C').2 true).symm⟩,
    ⟨rfl, le_rfl, le_rfl, by rw [Join.bits_ofNat 260]; rfl⟩, ?_, ⟨?_, by norm_num, ?_⟩, ⟨(Fintype.card_fin _).trans_le (by norm_num), ?_, one_le_two, d.1, d.2,
      (Fintype.card_fin _).trans_le hn⟩, ?_, fun f => ⟨⟨Setup.Witness.toyKem, Prod.snd, f⟩,
      ⟨Key, Key, Digest, fun k => (k, k), fun (e : Key) (s : Key) => ((s + e : Key), s), rfl, fun _ => rfl⟩, rfl,
      Setup.Witness.toy_failure.trans_le (by unfold bits; positivity), d.2⟩, fun derive f => ⟨⟨Digest, derive, f⟩, rfl, rfl, d.2⟩⟩
  · have x : ((F.setting C C').perStep : ℝ) ≤ 2 ^ 14 := by exact_mod_cast perStep_le h
    rw [Join.bits_ofNat 129]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg _)) (by norm_num [sizes])).trans (by norm_num [sizes])
  · show 2 ^ 127 + 2 ^ 113 + (2 + (Fintype.card (Fin p.N) + 1) * parts F.deep) * 2 ^ 113 ≤ 2 ^ 128
    have := h.parts_le
    rw [Fintype.card_fin]
    have : (p.N + 1) * parts F.deep ≤ 32 * 210 := Nat.mul_le_mul (by omega) this
    omega
  · show p.N + F.most * p.slots + 2 ≤ 2 ^ 32
    have := Nat.mul_le_mul h.most blocks
    omega
  · exact (Fintype.card_fun (α := Fin 64) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  · obtain ⟨τ, hτ⟩ := exists_fit (E := F.setting C C') (N := 28) (A := ∅) (Fin.castLEEmb h.parties) ok.sizes.1
      (many.trans_eq (Fintype.card_fin _).symm) (by simp)
    exact ⟨(τ, 0), hτ⟩

end MoulinCores.Run.Bytewise
