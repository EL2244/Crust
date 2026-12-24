import ExactSeeds.Joined.Witness.LongBlocks
import ExactSeeds.Joined.Witness.Whole
import ExactSeeds.Joined.Proof.LongUse
/-! # Streams from a cipher among nine holders -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite Blocks
open Shares (Engine)

section Any
variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- The label of a run is that of a seed. -/
def runSeed : Use G → Bool | .seed .. => true | _ => false
/-- Keys of 256 bits, tables of blocks for seeds, and strings of bits under other labels. -/
def blockRing (h : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f) (Blk : Type) [Fintype Blk] [Nonempty Blk] (z : Cut) : S.Keyring where
  Key := Fin (2 ^ 256)
  Raw₀ u := Raw (Fin z.c₁ → Fin z.b₁ → Blk) u.Ans (seeded u)
  Raw₁ _ u := Raw (Fin z.c₁ → Fin z.b₁ → Blk) u.Ans (seeded u)
  Raw₂ u := Raw (Fin z.c₂ → Fin z.b₂ → Blk) u.Ans (runSeed u)
  read₀ _ _ := read
  read₁ _ _ _ := read
  read₂ _ := read
  degree := h
/-- Bounds on the bits in the values of a seed. -/
structure FewBits (a₁ a₂ : ℕ) : Prop where
  key : ∀ rid U, Under (SeedEngine.Setting.Use.Ans S.E (.seed rid U)) a₁
  batch : ∀ A rid U, Under (SeedEngine.Setting.Use.Ans (S.J A).E (.seed rid U)) a₁
  run : ∀ x U, Under (Use.seed (G := G) x U).Ans a₂
variable {S} {Blk : Type} [Fintype Blk] [Nonempty Blk] {z : Cut}
theorem blockRing_reads (h) (card : Fintype.card Blk = 2 ^ 128) {a₁ a₂ : ℕ} (s : FewBits S a₁ a₂) (l₁ : a₁ + 300 ≤ 128 * (z.c₁ * z.b₁))
    (l₂ : a₂ + 300 ≤ 128 * (z.c₂ * z.b₂)) (p₀ : S.E.Program) (p : (A : Mat) → (S.J A).E.Program)
    (none : S.E.family = ∅ ∧ ∀ A, (S.J A).E.family = ∅) : (blockRing S h Blk z).Reads (1 / 2 ^ 300) 0 where
  key := ⟨by positivity, fun _ _ _ u => read_near card (fun k => by cases u <;> first | exact ⟨_, s.key .., l₁⟩ | cases k),
    .inr ⟨p₀, fun _ _ _ => rfl⟩⟩
  batches A := ⟨by positivity, fun _ _ _ u => read_near card (fun k => by cases u <;> first | exact ⟨_, s.batch .., l₁⟩ | cases k),
    .inr ⟨p A, fun _ _ _ => rfl⟩⟩
  runs u := read_near card fun k => by cases u <;> first | exact ⟨_, s.run .., l₂⟩ | cases k
  covers A B := by rw [none.1, none.2 A]; simp
theorem blockRing_rows (h) (P : SeedEngine.Setup.Setting) (l) : let Y := blockRing S h Blk z
    Y.keying.Ans l.2 = (Y.role P l).Table z Blk (Y.keying.Ans l.2) := by
  intro Y
  obtain ⟨d, l⟩ := l
  unfold Keyring.role
  split_ifs with a b
  · obtain ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ := a <;> rfl
  · obtain ⟨_, _, _, _, rfl⟩ := b
    rfl
  · rfl
theorem role_run {Y : S.Keyring} {P : SeedEngine.Setup.Setting} {l} (k : Y.OfRun l) : Y.role P l = .run := by
  refine (if_neg ?_).trans (if_pos k)
  obtain ⟨d, l⟩ := l
  obtain ⟨_, _, _, _, rfl⟩ := k
  rintro (⟨_, _, e⟩ | ⟨_, _, _, _, e⟩) <;> cases e
omit [Fintype Blk] [Nonempty Blk] in
theorem fromCipher_of (h) {size : ℕ} {ε : ℝ} (price : z.price size ≤ ε)
    (served : ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk], Fintype.card Blk = 2 ^ 128 → (blockRing S h Blk z).Served) :
    S.FromCipher size z ε := by
  refine fun Blk _ _ card => ⟨_, served Blk card, fun P => ⟨blockRing_rows h P, fun κ _ _ enc ctr₁ ctr₂ F₀ => ?_⟩⟩
  intro L C₁ C₂
  have M : L.Ciphered enc z C₁ C₂ := ⟨fun l _ => ⟨fun e => (congrArg (Role.count z) e).le, fun e => (congrArg (Role.count z) e).le⟩,
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun b => first_batch enc ctr₁ b.2, fun b => second_run enc ctr₂ b.2⟩
  exact ⟨fun _ _ => ⟨fun k => if_pos k, role_run⟩, M, fun T W H C cap strong B s₀ s₁ starts few =>
    ((Proof.cipherByUse H Γ G S _ P T W C cap s₀ s₁ size _ strong B L Blk κ enc z C₁ C₂ M starts).2 card few).trans price⟩
omit [Fintype Blk] [Nonempty Blk] in
/-- If a seed of each batch has more than `2 · 2^(128 n)` values, each form has more than `n` blocks. -/
theorem longer_of {size n parts : ℕ} {ε : ℝ} (three : 3 * 2 ^ 63 * ε ≤ n ^ 2) (more : (parts : ℝ) * 2 ^ 38 ≤ n ^ 2)
    (some : ∀ A, ∃ x, (S.J A).X.parse x ≠ none)
    (many : ∀ A rid U, 2 * 2 ^ (128 * n) < Fintype.card (SeedEngine.Setting.Use.Ans (S.J A).E (.seed rid U))) :
    S.Longer size n ε parts := by
  intro Y δ apart reads half P c L Blk κ _ _ _ enc z C₁ C₂ card whole M
  have : Nonempty Blk := Fintype.card_pos_iff.1 (card ▸ Nat.two_pow_pos _)
  let kid : S.Kid := (Classical.arbitrary _, Classical.arbitrary _, 0)
  exact Proof.Long.price_gt (lt_of_share card half
    ((Proof.longEnough Γ G S Y P c apart δ L Blk κ enc z C₁ C₂ reads whole M kid).1 (Classical.arbitrary _) kid.J.E.plus (some _))
    (many ..)) three more
end Any

variable (C : Finset (Fin 9)) (plus : SeedEngine.Sets (Fin 9) 4) (within : C ⊆ plus.1) (expandA : Rho → Mat)
theorem narrow_key : Narrow (suite true C plus within expandA).E :=
  ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
theorem narrow_batch (A : Mat) : Narrow (setup true C plus within A).E :=
  ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
theorem card_cols : Fintype.card (Option (Fin 1) × ZMod 9) = 18 := by decide
theorem key_short (rid U) : Under (SeedEngine.Setting.Use.Ans (suite true C plus within expandA).E (.seed rid U)) (2 ^ 25) := by
  refine (seed_under (narrow_key C plus within expandA) (key_under (Keygen.design (key C plus within 0) expandA) (n := 12600)
    (c := 6308) under_res ?_ rfl (Keygen.places_le ..)) (Fintype.card_fin 9) (Fintype.card_fin 1)
    (by decide : SeedEngine.parts 19 = 190) (t := 7) rfl rid U).mono (by norm_num)
  change Fintype.card (KeyBatch.Family × Fin 350 × Option (Fin 1) × ZMod 9) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_cols]
  decide
theorem batch_short (A rid U) : Under (SeedEngine.Setting.Use.Ans (setup true C plus within A).E (.seed rid U)) 556031445 :=
  (seed_under (narrow_batch C plus within A) (design_under (Prep.Witness.Full.design (key C plus within A)) (n := 49161) (f := 4) rfl
    card_cols (Prep.Witness.Full.circuit _).small.1 rfl) (Fintype.card_fin 9) (Fintype.card_fin 1)
    (by decide : SeedEngine.parts 28 = 406) (t := 9) rfl rid U).mono (by norm_num)
theorem run_short (x U) : Under (Use.seed (G := runs true C plus within) x U).Ans 207378 :=
  ((one_under _ rfl under_K (le_refl 4)).prod (Under.fin (Under.all (fun _ => Under.all (fun c => Under.all
    (fun _ : Option Unit => under_K c) (b := 2) (by simp)) (b := 3) (by decide)) (Fintype.card_fin 9).le))).mono (by norm_num)
theorem suite_short : FewBits (suite true C plus within expandA) 556031445 207378 :=
  ⟨fun _ _ => (key_short ..).mono (by norm_num), batch_short C plus within, run_short C plus within⟩
theorem suite_long (A : Mat) (rid U) :
    2 * 2 ^ (128 * 2 ^ 22) < Fintype.card (SeedEngine.Setting.Use.Ans (setup true C plus within A).E (.seed rid U)) := by
  exact seed_over (E := (setup true C plus within A).E)
    (design_over (Prep.Witness.Full.design (key C plus within A)) (n := 49161) rfl card_cols) (by norm_num) rid U
open SeedEngine.Setup.Witness in
theorem suite_served {z : Cut} (l₁ : 9 * 2 ^ 19 ≤ z.c₁ * z.b₁) (l₂ : 2 ^ 11 ≤ z.c₂ * z.b₂) (Blk : Type) [Fintype Blk] [Nonempty Blk]
    (card : Fintype.card Blk = 2 ^ 128) : (blockRing (suite true C plus within expandA) ⟨rfl, fun _ => rfl⟩ Blk z).Served := by
  let S := suite true C plus within expandA
  let Y := blockRing S ⟨rfl, fun _ => rfl⟩ Blk z
  refine ⟨Fintype.card_fin _, blockRing_reads _ card (suite_short C plus within expandA) (by omega) (by omega)
    (Prep.Key.Design.program (Keygen.order _ _)) (fun A => Prep.Design.program (order _ false 0)) ⟨rfl, fun _ => rfl⟩,
    fun A n hb hr => ?_, ?_⟩
  · have step : (((S.J A).E.perStep : ℕ) : ℝ) ≤ 370 := by exact_mod_cast perStep_le _ (Fintype.card_fin 9) rfl
    have most : (((runs true C plus within).most : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (runs_sized true C plus within).most
    have hb' : ((n.batch.steps + n.batch.tests : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hb
    have hr' : (n.steps : ℝ) + n.approvals ≤ 2 ^ 128 := by exact_mod_cast hr
    simp only [Suite.reading, SeedEngine.Setting.readCost, Nat.cast_zero, zero_mul, zero_div, add_zero]
    calc _ ≤ (370 : ℝ) * 2 ^ 128 * (1 / 2 ^ 300) + 2 * (2 ^ 16 + 4 * (9 : ℕ) ^ 3) * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
      _ < _ := by
        rw [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add]]
        norm_num
  · have key : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact ⟨Serving.under S.E Y.keying (0 : Fin 9) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
      ⟨key, digest, (Fintype.card_fin 9).ge, (Fintype.card_fin 9).trans_le (by norm_num), (Fintype.card_fin 9).trans_le (by norm_num)⟩,
      fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
        (by decide : 4 + 2 ≤ Fintype.card (Fin 9)) fun _ h => (notMem_empty _ h).elim,
        ⟨Serving.serves (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (Fintype.equivFinOfCardEq key), fun _ => trivial⟩,
        toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, toy_failure⟩⟩
theorem suite_ready : (suite true C plus within expandA).Ready expandA C 32 :=
  ⟨runs_fits .., runs_sized .., ⟨suite_fits .., (suite_rings ..).1, (suite_rings ..).2, (by decide : 9 ≤ 2 ^ 32), rfl, rfl,
      Keygen.places_le _ _, fun ν => ⟨ν, _, rfl, rfl⟩, fun x z h => by cases h; exact ⟨Keygen.last_le _ _, key_node_lt C _ within expandA⟩⟩,
    fun A => ⟨Prep.deals _ _ (setup_fits ..).design, setup_fits .., (setup_rings ..).1, (setup_rings ..).2, (by decide : 10 ≤ 2 ^ 32),
      Prep.Witness.Full.places_le _, ⟨(0, none), (picker_first _).trans_ne nofun⟩, batch_rounds true C _ within A, fun x y h => by
        obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
        change (if _ then some _ else none) = _ at h
        split_ifs at h
        cases h
        rfl⟩⟩

theorem cipherMet : CipherMet := by
  refine ⟨nine true, ⟨rfl, rfl, rfl, rfl⟩, (fits_met true ∅ (by decide)).2.2.1, fun expandA C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  have all (z : Cut) (l₁ : 9 * 2 ^ 19 ≤ z.c₁ * z.b₁) (l₂ : 2 ^ 11 ≤ z.c₂ * z.b₂) {ε} (price : z.price 32 ≤ ε) :=
    fromCipher_of _ price (suite_served C ⟨U, card⟩ sub expandA l₁ l₂)
  exact ⟨_, suite true C ⟨U, card⟩ sub expandA, suite_ready .., fun z l₁ l₂ => all z l₁ l₂ le_rfl,
    all _ (by decide) (by decide) (by norm_num [Cut.price]), all _ (by decide) (by decide) (by norm_num [Cut.price]),
    longer_of (by norm_num) (by norm_num) (fun _ => ⟨(0, none), nofun⟩) (suite_long C _ sub)⟩
theorem threeParts : ThreeParts := by
  obtain ⟨Γ, nine, small, h⟩ := cipherMet
  refine ⟨Γ, nine, small, fun expandA C few => ?_⟩
  obtain ⟨G, S, ready, all, -⟩ := h expandA C few
  refine ⟨G, S, ready, fun Blk _ _ card => ?_⟩
  intro z
  obtain ⟨Y, served, k⟩ := all z (by decide) (by decide) Blk card
  refine ⟨Y, served, fun P => ?_⟩
  obtain ⟨same, k⟩ := k P
  refine ⟨same, fun κ _ _ enc ctr₁ ctr₂ F₀ => ?_⟩
  obtain ⟨whole, M, -⟩ := k κ enc ctr₁ ctr₂ F₀
  refine ⟨fun l _ => show (Y.role P l).count z ≤ 3 by cases Y.role P l <;> decide, ?_⟩
  intro L C₁ C₂
  exact ⟨whole, ⟨M.parts, M.blocks, M.first, M.second⟩, fun T W H C cap strong B s₀ s₁ starts most =>
    (Proof.wholeCipher H Γ G S Y P T W C cap s₀ s₁ 32 3 strong B L starts Blk κ enc C₁ C₂ _ _ M.blocks.1 M.blocks.2 M.first
      M.second).2 card le_rfl most le_rfl le_rfl le_rfl⟩
end ExactSeeds.Joined.Witness
