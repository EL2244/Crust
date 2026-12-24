import ExactSeeds.Joined.Witness.LongBlocks
import ExactSeeds.SlotBatch.Witness.JoinServes
import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Proof.Joined.LongUse
/-! # Streams from a cipher among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite ExactSeeds.Joined.Witness.Blocks
open SlotRuns (Engine)
open ExactSeeds.Joined (Cut Role)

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
    (family : ∀ B, B ∈ G.family ↔ B.map S.holder.toEmbedding ∈ S.E.family)
    (covers : ∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family) :
    (blockRing S h Blk z).Reads (1 / 2 ^ 300) 0 where
  key := ⟨by positivity, fun _ _ _ u => read_near card (fun k => by cases u <;> first | exact ⟨_, s.key .., l₁⟩ | cases k),
    .inr ⟨p₀, fun _ _ _ => rfl⟩⟩
  batches A := ⟨by positivity, fun _ _ _ u => read_near card (fun k => by cases u <;> first | exact ⟨_, s.batch .., l₁⟩ | cases k),
    .inr ⟨p A, fun _ _ _ => rfl⟩⟩
  runs u := read_near card fun k => by cases u <;> first | exact ⟨_, s.run .., l₂⟩ | cases k
  covers := covers
  family := family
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
  intro L C₁ C₂ C₃
  have M : L.Ciphered enc z 0 0 C₁ C₂ C₃ := ⟨fun l _ => ⟨fun e => (congrArg (Role.count z) e).le, fun e => (congrArg (Role.count z) e).le, False.elim⟩,
    ⟨fun _ => le_rfl, fun _ => le_rfl, fun b => b.2.elim⟩, fun b => first_batch enc ctr₁ b.2, fun b => second_run enc ctr₂ b.2, fun b => b.2.elim⟩
  exact ⟨fun _ _ => ⟨fun k => if_pos k, role_run⟩, M, fun T W H C cap strong B s₀ s₁ k n pairs starts keeps few =>
    ((Proof.cipherByUse H Γ G S _ P T W C cap s₀ s₁ size _ pairs strong B L k n Blk κ enc z 0 0 C₁ C₂ C₃ M starts keeps).2 card few
      rfl).trans price⟩
omit [Fintype Blk] [Nonempty Blk] in
/-- If a seed of each batch has more than `2 · 2^(128 n)` values, each form has more than `n` blocks. -/
theorem longer_of {size n parts : ℕ} {ε : ℝ} (three : 3 * 2 ^ 63 * ε ≤ n ^ 2) (more : (parts : ℝ) * 2 ^ 38 ≤ n ^ 2)
    (some : ∀ A, ∃ x, (S.J A).X.parse x ≠ none)
    (many : ∀ A rid U, 2 * 2 ^ (128 * n) < Fintype.card (SeedEngine.Setting.Use.Ans (S.J A).E (.seed rid U))) :
    S.Longer size n ε parts := by
  intro Y δ apart reads half P c L Blk κ _ _ _ enc z c₃ b₃ C₁ C₂ C₃ card whole M
  have : Nonempty Blk := Fintype.card_pos_iff.1 (card ▸ Nat.two_pow_pos _)
  let kid : S.Kid := (Classical.arbitrary _, Classical.arbitrary _, 0)
  exact ExactSeeds.Joined.Proof.Long.price_gt (lt_of_share card half
    ((Proof.longEnough Γ G S Y P c apart δ L Blk κ enc z c₃ b₃ C₁ C₂ C₃ reads whole M kid).1 (Classical.arbitrary _) kid.J.E.plus (some _))
    (many ..)) three more
omit [Fintype Blk] [Nonempty Blk] in
theorem one_under (G : Engine Γ) (slots : Γ.σ = design) (K : ∀ c, Under (G.K c) 260) (deep : G.deep ≤ 4) (nine : Fintype.card G.Sl ≤ 9) :
    Under G.One (120798 + 3 * (4 * (14 * 260)) + 3 * (9 * 260)) := by
  have three : Fintype.card Shares.Rg ≤ 3 := by decide
  have plain : Under ((x : (c : Shares.Rg) × Shares.Place Γ.σ c) → x.1.V) 120798 := slots ▸ places_under
  refine ((plain.prod (Under.all (fun c => Under.all (fun _ : Fin G.deep => (K c).fin (n := 14)) ((Fintype.card_fin _).trans_le deep))
    three)).prod (Under.all (fun c => Under.all (fun _ : G.Sl => K c) nine) three)).equiv
    ⟨fun y => ((fun x => y (.plain x.1 x.2), fun c t m => y (.level c t m)), fun c s => y (.opened c s)),
      fun y => fun | .plain c x => y.1.1 ⟨c, x⟩ | .level c t m => y.1.2 c t m | .opened c s => y.2 c s, fun y => funext fun x => ?_,
      fun _ => rfl⟩
  cases x <;> rfl
end Any

theorem design_under {N : ℕ} (D : Prep.Design N) {n c m f : ℕ} (hn : D.n = n) (hc : Fintype.card D.ι = c) (hm : Fintype.card D.Node ≤ m)
    (hf : D.base.f = f) : Under D.setting.Stream (389 * (n * c) + m + (3994 + 10 * f) * n) := by
  subst hn hc hf
  have a := under_q.equiv D.toQ.toEquiv.symm
  have b := under_p.equiv D.toP.toEquiv.symm
  exact (stream_under (R := fun s => D.base.Res (D.mod s)) (V := fun s => (D.kind s).V) (fun s => by cases s; exacts [a, a, b, b])
    ⟨under_bit, a, b⟩).mono (by omega)
theorem design_over {N : ℕ} (D : Prep.Design N) {n c : ℕ} (hn : D.n = n) (hc : Fintype.card D.ι = c) :
    Over D.setting.Stream (38889 * (n * c) + 395714 * n) := by
  subst hn hc
  have a := over_q.equiv D.toQ.toEquiv.symm
  have b := over_p.equiv D.toP.toEquiv.symm
  exact stream_over (R := fun s => D.base.Res (D.mod s)) (V := fun s => (D.kind s).V) (fun s => by cases s; exacts [a, a, b, b])
    ⟨over_bit, a, b⟩

open SlotBatch.Witness SlotBatch.Witness.Join
variable (κ : Eight) (lever brief again : Bool) (expandA : Rho → Mat)
theorem narrow_key : Narrow (suite κ lever brief again expandA).E :=
  ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
theorem narrow_batch (A : Mat) : Narrow (setup κ lever brief A).E :=
  ⟨fun | .two => under_two | .odd m => under_odd m | .more r => r.elim, under_res, card_rings, card_sums, both_bits⟩
theorem card_cols : Fintype.card (Option (Fin 1) × ZMod 25) = 50 := by decide
theorem key_short (rid U) : Under (SeedEngine.Setting.Use.Ans (suite κ lever brief again expandA).E (.seed rid U)) (2 ^ 25) := by
  refine (seed_under (narrow_key κ lever brief again expandA) (key_stream (c := 6308) (n := 12600) (fun _ => under_res _)
    (fun _ => kind_under (Prep.Key.Wide.design κ expandA again).toDesign under_res _) ?_
    ((Prep.Key.Wide.places_le κ expandA again).trans (by norm_num))) (Fintype.card_fin 25) (Fintype.card_fin 9)
    (by decide : SeedEngine.parts 19 = 190) (t := 0) rfl rid U).mono (by norm_num)
  change Fintype.card (KeyBatch.Family × Fin 126 × Option (Fin 1) × ZMod 25) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, card_cols]
  decide
theorem batch_short (A rid U) : Under (SeedEngine.Setting.Use.Ans (setup κ lever brief A).E (.seed rid U)) 1329911264 :=
  (seed_under (narrow_batch κ lever brief A) (design_under (Full.design κ A) (n := 55575) (f := 8) rfl card_cols (Full.nodes_le κ A) rfl)
    (Fintype.card_fin 25) (Fintype.card_fin 9) (by decide : SeedEngine.parts 30 = 465) (t := 0) rfl rid U).mono (by norm_num)
theorem run_short (x U) : Under (Use.seed (G := engine κ lever brief) x U).Ans 756498 :=
  ((one_under _ rfl under_K (le_refl 4) (Fintype.card_fin 9).le).prod (Under.fin (Under.all (fun _ => Under.all (fun c =>
    Under.all (fun _ : Option (Fin 9) => under_K c) (b := 10) (by simp)) (b := 3) (by decide)) (Fintype.card_fin 25).le))).mono
      (by norm_num)
theorem suite_short : FewBits (suite κ lever brief again expandA) 1329911264 756498 :=
  ⟨fun _ _ => (key_short ..).mono (by norm_num), batch_short κ lever brief, run_short κ lever brief⟩
theorem suite_long (A : Mat) (rid U) :
    2 * 2 ^ (128 * 10 ^ 7) < Fintype.card (SeedEngine.Setting.Use.Ans (setup κ lever brief A).E (.seed rid U)) := by
  exact seed_over (E := (setup κ lever brief A).E) (design_over (Full.design κ A) (n := 55575) rfl card_cols) (by norm_num) rid U
open SeedEngine.Setup.Witness in
theorem suite_served {z : Cut} (l₁ : 5 * 2 ^ 21 ≤ z.c₁ * z.b₁) (l₂ : 2 ^ 13 ≤ z.c₂ * z.b₂) (Blk : Type) [Fintype Blk] [Nonempty Blk]
    (card : Fintype.card Blk = 2 ^ 128) : (blockRing (suite κ lever brief again expandA) ⟨rfl, fun _ => rfl⟩ Blk z).Served := by
  let S := suite κ lever brief again expandA
  let Y := blockRing S ⟨rfl, fun _ => rfl⟩ Blk z
  have met := suite_met κ lever brief again expandA
  obtain ⟨_, z, -⟩ := met.inputs.1 (Classical.arbitrary _)
  refine ⟨Fintype.card_fin _, blockRing_reads _ card (suite_short κ lever brief again expandA) (by omega) (by omega) z.prog
    (fun A => Prep.Design.program (Full.order κ A lever false 0 0)) met.family.1 met.family.2, fun A n hb hr => ?_, ?_⟩
  · have step : (((S.J A).E.perStep : ℕ) : ℝ) ≤ 2 ^ 39 := by exact_mod_cast perStep_le _ ((Fintype.card_fin 25).trans_le (by decide))
    have most : (((engine κ lever brief).most : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (engine_sized κ lever brief).most
    have sets : ((#(engine κ lever brief).family : ℕ) : ℝ) ≤ 2 ^ 32 := by
      exact_mod_cast card_sets ((Fintype.card_fin 25).trans_le (by decide)) (engine κ lever brief).family
    have hb' : ((n.batch.steps + n.batch.tests : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hb
    have hr' : (n.steps : ℝ) + n.approvals ≤ 2 ^ 128 := by exact_mod_cast hr
    simp only [Suite.reading, SeedEngine.Setting.readCost, Nat.cast_zero, zero_mul, zero_div, add_zero]
    calc _ ≤ (2 : ℝ) ^ 39 * 2 ^ 128 * (1 / 2 ^ 300) + 2 * (2 ^ 16 + 4 * (25 : ℕ) ^ 3 + 2 ^ 32) * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
      _ < _ := by
        rw [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add]]
        norm_num
  · have key : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact ⟨Serving.under S.E Y.keying (0 : Fin 25) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
      ⟨key, digest, (Fintype.card_fin 25).ge, (Fintype.card_fin 25).trans_le (by norm_num), (Fintype.card_fin 25).trans_le (by norm_num)⟩,
      fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
        (by decide : 8 + 2 ≤ Fintype.card (Fin 25)) fun B h => ((mem_covers B).1 h).1.ge.trans' (by decide),
        ⟨Serving.serves (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (Fintype.equivFinOfCardEq key), fun _ => trivial⟩,
        toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, toy_failure⟩⟩

theorem cipherMet : CipherMet := fun lever brief again => ⟨profile lever, Join.wide lever, fun expandA C few => by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  let κ : Eight := ⟨C, ⟨U, card⟩, sub⟩
  have all (z : Cut) (l₁ : 5 * 2 ^ 21 ≤ z.c₁ * z.b₁) (l₂ : 2 ^ 13 ≤ z.c₂ * z.b₂) {ε} (price : z.price 36 ≤ ε) :=
    fromCipher_of _ price (suite_served κ lever brief again expandA l₁ l₂)
  refine ⟨_, suite κ lever brief again expandA, runs_met .., suite_met .., fun A x y h => ?_, fun z l₁ l₂ => all z l₁ l₂ le_rfl,
    all _ (by decide) (by decide) (by norm_num [Cut.price]), all _ (by decide) (by decide) (by norm_num [Cut.price]),
    longer_of (by norm_num) (by norm_num) (fun _ => ⟨(0, none), nofun⟩) (suite_long κ lever brief)⟩
  obtain ⟨_, _, -, -, -, -, -, -, table⟩ := (setup_met κ lever brief A).table
  exact (table x y h).2⟩
theorem threeParts : ThreeParts := by
  intro lever brief again
  obtain ⟨Γ, wide, h⟩ := cipherMet lever brief again
  refine ⟨Γ, wide, fun expandA C few => ?_⟩
  obtain ⟨G, S, runs, met, size, all, -⟩ := h expandA C few
  refine ⟨G, S, runs, met, size, fun Blk _ _ card => ?_⟩
  intro z
  obtain ⟨Y, served, k⟩ := all z (by decide) (by decide) Blk card
  refine ⟨Y, served, fun P => ?_⟩
  obtain ⟨same, k⟩ := k P
  refine ⟨same, fun κ _ _ enc ctr₁ ctr₂ F₀ => ?_⟩
  obtain ⟨whole, M, -⟩ := k κ enc ctr₁ ctr₂ F₀
  refine ⟨fun l _ => show (Y.role P l).count z ≤ 3 by cases Y.role P l <;> decide, ?_⟩
  intro L C₁ C₂ C₃
  exact ⟨whole, ⟨M.parts, M.blocks, M.first, M.second, M.third⟩, fun T W H C cap strong B s₀ s₁ k n pairs starts keeps most =>
    (Proof.wholeCipher H Γ G S Y P T W C cap s₀ s₁ 36 3 pairs strong B L k n starts keeps Blk κ enc C₁ C₂ C₃ _ _ _ M.blocks.1
      M.blocks.2.1 M.blocks.2.2 M.first M.second M.third).2 card le_rfl most le_rfl le_rfl le_rfl rfl⟩
end ExactSeeds.SlotBatch.Joined.Witness
