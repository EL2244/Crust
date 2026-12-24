import ExactSeeds.Specified.Statement.Met
import ExactSeeds.Specified.Witness.Streams
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Setup.Witness.Serves
/-! # Pages, streams and a set-up for each suite whose programs follow courses -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness
open Finset Function Classical Common Suite
open Shares (Engine)
open SeedEngine.Specified (Sizes Follows Form)
open SeedEngine.Specified.Witness.Size (Block near_any)
open SeedEngine.Setting (Has perKey)
open Joined.Witness.Blocks (seeded)
open GyreHelped.Links (Key Digest)
open scoped BigOperators

/-- Three streams for a batch and two for an attempt. -/
@[reducible] def batchCut : Cut := ⟨3, 2 ^ 16, 2 ^ 22, by norm_num⟩
@[reducible, inherit_doc batchCut] def runCut : Cut := ⟨2, 2 ^ 6, 2 ^ 12, by norm_num⟩
/-- The numbers in the bound, for check rings with at least k residues. -/
def numbers (k : ℕ) : Sizes := ⟨k, 1, 1, 3, 1 / 2 ^ 300, 1 / 2 ^ 260⟩

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- The label of a run is that of a seed. -/
def runSeed : Use G → Bool | .seed .. => true | _ => false
/-- Codes for the coins of all engines, and ways to write messages. -/
structure Kit where
  keys : Codes S.E
  batches : (A : Mat) → Codes (S.J A).E
  write₀ : S.E.Msg → S.E.Str
  write : (A : Mat) → (S.J A).E.Msg → (S.J A).E.Str
  degree : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f
variable {S} (K : Kit S) (aes : Bool)
/-- The hashes and streams. -/
def Kit.paging : Paging S where
  Y₀ := hashing S.E K.keys.join
  own := streams S.E K.keys.join aes batchCut runCut (O := Empty) (fun _ => Unit) Empty.elim
  fill₀ := ownFill S.X K.write₀
  Y A := hashing _ (K.batches A).join
  low A := streams _ (K.batches A).join aes batchCut runCut Use.Ans runSeed
  fill A := ownFill (S.J A).X (K.write A)
  label _ := .refl _
  read _ u := runCut.value u.Ans aes (runSeed u)
  seeds A u h := by
    have := runCut.seed_of_keys h
    cases u <;> first | exact ⟨_, _, rfl⟩ | cases this
  degree := K.degree
/-- The programs follow the courses, strings can be read back, and the values of seeds are short enough. -/
structure Kit.Good : Prop where
  keys : ∀ x y, S.X.parse x = some y → Follows K.keys.courses y.prog ∧ y.prog.rings ≠ none
  batches : ∀ A x y, (S.J A).X.parse x = some y → Follows (K.batches A).courses y.prog ∧ y.prog.rings ≠ none
  kinds : K.keys.Wide ∧ ∀ A, (K.batches A).Wide
  read₀ : ∀ P r m, S.X.read P r (K.write₀ m) = some m
  read : ∀ A P r m, (S.J A).X.read P r (K.write A m) = some m
  short₀ : ∀ n U, Joined.Witness.Blocks.Under (SeedEngine.Setting.Use.Ans S.E (.seed n U)) (2 ^ 30 + 2 ^ 28)
  short : ∀ A n U, Joined.Witness.Blocks.Under (SeedEngine.Setting.Use.Ans (S.J A).E (.seed n U)) (2 ^ 30 + 2 ^ 28)
  run : ∀ x U, Joined.Witness.Blocks.Under (Use.seed (G := G) x U).Ans (2 ^ 20 - 300)

variable {K} (h : K.Good) (k : ℕ)
theorem batch_holds : batchCut.Holds (2 ^ 30 + 2 ^ 28) := ⟨by norm_num, by norm_num⟩
theorem run_holds : runCut.Holds (2 ^ 20 - 300) := ⟨by norm_num, by norm_num⟩
include h in
theorem top_reads : Reads (K.paging aes).top S.X (numbers k) := by
  have r : (K.paging aes).top.long.Reads S.X (1 / 2 ^ 300) 1 := ⟨by positivity, fun _ y _ u =>
    near_any (streams_near S.E K.keys.join aes batchCut runCut (O := Empty) (fun _ => Unit) Empty.elim h.short₀ batch_holds y.prog u), .inl rfl⟩
  refine ⟨r, SeedEngine.Specified.Proof.timed_of_const r (Classical.arbitrary Unit) fun _ _ _ => rfl,
    (K.keys.read_well S.X fun x y e => (h.keys x y e).1).2, ?_⟩
  rintro (u | x)
  exacts [batchCut.keys_le .., Nat.zero_le _]
include h in
theorem low_reads (A : Mat) : Reads ((K.paging aes).low A) (S.J A).X (numbers k) := by
  have r : ((K.paging aes).low A).long.Reads (S.J A).X (1 / 2 ^ 300) 1 := ⟨by positivity, fun _ y _ u =>
    near_any (streams_near _ (K.batches A).join aes batchCut runCut Use.Ans runSeed (h.short A) batch_holds y.prog u), .inl rfl⟩
  exact ⟨r, SeedEngine.Specified.Proof.timed_of_const r (Classical.arbitrary Unit) fun _ _ _ => rfl,
    ((K.batches A).read_well _ fun x y e => (h.batches A x y e).1).2, streams_most _ _ _ _ _ _ _⟩
include h in
theorem run_reads (A : Mat) (u : Use G) : statDist ((unif _).map ((K.paging aes).read A u)) (unif u.Ans) ≤ (numbers k).δ :=
  near_any (runCut.near aes (runSeed u) fun e => by cases u <;> first | exact ⟨_, h.run .., run_holds⟩ | cases e)
theorem formed : (K.paging aes).Formed aes := by
  have b (s) := (batchCut.pages_le aes s).trans (by norm_num : 3 * 2 ^ 16 ≤ 2 ^ 18)
  have r (s) := (runCut.pages_le aes s).trans (by norm_num : 2 * 2 ^ 6 ≤ 2 ^ 18)
  refine ⟨⟨fun _ _ => by cases aes <;> rfl, ?_⟩, fun _ => ⟨fun _ _ => by cases aes <;> rfl, fun _ _ => by cases aes <;> rfl, ?_⟩⟩
  · rintro (u | x)
    exacts [b _, Nat.zero_le _]
  · rintro (u | x)
    exacts [b _, r _]

variable (K)
/-- The split of the answers under the labels of a key. -/
def lowSplit (A : Mat) : (l : (K.paging aes).Label A) → Parting ((K.paging aes).Short A l)
  | .inl u => batchCut.split (S.J A).E.Dg u.Ans aes (seeded u)
  | .inr (_, (u : Use G)) => runCut.split (S.J A).E.Dg u.Ans aes (runSeed u)
/-- The split of all answers. -/
def topSplit : (l : (K.paging aes).top.short.Label) → Parting ((K.paging aes).top.short.Ans l)
  | .inl u => batchCut.split S.E.Dg u.Ans aes (seeded u)
  | .inr (.inl _, x) => (lowSplit K aes _ x.2).map (Equiv.uniqueProd _ (Fin 0 → S.E.Dg)).symm
  | .inr (.inr _, _) => .whole inferInstance inferInstance
theorem topSplit_seed (l) (e : (topSplit K aes l).Long) : (K.paging aes).top.OfSeed l ∧ aes := by
  rcases l with u | ⟨U | a, kid, u | ⟨_, u⟩⟩
  · obtain ⟨a, s⟩ := (batchCut.split_long S.E.Dg u.Ans aes (seeded u)).1 e
    cases u <;> first | exact ⟨⟨_, rfl⟩, a⟩ | cases s
  · exact ⟨⟨_, rfl⟩, ((batchCut.split_long kid.J.E.Dg u.Ans aes (seeded u)).1 ((Parting.long_map ..).1 e)).1⟩
  · have k (u : Use G) := (runCut.split_long kid.J.E.Dg u.Ans aes (runSeed u)).1
    exact ⟨⟨_, rfl⟩, (k u ((Parting.long_map ..).1 e)).1⟩
  all_goals exact e.elim
theorem topSplit_long (l) (e : (K.paging true).Seeded l) : 2 ≤ (topSplit K true l).count ∧ (topSplit K true l).Long := by
  rcases l with u | ⟨a, kid, l⟩
  · obtain ⟨_, _, rfl⟩ := e
    exact ⟨(by decide : 2 ≤ 3), trivial⟩
  · have k (U) (l : (K.paging true).Label (mat kid)) (h : 2 ≤ (lowSplit K true _ l).count ∧ (lowSplit K true _ l).Long) :
        2 ≤ (topSplit K true (.inr (.inl U, ⟨kid, l⟩))).count ∧ (topSplit K true (.inr (.inl U, ⟨kid, l⟩))).Long :=
      ⟨h.1.trans_eq (Parting.count_map ..).symm, (Parting.long_map ..).2 h.2⟩
    obtain ⟨⟨_, rfl⟩, ⟨n, U, e⟩ | ⟨x, U, e⟩⟩ := e <;> refine k _ _ ?_
    · rw [show l = .inl (.seed n U) from e]
      exact ⟨(by decide : 2 ≤ 3), trivial⟩
    · rw [show l = (K.paging true).spot (mat kid) (.seed x U) from e]
      exact ⟨le_refl 2, trivial⟩

/-- The label is one of a run. -/
def inRun : (K.paging aes).top.short.Label → Bool
  | .inr (_, ⟨_, .inr _⟩) => true
  | _ => false
theorem inRun_iff {P : SeedEngine.Setup.Setting} (z : P.Dg × (K.paging aes).top.short.Label) : InRun z ↔ inRun K aes z.2 = true := by
  obtain ⟨d, u | ⟨a, kid, u | y⟩⟩ := z
  · exact iff_of_false (fun ⟨_, _, _, e⟩ => nomatch e) nofun
  · refine iff_of_false (fun ⟨_, _, _, e⟩ => ?_) nofun
    cases e
  · exact iff_of_true ⟨_, _, _, rfl⟩ rfl
theorem run_short (l) (e : (topSplit K aes l).Long) (r : inRun K aes l = true) : (topSplit K aes l).count ≤ 2 ∧ (topSplit K aes l).len ≤ 2 ^ 12 := by
  rcases l with u | ⟨U | a, kid, u | ⟨_, u⟩⟩
  · cases r
  · cases r
  · have k (u : Use G) (a s : Bool) (h : (runCut.split kid.J.E.Dg u.Ans a s).Long) :
        (runCut.split kid.J.E.Dg u.Ans a s).count ≤ 2 ∧ (runCut.split kid.J.E.Dg u.Ans a s).len ≤ 2 ^ 12 := by
      cases a <;> cases s <;> first | exact h.elim | exact ⟨le_rfl, le_rfl⟩
    have := k u aes (runSeed u) ((Parting.long_map ..).1 e)
    exact ⟨(Parting.count_map ..).trans_le this.1, (Parting.len_map ..).trans_le this.2⟩
  all_goals exact e.elim
/-- The form with lengths of their own for batches and runs, for any cipher. -/
def uses (P : SeedEngine.Setup.Setting) (enc : Key → Equiv.Perm Block) : Uses (K.paging aes) P where
  π := (form P (topSplit K aes) (fun l e => (topSplit_seed K aes l e).1) (2 ^ 22) (fun _ _ => Parting.len_le _) enc
    fun _ _ => Classical.arbitrary _).π
  Y₀ b := (topSplit K aes b.1.2).Given
  Y₁ b := (topSplit K aes b.1.2).Half (inRun K aes b.1.2)
  F₀ _ _ := Classical.arbitrary _
  first b := (topSplit K aes b.1.2).early enc _
  second b := (topSplit K aes b.1.2).late enc _
  batch b := (topSplit K aes b.1.2).Long ∧ inRun K aes b.1.2 = false
  run b := (topSplit K aes b.1.2).Long ∧ inRun K aes b.1.2 = true
  Blk := Block
  κ := Key
  enc := enc
  C₁ := ⟨fun b => (topSplit K aes b.1.1.2).len, fun b => Parting.counter _ (Parting.len_le _), fun b => Parting.earlyRows _ _ b.2⟩
  C₂ := ⟨fun b => (topSplit K aes b.1.1.2).len, fun b => Parting.counter _ (Parting.len_le _), fun b => Parting.rows _ b.2.1⟩
  cut := ⟨3, 2 ^ 22, 2, 2 ^ 12⟩
  batches z _ e := ⟨(topSplit_seed K aes _ e.1).1, fun r => Bool.false_ne_true (e.2.symm.trans ((inRun_iff K aes z).1 r)), Parting.count_le _⟩
  runs z _ e := ⟨(topSplit_seed K aes _ e.1).1, (inRun_iff K aes z).2 e.2, (run_short K aes _ e.1 e.2).1⟩
  blocks := ⟨fun _ => Parting.len_le _, fun b => (run_short K aes _ b.2.1 b.2.2).2⟩
  plain b := ⟨Parting.early_plain enc _ _, Parting.late_plain enc _ _⟩
  cipher := ⟨fun b => Parting.early_long enc _ _ b.2, fun b => Parting.late_long enc _ _ b.2⟩

/-- The set-up, with one list of terms and one name of a run for each holder. -/
abbrev setUp (j : S.E.H) : SeedEngine.Setup.Setting :=
  SeedEngine.Setup.Witness.Serving.under S.E (K.paging aes).top.short j Key (fun _ => 0) (fun _ => 0) fun _ => 0
open SeedEngine.Setup.Witness in
/-- **It serves each such suite** among at most 32 holders. -/
theorem served (j : S.E.H) (room : Γ.f + 2 ≤ Γ.N) (few : Γ.N ≤ 32) (sizes : ∀ B ∈ S.E.family, 2 ≤ #B) :
    (K.paging aes).Served aes (setUp K aes j) := by
  let T := (K.paging aes).top.short
  have key : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have digest : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have block : Fintype.card Block = 2 ^ 128 := (Cut.card_bytes 16).trans rfl
  have card : Fintype.card S.E.H = Γ.N := (Fintype.card_congr S.holder.symm).trans (Fintype.card_fin _)
  refine ⟨⟨key, digest, card.ge, card.trans_le (few.trans (by norm_num)), card.trans_le few⟩,
    fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (by rw [← K.degree.1, card]; exact room) sizes,
      ⟨Serving.serves (E := S.E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (.refl _), fun _ => trivial⟩,
      ⟨toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some,
        ⟨Key, Key, Digest, fun k => (k, k), fun (e : Key) (s : Key) => ((s + e : Key), s), rfl, fun _ => rfl⟩, toy_failure, digest⟩,
      ⟨⟨Digest, fun k _ => k, fun _ _ => Classical.arbitrary _⟩, digest⟩,
      ⟨form _ (topSplit K aes) (fun l e => (topSplit_seed K aes l e).1) (if aes then 2 ^ 22 else 0) (fun l e => ?_) 1
        (fun _ _ => Classical.arbitrary _), rfl, block, key, ?_, ?_⟩, fun a => ⟨uses K aes _ 1, rfl, block, key, ?_, ?_⟩⟩⟩
  · rw [if_pos (topSplit_seed K aes l e).2]
    exact Parting.len_le _
  · show ((#({S.E.plus} : Finset S.E.Sets) : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * ((2 ^ 64 + (1 + 32) * 2 ^ 64 : ℕ) : ℝ)) *
      (((if aes then 2 ^ 22 else 0 : ℕ) : ℝ) * (((if aes then 2 ^ 22 else 0 : ℕ) : ℝ) - 1) / 2 / (Fintype.card Block : ℕ)) < _
    rw [block, card_singleton]
    cases aes <;> norm_num
  · cases aes
    · exact (if_neg nofun).mpr rfl
    · exact (if_pos rfl).mpr ⟨rfl, fun z e => ⟨(topSplit_long K _ e).1, fun _ => (topSplit_long K _ e).2⟩⟩
  · show ExactSeeds.Joined.Cut.price ⟨3, 2 ^ 22, 2, 2 ^ 12⟩ 32 < _
    norm_num [ExactSeeds.Joined.Cut.price]
  · subst a
    refine fun z e => ⟨(topSplit_long K _ e).1, fun _ => ?_⟩
    cases r : inRun K true z.2
    exacts [.inl ⟨(topSplit_long K _ e).2, r⟩, .inr ⟨(topSplit_long K _ e).2, r⟩]

variable {K} in
theorem streamed (h : K.Good) : Streamed (K.paging aes).Y₀ S.X (K.paging aes).fill₀ ∧
    ∀ A, Streamed ((K.paging aes).Y A) (S.J A).X ((K.paging aes).fill A) :=
  have pages : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36 := by norm_num
  ⟨⟨⟨rfl, Fintype.card_fin _, rfl, pages⟩, fun P r m => ⟨_, h.read₀ P r m⟩, ownFill_reads _ _ h.read₀, _, K.keys.rules h.kinds.1, h.keys⟩,
    fun A => ⟨⟨rfl, Fintype.card_fin _, rfl, pages⟩, fun P r m => ⟨_, h.read A P r m⟩, ownFill_reads _ _ (h.read A), _,
      (K.batches A).rules (h.kinds.2 A), h.batches A⟩⟩

/-! ## Numbers -/

theorem card_sets {α : Type} [Fintype α] (few : Fintype.card α ≤ 25) : Fintype.card (Finset α) ≤ 2 ^ 25 :=
  Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos few)
/-- A step reads at most 2^30 times among at most 25 holders. -/
theorem reads_le (E : SeedEngine.Setting) (few : Fintype.card E.H ≤ 25) (s : Finset E.KeyName) : ∑ a ∈ s, perKey a ≤ 2 ^ 30 := by
  have a : Fintype.card E.Sets ≤ 2 ^ 25 := (Fintype.card_subtype_le _).trans (card_sets few)
  have b : Fintype.card (Sym2 E.H) ≤ 25 * 25 := (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans
    ((Fintype.card_prod ..).trans_le (Nat.mul_le_mul few few))
  have c := card_sets few
  refine (sum_le_sum_of_subset (subset_univ s)).trans ?_
  simp only [Fintype.sum_sum_type, perKey, sum_const, card_univ, smul_eq_mul, mul_one]
  have : Fintype.card (Sym2 E.H) * (Fintype.card E.H + 1) ≤ 25 * 25 * (25 + 1) := Nat.mul_le_mul b (by omega)
  omega
/-- The counts are at most the large ones. -/
def Below (c : SeedEngine.Setting.Counts) : Prop :=
  c.hashes ≤ 2 ^ 126 ∧ c.steps ≤ 2 ^ 84 ∧ c.salts ≤ 2 ^ 128 ∧ c.tests ≤ 2 ^ 72 ∧ c.names ≤ 2 ^ 64
theorem below {m n t} (w : Within m n t) : Below m ∧ Below n.batch := ⟨w.1 _ (by simp), w.1 _ (by simp)⟩
theorem capped {E : SeedEngine.Setting} {X : E.Profile} (few : Fintype.card E.H ≤ 25) (deep : E.deep ≤ 30) (width : X.width ≤ 2 ^ 32)
    {c} (w : Below c) : (typed c).Capped X := by
  have p : SeedEngine.parts E.deep ≤ 465 := by
    generalize E.deep = d at deep
    interval_cases d <;> decide
  obtain ⟨a, b, s, t, n⟩ := w
  refine ⟨?_, n, t.trans (by norm_num), s, width⟩
  calc c.hashes + c.steps + (2 + (Fintype.card E.H + 1) * SeedEngine.parts E.deep) * c.steps
      ≤ 2 ^ 126 + 2 ^ 84 + (2 + (25 + 1) * 465) * 2 ^ 84 := by gcongr
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
theorem atSpec {E : SeedEngine.Setting} [E.Chosen] (join : Tail ≃ E.Tail) (k : ℕ) {X : E.Profile} (paired : E.Paired 256)
    (rings : E.Rings 256 X.used) (few : Fintype.card E.H ≤ 25) (deep : E.deep ≤ 30) (width : X.width ≤ 2 ^ 32) {c} (w : Below c) {reads : ℕ}
    (h : reads ≤ 2 ^ 128) : AtSpec (hashing E join) X (numbers k) 256 c reads := by
  refine ⟨paired, rings, capped few deep width w, h, ?_, card_fresh, le_rfl,
    (Fintype.card_subtype_le _).trans ((card_sets few).trans (by norm_num))⟩
  have a : (E.perStep : ℝ) ≤ 2 ^ 30 := by exact_mod_cast reads_le E few _
  have b : (reads : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  calc (E.perStep : ℝ) * reads * (1 / 2 ^ 300) ≤ 2 ^ 30 * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
    _ ≤ _ := by norm_num
theorem streams_le (G : Engine Γ) (most : G.most ≤ 2 ^ 16) (few : Γ.N ≤ 25) {m n t} (w : Within m n t) (β : ℕ) (h : β ≤ 2 ^ 30) :
    n.streams G β ≤ 2 ^ 127 := by
  have a : Fintype.card (SeedEngine.Sets G.H Γ.f) ≤ 2 ^ 25 :=
    (Fintype.card_subtype_le _).trans (card_sets ((Fintype.card_fin _).trans_le few))
  obtain ⟨-, c, -, d, -⟩ := (below w).2
  have e : n.steps ≤ 2 ^ 84 := w.2.2.1
  have f := w.2.2.2.2.1
  calc β * (n.batch.steps + n.batch.tests) + 2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3) * (n.steps + n.approvals)
      ≤ 2 ^ 30 * (2 ^ 84 + 2 ^ 72) + 2 * (2 ^ 16 * 2 ^ 25 + 4 * 25 ^ 3) * (2 ^ 84 + 2 ^ 80) := by gcongr
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
theorem run_cost (G : Engine Γ) (most : G.most ≤ 2 ^ 16) (few : Γ.N ≤ 25) {k : ℕ} {m n t} (w : Within m n t) :
    2 * ((G.most : ℝ) + 4 * Γ.N ^ 3) * (n.steps + n.approvals) * (numbers k).δ ≤ 1 / 2 ^ 129 := by
  have a : (G.most : ℝ) ≤ 2 ^ 16 := by exact_mod_cast most
  have b : (Γ.N : ℝ) ≤ 25 := by exact_mod_cast few
  have e : (n.steps : ℝ) ≤ 2 ^ 84 := by exact_mod_cast (w.2.2.1 : n.steps ≤ 2 ^ 84)
  have f : (n.approvals : ℝ) ≤ 2 ^ 80 := by exact_mod_cast w.2.2.2.2.1
  calc 2 * ((G.most : ℝ) + 4 * Γ.N ^ 3) * (n.steps + n.approvals) * (1 / 2 ^ 300)
      ≤ 2 * (2 ^ 16 + 4 * 25 ^ 3) * (2 ^ 84 + 2 ^ 80) * (1 / 2 ^ 300) := by gcongr
    _ ≤ _ := by norm_num
theorem small_within : Within (small 1) smallUnder (2 ^ 64) := by
  refine ⟨fun c h => ?_, by norm_num [smallUnder, large]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> norm_num [small, smallUnder, large]
end ExactSeeds.Joined.Specified.Witness
