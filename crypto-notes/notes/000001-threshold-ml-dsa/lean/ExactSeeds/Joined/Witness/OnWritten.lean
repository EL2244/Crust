import ExactSeeds.Joined.Statement.OnWritten
import ExactSeeds.Joined.Witness.Whole
import ExactSeeds.Joined.Witness.SetupSigns
import ExactSeeds.Prep.Witness.RowsPicker
import ExactSeeds.Prep.Witness.RowsKey
import ExactSeeds.Proof.LinesRankCycle
import ExactSeeds.Proof.Usual
/-! # Key generation and batches on the written programs, for each circulant code -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Written
open Classical Finset Function Common Setup MeasureTheory
open Prep Prep.Design Prep.Witness
open Shares (Engine)
open SeedEngine (Sets)
open ExactSeeds.Proof (muOf digest_fixedHash)
open scoped BigOperators ENNReal

section Any
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem reading_lt (few : Γ.N ≤ 32) (step : J.E.perStep ≤ 2 ^ 20) (sized : G.Sized) (n : Counts)
    (hb : n.batch.steps + n.batch.tests ≤ 2 ^ 128) (hr : n.steps + n.approvals ≤ 2 ^ 128) :
    Suite.reading J n (1 / 2 ^ 300) 0 < 1 / 2 ^ 120 := by
  have step : ((J.E.perStep : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast step
  have most : ((G.most : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast sized.most
  have few : ((Γ.N : ℕ) : ℝ) ≤ 32 := by exact_mod_cast few
  have hb' : ((n.batch.steps + n.batch.tests : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hb
  have hr' : (n.steps : ℝ) + n.approvals ≤ 2 ^ 128 := by exact_mod_cast hr
  simp only [Suite.reading, SeedEngine.Setting.readCost, Nat.cast_zero, zero_mul, zero_div, add_zero]
  calc _ ≤ (2 ^ 20 : ℝ) * 2 ^ 128 * (1 / 2 ^ 300) + 2 * (2 ^ 16 + 4 * 32 ^ 3) * 2 ^ 128 * (1 / 2 ^ 300) := by gcongr
    _ < _ := by
      rw [show (2 : ℝ) ^ 300 = 2 ^ 150 * 2 ^ 150 by rw [← pow_add]]
      norm_num
/-- A session with small losses delivers at the rate of a stock pass. -/
theorem delivers_often {A : Mat} {x : J.Session} {n : Counts} {k : ℕ} (slots : Γ.σ = design) (f : J.Fits A ∅ (q ^ 11))
    (g : G.Fits ∅ (q ^ 11)) (X : x.Fits ∅ k) (keeps : ∀ H pk, Keeps (x.sign H pk) n) (h₁ : short x.y k ≤ 7 / 2 ^ 70)
    (h₂ : x.loss n k (q ^ 11) < 1 / 2 ^ 119) (rho : Rho) (s : Pair) (r : Further.Regular Γ.setting.B A) (k₁ : size s.1 ≤ 4)
    (k₂ : size s.2 ≤ 4) (u : ¬ LowBits.Unusual (rho, A) s) : LowBits.Mean.tables {H | x.delivers H ∅ (rho, A) s < 0.018} ≤ 1 / 2 ^ 256 := by
  refine (measure_mono fun H (slow : x.delivers H ∅ (rho, A) s < 0.018) => ?_).trans
    (ExactSeeds.Proof.usualRate (rho, A) s x.msg k₁ k₂ u)
  have rate := Proof.releases H Γ G J ∅ (rho, A) s x k _ n _ f g X k₁ k₂ (keeps _ _) (digest_fixedHash ..)
  refine ⟨_, digest_fixedHash .., ?_⟩
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.018 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 7 / 2 ^ 70 + 1 / 2 ^ 119) : ℝ) ≤ 0.019 := by norm_num
  rw [Further.Regular] at r
  rw [slots] at rate
  linarith
theorem linked {N : ℕ} {D : Design N} (R : Tight.Fit D) (y : D.Order) {l j} (h : owner y l = some j) :
    (program (R.framed y)).Linked ∧ (program (R.framed y)).targets = (program (R.framed y)).preparers :=
  ⟨⟨j, mem_filter.2 ⟨mem_univ _, l, h⟩⟩, rfl⟩
theorem perStep_le (E : SeedEngine.Setting) [E.Chosen] (n : Fintype.card E.H ≤ 25) (none : E.family = ∅) : E.perStep ≤ 2 ^ 20 := by
  have c := SeedEngine.Keyed.termCount E {E.plus}
  rw [none, filter_empty, card_empty, card_singleton] at c
  have := Nat.choose_le_choose 2 ((Nat.sub_le _ #E.corrupt).trans n)
  refine (sum_le_card_nsmul _ _ 26 fun a _ => ?_).trans ?_
  · rcases a with _ | _ | _ <;> simp [SeedEngine.Setting.perKey, Nat.lt_succ_of_le n]
  · rw [c, smul_eq_mul]
    have : Nat.choose 25 2 = 300 := by decide
    omega
end Any

/-- A code, the number of approvers, and the flag for the early check. -/
structure Choice where
  (R : Row) (n : ℕ) (fast : Bool)
  ok : R.f < n ∧ n ≤ R.N ∧ (fast → 3 * R.f < R.N)
variable (X : Choice)
/-- All holders prepare and are online. -/
@[reducible] def Choice.all : Profile := ⟨X.R.N, X.R.f, X.R.N, X.R.N, X.n, design, true, true, X.fast, true, false, fun O _ P => O ⊆ P⟩
theorem Choice.valid : X.all.Valid :=
  ⟨⟨X.R.many, le_rfl, le_rfl⟩, ⟨X.ok.1, X.ok.2.1⟩, .inl rfl, X.ok.2.2, id, nofun, fun _ _ => ⟨Subset.rfl, fun _ _ _ _ c a a' =>
    lt_of_lt_of_le (by rw [c]; exact X.ok.1.trans_le X.ok.2.1) (card_le_card (subset_inter a a'))⟩, X.R.few.trans (by decide)⟩
theorem Choice.voters : ∃ S : Finset (Fin X.R.N), #S = X.n :=
  (exists_subset_card_eq (s := univ) (X.ok.2.1.trans_eq (Fintype.card_fin _).symm)).imp fun _ h => h.2
theorem Choice.among : Among X.all X.R.N X.R.f X.n X.fast :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), rfl, rfl, rfl, rfl⟩
theorem Choice.above {C : Finset (Fin X.R.N)} (few : #C ≤ X.R.f) : ∃ U : Sets (Fin X.R.N) X.R.f, C ⊆ U.1 :=
  let ⟨U, sub, card⟩ := exists_superset_card_eq few (by have := X.R.many; rw [Fintype.card_fin]; omega)
  ⟨⟨U, card⟩, sub⟩
theorem short_all {G : Engine X.all} {J : Setup X.all G} (y : J.D.Order) (B : Batch.Program X.R.N) (r : BatchReq X.R.N)
    (h : ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < 32, o.Gives B 0 r .low i}).toReal ≤ 7 / 2 ^ 70)
    (eB : J.D.batch = B) (er : y.r = r) : Setup.short y 32 ≤ 7 / 2 ^ 70 := (short_eq y 32 eB er).trans_le h

variable (C : Finset (Fin X.R.N)) (plus : Sets (Fin X.R.N) X.R.f) (within : C ⊆ plus.1)
@[reducible] def key (A : Mat) : X.R.Key := ⟨C, plus, within, A⟩
/-- The engine of runs, with the points of bits of the engine of batches. -/
def runs : Engine X.all :=
  { Shares.Witness.panelled X.valid plus (Shares.Witness.byPairs _) with ptsE := (key X C plus within 0).sizes.spotsE.points }
theorem runs_valid : (runs X C plus within).Valid :=
  let h := (Shares.Witness.by_pairs X.valid plus rfl rfl).valid
  { h with
    zero := fun
      | .two => slot_zero _ ▸ (key X C plus within 0).sizes.spotsE.slots.slot 0
      | .short => h.zero .short
      | .long => h.zero .long }
theorem runs_sized : (runs X C plus within).Sized :=
  let h := (Shares.Witness.by_pairs X.valid plus rfl rfl).sized
  ⟨h.two, h.short, h.long, h.digest, h.mac, h.most⟩
theorem runs_fits : (runs X C plus within).Fits C (q ^ 11) :=
  ⟨X.valid, runs_valid .., within, by norm_num, Shares.Witness.least_K⟩

theorem runs_node : (runs X C plus within).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((runs X C plus within).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (runs_sized X C plus within).short, show (runs X C plus within).deep = 4 from rfl]
  norm_num
theorem levels_le (one : Bool) : (runs X C plus within).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]

variable (A : Mat)
/-- The set-up at a matrix. -/
def setup : Setup X.all (runs X C plus within) where
  D := Row.design (key X C plus within A)
  X := Row.profile _
  π := Row.picker _
  online _ := some univ
  holder := .refl _
  bits := .refl _
  digest := .refl _
theorem setup_fits : (setup X C plus within A).Fits A C (q ^ 11) where
  design := Row.design_ok _
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  zero := ⟨slot_zero _, (SeedEngine.Witness.prime_row 1021 X.R.N (X.R.few.trans_lt (by decide))).2,
    (@SeedEngine.Witness.prime_row q X.R.N (Shares.Witness.prime .long) (X.R.few.trans_lt (by decide))).2⟩
  rings := ⟨(by decide : 2 ≤ 58), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num, Row.least _⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Row.serves _).2.2.2 x z h
    ⟨a, b, c, d, by
      obtain ⟨valid, rfl⟩ := Row.parsed h
      obtain ⟨l, e⟩ := Row.deals (x := Row.mix x) (key X C plus within A) 0
      exact linked (Row.fit _) _ e⟩
theorem valid : Mixed.Mix.Valid ⟨32, 32, []⟩ := ⟨le_rfl, le_rfl, nofun, List.nodup_nil⟩
/-- A session on 32 attempts with new parts and 32 gates. -/
def session (msg : Bytes) : (setup X C plus within A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Row.order (key X C plus within A) ⟨32, 32, []⟩
  name ν := (ν, 32, 32, [])
  write _ m := (Fintype.equivFin (Row.design (key X C plus within A)).setting.Msg m : ℕ)
  O := univ
  S := X.voters.choose
  msg := msg
theorem session_fits (msg : Bytes) : (session X C plus within A msg).Fits ∅ 32 := by
  have all : (setup X C plus within A).preparers (session X C plus within A msg).y = univ := filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, if_pos valid, fun _ _ => rfl, Row.get_order _ valid, rfl⟩,
    fun r m _ _ _ => Row.read_write (key X C plus within A) _ r m, fun _ => rfl, disjoint_empty_right _, ?_,
    ⟨(by decide : (Mixed.Mix.request ⟨32, 32, []⟩).attempts = (List.range 32).map fun i => ((0, i), (0, i))), le_rfl, le_rfl⟩, (by decide : 0 < 32), le_rfl, (by norm_num : 32 ≤ 2 ^ 16), le_rfl⟩
  rw [all]
  exact ⟨Fintype.card_fin _, Subset.rfl, Fintype.card_fin _, subset_univ _, X.voters.choose_spec⟩
theorem short_le (msg : Bytes) : short (session X C plus within A msg).y 32 ≤ 7 / 2 ^ 70 :=
  short_all X _ _ _ (short_of (N := X.R.N) (Row.design (key X C plus within A)).batch (Row.request X.R ⟨32, 32, []⟩)
    ⟨Row.length_eq X.R ⟨32, 32, []⟩, Row.gives (key X C plus within A) valid⟩) rfl rfl
theorem serves : (setup X C plus within A).Serves A C where
  fits := ⟨Prep.deals _ _ (Row.design_ok _), setup_fits ..⟩
  rings := ⟨Row.paired _, Row.rings _, (by decide : 58 ≤ 2 ^ 32)⟩
  size := ⟨(Row.places_le _).trans (by norm_num), fun x z h => by obtain ⟨-, rfl⟩ := Row.parsed h; exact Row.last_le ..⟩
  mixes ν new carried gates few gates_le := by
    let l : List ((SeedEngine.Witness.Digest × ℕ) × SeedEngine.Witness.Digest) := (List.range carried).map fun j => ((0, j), 0)
    let x := Row.mix (R := X.R) (ν, new, gates, l)
    have size : x.size = new + carried := by simp [x, l, Mixed.Mix.size, Row.mix]
    have v : x.Valid := ⟨size ▸ few, gates_le, by simp [x, l, Row.mix]; omega, by
      simp only [x, l, Row.mix, List.map_map]
      exact List.nodup_range.map fun a b e => congrArg Prod.snd e⟩
    refine ⟨(ν, new, gates, l), _, if_pos v, rfl, Row.order _ x, ?_, rfl, x.length_eq.trans size, rfl, ?_⟩
    · exact (congrArg (Option.bind · _) (if_pos v)).trans (Row.get_order _ v)
    · change (x.request.attempts.countP _) = _
      rw [Mixed.Mix.request, List.countP_map, size, List.range_add, List.countP_append, List.countP_map,
        List.countP_eq_zero.2 fun a ha => ?_, List.countP_eq_length.2 fun a _ => ?_, List.length_range, zero_add]
      · simp [Mixed.Mix.part, x, Row.mix]
      · simp [Mixed.Mix.part, x, Row.mix, List.mem_range.1 ha]
  few x y hy := by
    obtain ⟨z, hz, e⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨v, rfl⟩ := Row.parsed hz
    cases (Row.get_order _ v).symm.trans e
    exact Row.made_le X.R v .low
  session msg := ⟨session X C plus within A msg, rfl, session_fits .., short_le ..⟩
  reading := reading_lt (X.R.few.trans (by decide)) (perStep_le _ Row.holders rfl) (runs_sized ..)
theorem written : (setup X C plus within A).Written X.R.plan := ⟨_, _, rfl, Row.plan_eq _⟩

variable (expandA : Rho → Mat)
/-- Key generation and batches on the written programs. -/
def suite : Suite X.all (runs X C plus within) where
  K := Key.Rows.design (key X C plus within 0) expandA
  X := Key.Rows.profile _ _
  π := Key.Rows.picker _ _
  holder := .refl _
  J := setup X C plus within
theorem suite_rings : (suite X C plus within expandA).E.Rings 256 (suite X C plus within expandA).X.used := ⟨.inl rfl, fun r => r.elim⟩
theorem suite_fits : (suite X C plus within expandA).Fits expandA C (q ^ 11) where
  design := Key.Rows.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := C)).symm, (map_refl (s := plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  zero := (setup_fits X C plus within 0).zero.2
  rings := ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, by norm_num,
    SeedEngine.Proof.least_paired (Key.Rows.paired _ _) (suite_rings X C plus within expandA)⟩
  programs x z e := by
    cases e
    exact ⟨(SeedEngine.Witness.Exact.fields_le (G := (Key.Rows.design (key X C plus within 0) expandA).setting) _
      fun _ c => c.elim).trans Row.holders, (Key.Rows.get ..).trans_ne nofun, Key.Written.framed_shape _ rfl rfl,
      Key.Written.framed_separates _, rfl, rfl⟩

/-! ## The four codes -/

open ExactSeeds.Witness in
/-- Each pair of the list has a code. -/
theorem exists_row : ∀ x ∈ [(9, 4), (17, 8), (25, 8), (25, 12)], ∃ R : Row, x = (R.N, R.f) := by
  obtain ⟨⟨a, a'⟩, -, ⟨b, b'⟩, ⟨c, c'⟩, d, d'⟩ := codes_carries
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨⟨8, 4, 3, 1, _, _, _, chain9, by decide, fun i => ⟨(chain9_forms i).1, (chain9_forms i).2.1.trans_lt (by decide),
      (chain9_forms i).2.2, (by decide : 9 ≤ 33)⟩, ExactSeeds.Proof.rank9, ?_, by rw [a, a']; decide, ?_⟩, rfl⟩,
    ⟨⟨16, 8, 4, 2, _, _, _, chain17, by decide, fun i => ⟨(chain17_forms i).1, (chain17_forms i).2.1.trans_lt (by decide),
      (chain17_forms i).2.2, (by decide : 17 ≤ 33)⟩, ExactSeeds.Proof.rank17, ?_, by rw [b, b']; decide, ?_⟩, rfl⟩,
    ⟨⟨24, 8, 4, 1, _, _, _, chain25, by decide, fun i => ⟨(chain25_forms i).1, (chain25_forms i).2.1.trans_lt (by decide),
      (chain25_forms i).2.2, (by decide : 17 ≤ 33)⟩, ExactSeeds.Proof.rank25.1, ?_, by rw [c, c']; decide, ?_⟩, rfl⟩,
    ⟨⟨24, 12, 5, 2, _, _, _, chain25wide, by decide, fun i => ⟨(chain25wide_forms i).1, (chain25wide_forms i).2.1.trans_lt (by decide),
      (chain25wide_forms i).2.2, le_rfl⟩, ExactSeeds.Proof.rank25.2, ?_, by rw [d, d'], ?_⟩, rfl⟩⟩ <;>
    rw [Gates.sum_stock] <;> simp only [Stock.width, a, a', b, b', c, c', d, d'] <;> decide +kernel
theorem onCodes {claim : ℕ → ℕ → ℕ → Bool → Prop} (h : ∀ X : Choice, claim X.R.N X.R.f X.n X.fast) : OnCodes claim := by
  intro x hx n fast lo hi early
  obtain ⟨R, rfl⟩ := exists_row x hx
  exact h ⟨R, n, fast, lo, hi, early⟩

open SeedEngine.Setup.Witness in
theorem writtenMet : WrittenMet := onCodes fun X => by
  obtain ⟨U₀, sub₀⟩ := X.above (C := ∅) (Nat.zero_le _)
  refine ⟨X.all, Key.Rows.plan X.R, X.R.plan, X.among, (Key.Rows.facts (key X ∅ U₀ sub₀ 0) 0).2.2.2,
    (Row.built (key X ∅ U₀ sub₀ 0)).2.2.2, fun expandA C few => ?_⟩
  obtain ⟨U, sub⟩ := X.above few
  let S := suite X C U sub expandA
  let Y := bitRing S ⟨rfl, fun _ => rfl⟩
  have keys : Fintype.card GyreHelped.Links.Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have digest : Fintype.card GyreHelped.Links.Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have room : X.R.f + 2 ≤ Fintype.card (Fin X.R.N) := by have := X.R.sizes; rw [Fintype.card_fin]; show _ ≤ X.R.m + 1; omega
  exact ⟨_, S, Y, Serving.under S.E Y.keying (0 : Fin X.R.N) GyreHelped.Links.Key (fun _ => 0) (fun _ => 0) fun _ => 0,
    ⟨⟨_, rfl, Key.Rows.plan_eq ..⟩, written X C _ sub⟩,
    ⟨keys, digest, (Fintype.card_fin _).ge, Row.holders.trans (by norm_num), Row.holders.trans (by norm_num)⟩,
    fun h₁ h₂ h₃ => ⟨Serving.under_ok (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) room
      fun _ h => (notMem_empty _ h).elim, ⟨Serving.serves (E := S.E) (K := Y.keying) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
      (Fintype.equivFinOfCardEq keys), fun _ => trivial⟩,
      toy _ fun _ z => (SeedEngine.Setup.Setting.Label.some _ z).some, toy_failure⟩, Fintype.card_fin _,
    bitRing_reads _ _ (Key.Design.program (Key.Rows.order _ _)) (fun A => program (Row.order _ ⟨32, 32, []⟩))
      ⟨rfl, fun _ => rfl⟩, runs_fits .., runs_sized ..,
    ⟨suite_fits .., Key.Rows.paired _ _, suite_rings .., (by decide : 25 ≤ 2 ^ 32), rfl, rfl,
      (Key.Rows.places_le _ _).trans (by norm_num), fun ν => ⟨ν, _, rfl, rfl⟩, fun x z e => by
        cases e; exact (Key.Written.framed_last (Key.Rows.fit _ expandA)).trans (by decide : 70 + 8 + 1 ≤ 80)⟩, serves X C _ sub⟩

theorem signsStock : SignsStock := onCodes fun X => by
  obtain ⟨plus, within⟩ := X.above (C := ∅) (Nat.zero_le _)
  refine ⟨X.all, X.R.plan, _, setup X ∅ plus within, X.among, runs_fits .., fun A => ⟨written .., serves .., fun msg =>
    ⟨session X ∅ plus within A msg, rfl, session_fits .., ?_⟩⟩⟩
  let x := session X ∅ plus within A msg
  have few : calls x 4 ≤ 2 ^ 64 := (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right (Row.last_le ..) _) _)
    (Nat.succ_le_succ X.R.few)).trans (by decide : (153 + 16 + 32 * (4 + 7)) * 26 ≤ 2 ^ 64)
  refine delivers_often rfl (setup_fits ..) (runs_fits ..) (session_fits ..) (fun H pk => sign_keeps H pk _ (levels_le X ∅ plus _))
    (short_le ..) ?_
  have cap := capped_flat few
  have h₁ := Proof.size _ _ (setup X ∅ plus within A) 256 (flat (calls x 4)) (Row.paired _) (Row.rings _) Subset.rfl (runs_sized ..)
    (Row.capped _ _ (few.trans (by norm_num)) (few.trans (by norm_num)) (few.trans (by norm_num)) (few.trans (by norm_num)) few)
    cap.runs.1 cap.runs.2.1 cap.runs.2.2
  have h₂ := bound_nonneg (runs X ∅ plus within) (flat (calls x 4)).runs (q ^ 11)
  have h₃ : (program x.y).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Tight.node_le (Row.fit _) (Row.plain _ ⟨32, 32, []⟩) (Row.base_three (key X ∅ plus within A)) rfl
      fun c => Row.least _ c (mem_univ _))).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node X ∅ plus within) (Nat.cast_nonneg (α := ℝ) 32)
  have h₅ : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + (32 : ℕ) * (1 / 2 ^ 240) < 1 / 2 ^ 119 := by norm_num
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅
end ExactSeeds.Joined.Witness.Written
