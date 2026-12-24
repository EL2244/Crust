import ExactSeeds.Prep.Witness.MixedHolds
import ExactSeeds.Prep.Proof.Passes
import ExactSeeds.Prep.Proof.Tests
/-! # Witness: batches on the written program meet the premises, lie inside the bound, and an honest first batch gives output -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Mixed
open Classical Finset Design
open Batch hiding Counts
open Common hiding shown
open SeedEngine.Setting (Counts Call real bound sampler)
open SeedEngine.Witness (Digest)
open scoped ENNReal BigOperators

variable (κ : Key)
/-- **The premises of the claims on the engine hold on the written program,** among nine holders, for each matrix and each corrupt set within
a set of four. The plan of the program is the same for all of them. The program has at most 11,446,700 nodes and 39,057,356 products,
each factor has at most 152 terms, and each sum of bits that opens or goes out 11,149. Ties modulo 1021 take quotients of 31 bits, each dealer
runs the moduli of its own numbers, which are both, and weights come from two vectors of `2¹⁴` entries. Each batch has trees of 20 layers and 151 rounds before Verdict: 141 of the program, nine levels of
the check and one more. The script of the design counts eight levels, since it joins products. The header of `Witness.MixedBase` lists the limits. -/
theorem realized_met : let D := design κ; let X := profile κ
    (D = (bare κ).written Full.most ∧ (bare κ).plan Full.most = plan) ∧
    D.Ok ∧ D.Sound ∧ (picker κ).Serves X ∧ (∀ c ∈ X.used, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) ∧
    D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ D.base.corrupt = κ.C ∧
    D.A = κ.A ∧ D.batch.slots = ExactSeeds.design ∧ (Fintype.card D.Node ≤ 11446700 ∧ ∀ r, ∑ x, (D.prods r x).length ≤ 39057356) ∧
    (D.Sparse 152 11149 ∧ plan.run.2.length ≤ 11446700 ∧ (plan.run.2.map (·.prods.length)).sum ≤ 39057356) ∧
    (D.base.modulus D.large = .large 9 ∧ D.base.modulus D.small = .short 20) ∧
    (Fintype.card D.base.A = 2 ^ 14 ∧ Fintype.card D.base.B = 2 ^ 14) ∧ X.width = 42 ∧
    ∀ x z, X.parse x = some z → z.prog.depth = 141 ∧ z.prog.last = 151 ∧ (∀ j, z.prog.layers j = 20) ∧
      (∀ c, (z.prog.blocks c).length = 9) ∧ 
      ∀ j m, (z.prog.under j m ↔ ∃ l ∈ z.prog.numbers j, D.tieMod (l.map id Prod.fst) = m) ∧ z.prog.under j m :=
  ⟨⟨rfl, plan_eq κ⟩, design_ok κ, Proof.deals _ _ (design_ok κ), serves κ, least κ, paired κ, rings κ, Fintype.card_fin 9, rfl, rfl, rfl,
    rfl, (built κ).2.2.1, (built κ).2.2.2, ⟨rfl, rfl⟩, ⟨Fintype.card_fin _, Fintype.card_fin _⟩, rfl, fun x z h => by
      obtain ⟨valid, rfl⟩ := parsed h
      exact ⟨depth_eq .., last_eq .., fun _ => rfl, (fit κ).framed_blocks _, fun j m => ⟨(fit κ).framed_under _ j m, both κ valid j m⟩⟩⟩

/-- **The bound is small.** With up to `2¹²⁷` calls of the hash, `2¹⁰⁰` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names, the bound of the engine and
the distance to the preparation under the written sampler are below `2⁻¹²⁰`. -/
theorem bound_small (c : Counts) (hashes : c.hashes ≤ 2 ^ 127) (steps : c.steps ≤ 2 ^ 100) (salts : c.salts ≤ 2 ^ 128)
    (tests : c.tests ≤ 2 ^ 80) (names : c.names ≤ 2 ^ 64) : let D := design κ; let X := profile κ
    c.Capped X ∧ bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧
    ∀ (h : D.Sound) (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), c.Bound E →
      statDist ((real X).law E) (((picker κ).world h X (sampler tools)).law E) < 1 / 2 ^ 120 := by
  have calls : c.calls (design κ).setting = c.hashes + 2102 * c.steps :=
    congrArg (c.hashes + · * c.steps) (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 20 = 2102)
  have cap : c.Capped (profile κ) := ⟨by omega, names, tests, salts, (by decide : 42 ≤ 2 ^ 32)⟩
  exact ⟨cap, SeedEngine.Proof.whole_paired (paired κ) (rings κ) cap, fun h α E b =>
    Proof.atSize _ _ h _ (design_ok κ) _ (serves κ) _ (paired κ) (rings κ) α E c b cap _ (.inr rfl)⟩

variable (new gates : ℕ)
/-- The honest environment for a request on new parts alone, with any known streams and salts of corrupt holders. -/
def honest (known : (design κ).setting.Table) (salt : Fin 9 → Digest) : (design κ).setting.Plan where
  prog := program (order κ ⟨new, gates, []⟩)
  known := known
  lasting _ _ := none
  priv _ := ()
  salt := salt
  name ν := (ν, new, gates, [])
  source _ c := (0, ((address (order κ ⟨new, gates, []⟩) c).map (·.tag)).getD (.gate 0))
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin (design κ).setting.Msg m : ℕ)
  lead := (0 : Fin 9)
variable {new gates}
theorem honest_fits (valid : Mix.Valid ⟨new, gates, []⟩) (known salt) : (honest κ new gates known salt).Fits (profile κ) where
  parse _ _ := if_pos valid
  fresh _ c := no_reads κ ((Nat.lt_or_ge c.1.val new).imp_right .inl)
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [profile, honest]
    exact key m
/-- **An honest first batch passes inside the bound, and gives output.** Take up to 32 attempts on new parts and up to 32 gates. The honest
environment makes at most 2,875,841 calls of the hash, 1,377 steps, 9 salts and 18 tests, on one name. These counts times the number of
batches for `2⁶⁴` signatures lie within the caps. All holders outside the corrupt set get a result whose public values say that all parts and
attempts give output, but for a chance of `2⁻⁶⁷`, on the engine and over the preparation. One batch is played, and it carries no part.
Over all batches for `2⁶⁴` signatures the last chance adds up to `2^-5.6`. -/
theorem outputs_met (few : new ≤ 32 ∧ gates ≤ 32) (known salt) (h : (design κ).Sound) :
    let p := honest κ new gates known salt; let X := profile κ; let π := picker κ
    let fails (x : (design κ).setting.Dg × (design κ).setting.Replies × ((design κ).setting.H → Option (design κ).setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, ∀ P, ∀ i < new, π.reading.gives p.prog out.shown P i)
    p.Fits X ∧ (∀ j, p.Honest j ↔ j ∉ κ.C) ∧ apart p = ⟨2875841, 1377, 9, 18, 1⟩ ∧ (apart p).Bound (p.run X) ∧
    (repeated batches (apart p)).Capped X ∧ bound X (repeated batches (apart p)) (q ^ 11) 1 < 1 / 2 ^ 120 ∧
    mean ((real X).law (p.run X)) fails ≤ 1 / 2 ^ 67 ∧ mean ((π.world h X (sampler tools)).law (p.run X)) fails ≤ 1 / 2 ^ 67 := by
  intro p X π fails
  have valid : Mix.Valid ⟨new, gates, []⟩ := ⟨few.1, few.2, nofun, List.nodup_nil⟩
  have one : 1 ≤ q ^ 11 := Nat.one_le_pow _ _ (by decide)
  have las : Fintype.card ((s : (design κ).setting.S) × (design κ).setting.Las s) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  have nine : Fintype.card (design κ).setting.H = 9 := Fintype.card_fin 9
  have parts : SeedEngine.parts (design κ).setting.deep = 210 := (by decide : SeedEngine.parts 20 = 210)
  have last : p.prog.last = 151 := last_eq κ _
  have small : (counted p).steps ≤ 2 ^ 23 := by
    simp only [counted, las, nine, parts, last]
    decide
  obtain ⟨-, lt, -⟩ := bound_small κ (counted p) (small.trans (by norm_num)) (small.trans (by norm_num))
    (small.trans (by norm_num)) (small.trans (by norm_num)) (by decide : 1 ≤ 2 ^ 64)
  obtain ⟨-, -, a, b, c, d, e⟩ := Proof.manyBatches _ p nine last.le (by decide : 20 ≤ 28)
  obtain ⟨cap, lt', -⟩ := bound_small κ _ a b c d e
  have req : π.reading.req p.prog = Mix.request ⟨new, gates, []⟩ := congrArg (Option.elim · _ Order.r) (get_order κ valid)
  obtain ⟨real, ideal⟩ := Proof.outputs _ _ h _ (design_ok κ) _ (serves κ) _ one (least κ) p (honest_fits κ valid ..) rfl
    fun g => ∀ P, ∀ i < new, g P i
  rw [req] at real ideal
  have short : mean (openings (design κ).batch (Mix.request ⟨new, gates, []⟩))
      (fun o => ind (¬ ∀ P, ∀ i < new, o.Gives (design κ).batch 0 (Mix.request ⟨new, gates, []⟩) P i)) ≤ 7 / 2 ^ 70 := by
    refine le_trans (le_of_eq ?_) (gives κ valid)
    rw [← mean_ind]
    refine congrArg (mean _) (funext fun o => congrArg (fun x => ind (¬ x)) (propext (forall_congr' fun P => ?_)))
    rw [show made (Mix.request ⟨new, gates, []⟩) P = new by cases P; exacts [Mix.length_eq _, rfl, rfl]]
  have two := add_le_add (Tight.node_le (fit κ) (plain κ ⟨new, gates, []⟩) (Tight.base_three κ Input) rfl
    fun c => least κ c (mem_univ _)) short
  have sum : (1 : ℝ≥0∞) / 2 ^ 240 + 7 / 2 ^ 70 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 67 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  exact ⟨honest_fits κ valid .., fun j => and_iff_right (mem_univ _), by simp only [apart, nine, parts, last],
    Proof.apart _ X p (shape κ valid), cap, lt', real.trans (two.trans (le_self_add.trans sum)),
    (ideal _ (.inr rfl)).trans ((add_le_add two (ENNReal.ofReal_le_ofReal lt.le)).trans sum)⟩
end ExactSeeds.Prep.Witness.Mixed
