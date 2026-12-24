import ExactSeeds.Prep.Statement.KeyWritten
import ExactSeeds.Prep.Witness.KeyWrittenFrame
import ExactSeeds.Prep.Witness.KeySized
import ExactSeeds.Prep.Witness.Nine
import ExactSeeds.Prep.Proof.KeyWired
import SeedEngine.Witness.ProgramShort
/-! # Key generation among nine holders, on the written program

One program serves each function in place of ExpandA and each corrupt set. It has at most 253,260 nodes, where the script of the
design counts 215,635 with lines at their mean. Ties modulo 1021 take quotients of 31 bits. Trees have 14 layers, as by the script, and
the check takes seven levels, where the script counts six. The weights of rows are products from two vectors of 1,024 entries. Dealers
and panels do not turn. Only the plan is one for all corrupt sets. The numberings of leaves and rows and the strings for replies come
by choice, on types that hold the corrupt set, and the picker tests that two programs are equal. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Written
open Classical Finset Function Common Key.Design Framed
open KeyBatch (Family)
open Nine (Cols Among only card_in card_rings exists_code)
open SeedEngine (parts)
open SeedEngine.Setting (Call Counts real bound)
open SeedEngine.Proof.Honest
open ExactSeeds.Witness (chain9 chain9_forms)
open scoped BigOperators ENNReal

/-- What the program reads: 6,308 cubes, 630 groups of coefficients, and the circulant code among nine holders. -/
def plan : Plan := ⟨6308, 630, 9, 350, Cols, fun l => chain9 l⟩
variable (κ : Prep.Witness.Key) (expandA : Rho → Mat)
instance : (SeedEngine.Witness.Short.G κ.sizes).Chosen := ⟨κ.plus⟩
/-- The design before its rounds and its program. -/
@[reducible] def bare : Design :=
  { Nine.bare expandA 6308 630 with
    base := { SeedEngine.Witness.Short.G κ.sizes with
      deep := 14, top := 7, A := Fin 1024, B := Fin 1024, left := inferInstance, right := inferInstance }
    chosen := ⟨κ.plus⟩, large := true, small := false, toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    round := Empty.elim, prods := Empty.elim, lin := Empty.elim, opens := fun _ => ⟨0, 0⟩ }
@[reducible] def design : Design := (bare κ expandA).written
instance : (design κ expandA).setting.Chosen := ⟨κ.plus⟩
theorem most (i : ZMod 9) : ((chain9 i).most 10 + 15) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (chain9_forms i).2.2
theorem facts : let D := design κ expandA
    (D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth ∧ ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) ∧ D.Computes ∧
      (Fintype.card D.Node ≤ 253260 ∧ ∑ x, (D.prods x).length ≤ 253260) ∧ D.Sparse 60 89 ∧
      (bare κ expandA).plan.run.2.length ≤ 253260 ∧ ((bare κ expandA).plan.run.2.map (·.prods.length)).sum ≤ 253260 :=
  (show (bare κ expandA).size = 253260 from Nine.size_bare expandA) ▸ Wired.written (bare κ expandA) 9 most fun _ => le_rfl
theorem plan_eq : (bare κ expandA).plan = plan :=
  congrArg (fun i => @Plan.mk 6308 630 9 350 Cols i fun l => chain9 l) (Subsingleton.elim ..)
theorem design_ok : (design κ expandA).Ok :=
  let s := SeedEngine.Witness.Short.ok κ.sizes
  { setting := @SeedEngine.Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (chain9_forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_)
    most i := ⟨(chain9_forms i).2.1.trans_le (by decide : 4 ≤ 126), most i⟩
    fits := (by decide : 630 * 5 ≤ 9 * 350), times := (facts κ expandA).1.1, computes := (facts κ expandA).2.1 }
/-- Holder `j` deals entry `j` of each vector. -/
def dealer (d : Cols) : Fin 9 := d.2
theorem leaves (j : Fin 9) : Nat.card {l // own (D := design κ expandA) dealer j l} ≤ 2 ^ 14 := by
  let G := (design κ expandA).setting
  let code : (Fin 70 × Option (Fin 1) × Fin 23 ⊕ Fin 350 × Option (Fin 1) × Fin 10) ⊕
      ((k : G.Sums) × Fin (G.modulus k.1).nbits) ⊕ ((k : G.Sums) × Fin (G.modulus k.1).kbits) → G.Leaf
    | .inl (.inl x) => .num (.wide, x.1.castLE (by decide : 70 ≤ 350), x.2.1, j) x.2.2
    | .inl (.inr x) => .num (.small, x.1, x.2.1, j) (x.2.2.castLE (by decide : 10 ≤ 23))
    | .inr (.inl x) => .nu x.1 x.2
    | .inr (.inr x) => .quot x.1 x.2
  refine (Nat.card_mono (s := {l | own (D := design κ expandA) dealer j l}) (Set.finite_range code) fun l h => ?_).trans
    ((Finite.card_range_le code).trans ?_)
  · rcases l with ⟨⟨_ | _, a, d, e⟩, i⟩ | ⟨k, i⟩ | ⟨k, i⟩
    · obtain ⟨⟨u, rfl⟩, -⟩ := h
      exact ⟨.inl (.inl (⟨a, by change 9 * a.val < 630 at u; omega⟩, d, i)), rfl⟩
    · obtain ⟨⟨-, rfl⟩, w⟩ := h
      exact ⟨.inl (.inr (a, d, ⟨i, w⟩)), rfl⟩
    exacts [⟨.inr (.inl ⟨k, i⟩), rfl⟩, ⟨.inr (.inr ⟨k, i⟩), rfl⟩]
  · simp only [Nat.card_eq_fintype_card, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_option,
      Fintype.sum_sigma, sum_const, smul_eq_mul]
    let a := SeedEngine.Witness.Short.pair.modulus
    exact (by decide : 70 * ((1 + 1) * 23) + 350 * ((1 + 1) * 10) +
      (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 14)
theorem fit : Fit (D := design κ expandA) dealer := by
  obtain ⟨⟨times, late, rounds⟩, -, ⟨nodes, products⟩, -⟩ := facts κ expandA
  have rows : Fintype.card (design κ expandA).setting.Line ≤ 2 ^ 20 := by
    refine (SeedEngine.Witness.card_line _).trans ?_
    have a := card_place (c := 6308) (g := 630) (n := 350) (ι := Cols) (Node := (design κ expandA).Node)
    rw [card_in] at a
    exact (Nat.add_le_add (a.trans (Nat.add_le_add_right (Nat.add_le_add_left nodes _) _))
      (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 9) * (parts 14 + 1)) ≤ 956)).trans (by decide)
  exact ⟨(design_ok κ expandA).setting, (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)), ⟨times, late⟩, rounds,
    ((card_num _).trans (by decide : 2 * (350 * Fintype.card Cols) = 12600)).trans_le (by decide), leaves κ expandA,
    (Nat.add_le_add rows products).trans_lt (by decide : 2 ^ 20 + 253260 < 8 ^ 7),
    rows.trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; rfl),
    fun m h => by cases m; exacts [⟨rfl, rfl⟩, absurd h (Nat.lt_irrefl 23)]⟩
def order : (design κ expandA).Order := framed (fit κ expandA)
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA).setting.Profile :=
  { parse x := some ⟨program (order κ expandA), x, fun _ c => c.elim⟩
    read _ _ i := if h : i < Fintype.card (design κ expandA).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
    used := univ, rowed := univ, width := 9 }
def picker : (design κ expandA).Picker := only (order κ expandA) ExactSeeds.Proof.rank9
/-- The honest environment, with any known streams and salts of corrupt holders. -/
def honest (known : (design κ expandA).setting.Table) (salt : Fin 9 → SeedEngine.Witness.Digest) : (design κ expandA).setting.Plan :=
  { prog := program (order κ expandA), known := known, lasting := fun _ l => l.elim, priv := fun _ => (), salt := salt, name := id
    source := fun _ c => c.elim, first := fun _ _ => (), entry := fun _ _ _ => (), rule := fun _ _ _ => 0
    write := fun _ m => (Fintype.equivFin (design κ expandA).setting.Msg m : ℕ), lead := (0 : Fin 9) }
theorem among (known salt) :
    Among (design κ expandA) (picker κ expandA) (profile κ expandA) (order κ expandA) (honest κ expandA known salt) := by
  have get : (picker κ expandA).get (program (order κ expandA)) = some (order κ expandA) := if_pos rfl
  have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
      some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
  refine ⟨⟨design_ok κ expandA, ⟨(by decide : 2 ≤ 9), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z e => ?_⟩, ⟨0, Option.some_ne_none _⟩,
    let p := SeedEngine.Witness.Short.paired κ.sizes; ⟨p.two, p.odd, p.star, p.digest, p.mac⟩, .inl rfl, fun r => r.elim⟩, rfl, rfl,
    card_rings, fun j => ⟨(none, j), rfl⟩, get, fun x z e => by cases e; rfl, framed_last _, fun _ => List.length_replicate, rfl,
    ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim, fun r m _ _ _ => ?_, nofun⟩,
    fun j => and_iff_right (mem_univ _)⟩
  · cases e
    exact ⟨(SeedEngine.Witness.Exact.fields_le (G := (design κ expandA).setting) _ fun _ c => c.elim).trans_eq (Fintype.card_fin 9),
      get.trans_ne (Option.some_ne_none _), framed_shape _ rfl rfl, framed_separates _⟩
  · dsimp only [profile, honest]
    exact key m
theorem capped {c : Counts} (hashes : c.hashes ≤ 2 ^ 127) (steps : c.steps ≤ 2 ^ 100) (salts : c.salts ≤ 2 ^ 128)
    (tests : c.tests ≤ 2 ^ 80) (names : c.names ≤ 2 ^ 64) : c.Capped (profile κ expandA) := by
  have calls : c.calls (design κ expandA).setting = c.hashes + 1052 * c.steps :=
    congrArg (c.hashes + · * c.steps) (by decide : 2 + (Fintype.card (Fin 9) + 1) * parts 14 = 1052)
  exact ⟨by omega, names, tests, salts, (by decide : 9 ≤ 2 ^ 32)⟩
theorem plays (known salt) : let X := profile κ expandA; let p := honest κ expandA known salt
    misses X p (real X) ≤ 1 / 2 ^ 68 ∧ misses X p ((picker κ expandA).world X) ≤ 1 / 2 ^ 68 := by
  intro X p
  have h := among κ expandA known salt
  have few : (design κ expandA).times.depth + (design κ expandA).base.top + 1 < 2 ^ 19 := (by decide : 70 + 7 + 1 < 2 ^ 19)
  have shape : p.prog.Shape X := (h.serves.each _ _ (h.fits.parse p.salt fun _ _ => rfl)).2.2.1
  have calls {c} (hc : ∀ i n x y, c (.aside i n x y) = false) : (p.run X).Calls c (2 ^ 40) := (Nine.run_calls shape hc).mono (by
    have a : Fintype.card ((s : (design κ expandA).setting.S) × (design κ expandA).setting.Las s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun l => l.2.elim⟩
    have b : p.prog.last + 1 ≤ 2 ^ 19 := h.last.trans_lt few
    rw [a, show Fintype.card (design κ expandA).setting.H = 9 from Fintype.card_fin 9]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _).trans (by decide : 2 + 0 + 9 * 4 + 2 ^ 19 * ((9 + 1) * (2 + 9 * parts 14)) ≤ 2 ^ 40))
  have d := (Proof.keyAtSize _ _ X h.ok h.serves _ h.paired h.rings _ _ ⟨2 ^ 40, 2 ^ 40, 2 ^ 40, 2 ^ 40, 1⟩
    ⟨calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, calls fun _ _ _ _ => rfl, run_names⟩
    (capped κ expandA (by decide) (by decide) (by decide) (by decide) (by decide))).le
  have a := ((Proof.keyPasses _ _ X h.ok h.serves p h.fits).2 rfl rfl).trans (add_le_add_left (h.node few) _)
  rw [statDist_comm] at d
  have b := ((Coupled.of_statDist d).mean_le' (F := fun r => ind (¬ (design κ expandA).Keyed p r.2.2)) fun _ => ind_le_one _).trans
    (add_le_add_left ((one_mul _).trans_le a) _)
  have e : (1 : ℝ≥0∞) / 2 ^ 220 + 1 / 2 ^ 69 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 68 := by
    have r (n : ℕ) : (1 : ℝ≥0∞) / 2 ^ n = .ofReal (1 / 2 ^ n) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [r, r, r, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨a.trans (le_self_add.trans e), b.trans e⟩

/-- **The written program meets the premises on key generation,** among nine holders, for each function in place of ExpandA and each
corrupt set within a set of four. The design runs the written program of the one plan above, in 70 rounds, with at most 253,260 nodes and
as many products, at most 60 terms in a factor and 89 in a sum of bits that opens. Each list of salts names a run with at most 78 rounds
before Verdict, trees of 14 layers and seven levels, in which a dealer runs a modulus only if it has a number under it. Each
holder has numbers under both moduli. -/
theorem realized_met : let D := design κ expandA; let X := profile κ expandA
    (D = (bare κ expandA).written ∧ (bare κ expandA).plan = plan) ∧ D.Ok ∧ (picker κ expandA).Serves X ∧
    (D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ ∀ c ∈ X.used, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) ∧
    (D.expandA = expandA ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ D.base.corrupt = κ.C ∧ D.c = 6308 ∧ D.g = 630) ∧
    (D.times.depth = 70 ∧ Fintype.card D.Node ≤ 253260 ∧ ∑ x, (D.prods x).length ≤ 253260 ∧ D.Sparse 60 89 ∧
      plan.run.2.length ≤ 253260 ∧ (plan.run.2.map (·.prods.length)).sum ≤ 253260) ∧
    (D.base.modulus D.small = .short 20 ∧ Fintype.card D.base.A = 1024 ∧ Fintype.card D.base.B = 1024) ∧
    (∀ ν, ∃ x z, X.parse x = some z ∧ z.salt = ν) ∧ ∀ x z, X.parse x = some z → z.prog.depth = 70 ∧ z.prog.last ≤ 78 ∧
      (∀ j, z.prog.layers j = 14) ∧ (∀ c, (z.prog.blocks c).length = 7) ∧
      ∀ j m, (z.prog.under j m ↔ ∃ l ∈ z.prog.numbers j, D.mod l.1 = m) ∧ z.prog.under j m := by
  have h := among κ expandA (Classical.arbitrary _) 0
  obtain ⟨-, -, ⟨nodes, products⟩, sparse, all⟩ := facts κ expandA
  refine ⟨⟨rfl, plan_eq ..⟩, h.ok, h.serves, ⟨h.paired, h.rings, SeedEngine.Proof.least_paired h.paired h.rings⟩,
    ⟨rfl, Fintype.card_fin 9, rfl, rfl, rfl, rfl⟩, ⟨rfl, nodes, products, sparse, plan_eq κ expandA ▸ all⟩, ⟨rfl, Fintype.card_fin _, Fintype.card_fin _⟩,
    fun ν => ⟨ν, _, rfl, rfl⟩, fun x z e => ?_⟩
  cases e
  refine ⟨rfl, h.last, fun _ => rfl, h.levels, fun j m => ⟨framed_under (fit κ expandA) j m, ?_⟩⟩
  cases m
  exacts [⟨(.small, (0 : Fin 350), none, j), (by decide : 9 * 0 < 630 * 5), rfl, rfl⟩, ⟨(.wide, (0 : Fin 350), none, j), (by decide : 9 * 0 < 630), rfl, rfl⟩]
/-- **The bound is small, and an honest run gives a key.** With up to `2^127` calls of the hash, `2^100` steps, `2^128` salts, `2^80` tests and
`2^64` names, the bound of the engine and the distance to the ideal step are under `2^-120`. The honest environment fits, its honest
targets are the holders outside the corrupt set, and its run gives no key with chance at most `2^-68`, on the engine and on the ideal step. -/
theorem plays_met : let X := profile κ expandA; let π := picker κ expandA
    (∀ c : Counts, c.hashes ≤ 2 ^ 127 → c.steps ≤ 2 ^ 100 → c.salts ≤ 2 ^ 128 → c.tests ≤ 2 ^ 80 → c.names ≤ 2 ^ 64 →
      bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧ ∀ (α : Type) (E : Prog (design κ expandA).setting.Call (Call.Ans _) α), c.Bound E →
        statDist ((real X).law E) ((π.world X).law E) < 1 / 2 ^ 120) ∧
    ∀ known salt, let p := honest κ expandA known salt
      p.Fits X ∧ (∀ j, p.Honest j ↔ j ∉ κ.C) ∧ misses X p (real X) ≤ 1 / 2 ^ 68 ∧ misses X p (π.world X) ≤ 1 / 2 ^ 68 := by
  have h := among κ expandA
  refine ⟨fun c a b s t n => ?_, fun known salt => ⟨(h known salt).fits, (h known salt).honest, plays κ expandA known salt⟩⟩
  have h := h (Classical.arbitrary _) 0
  have cap := capped κ expandA a b s t n
  exact ⟨SeedEngine.Proof.whole_paired h.paired h.rings cap, fun α E e => Proof.keyAtSize _ _ _ h.ok h.serves _ h.paired h.rings α E c e cap⟩
end ExactSeeds.Prep.Key.Written
