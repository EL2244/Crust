import RobustTables.Witness.Joined.Allowed
import RobustTables.Witness.Joined.Gathers
import RobustTables.Witness.Joined.Forms

/-! # Joined accounts: limits of the claims, and a control on `x₀` -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm Firm.Joint
open RobustTools (Claim Checks Quad)
open Groups (Grouped Row)

/-! ## Products and levels -/
/-- **Limit: one by one, the rows hold one product for each row and shared factor,** beside their own. -/
theorem products_one_by_one {η K : Type} [CommRing K] (x : Grouped η K) :
    x.spread.products.length = x.spread.all.length * x.shared.length + x.own.products.length := by
  have s {T : Type} (l : List T) (f : T → ℕ) (n : ℕ) : (l.map fun q => n + f q).sum = l.length * n + (l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  rw [Knots.length_spread, Rowing.length_products, Rowing.length_products]
  simp only [Grouped.spread, Grouped.own, Row.spread, List.map_map, comp_def, List.length_append, List.length_mapIdx, List.length_map, s]
  ring
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] {C : Finset p.Party}
theorem refused_below (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) (k : ℕ) (deep : J.Y.deep ≤ k) (z : 8 ^ k ≤ #(J.R.zone b) * 2816)
    (rows : (flat C (joinedRun θ b j r) .word).all ≠ []) : ¬ Allowed C (joinedRun θ b j r) := by
  rintro ⟨valid, -, depth, -⟩
  have sh : (joinedRun θ b j r .word).shared.length = #(J.R.zone b) * 2816 := Knots.length_keys b
  have pos : 0 < 8 ^ k := by positivity
  have np : ¬ (joinedRun θ b j r .word).spread.Plain := fun h => by
    have := products_one_by_one (joinedRun θ b j r .word)
    rw [show (joinedRun θ b j r .word).spread.products = [] from h, sh] at this
    have a : 0 < (joinedRun θ b j r .word).spread.all.length := List.length_pos_iff.2 rows
    have := Nat.mul_pos a (pos.trans_le z)
    simp only [List.length_nil] at *
    omega
  have v := (valid .word).2
  rw [if_neg np] at v
  have le : (joinedRun θ b j r .word).spread.blocks.prod ≤ 8 ^ (joinedRun θ b j r .word).spread.blocks.length :=
    List.prod_le_pow_card _ 8 fun x hx => (v.1 x hx).2
  have d : (joinedRun θ b j r .word).spread.blocks.length ≤ k :=
    (Finset.le_sup (f := fun c => (flat C (joinedRun θ b j r) c).blocks.length) (mem_univ Ring.word)).trans (depth.trans deep)
  have := Nat.pow_le_pow_right (show 0 < 8 by decide) d
  have c : (joinedRun θ b j r .word).shared.length ≤ (joinedRun θ b j r .word).count := Nat.le_add_right ..
  omega
/-- **Limit: a joined account with a row is refused under a cap of four levels on two slots or more, and under a cap of three levels on one slot or more.** -/
theorem few_levels_refuse (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) (rows : (flat C (joinedRun θ b j r) .word).all ≠ [])
    (h : J.Y.deep ≤ 4 ∧ 2 ≤ #(J.R.zone b) ∨ J.Y.deep ≤ 3 ∧ 1 ≤ #(J.R.zone b)) : ¬ Allowed C (joinedRun θ b j r) :=
  h.elim (fun h => refused_below θ b j r 4 h.1 (by omega) rows) fun h => refused_below θ b j r 3 h.1 (by omega) rows
/-- **Limit: the premises also hold at a cap of two levels,** if blocks are of 8. -/
theorem two_levels_met [Fintype X.R.R₁] {ε : ℝ} (hX : X.Ok ε) (ok : J.Ok C) (blocks : ∀ k, J.Y.blocks k = List.replicate (Nat.log 8 k + 1) 8) (θ) :
    Knit.Ok ⟨⟨{ J.Y with deep := 2 }, J.R, J.ι⟩, joinedRun θ⟩ C := by
  let J' : X.Joint := ⟨{ J.Y with deep := 2 }, J.R, J.ι⟩
  have ok' : J'.Ok C := ⟨⟨ok.ledger.fine, ok.ledger.words, ok.ledger.residues, ⟨ok.ledger.room.1, ok.ledger.room.2.1, ok.ledger.room.2.2.1, fun n hn pos => by
    refine ⟨(ok.ledger.room.2.2.2 n hn pos).1, (ok.ledger.room.2.2.2 n hn pos).2.1, ?_⟩
    show (J.Y.blocks n).length ≤ 2
    rw [blocks, List.length_replicate]
    exact Nat.log_lt_of_lt_pow pos.ne' (by omega : n < 8 ^ 2)⟩, ok.ledger.code, ok.ledger.away⟩, ok.course, ok.least, ok.rings⟩
  exact (joinedRule p X J' C ε hX ok').1 θ

/-! ## Bundles -/
/-- **Limit: with no bundle the account after round 1 has no row.** -/
theorem no_bundle_no_row (b : Name) (j : p.Party) (g : J.R.Dg) (m : J.R.Msg) :
    (flat C (joinedRun (fun _ => []) b j ⟨⟨g, g, []⟩, [(⟨g, g, []⟩, m)], none⟩) .word).all = [] := by
  have : (univ.toList.filter fun x => decide (j ∈ ((⟨g, g, []⟩ : J.R.Sight).frame b (.inr x)).P)) = [] :=
    List.filter_eq_nil_iff.2 fun x _ => by rcases x with x | x <;> simp [Course.Sight.frame]
  simp [flat, Groups.spread, joinedRun, Groups.Grouped.spread, Claim.all, onMessage, this]
omit [Fintype X.R.Slot] in
/-- **Limit: two elements may move and leave the sum of their bundle as it was.** -/
theorem shifted_pair (z₀ z₁ : X.R.R₁) (x₀ x₁ : Fin J.R.most × Fin 256) (ne : x₀ ≠ x₁) (m : J.R.Msg) (t : X.R.R₁) :
    let m' : J.R.Msg := fun | .inl x => m (.inl x) + (if x = x₀ then z₁ * t else if x = x₁ then -(z₀ * t) else 0) | .inr x => m (.inr x)
    Bundle.sum (J := J) [(z₀, x₀), (z₁, x₁)] m' = Bundle.sum (J := J) [(z₀, x₀), (z₁, x₁)] m := by
  intro m'
  simp only [Bundle.sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m', if_true, if_neg ne.symm]
  ring

/-! ## Free searches -/
/-- **The joined account of a run has other factors of zero at each number with no shared factor.** -/
theorem no_tail (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) (g : ℕ) (h : (joinedRun θ b j r .word).shared.length ≤ g) :
    (∀ q ∈ (joinedRun θ b j r .word).inner, q.other g = 0) ∧ ∀ q ∈ (joinedRun θ b j r .word).rows, q.other g = 0 := by
  have no : ¬ g < #(J.R.zone b) * 2816 := not_lt.2 ((Knots.length_keys b).ge.trans h)
  have last (e) : (∀ q ∈ (onTally b j r.now e).1, q.other g = 0) ∧ (onTally b j r.now e).2.other g = 0 := by
    unfold onTally
    dsimp only
    split
    · exact ⟨nofun, rfl⟩
    · refine ⟨fun q hq => ?_, rfl⟩
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
      exact funext fun _ => if_neg fun k => no k.1
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · simp only [joinedRun] at hq
    cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.not_mem_nil] at hq
    exact (last _).1 q hq
  · rcases List.mem_append.1 hq with k | k
    · obtain ⟨q', h₁, rfl⟩ := List.mem_map.1 k
      obtain ⟨y, -, h₂⟩ := List.mem_flatMap.1 h₁
      rcases List.mem_append.1 h₂ with h | h <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 h <;> exact funext fun _ => if_neg no
    · cases e : r.entry <;> simp only [e, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.not_mem_nil, List.mem_singleton] at k
      exact k ▸ (last _).2
variable [Fintype X.R.R₁]
/-- A rule with no row whose block counts read a property of the record. -/
def telling (J : X.Joint) (P : Name → p.Party → J.Record → Prop) : X.Knit := ⟨J, fun b j r _ => ⟨[], [], 0, [], if P b j r then [] else [1]⟩⟩
/-- **Limit: a rule that meets the premises may decide any property of a record.** Its statement is allowed just if the property holds. -/
theorem rule_decides (ok : J.Ok C) (P : Name → p.Party → J.Record → Prop) :
    (telling J P).Ok C ∧ ∀ b j r, Joint.Allowed C ((telling J P).account b j r) ↔ P b j r := by
  refine ⟨⟨ok, fun b j r h _ c y hy => absurd hy List.not_mem_nil⟩, fun b j r => ⟨fun h => ?_, fun h => ⟨fun c => ⟨Nat.zero_le _, ?_⟩,
    fun c y hy => absurd hy List.not_mem_nil, ?_, fun c => Nat.zero_le _⟩⟩⟩
  · by_contra hn
    have := (h.1 .word).2
    have pl : ((telling J P).account b j r .word).spread.Plain := rfl
    rw [if_pos pl] at this
    have e : (if P b j r then ([] : List ℕ) else [1]) = [] := this
    simp [hn] at e
  · have pl : ((telling J P).account b j r c).spread.Plain := rfl
    refine (if_pos pl).mpr ?_
    show (if P b j r then ([] : List ℕ) else [1]) = []
    simp [h]
  · refine Finset.sup_le fun c _ => ?_
    show (if P b j r then ([] : List ℕ) else [1]).length ≤ _
    simp [h]
/-- A summary with one row, whose other factors beside no shared factor read a property of numbers. -/
def tailed (K : X.Knit) (C : Finset p.Party) (j : p.Party) (st : K.Y.Dg) (φ : ℕ → Prop) : K.Summary C :=
  ⟨j, ⟨[], []⟩, [], st, fun _ => ⟨[], [], 0, [⟨⟨[], 0⟩, fun n _ => if φ n then 1 else 0⟩], []⟩, [], fun _ => [], fun _ => (0, 0)⟩
/-- **Limit: such factors are read by the digest alone.** Two summaries have the same rows, and their digests are one call just if no number has the property. -/
theorem tail_decides (K : X.Knit) (j st φ) : flat C (tailed K C j st φ).claim = flat C (tailed K C j st fun _ => False).claim ∧
    ((Knit.More.summary (tailed K C j st φ) : K.More C) = .summary (tailed K C j st fun _ => False) ↔ ∀ n, ¬ φ n) := by
  refine ⟨rfl, fun h n hn => ?_, fun h => ?_⟩
  · have e := congrArg (fun s : K.Summary C => ((s.claim .key).rows.map fun q => q.other n (0, 0))) (Knit.More.summary.inj h)
    simp [tailed, hn] at e
  · rw [show φ = fun _ => False from funext fun n => propext ⟨h n, False.elim⟩]

/-! ## No attempt is left out -/
/-- **A step of a run is answered as in `Run/Game`, on all attempts of its batch, and the move `pass` leaves the state as it was.** -/
theorem uncut_reads_all {Y : X.Course} (U : Sets p.Party p.f) (N : ℕ) (key : Key) (s : X.State × Y.Track × Prop) :
    (∀ x : Y.Turn C, Course.uncutHost U N key (.inr (.inr x)) s = Course.host U N key (.inr (.inr x)) s) ∧
      ∀ j b K, Course.uncutHost (C := C) U N key (.inr (.inl (.pass j b K))) s = pure ((), s) := by
  rw [Knitting.uncut_eq]
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-! ## A control -/
/-- One row `u 1 · u 0` on a shared wire, with blocks whose product equals the count, so that `x₀` has no place. -/
def unmasked (k : ℕ → ZMod 8380417) : Groups.Statement (Sharing.room 1) := fun _ => { Sharing.onZero 1 k with blocks := [] }
/-- **Control on `x₀`,** on values. This statement is not valid, and the value `x` of honest code is the weight times a point of the prover, with no mask. -/
theorem unmasked_leaks (k : ℕ → ZMod 8380417) (h : (Sharing.room 1).Hand) (e : (Sharing.room 1).Part) (a : (Sharing.room 1).Coins) :
    (unmasked k ()).count = (unmasked k ()).blocks.prod ∧ ¬ Groups.Valid (unmasked k) ∧
      Groups.part (unmasked k) [(e, a)] h () 0 = Checks.omega [(e, a)] () 0 * (h ()).1.2 1 := by
  have np : ¬ (unmasked k ()).spread.Plain := by
    simp [unmasked, Sharing.onZero, Grouped.spread, Claim.Plain, Claim.products, Claim.all, Row.spread]
  refine ⟨rfl, fun v => ?_, ?_⟩
  · have := (v ()).2
    rw [if_neg np] at this
    exact absurd this.2 (Nat.lt_irrefl 1)
  · have d : Checks.depth (Groups.spread (unmasked k)) = 0 := by simp [Checks.depth, Groups.spread, unmasked, Grouped.spread]
    have u : Checks.Used (Groups.spread (unmasked k)) () 1 0 := by simp [Checks.Used, d]; exact np
    simp only [Groups.part, List.length_singleton, u, if_true, d]
    simp [Groups.spread, unmasked, Grouped.spread, Groups.folded, Grouped.start, Grouped.others, Sharing.onZero, Claim.wires]

end RobustTables.Witness.Knitted
