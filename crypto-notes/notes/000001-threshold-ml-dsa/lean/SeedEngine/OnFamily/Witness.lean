import SeedEngine.OnFamily.Main
import SeedEngine.Witness.ProgramAtSize
import SeedEngine.Witness.ProgramPasses
import SeedEngine.Witness.PackedProgram
import SeedEngine.Witness.GameNoMask
import SeedEngine.Lemmas.Main
/-! # The engine on a covering: an instance and a control

The twelve lines of the affine plane of order three cover each pair among nine holders, as in `specs/moulin-on-coverings.md`. Anchors from groups
serve on slots. A family with no member over the corrupt set shows a lasting value. -/
noncomputable section
namespace SeedEngine.OnFamily.Witness
open Common Finset Function Setting SeedEngine.Witness
open scoped ENNReal

/-- The lines, with holder `3x + y` at `(x, y)`. -/
def lines : List (Finset (Fin 9)) :=
  [{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {1, 4, 7}, {2, 5, 8}, {0, 4, 8}, {1, 5, 6}, {2, 3, 7}, {0, 5, 7}, {1, 3, 8}, {2, 4, 6}]

theorem lines_card : ∀ U ∈ lines, #U = 3 := by decide +kernel
theorem lines_pairs : ∀ A : Finset (Fin 9), #A ≤ 2 → ∃ U ∈ lines, A ⊆ U := by decide +kernel
theorem lines_miss : ∀ U ∈ lines, ¬ ({0, 1, 3} : Finset (Fin 9)) ⊆ U := by decide +kernel
theorem lines_third : ∀ U ∈ lines, ({0, 1} : Finset (Fin 9)) ⊆ U → 2 ∈ U := by decide +kernel

open Classical

/-- The family. -/
def plane : Finset (Sets (Fin 9) 3) := {U | U.1 ∈ lines}

/-- **The plane covers two holders and not three,** with 12 of the 84 sets of three. -/
theorem plane_covers : IsCovering plane 2 ∧ ¬ IsCovering plane 3 ∧ #plane = 12 ∧ Fintype.card (Sets (Fin 9) 3) = 84 := by
  refine ⟨fun A hA => ?_, fun h => ?_, ?_, by simp [Fintype.card_finset_len]; rfl⟩
  · obtain ⟨U, hU, s⟩ := lines_pairs A hA
    exact ⟨⟨U, lines_card U hU⟩, mem_filter.2 ⟨mem_univ _, hU⟩, s⟩
  · obtain ⟨U, hU, s⟩ := h {0, 1, 3} (by decide)
    exact lines_miss U.1 (mem_filter.1 hU).2 s
  · rw [← card_image_of_injective plane Subtype.val_injective, show (12 : ℕ) = lines.length from rfl,
      ← List.toFinset_card_of_nodup (by decide +kernel)]
    refine congrArg card (ext fun U => ?_)
    simp only [plane, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun ⟨V, h, e⟩ => e ▸ h, fun h => ⟨⟨U, lines_card U h⟩, h, rfl⟩⟩

/-- **Two cheaters expose a third holder.** One line alone holds them, so its third holder lies in each member over them. -/
theorem plane_exposes : ∀ U ∈ plane, ({0, 1} : Finset (Fin 9)) ⊆ U.1 → 2 ∈ U.1 := fun U hU => lines_third U.1 (mem_filter.1 hU).2

/-- Nine holders at degree three. -/
def nine (C : Finset (Fin 9)) (U : Sets (Fin 9) 3) (h : C ⊆ U.1) : SeedEngine.Witness.Sizes := ⟨9, 3, by decide, by decide, by decide, C, U, h⟩

/-- **The premises can be met.** For each corrupt set of at most two among nine holders a line holds it, and the two plain programs of
`Pair.plain_ok` run on the plane under the bound `2⁻¹²⁰`. -/
theorem plane_close (C : Finset (Fin 9)) (hC : #C ≤ 2) : ∃ U ∈ plane, ∃ h : C ⊆ U.1,
    let X := Sizes.profile (Pair.parse (nine C U h)) (9 + 1)
    ∃ M, X.Ok M ∧ ∀ z (α : Type) (A : Prog _ (Call.Ans _) α) (N : Counts), N.Bound A → N.Capped X →
      statDist ((realOn plane z univ X).law A) ((ideal X M).law (A.via (onMembers plane z univ))) < 1 / 2 ^ 120 := by
  obtain ⟨U, hU, h⟩ := plane_covers.1 C hC
  obtain ⟨ok, sized, rings, M, good, -⟩ := (Pair.plain_close (nine C U h)).1
  exact ⟨U, hU, h, M, good, fun z α A N b c => atSize _ ok plane z univ hU _ M good (.inl (subset_univ _)) 256 sized rings α A N b c⟩

/-- **An honest batch passes on the plane,** as in `Pair.first_passes`. -/
theorem plane_passes (C : Finset (Fin 9)) (U) (hU : U ∈ plane) (h : C ⊆ U.1) (h0 : 0 ∉ C) (z known x) :
    let X := Sizes.profile (Pair.parse (nine C U h)) (9 + 1)
    let p := Pair.plan (nine C U h) (Table.on plane z univ known) x
    mean ((realOn plane z univ X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) < 1 / 1000 := by
  intro X p
  rw [passes _ plane z univ hU X (.inl (subset_univ _)) p (Proof.on_on _)]
  exact (Pair.first_passes (Z := nine C U h) h0 _ x).2.2.2.2.2.1

/-! ## Slots, with the keys for covers of the specification -/

/-- The keys for covers: a set of `κ` holders in one group, and one more holder. -/
def crews {N n : ℕ} (κ : ℕ) (group : Fin N → Fin n) : Finset (Finset (Fin N)) :=
  {B | ∃ O j i, #O = κ ∧ (∀ l ∈ O, group l = i) ∧ j ∉ O ∧ B = insert j O}

theorem mem_crews {N n κ : ℕ} {group : Fin N → Fin n} {B} :
    B ∈ crews κ group ↔ ∃ O j i, #O = κ ∧ (∀ l ∈ O, group l = i) ∧ j ∉ O ∧ B = insert j O := by simp only [crews, mem_filter, mem_univ, true_and]

theorem card_more {H : Type} (d : DecidableEq H) {O : Finset H} {j : H} {k : ℕ} (h : j ∉ O) (e : #O = k) : #(@insert _ _ instInsert j O) = k + 1 :=
  (card_insert_of_notMem h).trans (congrArg (· + 1) e)

theorem insert_same {H : Type} (d d' : DecidableEq H) (O : Finset H) (j : H) : @insert _ _ (@instInsert H d) j O = @insert _ _ (@instInsert H d') j O := by
  cases Subsingleton.elim d d'; rfl

/-- `N` holders at degree `d` on `κ + 1` slots. All sets of `κ + 2` serve the rules. -/
def slotted (N d κ : ℕ) (one : 1 ≤ d) (room : N + (κ + 1) ≤ 256) (C : Finset (Fin N)) (U : Sets (Fin N) d) (h : C ⊆ U.1) : Wide :=
  { N, f := d, κ := κ + 1, one, room, corrupt := C, plus := U, within := h, family := powersetCard (κ + 2) univ }

/-- **Anchors for the cheaters serve.** Cut all holders into `n` groups. If the corrupt holders leave more than `n κ`, a packed program at degree
`d` runs on each family with a member over them and on the keys of the groups, under the bound `2⁻¹²⁰`. -/
theorem slotted_close {N d κ n : ℕ} (one : 1 ≤ d) (room : N + (κ + 1) ≤ 256) (a : 2 * d + (κ + 1) ≤ N) (b : κ ≤ d) (group : Fin N → Fin n)
    (C : Finset (Fin N)) (few : #C + n * κ < N) (𝒰 : Finset (Sets (Fin N) d)) (U) (hU : U ∈ 𝒰) (h : C ⊆ U.1) :
    let X := (slotted N d κ one room C U h).profile
    ∃ M, X.Ok M ∧ Anchored (crews (κ + 1) group) X ∧ ∀ z (α : Type) (A : Prog _ (Call.Ans _) α) (K : Counts), K.Bound A → K.Capped X →
      statDist ((realOn 𝒰 z (crews (κ + 1) group) X).law A) ((ideal X M).law (A.via (onMembers 𝒰 z (crews (κ + 1) group)))) < 1 / 2 ^ 120 := by
  intro X
  have c : Fintype.card (slotted N d κ one room C U h).setting.σ = κ + 1 := Fintype.card_fin _
  have m : #(slotted N d κ one room C U h).program.preparers = N := (card_univ (α := Fin N)).trans (Fintype.card_fin N)
  have fam (B : Finset (Fin N)) : B ∈ (slotted N d κ one room C U h).setting.family ↔ #B = κ + 2 :=
    mem_powersetCard.trans (and_iff_right (subset_univ _))
  have spare : (slotted N d κ one room C U h).program.Spare := by
    simp only [Program.Spare, c, m]
    refine ⟨a, Nat.succ_le_succ b, fun B hB => (fam B).1 hB, fun A _ hA => ?_⟩
    have hA : N ≤ #A + d := hA
    obtain ⟨O, o₁, o₂⟩ := exists_subset_card_eq (s := A) (n := κ + 1) (by omega)
    exact ⟨O, o₁, o₂, fun j _ hj => (fam _).2 (card_more _ hj o₂)⟩
  obtain ⟨ok, sized, rings, M, good, -⟩ := Wide.packed_at_size spare
  have anchored : Anchored (crews (κ + 1) group) X := by
    obtain ⟨O, o₁, o₂, i, o₃⟩ := SeedEngine.anchors (Fin N) n (κ + 1) #C univ {l | l ∉ C} group
      (card_le_card fun l hl => by simpa using hl) (by simpa using few)
    refine .inr ⟨fun B hB => ?_, fun B hB => c ▸ (fam B).1 hB, fun x y e => by cases e; rfl, O, o₁.trans c.symm,
      disjoint_left.2 fun l hl => show l ∉ C by simpa using o₂ hl, fun j hj => ?_⟩
    · obtain ⟨O, j, -, e, -, hj, rfl⟩ := mem_crews.1 hB
      exact (fam _).2 (card_more _ hj e)
    · exact mem_crews.2 ⟨O, j, i, o₁, o₃, hj, insert_same _ _ _ _⟩
  exact ⟨M, good, anchored, fun z α A K p q => atSize _ ok 𝒰 z _ hU _ M good anchored 256 sized rings α A K p q⟩

/-- **The sizes of the specification meet these counts:** nine holders at degree 3 on three slots with three groups and two cheaters, and 25 at
degree 10 on five slots with four groups and eight cheaters. With as many cheaters as the degree the count fails in both. -/
theorem rows_meet : (2 * 3 + (2 + 1) ≤ 9 ∧ 2 ≤ 3 ∧ 2 + 3 * 2 < 9 ∧ ¬ 3 + 3 * 2 < 9) ∧
    (2 * 10 + (4 + 1) ≤ 25 ∧ 4 ≤ 10 ∧ 8 + 4 * 4 < 25 ∧ ¬ 10 + 4 * 4 < 25) := by decide

/-! ## A family that misses the corrupt set -/
open Small Lasting NoMask Proof.Promise

/-- All sets of one holder but that of the corrupt holder 0. -/
def others : Finset L.Sets := univ.erase L.plus

/-- On this family all pieces are zero. -/
theorem src_zero (t : L.Table) (n : Dg) (U : L.Sets) : ((t.on others 0 univ).mix (NoMask.zero.on others 0 univ)).src n U = 0 := by
  simp only [Table.mix, Table.on, pick, others, mem_erase, ne_eq, not_true, false_and, if_false, NoMask.zero]
  split_ifs <;> rfl

theorem zero_on {Φ} : NoMask.zero.on others 0 Φ = NoMask.zero := by
  simp only [Table.on, NoMask.zero, Pi.zero_apply, ite_self]
  rfl

/-- The request that a name holds. -/
abbrev asked (n : Name) : L.Request := ⟨prog, n.salt, fun _ _ => n.source⟩

/-- With no piece in its mask, the message of a sender is its weighted point and its pads. -/
theorem term_bare (K : L.Live) (n : Name) (rid : Dg) (hr : K.req = asked n) (hv : K.view = ⟨rid, []⟩) (t : L.Table)
    (ht : ∀ U, t.src rid U = 0) {j : Fin 4} (hj : j ≠ 3) :
    term (sending NoMask.profile K t j ()).1 = res.pts.weight (res.slot ()) {0, 1, 2} j * K.las () () +
      ∑ l ∈ ({0, 1, 2} : Finset (Fin 4)).erase j, signed j l (t.pad 1 rid s(j, l) (.prog ())) := by
  have lt : K.view.len < K.req.prog.last := by rw [hr, hv]; simp [Program.last, Program.span, View.len]
  have mem : j ∈ ({0, 1, 2} : Finset (Fin 4)) := by fin_cases j <;> simp at hj ⊢
  rw [sending, if_pos lt]
  obtain ⟨y, priv, vals, car, las, view, sent, got⟩ := K
  cases hr
  cases hv
  simp [term, Live.message, Live.padded, Program.when, Program.owner, Program.senders, View.len, View.now, mem, ht,
    Program.cut, Program.term, Program.privately, padding, Program.form, Program.linear, Program.masked, Program.wire,
    Lasting.wire, Points.at, Points.point, Setting.weights, Live.world, Spot.IsBundle]

theorem real_side (t : L.Table) : Runs (covered others 0 univ NoMask.profile) attack (begin t) (fun _ => none) fun a _ _ => a := by
  intro v
  have stored : Store.put (G := L) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  have src (n U) : ((t.on others 0 univ).mix NoMask.zero).src n U = 0 := zero_on ▸ src_zero t n U
  refine Runs.bind (p := probe v) (f := fun g => pure (g = v)) (runs_call.2 (ends_pure.2 ?_))
  dsimp only [begin, Real.onFamily, Option.map]
  rw [stored]
  refine runs_call.2 (ends_fix (X := NoMask.profile) ?_)
  simp only [Real.onFamily, Option.map, Option.getD, Proof.on_on]
  refine runs_call.2 (ends_draw (X := NoMask.profile) (by decide) rfl fun a => ?_)
  simp only [Real.onFamily, Option.map, Proof.on_on, zero_on]
  refine runs_call.2 (ends_draw (X := NoMask.profile) (by decide) rfl fun b => ?_)
  simp only [Real.onFamily, Option.map, Proof.on_on, zero_on]
  refine runs_call.2 (ends_start (X := NoMask.profile) (y := asked _) rfl
    ⟨by simp, by simp [request, Real.onFamily], trivial, fun _ _ _ => by simp [Real.onFamily], nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid T₁ k₁ _ => ?_)
  simp only [Real.onFamily, Option.map, Proof.on_on, zero_on]
  refine runs_call.2 (ends_start (X := NoMask.profile) (y := asked _) rfl
    ⟨by simp, by simp [request, Real.onFamily], trivial, fun _ _ _ => by simp [Real.onFamily], nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid' T₂ k₂ g₂ => ?_)
  simp only [Real.onFamily, Option.map, Proof.on_on, zero_on]
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (ends_join (X := NoMask.profile) (by simp [put, Real.onFamily]; rfl) rfl ?_ ?_)
  · simp only [Real.onFamily, Option.map, Real.table, Option.getD, opening, Proof.on_on, zero_on]
    convert sum_join (t.on others 0 univ) rid' (request (some a) (some b)) (.inl ⟨rfl, rfl⟩) <;> first | rfl | exact zero_on
  simp only [Real.onFamily, Option.map, Proof.on_on, zero_on]
  refine runs_call.2 (ends_join (X := NoMask.profile) (by simp [put, Real.onFamily]; rfl) rfl ?_ ?_)
  · simp only [Real.onFamily, Option.map, Real.table, Option.getD, opening, Proof.on_on, zero_on]
    convert sum_join (t.on others 0 univ) rid' (request (some a) (some b)) (.inr ⟨rfl, rfl⟩) <;> first | rfl | exact zero_on
  show term _ + term _ = v
  simp only [Real.onFamily, Option.map, Real.table, Option.getD, Proof.on_on, zero_on]
  rw [term_bare _ _ rid' rfl rfl _ (src _) (by decide), term_bare _ _ rid' rfl rfl _ (src _) (by decide)]
  have all := SeedEngine.Proof.interpolates _ _ res.pts (res.slot ()) {0, 1, 2} 1 _ v (by decide) ((points_share v).subset (Set.subset_univ _))
  rw [sum_insert (by decide), sum_pair (by decide), points_zero, mul_zero, zero_add] at all
  have z (l : Fin 4) : ((t.on others 0 univ).mix NoMask.zero).pad 1 rid' s(l, 0) = 0 := if_neg fun k => (quiet'.1 k).2 rfl
  rw [show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide, show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide,
    sum_pair (by decide), sum_pair (by decide), z, z, Sym2.eq_swap (a := 2)]
  refine Eq.trans ?_ all
  simp [signed, opening, Store.at]
  ring

/-- **A family that misses the corrupt set.** The messages show a lasting value, which each use of the functionality finds with chance at most
`1 / q`. -/
theorem control : (∀ U ∈ others, ¬ L.corrupt ⊆ U.1) ∧
    Finds NoMask.profile (fun _ => Lasting.matching) (covered others 0 univ NoMask.profile) attack (1 / q) := by
  refine ⟨fun U hU h => ne_of_mem_erase hU (Subtype.ext (eq_of_subset_of_card_le h (U.2.trans rfl).le).symm), ?_⟩
  exact { NoMask.control with real := sure real_side }

/-- The claim `RealizesCovered` fails without the premise that `C⁺` is a member. -/
theorem needs_member : ¬ ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)),
    ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → Anchored Φ X →
    ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
    (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
    ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
      statDist ((realOn 𝒰 z Φ X).law A) ((ideal X M).law (A.via (onMembers 𝒰 z Φ))) ≤ bound X N k link := fun k => by
  have h := control.2
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have a := k L h.setting others 0 univ NoMask.profile _ h.profile (.inl (subset_univ _)) n 0 one res (.inr h.unlinked) _ attack N b
  have e : attack.via (onMembers others 0 univ) = attack := by
    simp only [attack, probe, NoMask.listen, via_bind, via_map, via_call, via_sample, via_pure, onMembers]
    rw [zero_on]
  rw [e] at a
  have c := abs_apply_sub_le ((realWith NoMask.profile (covered others 0 univ NoMask.profile)).law attack) ((ideal NoMask.profile fun _ => Lasting.matching).law attack) True
  have d := ENNReal.toReal_mono (by simp) ((h.ideal (ownUse NoMask.profile fun _ => Lasting.matching)).trans (show (1 / q : ℝ≥0∞) ≤ 1 / 2 by gcongr; norm_num))
  rw [idealWith_own] at d
  rw [h.real] at c
  have := ((le_abs_self _).trans (c.trans a)).trans_lt lt
  norm_num at this d
  linarith

end SeedEngine.OnFamily.Witness
