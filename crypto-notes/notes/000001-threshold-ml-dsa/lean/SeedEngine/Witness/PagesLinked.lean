import SeedEngine.Witness.Pages
import SeedEngine.Witness.ProgramExactRules

/-! # Programs with a link that read their weights at positions of their own

Holder 0 knows four numbers of three drawn bits and hands each in as a residue. A program with `m` ties in use ties the first `m`
residues to their numbers, and reads the weights of its link from the stream of the first coin in the order for `m` ties. -/
noncomputable section
namespace SeedEngine.Witness.Lanes
open Common Finset Function Classical Setting Sizes Proof.Plain

/-- The pieces of the bits in a stream. -/
abbrev Src := Fin 4 → Fin 3 → ZMod 2

/-- The names. A request names the salts and the number of ties in use. The stream of an answer holds 64 strings of 23 bits. -/
@[reducible] def names (N : ℕ) : Names where
  Place := Fin 4
  Claim := Empty
  Tie := Fin 4
  Num := Fin 4
  Digit := Fin 3
  sort _ := .res
  claimSort _ := .res
  Car _ := Empty
  Las _ := Empty
  Out _ := Fin 4
  Stream := Src × (Fin 4 → ZMod q)
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Unit
  Rest := Src × (Fin 4 → ZMod q)
  Name := (Fin N → Digest) × ℕ
  Tail := Fin 64 → ZMod q ⊕ Fin (2 ^ 23 - q)

variable (Z : Sizes)

/-- The setting. -/
abbrev G : Setting := Z.setting (names Z.N)

instance : (G Z).Chosen := ⟨Z.plus⟩

/-- The layout of the streams. -/
def layout : (G Z).Layout := ⟨Src, Prod.fst, .refl _⟩

/-- Number `i` and the mask of input `i`, from the streams `t`. -/
def count (i : Fin 4) (t : (G Z).Sets → Option (G Z).Stream) : ℕ :=
  number (fun b : Fin 3 => 2 ^ b.val) fun b => ∑ U, ((t U).map fun a => a.1 i b).getD 0 ≠ 0
@[inherit_doc count] def cover (i : Fin 4) (t : (G Z).Sets → Option (G Z).Stream) : ZMod q := ∑ U, ((t U).map fun a => a.2 i).getD 0

/-- Bit `b` of number `i`. -/
def digit (i : Fin 4) (b : Fin 3) : (G Z).Wire (G Z).bits := .known 0 0 fun t => ⟨Z.bit.up (t.1 i b), Z.bit.up_mem _⟩
/-- The wire of input `i`. -/
def held (i : Fin 4) : (G Z).Wire Z.res := .held (G := G Z) i 0 (some 0) fun t => t.2 i
/-- One for a tie in use, and zero for the others. -/
def used (m : ℕ) (i : Fin 4) : ZMod q := if i.val < m then 1 else 0

/-- The outputs are the wires of the inputs. -/
def out : (s : Row4) → Fin 4 → Option ((G Z).Output (Z.kind s))
  | .res, i => some ⟨held Z i, none, {0}⟩
  | _, _ => none

/-- The program without the positions of its leaves. -/
def core (m : ℕ) : (G Z).Program :=
  { Z.empty (names Z.N) with
    round := 1, role := fun i => .input 0 fun o _ => (count Z i o.t : ZMod q), mask := fun i t => t.2 i, depth := 5, out := out Z
    dealers := {0}, numbers := fun _ => univ, weight := fun _ _ b => 2 ^ b.val, bit := fun _ => digit Z
    factor := fun _ l ι _ => if l = ι.2 then used m ι.2 else 0
    side := fun ι => (held Z ι.2).map fun _ => .times Z.res ⟨used m ι.2, trivial⟩
    expand := Pages.weights (G := G Z) (Equiv.curry _ _ _).symm (.refl _) (Pages.lanes Z m) }

/-- The program with `m` ties in use. -/
def program (m : ℕ) : (G Z).Program := { core Z m with leafAt := leaves (core Z m) }

/-- The public rule from names to requests. -/
def parse (x : (Fin Z.N → Digest) × ℕ) : Option (G Z).Request := some ⟨program Z x.2, x.1, fun _ c => c.elim⟩

/-- The gap on the streams that holder 0 holds. -/
def miss (m : ℕ) (t : (G Z).Sets → Option (G Z).Stream) (e : (G Z).Replies) (i : Fin 4) : ZMod q :=
  used m i * (count Z i t - (cover Z i t + e i))

/-- The gap is zero if holder 0 is outside `C⁺`, and else it reads known streams only. -/
def gap (m : ℕ) (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e _shown : (G Z).Replies) (ι : (G Z).Ties) : ZMod q :=
  if 0 ∈ Z.plus.1 then miss Z m (fun U => if 0 ∈ U.1 then none else t U) e ι.2 else 0

variable (m : ℕ)

theorem framed : Framed (program Z m) := ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape (width : ℕ) : (program Z m).Shape (profile (parse Z) width) := by
  refine (framed Z m).shape _ _ (by simp) ⟨fun p S φ _ h => ?_, fun c => c.elim⟩ (fun _ => .inl rfl)
    (fun p => ⟨⟨le_rfl, mem_univ _⟩, (by decide : 1 ≤ 5)⟩) (by decide : 1 ≤ 5) (fun c => c.elim) (fun s o u h => ?_)
    (fun _ => ⟨le_rfl, le_rfl, by simp, by simp⟩)
    (fun j hj l _ => ⟨(by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 23), fun i => ⟨placed_known _ _ _ _, ?_⟩⟩)
    (fun _ => placed_map _ (placed_held _ _ _ _ _) _) (fair := Pages.weights_fair _ _ (Pages.lanes_apart Z m) rfl rfl)
  · rcases h with h | ⟨_, h⟩ <;> cases h
  · cases s <;> cases h
    exact ⟨placed_held _ _ _ _ _, fun j hj => by cases mem_singleton.1 hj; exact known_held _ _ _ _⟩
  · cases mem_singleton.1 hj
    exact known_known _ _ _

theorem plain : (program Z m).Plain (layout Z) := by
  have held {v B} {A : Fin 4 → Prop} (i) (h : A i) : (program Z m).Built (layout Z) v A B (held Z i) :=
    .input (G := G Z) (P := program Z m) (p := i) h rfl
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun i => h' i trivial), fun a e => ⟨(a.1, e), rfl, fun _ _ => rfl⟩⟩,
    fun i x y t t' h => ?_, fun c => c.elim, fun j _ l _ b => ?_, fun ι => ?_, fun s o u h => ?_, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => by cases h⟩
  · have e (b) (U) : (t U).map (fun a => a.1 i b) = (t' U).map fun a => a.1 i b := by
      simpa [Option.map_map, layout, comp_def] using congrArg (Option.map fun a : Src => a i b) (h U)
    simp only [count, e]
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a : Src => ⟨Z.bit.up (a l b), Z.bit.up_mem _⟩
  · exact .map (G := G Z) (k := Z.res) (k' := Z.res) (fun _ => .times Z.res ⟨used m ι.2, trivial⟩)
      (fun _ => map_respects_of_exact Z.res_exact _) (held _ (by decide : 1 < 2))
  · cases s <;> cases h
    exact ⟨held _ trivial, Z.res_exact⟩

variable (h : (G Z).Hand) (e : (G Z).Replies) (i : Fin 4)

theorem num_eq (j) : (program Z m).num h e j i = count Z i (Program.held (G := G Z) 0 h.t) := by
  refine congrArg (number _) (funext fun b => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z m).wire (digit Z i b) none h ((program Z m).before 2 e) =
      Z.bit.up (∑ U, ((Program.held (G := G Z) 0 h.t U).map fun a => a.1 i b).getD 0) := by
    refine (wire_known_none (program Z m) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : 0 ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

theorem cover_eq : (program Z m).masked i none h = cover Z i (Program.held (G := G Z) 0 h.t) := by
  refine (pr_masked_input (program Z m) h (p := i) rfl).trans (sum_congr rfl fun U _ => ?_)
  by_cases hU : 0 ∈ U.1 <;> simp [Program.held, hU]
  rfl

theorem gap_eq : (program Z m).gap h e ⟨(), i⟩ = miss Z m (Program.held (G := G Z) 0 h.t) e i := by
  have side : (program Z m).wire ((program Z m).side ⟨(), i⟩) none h ((program Z m).before 2 e) =
      used m i * (cover Z i (Program.held (G := G Z) 0 h.t) + e i) := by
    refine (wire_map (program Z m) none h _ (held Z i) _).trans (congrArg (used m i * ·) ?_)
    exact (value_input (program Z m) h _ (p := i) rfl).trans (congrArg (· + e i) (cover_eq Z m h i))
  have left : ∑ l : Fin 4, (if l = i then used m i else 0) * ((program Z m).num h e 0 l : ZMod q) =
      used m i * count Z i (Program.held (G := G Z) 0 h.t) := by simp [num_eq]
  rw [miss, mul_sub, ← side, ← left]
  exact congrArg (· - _) (sum_singleton ..)

/-- The matching. -/
def matching : (G Z).Matching := (program Z m).natural (layout Z) (gap Z m)

theorem gaps : (program Z m).Gaps (matching Z m) := fun _ h x y e _ hs _ => funext fun ⟨⟨⟩, i⟩ => by
  refine (gap_eq Z m h e i).trans (Eq.symm ?_)
  change gap Z m (known h.t) ((program Z m).open' h.vals) e ((program Z m).showsOn h x y e) ⟨(), i⟩ = _
  unfold gap
  split_ifs with h0
  · refine congrArg (miss Z m · e i) (funext fun U => ?_)
    by_cases hU : 0 ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ h0)
      simp [Program.held, known, hU, this]
  · have st : e i = (count Z i (Program.held (G := G Z) 0 h.t) : ZMod q) - (program Z m).masked i none h :=
      (hs 0 (mem_univ _) fun c => h0 (Z.within c)).2 i _ rfl
    rw [miss, st, cover_eq, add_sub_cancel, sub_self, mul_zero]

theorem good (width : ℕ) : (program Z m).Good (matching Z m) (profile (parse Z) width) :=
  let ⟨a, b, c, d, e⟩ := plainRules _ _ _ _ (gap Z m) (shape Z m width) (plain Z m)
  ⟨shape Z m width, (framed Z m).separates, fun _ _ _ c => c.elim, a, b, c, d, e, gaps Z m⟩

/-- **Programs with a link and unlike positions meet all rules in one profile,** beside pages that stand in the stream as they are.
Each program has a link, tie `i` is in use exactly if `i < m`, and the weights are read in the order for `m` ties. -/
theorem lanes_ok : (G Z).Ok ∧ (∃ M, (profile (n := names Z.N) (parse Z) Z.N).Ok M) ∧
    (Pages.kept (G Z) (n := 63) (.refl _)).Near 0 ∧
    ∀ m, (program Z m).Linked ∧ (∀ i e, (program Z m).factor 0 i ⟨(), i⟩ e ≠ 0 ↔ i.val < m) ∧
      ∀ x t i, ((program Z m).expand false x).1 t i = Pages.reads (Pages.lanes Z m) (uncurry x.1.1) x.2 (t, i) := by
  refine ⟨Z.setting_ok _, ⟨fun P => @epsilon _ ⟨matching Z 0⟩ fun N => P.Good N (profile (parse Z) Z.N),
    profile_ok _ _ _ (by have := Z.one; have := Z.many; omega) fun x y hy => ?_⟩, Pages.near_met _ _,
    fun m => ⟨singleton_nonempty _, fun i e => ?_, fun _ _ _ => rfl⟩⟩
  · cases hy
    exact ⟨epsilon_spec (p := fun N => (program Z x.2).Good N (profile (parse Z) Z.N)) ⟨_, good Z _ _⟩,
      (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  · change (if i = i then used m i else 0) ≠ 0 ↔ _
    rw [if_pos rfl, used]
    split_ifs with c <;> simp [c]

end SeedEngine.Witness.Lanes
