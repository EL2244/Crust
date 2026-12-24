import LargeTables.Witness.Controls.EngineTools
import LargeTables.Proof.Rings.Residues
import LargeTables.Proof.Rings.Shapes

/-! # Controls for the engine: one holder on residues

One holder, none corrupt, one slot. The wire false is stored, and the wire true is kept in round 2 or chosen. The holder reads its drafts from its own key. -/
noncomputable section
namespace LargeTables.Witness.Controls
open Finset Function Classical Common SeedEngine LargeTables.Setting LargeTables.Proof
set_option exponentiation.threshold 1024

theorem room : 1 + 1 < Common.q := by norm_num [Common.q]
abbrev K : Kind (Fin 1) (Fin 1) := residueKind room
@[reducible] def S (St A : Type) [AddCommGroup St] [Fintype St] [Fintype A] : Setting where
  H := Fin 1
  f := 0
  σ := Fin 1
  base := 0
  Rg := Unit
  kind _ := K
  bit := ()
  Wire _ := Bool
  Cover _ := Empty
  Value _ := Bool
  Lift _ := Empty
  Stored _ := Unit
  Further _ := Empty
  wires _ := inferInstance
  covers _ := inferInstance
  values _ := inferInstance
  furthers _ := inferInstance
  lifts _ := inferInstance
  down _ l := l.elim
  laned _ := ⟨univ, 0⟩
  plain _ := ⟨univ, 0⟩
  storedAt _ _ := univ
  top := 1
  nodeAt m := (m, 0)
  shown _ := univ
  Key := Unit
  St := St
  Priv := Fq
  Listed := Fq
  members _ := univ
  Dg := Fin 512 → Bool
  Mac := Fin 512 → ZMod 2
  Name := Fin 512 → Bool
  A := A
  B := Unit
section Names
variable {St A St' A' : Type} [AddCommGroup St] [Fintype St] [Fintype A] [AddCommGroup St'] [Fintype St'] [Fintype A']
def conv : (S St A).Held () → (S St' A').Held ()
  | .prog x => .prog x | .seed l => l.elim | .root l => l.elim | .iota l => l.elim | .x₀ t => .x₀ t | .y₀ t => .y₀ t
  | .level i n t => .level i n t | .blind t => .blind t | .last t => .last t | .form t => .form t
theorem conv_conv (x : (S St A).Held ()) : conv (conv (St' := St') (A' := A') x) = x := by cases x <;> first | rfl | (rename_i l; exact l.elim)
def convRow : (S St A).Row () → (S St' A').Row ()
  | .value v => .value v | .guard x i => .guard (conv x) i | .square l _ => l.elim | .inverse l _ => l.elim | .bits _ l _ _ => l.elim | .further e => e.elim
theorem convRow_convRow (x : (S St A).Row ()) : convRow (convRow (St' := St') (A' := A') x) = x := by
  cases x with
  | value v => rfl
  | guard x i => exact congrArg (Row.guard · i) (conv_conv x)
  | square l _ => exact l.elim
  | inverse l _ => exact l.elim
  | bits _ l _ _ => exact l.elim
  | further e => exact e.elim
end Names
abbrev S₀ := S Unit Unit
/-- The setting: a stream has a residue for each wire, and each row and wire has a weight of its own. -/
abbrev G₁ := S (S₀.Held () → Fq) (S₀.Row () ⊕ S₀.Held () × Bool)
theorem ok₁ : G₁.Ok where
  holders := by simp [Setting.f']
  shapes _ := ⟨⟨rfl, fun m => by simp only [Ring.mem_whole]; exact ⟨fun _ s => ⟨fun _ => m s, rfl⟩, fun _ s hs => absurd (mem_univ s) hs⟩⟩,
    rfl, fun m => by simp only [Ring.mem_whole]; exact ⟨fun _ => ⟨m 0, fun s => by rw [Subsingleton.elim s 0]; rfl⟩, fun _ s hs => absurd (mem_univ s) hs⟩⟩
  nodes := fun _ _ h => congrArg Prod.fst h
  shown := ⟨rfl, by simp [Setting.f']⟩
theorem spare₁ : G₁.spare = 0 := by simp [Setting.spare]
/-- The bound for a short run is under a thousandth. -/
theorem bound_small {n : ℕ} (h : n ≤ 100) : G₁.bound ⟨0, n, 1, 1⟩ (1 / Common.q ^ 11) ≤ 1 / 1000 := by
  have h : (n : ℝ) ≤ 100 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Setting.bound, spare₁, mul_zero, add_zero, Counts.all, Counts.calls, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card, Common.q]
  push_cast
  calc _ ≤ 3 * (2 * 100 + 1 : ℝ) ^ 2 / 2 ^ 512 + (100 + 100) / 2 ^ 512 + 100 * (14 * (1 / 8380417 ^ 11)) + 1 * (5 * (1 / 8380417 ^ 11)) := by
        simp only [zero_add]; gcongr <;> norm_num
    _ ≤ _ := by norm_num

/-- The draft of each wire is read at its place in the stream, but for the wires in Z. Covers are zero. -/
def reading (Z : G₁.Held () → Prop) : G₁.Streams × G₁.Priv →+ G₁.Drafts :=
  .mk' (fun z => (fun _ x => if Z x then 0 else z.1 () (conv x), 0, 0)) fun a b => by
    refine Prod.ext (funext fun _ => funext fun x => ?_) (by simp)
    by_cases h : Z x <;> simp [h]
/-- A term that reads one wire, and the constant 1. -/
def term (x : Bool) : G₁.V () × G₁.Pos () × G₁.Term () := (1, (0, ()), .prod ⟨[(1, x)], 0⟩ ⟨[], 1⟩)
def unit : G₁.V () × G₁.Pos () × G₁.Term () := (1, (0, ()), .prod ⟨[], 1⟩ ⟨[], 1⟩)
/-- The program, from the role and shape of the wire true, the terms of its values, the supply and the entries. -/
def prog (role : G₁.Role ()) (shape : K.Shape) (reads : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ()))) (draft : G₁.Streams × G₁.Priv →+ G₁.Drafts)
    (list : G₁.Streams × G₁.Priv →+ Fq) (entry : G₁.Row () → ℕ → ℕ := fun _ _ => 2) : G₁.Program where
  rings := univ
  depth := 2
  role _ x := match x with | false => .stored () | true => role
  shape _ x := match x with | false => ⟨univ, 0⟩ | true => shape
  value _ v := (reads v).map fun l => ⟨true, (0, ()), 1, .values l⟩
  cover _ t := t.elim
  lift _ l := l.elim
  output _ x := x = true
  draft _ _ := draft
  list _ _ := list
  pair _ z := (.inl (convRow z), none)
  scale _ _ := 1
  formPair _ x := (.inr (conv x.1, x.2), none)
  formScale _ _ := 1
  blocks _ := [3]
  entry _ := entry
  lead _ n := if n = 2 then some (.value false, 0) else none
  atX _ := 0
  atY _ := 1
theorem load_prog (role shape reads draft list entry) : (prog role shape reads draft list entry).load ≤ 1 / Common.q ^ 11 := by
  have : residues (G₁.Λ ()) = Common.q ^ 11 := (residueKind_spec room).1
  simp [Program.load, prog, this]
theorem smul_one_eq {ι R M : Type} [CommRing R] [CommRing M] [Nontrivial M] [Algebra R M] (c : Module.Basis ι R M) {r : R} (h : r • (1 : M) = 0) : r = 0 := by
  obtain ⟨i⟩ := c.index_nonempty
  have : r • c i = 0 := by rw [← one_mul (c i), ← smul_mul_assoc, h, zero_mul]
  simpa using congrArg (c.repr · i) this
theorem separates_of {G : Setting} (P : G.Program) (ρ : G.Rg) (hp : Injective (P.pair ρ)) (hf : Injective (P.formPair ρ)) (s : ∀ z, P.scale ρ z = 1)
    (s' : ∀ z, P.formScale ρ z = 1) : P.Separates ρ := by
  refine ⟨fun a w h _ z hz => ?_, fun a w h x tx hx => ?_⟩
  · rw [sum_eq_single_of_mem z (mem_filter.2 ⟨mem_univ _, hz⟩) fun z' h' ne => absurd (hp ((mem_filter.1 h').2.trans hz.symm)) ne, s] at h
    exact smul_one_eq (G.kind ρ).coords h
  · rw [sum_eq_single_of_mem x (mem_filter.2 ⟨mem_univ _, tx, hx⟩) fun z' h' ne => absurd (hf ((mem_filter.1 h').2.2.trans hx.symm)) ne, s'] at h
    exact smul_one_eq (G.kind ρ).whole h
theorem separates_prog (role shape reads draft list entry) : (prog role shape reads draft list entry).Separates () :=
  have hp : Injective (convRow : G₁.Row () → S₀.Row ()) := LeftInverse.injective convRow_convRow
  have hf : Injective (conv : G₁.Held () → S₀.Held ()) := LeftInverse.injective conv_conv
  separates_of _ _ (fun _ _ h => hp (Sum.inl.inj (congrArg Prod.fst h)))
    (fun _ _ h => have := Prod.mk.inj (Sum.inr.inj (congrArg Prod.fst h)); Prod.ext (hf this.1) this.2) (fun _ => rfl) fun _ => rfl
/-- All terms have the right factor 1. -/
def Linear (reads : Bool → Option (List (G₁.V () × G₁.Pos () × G₁.Term ()))) : Prop := ∀ v l, reads v = some l → ∀ t ∈ l, ∃ x, t.2.2 = .prod x ⟨[], 1⟩
/-- Each product of a row has the right factor 1. -/
theorem right_one {role shape reads draft list entry} (h : Linear reads) (y) (z : G₁.Row ()) :
    ∀ t ∈ (prog role shape reads draft list entry).row y z, t.2.2.2 = 1 := by
  intro t m
  cases z with
  | value v =>
    rcases e : reads v with _ | l
    · simp [Program.row, prog, e] at m
    · simp only [Program.row, prog, e, Option.map_some, Option.getD_some, Program.reads, List.mem_cons, List.mem_map] at m
      rcases m with rfl | ⟨u, hu, rfl⟩
      · rfl
      · obtain ⟨x, hx⟩ := h v l e u hu
        simp [hx, Term.factors, Line.at]
  | guard x g =>
    simp only [Program.row] at m
    split_ifs at m
    · simp at m
    · obtain ⟨s, _, rfl⟩ := List.mem_map.1 m; rfl
  | square l _ => exact l.elim
  | inverse l _ => exact l.elim
  | bits _ l _ _ => exact l.elim
  | further e => exact e.elim
theorem laid_prog {role shape reads draft list} (h : Linear reads) (h₀ : (reads false).isSome) : (prog role shape reads draft list).Laid () := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 h₀
  refine ⟨by simp [prog], by simp [prog], by simp [prog], rfl, rfl, fun y z i t ht => ⟨by simp [prog], by simp [prog], by simp [prog],
    (-K.lane (), 0, y () (.prog true), 1), by simp [prog, Program.row, e], (right_one h y z t (List.mem_of_getElem? ht)).symm⟩⟩
/-- The rules, with the rule V on values and the rule L on entries in the place of those of Good. -/
structure GoodBut {G : Setting} (P : G.Program) (V : (ρ : G.Rg) → G.Value ρ → G.Kept ρ → Prop) (L : G.Rg → Prop) : Prop where
  depth : 2 ≤ P.depth
  wires : ∀ ρ (x : G.Wire ρ), P.WireOk x
  values : ∀ ρ v u, P.value ρ v = some u → V ρ v u
  covers : ∀ ρ t r φ, P.cover ρ t = some (r, φ) → ρ ∈ P.rings ∧ 2 ≤ r ∧ r ≤ P.depth ∧ ∀ a ∈ φ, P.Reads r ∅ a
  lifts : ∀ ρ l u, P.lift ρ l = some u → ρ ∈ P.rings ∧ G.bit ∈ P.rings ∧ 1 ≤ u.m ∧ u.m ≤ (G.down ρ l).n ∧ 2 ≤ u.round ∧ u.round ≤ P.depth ∧
    ∀ φ ∈ u.form, ∀ a ∈ φ, P.Reads u.round univ a
  checks : ∀ ρ ∈ P.rings, P.blocks ρ ≠ [] ∧ (P.blocks ρ).length ≤ G.top ∧ (∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) ∧ L ρ ∧ P.Separates ρ
  further : ∀ ρ (e : G.Further ρ), P.Backed e := by exact fun _ e => e.elim
theorem goodBut_iff {G : Setting} (P : G.Program) : GoodBut P (fun _ => P.ValueOk) P.Laid ↔ P.Good :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩
theorem goodBut_prog {shape reads draft list entry V L} (hs : shape.used = univ) (hV : ∀ v l, reads v = some l → V () v ⟨true, (0, ()), 1, .values l⟩) (hL : L ()) :
    GoodBut (prog (.kept 2) shape reads draft list entry) V L where
  depth := le_rfl
  wires ρ x := by cases x <;> exact ⟨by simp [prog, hs], fun _ => mem_univ _, by simp [prog]⟩
  values ρ v u h := by
    obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hV v l e
  covers _ t := t.elim
  lifts _ l := l.elim
  checks ρ _ := ⟨by simp [prog], le_rfl, by simp [prog], hL, separates_prog ..⟩
/-- With one holder the slot of a vector is its point. -/
theorem extend_one (y : Fin 1 → Fq) (z : Fq) : K.toRing.extend univ y z = y 0 := by simp [Ring.extend, Points.weight]
/-- The supply has the property Shifts if words vanish on the wires that it leaves out. -/
theorem shifts_prog {role shape reads entry} {Z : G₁.Held () → Prop}
    (hZ : ∀ x, Z x → let h := (prog role shape reads (reading Z) 0 entry).held x; h.used = univ ∧ ∀ m ∈ h.domain, m = 0) : (prog role shape reads (reading Z) 0 entry).Shifts ∅ := by
  intro _ d δ _ hw
  refine ⟨fun _ x => (d 0).1 () (conv x), fun k h => absurd (disjoint_empty_right _) h, fun j => ⟨rfl, fun ρ => ⟨fun x hx => ?_, fun t ht => ?_, fun l => l.elim⟩⟩⟩
  · obtain rfl : j = 0 := Subsingleton.elim ..
    show (if Z x then 0 else (d 0).1 () (conv (conv x))) = _
    rw [conv_conv]
    split_ifs with h
    · have := congrFun ((hZ x h).2 _ ((hw ()).1 x hx).2) 0
      rw [Ring.Shape.values, if_pos ((hZ x h).1 ▸ mem_univ _), extend_one] at this
      exact this.symm
    · rfl
  · obtain rfl : j = 0 := Subsingleton.elim ..
    cases t with
    | opened t => exact ((extend_one _ _).symm.trans ((hw ()).2.2.2.2.2 (mem_univ _) t 0)).symm
    | prog t => exact t.elim
    | square l => exact l.elim

end LargeTables.Witness.Controls
