import ExactSeeds.SlotBatch.Statement.KeyProgram
import ExactSeeds.Prep.Proof.RulesBuilt
/-! # The wires of key generation are built from the constructors of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Rules
open Classical Finset Function KeyBatch Lines Key.Design
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (Wire Program)
open SeedEngine.Setting.Program (Built)
open ExactSeeds.Prep.Proof.Rules (bits_exact residue_exact)

variable {D : Design} (y : D.Order)

/-- The sources of a stream are the sources of the design and the pieces at places that have no mask. -/
def layout : D.setting.Layout :=
  ⟨D.Src × D.Masks, fun a => (a.1, fun p => if (flat y).Masked p then 0 else a.2 p), .refl _⟩

theorem kind_exact : ∀ s, (D.kind s).Exact
  | .bit => bits_exact _
  | .large | .small => residue_exact _ _

/-! ## Roles -/

theorem role_enter {x : In D.n D.ι} (h : D.since (.inl x) ≠ none) : (flat y).role (.enter x) =
    .input (y.dealer x.1.2.2) fun o e =>
      bit (sign x.1.1 * ∑ U, ((o.t U).map fun t => t.1.1 x.1).getD 0 + shift (D.decode e).diff x.1).val x.2 := if_neg h
theorem role_unused {x : In D.n D.ι} (h : D.since (.inl x) = none) : (flat y).role (.enter x) = .idle := if_pos h

theorem side_column {x : Col D.n D.ι} (h : D.Used x) : (flat y).side ⟨_, x, rfl⟩ =
    ((column y x).map fun _ => .times _ (sign x.1)).add (.public' D.base.base fun e => res (shift (D.decode e).diff x)) := if_pos h
theorem side_column' {x : Col D.n D.ι} (h : ¬ D.Used x) : (flat y).side ⟨_, x, rfl⟩ = .public' D.base.base 0 := if_neg h

/-- The openings read the public values of the engine only. -/
theorem decode_pub (e : D.setting.Replies) : D.decode ((flat y).pub e) = D.decode e := rfl

/-! ## Built wires in the first slot -/

variable {k : SeedEngine.Kind D.base.H D.base.σ}
/-- The wire is built from public values and the inputs and kept places in `A`, and it lies in the first slot. -/
def Made (A B : Place D.c D.g D.n D.ι D.Node → Prop) {k : SeedEngine.Kind D.base.H D.base.σ} (w : D.setting.Wire k) : Prop :=
  (flat y).Built (layout y) (flat y).pub A B w ∧ w.slot = D.base.base

variable {y} {A B : Place D.c D.g D.n D.ι D.Node → Prop}
theorem Made.add {w w' : D.setting.Wire k} (h : Made y A B w) (h' : Made y A B w') : Made y A B (w.add w') :=
  ⟨.add h.1 h'.1 (h.2.trans h'.2.symm), h.2⟩
theorem Made.public (z : D.setting.Replies → k.W) (hz : ∀ e, z ((flat y).pub e) = z e) :
    Made y A B (.public' D.base.base z) :=
  ⟨funext hz ▸ Built.public' (P := flat y) (view := (flat y).pub) D.base.base z, rfl⟩
theorem Made.times {w : D.setting.Wire k} (h : Made y A B w) (hk : k.Exact) (c : D.setting.Replies → k.W)
    (hc : ∀ e, c ((flat y).pub e) = c e) : Made y A B (w.map fun e => .times k (c e)) := by
  have := Built.map (P := flat y) (fun e => SeedEngine.Kind.Map.times k (c e))
    (fun _ => SeedEngine.Proof.Plain.map_respects_of_exact hk _) h.1
  simp only [hc] at this
  exact ⟨this, h.2⟩
theorem Made.linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (hw : ∀ a, Made y A B (w a)) (hk : k.Exact)
    {c : D.setting.Replies → α → k.W} (hc : ∀ e, c ((flat y).pub e) = c e) {z : D.setting.Replies → k.W}
    (hz : ∀ e, z ((flat y).pub e) = z e) : Made y A B (linear w c z) := by
  unfold Design.linear
  induction (univ : Finset α).toList with
  | nil => exact .public z hz
  | cons a l ih => exact ((hw a).times hk (c · a) fun e => congrFun (hc e) a).add ih
theorem Made.column (x) : Made y A B (column y x) :=
  ⟨Built.family (P := flat y) (L := layout y) (k := D.base.residue (D.mod x.1)) _ _
    fun a : D.Src × D.Masks => res (a.1.1 x), rfl⟩
theorem Made.drawn (l) : Made y A B (drawn l) :=
  ⟨Built.family (P := flat y) (L := layout y) (k := D.base.residue D.large) _ _
    fun a : D.Src × D.Masks => res (D.toQ (a.1.2.1 l)), rfl⟩
theorem Made.enter {x : In D.n D.ι} (h : D.since (.inl x) ≠ none) (hA : A (.enter x)) :
    Made y A B (Design.kept (.enter x) (some (y.dealer x.1.2.2))) := ⟨Built.input (P := flat y) hA (role_enter y h), rfl⟩
theorem Made.node {x : D.Node} (hA : A (.node x)) : Made y A B (Design.kept (.node x) none) :=
  ⟨Built.kept (P := flat y) (p := .node x) hA rfl, rfl⟩
theorem Made.square {l : Fin D.c} (hA : A (.square l)) : Made y A B (Design.kept (.square l) none) :=
  ⟨Built.kept (P := flat y) (p := .square l) hA rfl, rfl⟩

theorem Made.combine (hA : ∀ l, A (.square l)) (a z) : Made y A B (combine a z) := by
  refine .linear ?_ (residue_exact _ _) (fun e => by rw [decode_pub]) fun e => by rw [decode_pub]
  rintro (l | l)
  exacts [.drawn l, .square (hA l)]
theorem Made.rows (F a z) : Made y A B (rows y F a z) :=
  .linear (fun x => .column (F, x)) (residue_exact _ _) (fun e => by rw [decode_pub]) fun e => by rw [decode_pub]
theorem Made.bitWire {ρ} (hA : ∀ p, (flat y).round p < ρ → A p) (x) : Made y A B (bitWire y ρ x) := by
  refine .linear ?_ (bits_exact _) (fun e => by rw [decode_pub]) fun e => by rw [decode_pub]
  rintro ⟨i | i, b, hb, h⟩
  · refine .enter (by simp [Option.mem_def.1 hb]) (hA _ ?_)
    change (D.since (.inl i)).getD 0 < ρ
    rwa [Option.mem_def.1 hb]
  · cases hb
    exact .node (hA _ h)

theorem role_againQ (a : D.again) (x) : (flat y).role (.againQ x) = .kept y.frame.narrow ⟨[], [keyQ x]⟩ := if_pos a
theorem role_againP (a : D.again) (x) : (flat y).role (.againP x) = .kept y.frame.narrow ⟨[], [keyP y x]⟩ := if_pos a
theorem Made.out {s x w} (h : out y s x = some w) : Made y (fun _ => True) B w := by
  cases s
  · cases h
  · cases h
    split_ifs with a
    exacts [⟨Built.kept (P := flat y) (p := .againQ x) trivial (role_againQ a x), rfl⟩, .combine (fun _ => trivial) _ _]
  · cases h
    split_ifs with a
    exacts [⟨Built.kept (P := flat y) (p := .againP x) trivial (role_againP a x), rfl⟩, .rows ..]

theorem Made.side : ∀ ι, Made y A B ((flat y).side ι)
  | ⟨_, x, rfl⟩ => by
    by_cases h : D.Used x
    · rw [side_column y h]
      exact ((Made.column x).times (residue_exact _ _) _ fun _ => rfl).add (.public _ fun e => by rw [decode_pub])
    · exact side_column' y h ▸ .public _ fun _ => rfl

end ExactSeeds.SlotBatch.Prep.Key.Rules
