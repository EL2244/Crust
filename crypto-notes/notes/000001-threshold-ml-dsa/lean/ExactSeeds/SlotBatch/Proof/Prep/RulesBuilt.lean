import ExactSeeds.SlotBatch.Statement.Program
import SeedEngine.Proof.PlainWires
/-! # The wires of the batch are built from the constructors of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Rules
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Program)
open SeedEngine.Setting.Program (Built)

variable {N : ℕ} {D : Design N} (y : D.Order)

/-- The sources of a stream are the sources of the design and the pieces at places that have no mask. -/
def layout : D.setting.Layout :=
  ⟨D.Src × D.Masks, fun a => (a.1, fun p => if (flat y).Masked p then 0 else a.2 p), .refl _⟩

theorem bits_exact (G : Setting) : G.bits.Exact := by
  rintro _ ⟨v, rfl⟩ h
  rw [(G.bits.pr_up v).symm.trans h, map_zero]
theorem residue_exact (G : Setting) (m : G.Mod) : (G.residue m).Exact := fun _ _ h => h
theorem kind_exact : ∀ s, (D.kind s).Exact
  | .bit => bits_exact _
  | .large | .small => residue_exact _ _

/-! ## Roles -/

theorem role_enter {x : In D.n D.ι} (h : D.since y.r (.inl x) ≠ none) : (flat y).role (.enter x) =
    .input (y.dealer x.1.2.2) fun o e => bit (sign x.1.1 * own o (·.1 x.1) + shift y.r (seen y e) x.1).val x.2 := if_neg h
theorem role_unused {x : In D.n D.ι} (h : D.since y.r (.inl x) = none) : (flat y).role (.enter x) = .idle := if_pos h
theorem role_node {x} (h : D.keeps y.r x) : (flat y).role (.node x) = .kept y.frame.wide ⟨(D.prods y.r x).map fun t =>
    (bitWire y (D.round x) t.1, bitWire y (D.round x) t.2), [bitWire y (D.round x) (D.lin y.r x)]⟩ := if_pos h
theorem role_opens {x} (h : D.InUse y.r x) :
    (flat y).role (.opens x) = .opened y.frame.narrow ⟨[], [bitWire y (D.times.opens x) (D.opens y.r x)]⟩ .bare := if_pos h
theorem role_diff {l : Fin D.n} (h : l < D.count y.r .round) :
    (flat y).role (.diff l) = .opened y.frame.narrow ⟨[], [diffWire y l]⟩ .bare := if_pos h
theorem role_power {u l} {e : Fin 64} (h : l.val < D.count y.r (.mask u.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ u.bits) :
    (flat y).role (.power u l e) =
    .kept y.frame.wide ⟨[(powerWire y u l 1, powerWire y u l (e - 1))], []⟩ := if_pos h
theorem role_sum {l : Fin D.n} (h : l < 1536 * y.r.gates) : (flat y).role (.sum l) =
    .sum (insert (y.further l) (univ.map (y.leader l)))
      (fun j o _ _ => ∑ d with y.leader l d = j, (bits 10 fun i => own o (·.2.2.1 l d i) : ℕ))
      [(drawnWire l).map fun _ => .times _ (-1)] id false := if_pos h

theorem side_column {c : Col D.n D.ι} (h : D.Used y.r c) : side y ⟨_, .inl c, rfl⟩ =
    ((column y c).map fun _ => .times _ (sign c.1)).add (.public' D.base.base fun e => res (shift y.r (seen y e) c)) := if_pos h
theorem side_column' {c : Col D.n D.ι} (h : ¬ D.Used y.r c) : side y ⟨_, .inl c, rfl⟩ = .public' D.base.base 0 := if_neg h
theorem side_gate {l : Fin D.n} (h : l < 1536 * y.r.gates) : side y ⟨_, .inr l, rfl⟩ =
    (drawnWire l).add (.public' D.base.base fun e => res (pub y e (.sum l))) := if_pos h
theorem side_gate' {l : Fin D.n} (h : ¬ l < 1536 * y.r.gates) : side y ⟨_, .inr l, rfl⟩ = .public' D.base.base 0 := if_neg h

/-- The public values of the batch read the public values of the engine only. -/
theorem pub_pub (e : D.setting.Replies) : pub y ((flat y).pub e) = pub y e := by
  funext p
  cases p with
  | opens x =>
    by_cases h : D.InUse y.r x
    · simp only [pub, if_pos h, Program.pub, role_opens y h]
    · simp only [pub, if_neg h]
  | diff l =>
    by_cases h : l < D.count y.r .round
    · simp only [pub, if_pos h, Program.pub, role_diff y h]
    · simp only [pub, if_neg h]
  | sum l =>
    by_cases h : l < 1536 * y.r.gates
    · simp only [pub, if_pos h, Program.pub, role_sum y h]
    · simp only [pub, if_neg h]
  | _ => rfl
theorem seen_pub (e : D.setting.Replies) : seen y ((flat y).pub e) = seen y e := congrArg (D.decode y.r) (pub_pub y e)

/-! ## Built wires in the first slot -/

variable {k : SeedEngine.Kind D.base.H D.base.σ}
/-- The wire is built from public values and the inputs and kept places in `A`, and it lies in the first slot. -/
def Made (A B : Place D.n D.ι D.Node → Prop) {k : SeedEngine.Kind D.base.H D.base.σ} (w : D.setting.Wire k) : Prop :=
  (flat y).Built (layout y) (flat y).pub A B w ∧ w.slot = D.base.base

variable {y} {A B : Place D.n D.ι D.Node → Prop}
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
theorem Made.known (j) (g : D.Src → k.W) : Made y A B (.known (G := D.setting) D.base.base j fun t => g t.1) :=
  ⟨Built.family (P := flat y) (L := layout y) _ _ fun a : D.Src × D.Masks => g a.1, rfl⟩
theorem Made.drawn (l) : Made y A B (drawnWire l) :=
  ⟨Built.family (P := flat y) (L := layout y) (k := D.base.residue D.large) _ _
    fun a : D.Src × D.Masks => res (D.toQ (a.1.2.1 l)), rfl⟩
theorem Made.enter {x : In D.n D.ι} (h : D.since y.r (.inl x) ≠ none) (hA : A (.enter x)) :
    Made y A B (Design.kept (.enter x) (some (y.dealer x.1.2.2))) := ⟨Built.input (P := flat y) hA (role_enter y h), rfl⟩
theorem Made.node {x : D.Node} (h : D.keeps y.r x) (hA : A (.node x)) : Made y A B (Design.kept (.node x) none) :=
  ⟨Built.kept (P := flat y) (p := .node x) hA (role_node y h), rfl⟩

theorem Made.rows (s c z) : Made y A B (rows y s c z) :=
  .linear (fun x => .known _ fun t => res (t.1 (s, x))) (residue_exact _ _) (fun e => by rw [seen_pub]) fun e => by rw [seen_pub]
theorem Made.bitWire {ρ} (hA : ∀ p, (flat y).round p < ρ → A p) (x) : Made y A B (bitWire y ρ x) := by
  refine .linear ?_ (bits_exact _) (fun e => by rw [seen_pub]) fun e => by rw [seen_pub]
  rintro ⟨i | i, b, hb, h⟩
  · refine .enter (by simp [Option.mem_def.1 hb]) (hA _ ?_)
    change (D.since y.r (.inl i)).getD 0 < ρ
    rwa [Option.mem_def.1 hb]
  · obtain ⟨a, e⟩ := Option.ite_none_right_eq_some.1 hb
    cases e
    exact .node a (hA _ ((if_pos a).trans_lt h))
theorem Made.partWire (P i t) : Made y A B (partWire y P i t) := .rows ..
theorem Made.nonceWire (x) : Made y A B (nonceWire y x) := by
  unfold Design.nonceWire
  dsimp only
  split_ifs
  exacts [⟨Built.carry (P := flat y) _ ExactSeeds.Prep.Ring.large x, rfl⟩, .partWire .., .partWire ..]
theorem Made.diffWire (l) : Made y A B (diffWire y l) :=
  .add (.linear (fun _ => .nonceWire _) (residue_exact _ _) (fun _ => rfl) fun _ => rfl) (.rows ..)
theorem Made.digitWire (u l) : Made y A B (digitWire y u l) := by
  unfold Design.digitWire
  exact .linear (fun v => .rows (.digit v) _ _) (residue_exact _ _) (fun _ => rfl) fun e => by rw [seen_pub]
theorem Made.powerWire {u l} {e : Fin 64} (h : l.val < D.count y.r (.mask u.1)) (he : e.val < 2 ^ u.bits)
    (hA : 2 ≤ e.val → A (.power u l e)) : Made y A B (powerWire y u l e) := by
  unfold Design.powerWire
  split_ifs
  · exact .public _ fun _ => rfl
  · exact .digitWire ..
  · exact ⟨Built.kept (P := flat y) (hA (by omega)) (role_power y ⟨h, by omega, he⟩), rfl⟩
theorem Made.given {m} {w : D.setting.Wire (D.base.residue m)} (h : Made y A B w) (P i) : Made y A B (given y P i w) :=
  h.times (residue_exact _ _) _ fun e => by rw [seen_pub]
theorem Made.reply (l) : Made y A B (.public' (G := D.setting) (k := D.base.residue D.large) D.base.base fun e => res (pub y e (.sum l))) :=
  .public _ fun e => by rw [pub_pub]

theorem Made.outWire {s x w} (h : outWire y s x = some w) : Made y (fun _ => True) B w := by
  obtain ⟨mk, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold Design.outForm at h
  split at h
  · cases h; exact (Made.partWire ..).given ..
  · cases h; exact (Made.partWire ..).given ..
  · split_ifs at h
    cases h
    exact ((Made.drawn _).add (.reply _)).add ⟨Built.ofSet (P := flat y) (L := layout y) (k := D.base.residue D.large) _ _
      fun a : D.Src × D.Masks => fun _ _ => res (a.1.2.2.2 _).val, rfl⟩
  · cases h
    exact (Made.linear (fun x => .powerWire mk x.2 fun _ => trivial) (residue_exact _ _) (fun e => by rw [seen_pub])
      fun _ => rfl).given ..
  · cases h; exact (Made.rows ..).given ..
  · cases h; exact ((Made.rows ..).add (.public _ fun e => by rw [pub_pub])).given ..
  · cases h; exact .bitWire (fun _ _ => trivial) _
  · cases h; exact .bitWire (fun _ _ => trivial) _
  · cases h; exact .bitWire (fun _ _ => trivial) _
  · cases h

theorem Made.side : ∀ ι, Made y A B (side y ι)
  | ⟨_, .inl c, rfl⟩ => by
    by_cases h : D.Used y.r c
    · rw [side_column y h]
      exact ((Made.known _ fun t => res (t.1 c)).times (residue_exact _ _) _ fun _ => rfl).add
        (.public _ fun e => by rw [seen_pub])
    · exact side_column' y h ▸ .public _ fun _ => rfl
  | ⟨_, .inr l, rfl⟩ => by
    by_cases h : l < 1536 * y.r.gates
    · exact side_gate y h ▸ (Made.drawn _).add (.reply _)
    · exact side_gate' y h ▸ .public _ fun _ => rfl

end ExactSeeds.SlotBatch.Prep.Proof.Rules
