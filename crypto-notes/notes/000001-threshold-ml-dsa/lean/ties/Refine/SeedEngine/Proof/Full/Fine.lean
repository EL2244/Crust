import Refine.SeedEngine.Proof.Full.Keeps
/-! # The calls that plain and firm programs share -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (wire Binary)

/-- late with the round t and the switch on for the inner dot. -/
def lateAt (e t : Usize) (on : Bool) : Build.Makes Wire := fun c =>
  let a := c.growth.ahead.val[e.val]!
  let s := step c.plan a.place.val
  let Y := keepDot a.inner c.plan.parties.preparers t (Build.need { c with
    slot := s.slot, packs := on, growth.ahead := Build.vec (c.growth.ahead.val.set e.val { a with kept := true }) } (a.kept = false ∧ a.«name» = c.«name».1))
  (Y.1, addRow ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, Build.ruled 39 ||| a.rule,
    some { a.dot with right.wire := Y.1 }, Build.vec [], 0#usize⟩ { Y.2 with slot := c.slot, packs := c.packs })
theorem late_at (e after : Usize) (c : Program) : late e after c =
    lateAt e (Build.word (max after.val (step c.plan c.growth.ahead.val[e.val]!.place.val).round.val)) c.packs c := by
  have e (x U t) (d : Program) : (keepDot x U t d).2.packs = d.packs := by
    simp only [keepDot, masked, maskedIn, addRow, Build.addStep, Build.addShown, addNodes, Build.need, drawnIn]
  unfold late lateAt
  dsimp only
  rw [e]; rfl
/-- w lies in no check of either kind, and no reply uses it up. -/
def Own (c : Program) (w : ℕ) : Prop := Has c w ∧ ∀ k ∈ tallies c.plan, w < k.wires.1.val ∨ k.wires.2.val ≤ w
/-- w is a wire that a call has returned. -/
def Held (c : Program) (w : ℕ) : Prop := Own c w ∧ ∀ n, (node c.plan w).ring ≠ .L n
instance {c w} : Coe (Held c w) (Own c w) := ⟨And.left⟩
def Sides (c : Program) (d : Dot) : Prop := Own c d.left.wire.val ∧ Own c d.right.wire.val
def Flanked (c : Program) (d : Dot) : Prop := Held c d.left.wire.val ∧ Held c d.right.wire.val
theorem Flanked.sides {c d} (x : Flanked c d) : Sides c d := ⟨x.1.1, x.2.1⟩
/-- While packing is on, a firm batch packs in slot s. -/
def Packs (c : Program) (s : Usize) : Prop :=
  c.packs = true → ∀ F ∈ c.plan.firm, c.plan.run = true ∨ 1 < F.span.val ∧ s.val < F.span.val
section
variable [M : Mode]
def Formed (c : Program) (f : Form) : Prop := (f.star ≠ none → M.firm = true) ∧ formWires f ≠ [] ∧ ∀ w ∈ reads f, Held c w
/-- Call.Ok for both kinds of programs. Calls that differ in firm programs are left to plain ones. -/
def Fine (c : Program) : Call → Prop
  | .first (.output w) | .first (.not w) | .first (.tie w) => Held c w.val
  | .first (.low w) => M.firm = true ∧ Held c w.val
  | .first (.source y ring _) => FormRing ring ∧ (c.refused = false → y = .All ∨ ¬ Binary ring)
  | .first (.given ring ..) | .first (.input _ ring ..) | .first (.loose ring ..) => FormRing ring
  | .first (.xor a b) => Held c a.val ∧ Held c b.val
  | .first (.and a p) | .first (.flip a p) => Held c a.val ∧ p.val < c.plan.publics.val.length
  | .first (.concat l) => ∀ x ∈ l, Held c x.1.val ∧ x.2.1.val < cap
  | .first (.keep f ..) | .first (.open f ..) | .keepIn f .. => M.firm = false ∧ Formed c f
  | .first (.claim f) => Formed c f
  | .first (.sumOf l _) => l ≠ [] ∧ ∀ x ∈ l, Held c x.val
  | .openParts l .. => l ≠ [] ∧ (∀ x ∈ l, Held c x.val) ∧ (c.refused = false → ¬ Binary (wire c l[0]!).ring)
  | .first (.numbers j bits by') => (∀ b ∈ bits, Held c b.1.val) ∧ (Build.Call.numbers j [] by').Ok c
  | .first (.checkRing b) => M.firm = true ∧ 1 ≤ b.val ∧ b.val ≤ 41
  | .first (.sourceUp _) | .first (.sourceDown _) | .first (.sourceSmall _) | .first (.keepUnder ..) => False
  | .first (.guard ..) | .first (.seal _) | .named .. | .tag _ | .check _ | .grow => M.firm = false
  | .first x => x.Ok c
  | .pick l by' => (∀ x ∈ l, Held c x.val) ∧ by'.val < c.plan.publics.val.length ∧ IsPicks (shown c.plan by'.val)
  | .tieParts l => ∀ x ∈ l, Held c x.val
  | .keepDot d .. => Flanked c d ∧ Packs c (wire c d.left.wire).slot
  | .openDot d a .. => Flanked c d ∧ (∀ w ∈ a, Held c w.val) ∧ Packs c (wire c d.left.wire).slot
  | .early L ψ μ _ => Held c L.wire.val ∧ Flanked c ψ ∧ Held c μ.val
  | .late e _ => M.firm = false ∧ e.val < c.growth.ahead.val.length
  | _ => True
variable {c : Program} {n : ℕ}
theorem Mode.eq_plain (h : M.firm = false) : M = plainMode := by cases M; cases h; rfl
omit M in
theorem Has.lt {w : ℕ} (h : Has c w) : w < c.plan.nodes.val.length := h.1.1
omit M in
theorem Own.lt {w : ℕ} (h : Own c w) : w < c.plan.nodes.val.length := h.1.lt
omit M in
theorem Held.lt {w : ℕ} (h : Held c w) : w < c.plan.nodes.val.length := h.1.lt
theorem Firm.form (h : Firm c n) {w : ℕ} (x : Held c w) : FormRing (node c.plan w).ring :=
  (h.wire x.lt).1.resolve_right fun ⟨_, k, e, _⟩ => x.2 k e
theorem Formed.wires {f : Form} (x : Formed c f) {w : ℕ} (hw : w ∈ formWires f) : Held c w := x.2.2 w (List.mem_append_left _ hw)
theorem Formed.stars {f : Form} (x : Formed c f) : ∀ w ∈ starWires f, M.firm = true ∧ w < c.plan.nodes.val.length := fun w hw =>
  ⟨x.1 fun e => by simp [stars_none e] at hw, (x.2.2 w (List.mem_append_right _ hw)).lt⟩
theorem Formed.head (h : Firm c n) {f : Form} (x : Formed c f) : FormRing (Build.head c f).ring :=
  h.form (x.wires (mem_get (List.length_pos_iff.2 x.2.1)))
theorem Formed.none {f : Form} (x : Formed c f) (p : M.firm = false) : f.star = none := by
  by_contra e; rw [x.1 e] at p; cases p
theorem FormRing.lane {r : Ring} (h : FormRing r) (a : ¬ Whole r) (b : ¬ Binary r) : LaneRing r := by
  rcases h with (((e | e | e | e) | e | e)) | ⟨-, k, e, -⟩ <;> simp_all [LaneRing, Whole, Binary]
end
variable {c : Program} {n : ℕ}
theorem Firm.held (h : Firm c n) {w : ℕ} (x : Has c w) : Held c w := by
  refine ⟨⟨x, by simp [tallies, h.plain]⟩, fun k e => ?_⟩
  have := (h.wire x.lt).1.served
  rw [e] at this
  simp [Served, PlainRing] at this
theorem Firm.packs (h : Firm c n) (s : Usize) : Packs c s := by simp [Packs, h.plain]
theorem Firm.unpacked [M : Mode] (h : Firm c n) (p : M.firm = false) (s : Usize) : Packs c s := by
  obtain rfl := Mode.eq_plain p; exact h.packs s
theorem Firm.formed (h : Firm c n) {f : Form} (x : Named c f) : Formed c f :=
  ⟨fun e => absurd x.1 e, x.2.1, fun w hw => h.held (x.2.2 w (Build.reads_none x.1 ▸ hw))⟩
theorem Served.plain {r : Ring} (h : Served r) : ¬ Binary r := by
  rintro ⟨k, rfl⟩; simp [Served, PlainRing] at h
theorem Firm.fine (h : Firm c n) {x : Call} (hx : x.Ok c) : Fine c x := by
  cases x
  case first x =>
    cases x <;> simp only [Call.Ok, Fine] at hx ⊢
    case output | not | tie => exact h.held hx
    case source => exact ⟨.inl hx, fun _ => .inr hx.plain⟩
    case xor => exact ⟨h.held hx.1, h.held hx.2⟩
    case and | flip => exact ⟨h.held hx.1, hx.2⟩
    case concat => exact fun x m => ⟨h.held (hx x m).1, (hx x m).2⟩
    case keep | «open» => exact ⟨rfl, h.formed hx⟩
    case claim => exact h.formed hx
    case sumOf => exact ⟨hx.1, fun x m => h.held (hx.2 x m)⟩
    case numbers => exact ⟨fun x m => h.held (hx.1 x m), hx.2⟩
    case guard | «seal» => rfl
    case given | input | loose => exact .inl hx
    all_goals exact hx
  all_goals simp only [Call.Ok, Fine] at hx ⊢
  case pick => exact ⟨fun x m => h.held (hx.1 x m), hx.2⟩
  case keepIn => exact ⟨rfl, h.formed hx⟩
  case openParts l _ _ =>
    exact ⟨hx.1, fun x m => h.held (hx.2 x m), fun _ => (h.wire (hx.2 _ (mem_get (List.length_pos_iff.2 hx.1))).lt).1.served.plain⟩
  case tieParts => exact fun x m => h.held (hx x m)
  case keepDot => exact ⟨⟨h.held hx.1, h.held hx.2⟩, h.packs _⟩
  case openDot => exact ⟨⟨h.held hx.1.1, h.held hx.1.2⟩, fun x m => h.held (hx.2 x m), h.packs _⟩
  case early => exact ⟨h.held hx.1, ⟨h.held hx.2.1.1, h.held hx.2.1.2⟩, h.held hx.2.2⟩
  case late => exact ⟨rfl, hx⟩
  all_goals rfl

end Refine.SeedEngine.Batch.Full
