import MoulinCores.Statement.Engine.Translator
import MoulinCores.Proof.Engine.Wired

/-! # Tags before the check, or beside its first level -/
namespace MoulinCores.Run.Beside
open Common SeedEngine SeedEngine.Setting Frame Classical
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The same rules, with the tags beside the check (`true`) or before it. -/
def placed (X : F.Rules C C') (b : Bool) : F.Rules C C' := ⟨fun o => { X.layout o with beside := b }, X.read⟩
/-- The wire reads the same on both lists of replies. -/
def Same {G : Setting} (e e' : G.Replies) {k : Kind G.H G.σ} (w : G.Wire k) : Prop :=
  (∀ U t x, w.piece U t x e = w.piece U t x e') ∧ (∀ s c, w.carried s c e = w.carried s c e') ∧ (∀ s l, w.lasting s l e = w.lasting s l e') ∧ w.const e = w.const e'
theorem closed {G : Setting} (e e' : G.Replies) : Wired.Closed (fun _ => 0) (Same e e') where
  pub _ _ := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  add a b _ := by
    refine ⟨fun U t x => ?_, fun s c => ?_, fun s l => ?_, ?_⟩ <;> simp only [Setting.Wire.add, Pi.add_apply, a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2]
  map _ _ a := by
    refine ⟨fun U t x => ?_, fun s c => ?_, fun s l => ?_, ?_⟩ <;> simp only [Setting.Wire.map, a.1, a.2.1, a.2.2.1, a.2.2.2]
theorem row_eq (o : F.Order) (L : F.Layout C C') (b : Bool) : (o.program' { L with beside := b }).row = (o.program' L).row := by
  funext c u W v l
  rcases l with x | n | _ | _ | _ <;> try rfl
  by_cases hx : o.New n.1.1 (F.home n.1.2.1)
  swap
  · simp only [Program.row, show (o.program' L).claim n = none from if_neg hx, show (o.program' { L with beside := b }).claim n = none from if_neg hx]
  set P := o.program' L
  set P' := o.program' { L with beside := b }
  have all := Wired.all_left ((closed (P'.before (P'.depth + 1) (P.replies v)) (P.before (P.depth + 1) (P.replies v))).quad
    (s := F.groupSlot n.1.1 n.1.2.1) (φ := F.core.upper n.2) (π := fun _ => ()) (w := o.inputWire n.1) (fun _ => rfl) (Quad.reads_all _) fun i _ =>
      ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by
        have r (L : F.Layout C C') : (o.program' L).round (.input n.1 i) < (o.program' L).depth + 1 :=
          (Wired.round_uses (x := .input n.1 i) hx).trans_lt (by have := Depth.five L hx; show 1 < _; omega)
        exact congrArg (fun y => (0 : F.E) + F.bits.up y) ((if_pos (r _)).trans (if_pos (r _)).symm)⟩, rfl⟩)
  have w {k} {w : (F.setting C C').Wire k} (h : Same (P'.before (P'.depth + 1) (P.replies v)) (P.before (P.depth + 1) (P.replies v)) w) :
      P'.wire w u W.toHand (P'.before (P'.depth + 1) (P.replies v)) = P.wire w u W.toHand (P.before (P.depth + 1) (P.replies v)) := by
    simp only [Program.wire, h.1, h.2.1, h.2.2.1, h.2.2.2]; rfl
  simp only [Program.row, show P.claim n = some _ from if_pos hx, show P'.claim n = some _ from if_pos hx, show P'.into = P.into from rfl,
    show P'.replies v = P.replies v from rfl]
  split
  · next a b =>
    cases a
    simp only [Program.formRow, Program.linear]
    congr 1
    · exact List.map_congr_left fun t ht => by rw [w (all.1 t ht).1, w (all.1 t ht).2.1]
    · funext s; rw [List.map_congr_left fun t ht => by rw [w (all.2 t ht)]]
  · rfl
theorem ok {X : F.Rules C C'} (h : X.Ok) (b : Bool) : (placed X b).Ok := fun o s => by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := h o s
  have e := row_eq o (X.layout o) b
  have len (c u W v z) : ((o.program' ((placed X b).layout o)).entries c u W v z).length = ((o.program' (X.layout o)).entries c u W v z).length := by
    simp only [Program.entries, List.length_flatMap, List.length_map]
    exact congrArg (fun r : (c : _) → _ → _ → _ → _ → (F.setting C C').Row ((F.setting C C').ring c).Λ =>
      ((X.layout o).lines.map fun l => ((r c u W v l).prods.filter fun t => t.1 = z).length).sum) e
  refine ⟨a₁, a₂, a₃, a₄, a₅, a₆, fun c u W v z => ?_, fun c W v hW a => ?_, a₉⟩
  · have := a₇ c u W v z
    rw [← List.length_eq_zero_iff, ← len] at this
    rwa [← List.length_eq_zero_iff]
  · have := a₈ c W v hW a
    rwa [← e] at this
theorem joined {X : F.Rules C C'} {k} (J : Joined X k) (b : Bool) : Joined (placed X b) k := { J with rules := ok J.rules b }

/-- **Both places are in bounds.** The premises of the joined bounds hold for either place of the tags. Let the tags go beside the check, and let the carries end in
round 5 or later if a block is new. Then each tag of an attempt leaves in the round after the last one that the check waits for, and this is the last round of the program. With
the tags before the check, the check waits for them. -/
theorem both (X : F.Rules C C') (k : ℕ) (J : Joined X k) : (∀ b, Joined (placed X b) k) ∧
    ∀ (o : F.Order) a v, o.Tags a v → (o.Fresh → 5 ≤ o.ready + F.core.carry.depth) → ∀ y, y = .tagLow a v ∨ y = .tagTop a v →
      (let P := o.program' ((placed X true).layout o); P.Loose y ∧ P.round y = P.depth + 1 ∧ P.span = P.depth + 1) ∧
      let P := o.program' ((placed X false).layout o); P.round y = P.depth ∧ P.tail = 0 := by
  refine ⟨joined J, fun o a v t five y hy => ?_⟩
  have r (L : F.Layout C C') : (o.program' L).round y = o.ready + F.core.carry.depth + 1 := by
    rcases hy with rfl | rfl <;> exact Wired.round_uses (by exact t)
  have d : o.depth = o.ready + F.core.carry.depth + 1 := by
    simp only [Order.depth, t.2.1.1, t.1, Bool.toNat_true]; split_ifs with n
    exacts [by have := five n; omega, by omega]
  have e : o.depth - o.tail = o.ready + F.core.carry.depth := by
    rw [Depth.plain t.2.1.1]; split_ifs with n
    exacts [by have := five n; omega, by omega]
  refine ⟨⟨by rcases hy with rfl | rfl; exacts [⟨_, _, _, Wired.role_tagLow t⟩, ⟨_, _, _, Wired.role_tagTop t⟩], ?_, ?_⟩, ?_, Depth.flat _ (.inr rfl)⟩
  · exact (r _).trans (congrArg (· + 1) e.symm)
  · exact (Depth.span_eq _).trans (d.trans (congrArg (· + 1) e.symm))
  · exact (r _).trans d.symm

end MoulinCores.Run.Beside
