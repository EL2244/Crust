import ExactSeeds.Robust.Proof.Join.EngineQuiet
/-! # A verdict in the preparation -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (Twin Near)
open SeedEngine.Setting (put Func Record Output)

section Pass
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
/-- The state after a pass with the values `value` of the outputs. -/
def passed (s : J.E.Func) (i : J.E.H) (n : ℕ) (rid : J.E.Dg) (B : J.E.Record) (g : J.E.Dg) (shown : J.E.Replies) (y : J.E.Outs)
    (point : (k : J.E.S) → J.E.Out k → J.E.Output (J.E.kind k) → (J.E.kind k).P) (value : (k : J.E.S) → J.E.Out k → (J.E.kind k).P)
    (address : (k : J.E.S) → J.E.Output (J.E.kind k) → Option J.E.Address) :
    J.E.Func :=
  { s.note rid { B with first := some (g, y) } with
    stand := put s.stand i n (.passed ⟨g, shown, fun k o => (B.req.prog.out k o).map fun u => ⟨address k u, point k o u, none⟩⟩)
    made := update s.made g (some fun k o => (B.req.prog.out k o).map fun u => (address k u, value k o))
    holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) }
theorem hollow_passed (s : J.E.Func) (i n rid) (B : J.E.Record) (ns : ¬ B.spoiled) (g shown y point value address) :
    hollow (passed s i n rid B g shown y point value address) =
      passed (hollow s) i n rid { B with car := 0 } g shown y 0 0 address := by
  rw [hollow_eq, hollow_eq]
  unfold passed SeedEngine.Setting.Func.note
  dsimp only
  congr 1
  · funext j m
    by_cases p : j = i
    · subst p
      by_cases q : m = n
      · subst q; simp only [put, update_self, holStand, hollowOut, Option.map_map]; rfl
      · simp only [put, update_self, update_of_ne q]
    · simp only [put, update_of_ne p]
  · funext r
    by_cases p : r = rid
    · subst p; simp only [update_self, Option.map_some, holRecord, if_neg ns]
    · simp only [update_of_ne p]
  · funext r
    by_cases p : r = g
    · subst p; simp only [update_self, Option.map_some]; unfold holMade; simp only [Option.map_map]; rfl
    · simp only [update_of_ne p]
end Pass

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {bad : Prop} {cap : ℕ}
  {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop} {x₀ : Ideal J h} {T : Tape G}
  {Q : Type} {R : Q → Type} {g : (x : Q) → Ideal J h × Tape G × Unit → PMF (R x × Ideal J h × Tape G × Unit)}
  {back : (J A).Back (h A) Q R} {want : Option (J A).E.Dg}
theorem agrees_judge {i n o} : Agrees bad cap k ends x₀ T g back want (.inr (.judge i n o)) := by
  rintro ⟨⟨s, v⟩, tb, ofs, we⟩ ⟨⟨s', v'⟩, tb', ofs', we'⟩ u m
  have e : hollow s' = hollow s := m.1.1.same.2.2.2
  have fail : hollow { s' with stand := put s'.stand i n .over } = hollow { s with stand := put s.stand i n .over } :=
    (hollow_put s' i n .over).trans (by rw [e, ← hollow_put])
  refine .pure ⟨rfl, m.func ?_ ?_⟩
  · dsimp only
    repeat' split
    all_goals first | exact .of_eq rfl | skip
    rename_i hB _ _
    exact .of_note hB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨.rfl, fun _ => nofun⟩ fun _ _ _ => ⟨.rfl, id⟩
  · dsimp only
    rcases stand_cases e i n with ⟨p, -⟩ | ⟨o₁, o₂, p, q, -⟩
    · rw [p]
      cases s.stand i n with
      | joined rid => exact fail
      | going rid r =>
        rcases o with _ | ⟨dg, shown, y⟩
        · exact fail
        have hv : (v' rid).map (·.2) = (v rid).map (·.2) := (m.1.1.held rid).1
        dsimp only
        rcases hollow_cases e rid with ⟨p, q⟩ | ⟨B, car, p, q, c⟩ <;> rw [p, q]
        · exact fail
        rcases hw : v rid with _ | ⟨held, gives⟩ <;> rcases hw' : v' rid with _ | ⟨held', gives'⟩ <;> rw [hw, hw'] at hv <;> cases hv
        · exact fail
        dsimp only
        rw [show (s'.made dg = none) = (s.made dg = none) from propext (hollow_made e dg)]
        split_ifs with z
        · have l (s : (J A).E.Func) (B : (J A).E.Record) (z : ¬ B.spoiled) (point value) :=
            hollow_passed s i n rid B z dg shown ((B.first.map (·.2)).getD y) point value fun _ u => u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩)
          exact (l s' { B with car := car } z.1 _ _).trans (Eq.trans (by rw [e]) (l s B z.1 _ _).symm)
        · exact fail
      | _ => rcases o with _ | _ <;> exact e
    · rw [p, q]; exact e
end ExactSeeds.Robust.Join.Proof.Backs
