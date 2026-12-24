import RobustTables.Proof.Batches.Over.Small.Engine

/-! # The key, and the small moves joined -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
namespace Small
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}

/-- The first call for the key in the game of the holders. -/
theorem key_law (o : Ora Y) (D : Finset p.Party) (named) (G : Y.firm.Front) (W : Y.firm.Held) (V : Vault p) (h : W.desk.book.key = none) (h' : ¬ W.desk.book.keyed) :
    fixed o (Firm.move C D N key (.late (.call .key named)) (G, W, V)) = let k := if KeyTest key.2 then some key.pub else none
      .pure ((k, none), G, { W with desk := { W.desk with book := { W.desk.book with key := k, keyed := True } } }, V) := by
  simp only [Firm.move, Firm.step, Desk.Admits, Allows, and_self, if_true, booked, Book.step, h, h', if_false, vault, serve_map, serve_call,
    Wire.Stays, Vault.answer, fixed_map, fixed_lift, fixed_bind, fixed_sample, PMF.pure_map, PMF.pure_bind, Core.note, Desk.note, fixed_pure, Front.note]
  erw [PMF.pure_map, PMF.pure_bind, PMF.pure_map]
  simp

theorem agree_key (named) : Agree X N g key c υ ω (.key named) := by
  rintro ⟨s, e⟩ ⟨r, G, W, V⟩ R
  have ky : r.key = s.held.desk.book.key := R.copied.key
  have kd : r.keyed ↔ s.held.desk.book.keyed := R.copied.keyed
  simp only [left, turn, ahead, right, Copy.move, runL_pure, PMF.pure_map]
  by_cases h : s.held.desk.book.keyed
  · simp only [h, kd.2 h, if_true, runR_pure, PMF.pure_map]
    exact Coupled.pure (.inr ⟨ky.symm, R⟩)
  obtain ⟨nn, kn⟩ : G.names none = none ∧ s.held.desk.book.key = none := R.fronts.dealer.2.1 h
  have held : W = { s.held with desk := { s.held.desk with book := { s.held.desk.book with made := W.desk.book.made }, named := W.desk.named } } := R.desks.held
  have no (j y) : y ∉ s.has j := fun q => (R.fronts.has j y q).2.1 kn
  rw [if_neg h, if_neg (mt kd.1 h)]
  simp only [ideal', runR_bind, runR_map]
  erw [runR_relay, key_law g.right C'.1 _ G W V (by rw [held]; exact kn) (by rw [held]; exact h), PMF.pure_map, PMF.pure_bind, runR_relay]
  simp only [PMF.pure_map, PMF.pure_bind, Firm.move, fixed_pure, runR_pure, Front.note, nn, true_and, Option.not_mem_none, false_imp_iff, implies_true, if_true]
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  generalize hk : (if KeyTest key.2 then some key.pub else none) = k
  exact {
    linked := R.linked
    sim := R.sim
    sound := R.sound
    twin := R.twin
    copied := { R.copied with keyed := Iff.rfl, key := rfl }
    noted := { R.noted with runs := fun j n rid o q => ((R.noted.runs j n rid o q).2.2.2 kn).elim }
    stocked := { R.stocked with }
    fronts := { R.fronts with
      dealer := ⟨fun _ => ⟨named k, by dsimp only; rw [update_self], fun j => by
          dsimp only
          rw [update_self]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩⟩, fun q => (q trivial).elim, fun k' q => by
        have q : k = some k' := q
        rw [← hk] at q
        split_ifs at q
        exact (Option.some.inj q).symm⟩
      named := fun y n q => by
        dsimp only at q
        rw [update_of_ne (Option.some_ne_none y)] at q
        obtain ⟨rid, o, a, B, d, z, h₁, h₂, h₃, h₄, h₅, h₆⟩ := R.fronts.named y n q
        exact ⟨rid, o, a, B, d, z, h₁, h₂, h₃, h₄, h₅, fun a' u => by
          dsimp only; rw [if_neg (Option.some_ne_none _).symm]; exact h₆ a' u⟩
      has := fun j y q => (no j y q).elim }
    desks := { R.desks with
      held := by
        dsimp only
        conv_lhs => rw [held]
      named := fun y n q => by
        have old : G.names y = some n := R.desks.named y n q
        dsimp only
        rw [update_of_ne (by rintro rfl; cases nn.symm.trans old)]; exact old
      marks := fun j y q => (no j y (R.desks.marks j y q).1).elim } }
end Small
open Small

theorem simSmall_of (es : EngineStep) : SimSmall := fun _ _ _ _ _ _ _ _ _ J _ _ _ _ _ x sh h => by
  cases x with
  | hash z => exact agree_hash z
  | key named => exact agree_key named
  | fix k marks beside => exact agree_fix k marks beside
  | draw j => exact agree_draw j
  | post j n z => exact agree_post es J sh j n z
  | _ => exact h.elim

end RobustTables.Batch.Over
