import RobustTables.Proof.Batches.Over.Touch.Appears
import MoulinTables.Proof.Engine.SimFrame

/-! # A start at the functionality and at its copy -/
noncomputable section
namespace RobustTables.Batch.Over.Touching
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Over.Quiet (put_apply note_records)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'}
  {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {f f' f₁ f₁' : (F.setting C C').Func}

/-- What a start leaves as it is. -/
structure Keeps (f f₁ : (F.setting C C').Func) : Prop where
  (hid : f₁.hid = f.hid) (known : f₁.known = f.known) (count : f₁.count = f.count)
  records : ∀ rid B, f.records rid = some B → ∃ B₁, f₁.records rid = some B₁ ∧ B₁.x = B.x ∧ B₁.req = B.req ∧ B₁.first = B.first
theorem Keeps.recorded (k : Keeps f f₁) {rid o} (h : Recorded X f rid o) : Recorded X f₁ rid o := by
  obtain ⟨B, t, a, b, e⟩ := h
  obtain ⟨B₁, a₁, b₁, -⟩ := k.records rid B a
  exact ⟨B₁, t, a₁, b₁.trans b, e⟩
theorem Keeps.knownAt (k : Keeps f f₁) (P rid) : knownAt f₁ P rid = knownAt f P rid := by simp only [Over.knownAt, k.known]
theorem rel_frame {s : Home Y} {u u₁ : E.Mem × E.Sim} {d : Copy Y E} {w : Y.firm.State} (R : Rel X g key c υ ω (s, u, f) (d, w)) (k : Keeps f f₁)
    (runs : p.Party → ℕ → Option (F.Dg × Request F))
    (hr : ∀ j m rid o, runs j m = some (rid, o) → Recorded X f₁ rid o ∧ Bound f₁ j m rid ∧ j ∈ o.crew \ C ∧ s.held.desk.book.key ≠ none)
    (hs : Sound X f₁) (ht : Twin c f₁ f₁') (rc : ∀ rid o, Recorded X f₁ rid o → (d.rounds rid o.crew).isSome) :
    Rel X g key c υ ω ({ s with runs := runs }, u₁, f₁) ({ d with mem := u₁.1, sim := u₁.2, func := f₁', home := { d.home with runs := runs } }, w) := by
  refine ⟨k.hid ▸ R.linked, rfl, hs, ht, ⟨R.copied.fixed, R.copied.salts, rfl, R.copied.has, R.copied.takers, R.copied.under, R.copied.leaf,
    R.copied.set, R.copied.stage, R.copied.chosen, R.copied.keyed, R.copied.key, R.copied.leaves⟩,
    ⟨R.noted.salts.trans k.count.symm, k.known ▸ R.noted.fixed, fun h => ?_, hr, fun j y h => ?_, fun b l h => ?_⟩, ⟨R.stocked.made, rc, fun rid S z e => ?_⟩,
    ⟨R.fronts.chosen, R.fronts.summed, R.fronts.spoiled, R.fronts.stage, R.fronts.audits, R.fronts.chose, R.fronts.dealer, fun y n e => ?_, R.fronts.has⟩,
    ⟨R.desks.held, R.desks.all, R.desks.shifts, R.desks.named, R.desks.marks, R.desks.lists⟩⟩
  · simpa only [k.knownAt] using R.noted.known (k.known ▸ h)
  · obtain ⟨rid, o, a, b⟩ := R.noted.has j y h; exact ⟨rid, o, k.recorded a, b⟩
  · obtain ⟨rid, o, a, b⟩ := R.noted.takers b l h; exact ⟨rid, o, k.recorded a, b⟩
  · simpa only [k.knownAt] using R.stocked.values rid S z e
  · obtain ⟨rid, o, a, B, dg, z, h₁, h₂, h₃, h₄, h₅, h₆⟩ := R.fronts.named y n e
    obtain ⟨B₁, b₁, -, b₂, b₃⟩ := k.records rid B h₂
    exact ⟨rid, o, a, B₁, dg, z, k.recorded h₁, b₁, b₃.trans h₃, h₄, by rw [b₂, k.knownAt]; exact h₅, h₆⟩

/-! ## A salt is spent -/
/-- The state after a start that spends the salt and is refused. -/
def spent (f : (F.setting C C').Func) (j : p.Party) : (F.setting C C').Func := { f with salt := update f.salt j none }
theorem keeps_spent (j) : Keeps f (spent f j) := ⟨rfl, rfl, rfl, fun _ B h => ⟨B, h, rfl, rfl, rfl⟩⟩
theorem salt_spent {j l} (h : ((spent f j).salt l).isSome) : l ≠ j ∧ (f.salt l).isSome := by
  by_cases e : l = j
  · subst e; simp [spent] at h
  · exact ⟨e, by simpa [spent, e] using h⟩
theorem sound_spent (S : Sound X f) (j) : Sound X (spent f j) := ⟨S.store, fun l h => S.salt l (salt_spent h).2, S.later, S.request, S.first⟩
theorem twin_spent (t : Twin c f f') (j) : Twin c (spent f j) (spent f' j) := by
  refine ⟨?_, t.stand, t.made, t.link⟩
  unfold spent; conv_lhs => rw [t.same]

/-! ## A party joins -/
/-- The state after a start that is taken, with the record B. -/
def joined (f : (F.setting C C').Func) (j : p.Party) (rid : F.Dg) (B : (F.setting C C').Record) : (F.setting C C').Func :=
  { (spent f j).note rid { B with priv := update B.priv j (some ()) } with stand := put f.stand j (f.count j) (.joined rid) }
variable {j : p.Party} {rid : F.Dg} {B : (F.setting C C').Record}
theorem joined_records (rid') : (joined f j rid B).records rid' = if rid' = rid then some { B with priv := update B.priv j (some ()) } else f.records rid' :=
  note_records ..
theorem joined_stand (l m) : (joined f j rid B).stand l m = if l = j ∧ m = f.count j then .joined rid else f.stand l m := put_apply (G := F.setting C C') ..
theorem keeps_joined (h : ∀ D, f.records rid = some D → D = B) : Keeps f (joined f j rid B) := by
  refine ⟨rfl, rfl, rfl, fun rid' D e => ?_⟩
  rw [joined_records]; split_ifs with q
  · subst q; obtain rfl := h D e; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨D, e, rfl, rfl, rfl⟩
theorem sound_joined (S : Sound X f) (hj : (f.salt j).isSome) (b : (∀ y, B.own y = none) ∧
    (∃ t o, B.x = .inr t ∧ X.request t = some o ∧ B.req.prog = o.program (X.layout o)) ∧ (B.first ≠ none → F.depth ≤ B.stage)) : Sound X (joined f j rid B) := by
  refine ⟨S.store, fun l h => ?_, fun l m h => ?_, fun rid' D e => ?_, fun rid' D e => ?_⟩
  · obtain ⟨q, h⟩ := salt_spent h
    exact ⟨(S.salt l h).1, (S.salt l h).2.1, by rw [joined_stand, if_neg fun e => q e.1]; exact (S.salt l h).2.2⟩
  · rw [joined_stand, if_neg fun e => by obtain ⟨rfl, rfl⟩ := e; exact lt_irrefl _ h]; exact S.later l m h
  · rw [joined_records] at e; split_ifs at e
    · cases e; exact ⟨(S.salt j hj).2.1, b.1, b.2.1⟩
    · exact S.request rid' D e
  · rw [joined_records] at e; split_ifs at e
    · cases e; exact b.2.2
    · exact S.first rid' D e
theorem result_priv (v t rid j d got y) : Record.result { B with priv := v } t () rid j d got y = B.result t () rid j d got y := by
  have e : Record.privs { B with priv := v } () = B.privs () := funext fun _ => rfl
  simp only [Record.result, Record.run, Record.hand, e]
theorem bound_joined (idle : f.stand j (f.count j) = .idle) (h : ∀ D, f.records rid = some D → D = B) {l m rid'} (b : Bound f l m rid') :
    Bound (joined f j rid B) l m rid' := by
  have q : ¬ (l = j ∧ m = f.count j) := by
    rintro ⟨rfl, rfl⟩
    rcases b with b | ⟨_, b⟩ | b | ⟨_, _, _, _, b, -⟩ <;> cases idle.symm.trans b
  unfold Bound
  rw [joined_stand, if_neg q]
  refine b.imp_right (.imp_right (.imp_right fun ⟨out, D, y, got, a₁, a₂, a₃, a₄⟩ => ?_))
  by_cases e : rid' = rid
  · subst e; obtain rfl := h D a₂
    exact ⟨out, _, y, got, a₁, (joined_records _).trans (if_pos rfl), a₃, a₄.trans (result_priv ..).symm⟩
  · exact ⟨out, D, y, got, a₁, (joined_records _).trans ((if_neg e).trans a₂), a₃, a₄⟩
theorem streams_congr (k : f₁.known = f.known) (h : f₁.hid rid = f.hid rid) (P) : f₁.streams P rid = f.streams P rid := by
  unfold Func.streams
  rw [k, h]
  cases f.known
  · simp only [Option.getD_none, h]
  · rfl
theorem streams_eq (k : f.known.isSome) (P) : f.streams P rid = pick (G := F.setting C C') (f.hid rid) (knownAt f P rid) := by
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 k
  simp only [Func.streams, knownAt, e, Option.getD_some, Option.map_some]
/-- The copy after the start, with the hidden streams h. -/
theorem twin_joined (t : Twin c f f') (h : F.Dg → F.Sources × F.Values) (off : ∀ rid', rid' ≠ rid → h rid' = f'.hid rid')
    (link : let P := B.req.prog
      ∃ b, c rid = some (withRounds (knownAt f P rid) 0, P.preparers, b) ∧ (B.spoiled → b = true) ∧ (B.first ≠ none → b = false) ∧
      (b = true → f.hid rid = h rid) ∧ ∀ y, Shows y → shown (f.streams P rid) 0 y = shown (Func.streams { f' with hid := h } P rid) 0 y) :
    Twin c (joined f j rid B) { joined f' j rid B with hid := h } := by
  have ct : f'.count = f.count := by rw [t.same]
  refine ⟨?_, fun l m => ?_, t.made, fun rid' D e => ?_⟩
  · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, f' = { f with hid := a, stand := b, made := d } := ⟨_, _, _, t.same⟩
    rfl
  · show StandRel _ ((joined f' j rid B).stand l m)
    rw [joined_stand, joined_stand, ct]; split_ifs
    exacts [rfl, t.stand l m]
  · rw [joined_records] at e; split_ifs at e with q
    · cases e; subst q; exact link
    · obtain ⟨b, a₁, a₂, a₃, a₄, a₅⟩ := t.link rid' D e
      have kn : Func.streams { joined f' j rid B with hid := h } D.req.prog rid' = f'.streams D.req.prog rid' :=
        streams_congr (f := f') (f₁ := { joined f' j rid B with hid := h }) rfl (off _ q) _
      exact ⟨b, a₁, a₂, a₃, fun e => (a₄ e).trans (off _ q).symm, fun y hy => (a₅ y hy).trans (by rw [kn])⟩

end RobustTables.Batch.Over.Touching
