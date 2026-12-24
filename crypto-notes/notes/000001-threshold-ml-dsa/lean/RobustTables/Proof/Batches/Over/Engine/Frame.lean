import RobustTables.Proof.Batches.Over.Basic

/-! # Quiet moves of the functionality -/
noncomputable section
namespace RobustTables.Batch.Over.Engine
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : Rules F C C'} {c : Guess F}
  {f f₁ f₂ : (F.setting C C').Func} {rid : F.Dg} {B B₁ : (F.setting C C').Record}

theorem put_apply {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  by_cases e : j = i
  · subst e; simp [Setting.put, update_apply]
  · simp [Setting.put, e]
theorem put_self {β : Type} (s : p.Party → ℕ → β) (i n b) : put (G := F.setting C C') s i n b i n = b := by
  rw [put_apply (G := F.setting C C'), if_pos ⟨rfl, rfl⟩]
theorem note_records (rid B₁ rid') : (f.note rid B₁).records rid' = if rid' = rid then some B₁ else f.records rid' := by
  simp only [Func.note, update_apply]

/-- The record keeps its request, and all that its results read once a first pass stands. -/
structure Keep (B B₁ : (F.setting C C').Record) : Prop where
  (x : B₁.x = B.x) (req : B₁.req = B.req) (car : B₁.car = B.car) (las : B₁.las = B.las)
  own : (∀ y, B.own y = none) → ∀ y, B₁.own y = none
  done : ∀ z, B.first = some z → B₁.first = some z ∧ B₁.named = B.named ∧ B₁.stage = B.stage
  depth : B₁.first ≠ none → B.first ≠ none ∨ (F.depth ≤ B₁.stage ∧ ¬ B₁.spoiled)
theorem Keep.refl (B : (F.setting C C').Record) : Keep B B := ⟨rfl, rfl, rfl, rfl, id, fun _ h => ⟨h, rfl, rfl⟩, .inl⟩
theorem Keep.result (k : Keep B B₁) {z} (h : B.first = some z) (t rid j d got y) :
    B₁.result t () rid j d got y = B.result t () rid j d got y := by
  obtain ⟨-, a, b⟩ := k.done z h
  have e : B₁.privs () = B.privs () := funext fun _ => rfl
  simp only [Record.result, Record.run, Record.hand, k.req, k.car, k.las, e, a, b]
theorem keep_all (f : (F.setting C C').Func) (rid) : Option.Rel Keep (f.records rid) (f.records rid) := by
  cases f.records rid with
  | none => exact .none
  | some B => exact .some (.refl B)
theorem keep_note (e : f.records rid = some B) (k : Keep B B₁) (rid') : Option.Rel Keep (f.records rid') ((f.note rid B₁).records rid') := by
  rw [note_records]; split_ifs with c
  · rw [c, e]; exact .some k
  · exact keep_all f rid'

/-- A run that was under way on a name ends, goes on or passes. -/
def Turns (f f₁ : (F.setting C C').Func) (j : p.Party) (m : ℕ) : Prop := ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
  (f₁.stand j m = .over ∨ (∃ r, f₁.stand j m = .going rid r) ∨ ∃ B out y got, f₁.records rid = some B ∧ f₁.stand j m = .passed out ∧
    B.first = some (out.digest, y) ∧ out = B.result (f.streams B.req.prog rid) () rid j out.digest got y)
/-- A quiet move. -/
structure Move (f f₁ : (F.setting C C').Func) : Prop where
  (hid : f₁.hid = f.hid) (known : f₁.known = f.known) (store : f₁.store = f.store) (count : f₁.count = f.count) (salt : f₁.salt = f.salt)
  records : ∀ rid, Option.Rel Keep (f.records rid) (f₁.records rid)
  stand : ∀ j m, f₁.stand j m = f.stand j m ∨ Turns f f₁ j m
theorem Move.refl (f : (F.setting C C').Func) : Move f f := ⟨rfl, rfl, rfl, rfl, rfl, keep_all f, fun _ _ => .inl rfl⟩
namespace Move
variable (M : Move f f₁)
include M
theorem streams (P rid) : f₁.streams P rid = f.streams P rid := by simp only [Func.streams, M.hid, M.known]
theorem knownAt (P rid) : knownAt f₁ P rid = knownAt f P rid := by simp only [Over.knownAt, M.known]
theorem up (h : f.records rid = some B) : ∃ B₁, f₁.records rid = some B₁ ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f₁.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem down (h : f₁.records rid = some B₁) : ∃ B, f.records rid = some B ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem idle {j m} : f₁.stand j m = .idle ↔ f.stand j m = .idle := by
  rcases M.stand j m with e | ⟨rid, a, b⟩
  · rw [e]
  · rcases a with a | ⟨_, a⟩ <;> rcases b with b | ⟨_, b⟩ | ⟨_, _, _, _, -, b, -⟩ <;> simp [a, b]
theorem sound (S : Sound X f) : Sound X f₁ where
  store := M.store.trans S.store
  salt j h := by
    rw [M.salt] at h; rw [M.known, M.count, M.idle]; exact S.salt j h
  later j m h := M.idle.2 (S.later j m (M.count ▸ h))
  request rid B₁ e := by
    obtain ⟨B, e', k⟩ := M.down e
    obtain ⟨a, own, t, o, b, d, q⟩ := S.request rid B e'
    exact ⟨M.known ▸ a, k.own own, t, o, k.x.trans b, d, k.req ▸ q⟩
  first rid B₁ e h := by
    obtain ⟨B, e', k⟩ := M.down e
    refine (k.depth h).elim (fun u => ?_) (·.1)
    obtain ⟨z, v⟩ := Option.ne_none_iff_exists'.1 u
    exact (k.done z v).2.2 ▸ S.first rid B e' u
theorem grows : Grows f f₁ where
  hid := M.hid
  known := M.known
  count := M.count
  fresh rid e := by
    rcases u : f₁.records rid with _ | B₁
    · rfl
    · obtain ⟨B, e', -⟩ := M.down u
      cases e.symm.trans e'
  records rid B e := by
    obtain ⟨B₁, e', k⟩ := M.up e
    refine ⟨B₁, e', k.x, k.req, fun u => ?_⟩
    obtain ⟨z, v⟩ := Option.ne_none_iff_exists'.1 u
    exact (k.done z v).1.trans v.symm
  bound j m rid z := by
    rcases M.stand j m with u | ⟨rid', u, v⟩
    · unfold Bound
      rw [u]
      refine z.imp_right (Or.imp_right (Or.imp_right fun ⟨out, B, y, got, z₁, e, z₂, z₃⟩ => ?_))
      obtain ⟨B₁, e', k⟩ := M.up e
      exact ⟨out, B₁, y, got, z₁, e', (k.done _ z₂).1, by rw [M.streams, k.result z₂, k.req]; exact z₃⟩
    · obtain rfl : rid' = rid := by
        rcases u with u | ⟨_, u⟩ <;> rcases z with z | ⟨_, z⟩ | z | ⟨_, _, _, _, z, -⟩ <;> cases u.symm.trans z <;> rfl
      rcases v with v | v | ⟨D, out, y, got, v₁, v₂, v₃, v₄⟩
      · exact .inr (.inr (.inl v))
      · exact .inr (.inl v)
      · exact .inr (.inr (.inr ⟨out, D, y, got, v₂, v₁, v₃, by rw [M.streams]; exact v₄⟩))
end Move
theorem _root_.RobustTables.Batch.Over.Grows.trans (a : Grows f f₁) (b : Grows f₁ f₂) : Grows f f₂ where
  hid := b.hid.trans a.hid
  known := b.known.trans a.known
  count := b.count.trans a.count
  fresh rid e := b.fresh rid (a.fresh rid e)
  records rid B e := by
    obtain ⟨B₁, e₁, x, q, u⟩ := a.records rid B e
    obtain ⟨B₂, e₂, x', q', u'⟩ := b.records rid B₁ e₁
    exact ⟨B₂, e₂, x'.trans x, q'.trans q, fun v => (u' (by rw [u v]; exact v)).trans (u v)⟩
  bound j m rid z := b.bound j m rid (a.bound j m rid z)

/-- The state with other hidden streams and other results. -/
def alt (f : (F.setting C C').Func) (h : F.Dg → F.Sources × F.Values) (st : p.Party → ℕ → (F.setting C C').Stand)
    (md : F.Dg → Option ((s : Sort' p) → F.Made s → Option (Option (F.setting C C').Address × (F.kind s).P))) : (F.setting C C').Func :=
  { f with hid := h, stand := st, made := md }
variable (X c) in
/-- What holds after a call, unless the guess has failed. -/
def After (f a b : (F.setting C C').Func) : Prop := Sound X a ∧ Twin c a b ∧ Grows f a
theorem after {h st md st₁ md₁} (S : Sound X f) (T : Twin c f (alt f h st md)) (M : Move f f₁) (stand : ∀ j m, StandRel (f₁.stand j m) (st₁ j m))
    (made : ∀ d, (f₁.made d).isSome = (md₁ d).isSome) : Dead c f₁ ∨ After X c f f₁ (alt f₁ h st₁ md₁) := by
  refine or_iff_not_imp_left.2 fun live => ⟨M.sound S, ⟨rfl, stand, made, fun rid B₁ e => ?_⟩, M.grows⟩
  obtain ⟨B, e', k⟩ := M.down e
  obtain ⟨b, a, -, first, hid, sh⟩ := T.link rid B e'
  have a' : c rid = some (withRounds (knownAt f₁ B₁.req.prog rid) 0, B₁.req.prog.preparers, b) := by rw [M.knownAt, k.req]; exact a
  have n : ¬ ((B₁.spoiled ∧ b = false) ∨ (B₁.first ≠ none ∧ ¬ B₁.spoiled ∧ b = true)) := fun u =>
    live ⟨((M.sound S).request rid B₁ e).1, rid, B₁, e, fun b' v => by cases a'.symm.trans v; exact u⟩
  refine ⟨b, a', fun u => ?_, fun u => ?_, fun u => M.hid ▸ hid u, fun y hy => ?_⟩
  · cases b
    exacts [(n (.inl ⟨u, rfl⟩)).elim, rfl]
  · cases b
    · rfl
    · exact (k.depth u).elim first fun v => (n (.inr ⟨u, v.2, rfl⟩)).elim
  · have : (alt f₁ h st₁ md₁).streams B₁.req.prog rid = (alt f h st md).streams B.req.prog rid := by
      simp only [Func.streams, alt, M.known, k.req]
    rw [M.streams, this, k.req]; exact sh y hy
theorem stand_put {st st' : p.Party → ℕ → (F.setting C C').Stand} (t : ∀ j m, StandRel (st j m) (st' j m)) {i n a a'} (h : StandRel a a') (j m) :
    StandRel (put (G := F.setting C C') st i n a j m) (put (G := F.setting C C') st' i n a' j m) := by
  rw [put_apply (G := F.setting C C'), put_apply (G := F.setting C C')]; split_ifs
  exacts [h, t j m]
theorem turns_put {i n st} (e : f₁.stand = put f.stand i n st) (h : Turns f f₁ i n) (j m) : f₁.stand j m = f.stand j m ∨ Turns f f₁ j m := by
  by_cases c : j = i ∧ m = n
  · exact .inr (c.1 ▸ c.2 ▸ h)
  · exact .inl (by rw [e, put_apply (G := F.setting C C'), if_neg c])
theorem move_stand {i n st} (v) (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) (hs : st = .over ∨ ∃ r, st = .going rid r) :
    Move f { f with stand := put f.stand i n st, went := v } :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_all f, turns_put rfl ⟨rid, h, hs.elim (fun e => .inl ((put_self ..).trans e))
    fun ⟨r, e⟩ => .inr (.inl ⟨r, (put_self ..).trans e⟩)⟩⟩
theorem move_note {D} (e : f.records rid = some B) (k : Keep B D) : Move f (f.note rid D) :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_note e k, fun _ _ => .inl rfl⟩
theorem move_entry (v) : Move f { f with entry := v } := ⟨rfl, rfl, rfl, rfl, rfl, keep_all f, fun _ _ => .inl rfl⟩
theorem move_enter {i n r} (st : f.stand i n = .going rid r) (a : f.records rid = some B) (v w) :
    Move f { f.note rid { B with given := v } with stand := put f.stand i n (.going rid (r + 1)), entry := w } :=
  ⟨rfl, rfl, rfl, rfl, rfl, keep_note a ⟨rfl, rfl, rfl, rfl, id, fun _ h => ⟨h, rfl, rfl⟩, .inl⟩,
    turns_put rfl ⟨rid, .inr ⟨r, st⟩, .inr (.inl ⟨_, put_self ..⟩)⟩⟩

end RobustTables.Batch.Over.Engine
