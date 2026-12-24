import OutsideTables.Proof.Engine.Over.Basic

/-! # Moves of the functionality that leave streams, desks and the vault as they are -/
noncomputable section
namespace OutsideTables.Run.Over.Quiet
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {key : Key}
variable {g : (z : Z F C C') → ZV F C C' z} {s₁ : Pair} {f f₁ : (F.setting C C').Func} {ρ : F.Dg → Option F.Rounds}

theorem put_apply {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  by_cases e : j = i
  · subst e; simp [Setting.put, update_apply]
  · simp [Setting.put, e]
theorem note_records (rid B₁ rid') : (f.note rid B₁).records rid' = if rid' = rid then some B₁ else f.records rid' := by
  simp only [Func.note, update_apply]

/-- The record keeps its request, and all that its results read once a first pass stands. -/
structure Keep (B B₁ : (F.setting C C').Record) : Prop where
  (x : B₁.x = B.x) (req : B₁.req = B.req) (car : B₁.car = B.car) (las : B₁.las = B.las) (priv : B₁.priv = B.priv) (spoiled : B₁.spoiled = B.spoiled)
  own : (∀ y, B.own y = none) → ∀ y, B₁.own y = none
  done : ∀ z, B.first = some z → B₁.first = some z ∧ B₁.named = B.named ∧ B₁.stage = B.stage
  depth : ∀ z, B₁.first = some z → B.first = some z ∨ F.depth ≤ B₁.stage
theorem Keep.refl (B : (F.setting C C').Record) : Keep B B := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ h => ⟨h, rfl, rfl⟩, fun _ => .inl⟩
theorem Keep.result {B B₁ : (F.setting C C').Record} (k : Keep B B₁) {z} (h : B.first = some z) (t rid j d got y) :
    B₁.result t () rid j d got y = B.result t () rid j d got y := by
  obtain ⟨-, a, b⟩ := k.done z h
  have e : B₁.privs () = B.privs () := funext fun _ => rfl
  simp only [Record.result, Record.run, Record.hand, k.req, k.car, k.las, e, a, b]
theorem keep_all (f : (F.setting C C').Func) (rid) : Option.Rel Keep (f.records rid) (f.records rid) := by
  cases f.records rid with
  | none => exact .none
  | some B => exact .some (.refl B)
theorem keep_note {rid B B₁} (e : f.records rid = some B) (k : Keep B B₁) (rid') :
    Option.Rel Keep (f.records rid') ((f.note rid B₁).records rid') := by
  rw [note_records]; split_ifs with c
  · rw [c, e]; exact .some k
  · exact keep_all f rid'

/-- A run that was under way on the name `rid` ends, goes on or passes. -/
def Turns (f f₁ : (F.setting C C').Func) (j : p.Helper) (m : ℕ) : Prop := ∃ rid, (f.stand j m = .joined rid ∨ ∃ r, f.stand j m = .going rid r) ∧
  (f₁.stand j m = .over ∨ (∃ r, f₁.stand j m = .going rid r) ∨ ∃ B out y got, f₁.records rid = some B ∧ f₁.stand j m = .passed out ∧
    B.first = some (out.digest, y) ∧ (B.priv j).isSome ∧ out = B.result (f.streams B.req.prog rid) () rid j out.digest got y)
/-- A quiet move. -/
structure Move (f f₁ : (F.setting C C').Func) : Prop where
  (hid : f₁.hid = f.hid) (known : f₁.known = f.known) (store : f₁.store = f.store) (count : f₁.count = f.count) (salt : f₁.salt = f.salt)
  records : ∀ rid, Option.Rel Keep (f.records rid) (f₁.records rid)
  stand : ∀ j m, f₁.stand j m = f.stand j m ∨ Turns f f₁ j m
namespace Move
variable (M : Move f f₁)
include M
theorem streams (P rid) : f₁.streams P rid = f.streams P rid := by simp only [Func.streams, M.hid, M.known]
theorem under (rid) : Frame.under f₁ rid = Frame.under f rid := by simp only [Frame.under, M.streams, M.hid]
theorem up {rid B} (h : f.records rid = some B) : ∃ B₁, f₁.records rid = some B₁ ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f₁.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem down {rid B₁} (h : f₁.records rid = some B₁) : ∃ B, f.records rid = some B ∧ Keep B B₁ := by
  have := M.records rid
  rw [h] at this
  generalize f.records rid = z at this
  cases this; exact ⟨_, rfl, ‹_›⟩
theorem idle {j m} : f₁.stand j m = .idle ↔ f.stand j m = .idle := by
  rcases M.stand j m with e | ⟨rid, a, b⟩
  · rw [e]
  · rcases a with a | ⟨_, a⟩ <;> rcases b with b | ⟨_, b⟩ | ⟨_, _, _, _, -, b, -⟩ <;> simp [a, b]
theorem sound (S : Sound X s₁ f ρ) : Sound X s₁ f₁ ρ where
  touched rid h := M.known ▸ S.touched rid h
  even P rid := by rw [M.streams, M.under]; exact S.even P rid
  salt j h := by
    rw [M.salt] at h; rw [M.known, M.count, M.store, M.idle]; exact S.salt j h
  later j m h := M.idle.2 (S.later j m (M.count ▸ h))
  request rid B₁ e := by
    obtain ⟨B, e', k⟩ := M.down e
    obtain ⟨t, o, a, b, c, d, fair, own, pr⟩ := S.request rid B e'
    exact ⟨t, o, k.x.trans a, b, k.req ▸ c, k.spoiled ▸ d, fun t l => (congrFun (congrFun k.las _) l).trans (fair t l), k.own own, k.priv ▸ pr⟩
  first rid B₁ d y e h := by
    obtain ⟨B, e', k⟩ := M.down e
    exact (k.depth _ h).elim (fun u => (k.done _ u).2.2 ▸ S.first rid B d y e' u) id
  passed j m out h := by
    rcases M.stand j m with e | ⟨rid, -, b | ⟨_, b⟩ | ⟨B, out', y, got, a, b, c⟩⟩
    · obtain ⟨rid, B, y, got, a, b, c, d⟩ := S.passed j m out (e ▸ h)
      obtain ⟨B₁, a', k⟩ := M.up a
      exact ⟨rid, B₁, y, got, a', (k.done _ b).1, k.priv ▸ c, by rw [M.streams, k.result b, k.req]; exact d⟩
    · cases b.symm.trans h
    · cases b.symm.trans h
    · obtain rfl := Stand.passed.inj (b.symm.trans h)
      exact ⟨rid, B, y, got, a, by rw [M.streams]; exact c⟩
theorem runs {s : F.Home} (h : Runs s f) : Runs s f₁ where
  salts := M.count ▸ h.salts
  fixed := M.known ▸ h.fixed
  key := by rw [M.store, M.salt]; exact h.key
  keyed := h.keyed
  one := h.one
  runs j m rid o e := by
    obtain ⟨a, b, B, c, d, pr, z⟩ := h.runs j m rid o e
    obtain ⟨B₁, c', k⟩ := M.up c
    refine ⟨M.count ▸ a, fun u => b (M.idle.1 u), B₁, c', k.x.trans d, k.priv ▸ pr, ?_⟩
    rcases M.stand j m with u | ⟨rid', u, v⟩
    · rw [u]
      refine z.imp_right (Or.imp_right (Or.imp_right fun ⟨out, y, got, z₁, z₂, z₃⟩ => ⟨out, y, got, z₁, (k.done _ z₂).1, ?_⟩))
      rw [M.streams, k.result z₂, k.req]; exact z₃
    · obtain rfl : rid' = rid := by
        rcases u with u | ⟨_, u⟩ <;> rcases z with z | ⟨_, z⟩ | z | ⟨_, _, _, z, -⟩ <;> cases u.symm.trans z <;> rfl
      rcases v with v | v | ⟨D, out, y, got, v₁, v₂, v₃, -, v₄⟩
      · exact .inr (.inr (.inl v))
      · exact .inr (.inl v)
      · obtain rfl := Option.some.inj (c'.symm.trans v₁)
        exact .inr (.inr (.inr ⟨out, y, got, v₂, v₃, by rw [M.streams]; exact v₄⟩))
end Move

theorem rel_mono {α β : Type} {r r' : α → β → Prop} {a b} (h : Option.Rel r a b) (m : ∀ x y, r x y → r' x y) : Option.Rel r' a b := by
  cases h with
  | none => exact .none
  | some h => exact .some (m _ _ h)
/-- The whole relation after a quiet move on both sides. -/
theorem rel_move {s : F.Home} {c : F.Copy C C'} {W V g₁} (R : Rel X g key (s, f, ρ) (c, W, V)) (M : Move f f₁) (M' : Move c.func g₁)
    (stood : ∀ j k l, (f₁.stood j k l).isSome = (g₁.stood j k l).isSome) (stand : ∀ j m, StandRel (f₁.stand j m) (g₁.stand j m))
    (records : ∀ rid, Option.Rel (fun B B' => B' = { B with las := B'.las }) (f₁.records rid) (g₁.records rid))
    (made : ∀ d, (f₁.made d).isSome = (g₁.made d).isSome) : Rel X g key (s, f₁, ρ) ({ c with func := g₁ }, W, V) where
  rounds := R.rounds
  salts := R.salts
  runs := R.runs
  sound := M.sound R.sound
  copy := M'.sound R.copy
  twin := {
    known := M.known.trans (R.twin.known.trans M'.known.symm), count := M.count.trans (R.twin.count.trans M'.count.symm)
    salt := M.salt.trans (R.twin.salt.trans M'.salt.symm), store := by rw [M.store, M'.store]; exact R.twin.store
    stood, stand, records, made
    link := fun rid h => by rw [M.under, M'.under]; exact R.twin.link rid h }
  noted := M.runs R.noted
  secrets := { R.secrets with values := fun rid a h => by rw [M.under]; exact R.secrets.values rid a h }
  desks := { R.desks with
    named := fun b => rel_mono (R.desks.named b) fun _ _ ⟨u, v, w, rid, _, d, y, e₁, e, z, o⟩ =>
      let ⟨B₁, e', k⟩ := M.up e; ⟨u, v, w, rid, B₁, d, y, e₁, e', (k.done _ z).1, o⟩ }

end OutsideTables.Run.Over.Quiet
