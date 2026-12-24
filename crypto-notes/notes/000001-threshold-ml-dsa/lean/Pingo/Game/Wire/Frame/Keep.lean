import Pingo.Game.Wire.Frame.Change
import Pingo.Game.Wire.Frame.Order

/-! # Pingo: how changes are made and joined, and what they keep of blocks, runs and the real game -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {C : Finset (Party Γ)} {V V' : Touch Γ → Prop} {s s' s'' : Mir Γ} {L L' L'' : Rec Γ}
  {h h' h'' : Ghost Γ} {g : Table Γ}

theorem New.left {x} (n : New s s' x) (e : s'.ledger <:+ s''.ledger) : New s s'' x := ⟨n.1.mono e, n.2⟩
theorem New.right {x} (n : New s' s'' x) (e : s.ledger <:+ s'.ledger) : New s s'' x := ⟨n.1, fun m => n.2 (m.mono e)⟩
theorem grows_trans {a b c P : Prop} (u : (a → b) ∧ (b → a ∨ P)) (v : (b → c) ∧ (c → b ∨ P)) : (a → c) ∧ (c → a ∨ P) :=
  ⟨v.1 ∘ u.1, fun m => (v.2 m).elim u.2 .inr⟩
theorem same_trans {α : Type} {a b c : α} {P : Prop} (u : b = a ∨ P) (v : c = b ∨ P) : c = a ∨ P :=
  u.elim (fun e => v.imp_left (·.trans e)) .inr
theorem once_trans {α : Type} {a b c : Option α} {P : Prop} (u : b = a ∨ a = none ∧ P) (v : c = b ∨ b = none ∧ P) :
    c = a ∨ a = none ∧ P := u.elim (fun e => e ▸ v) .inr
theorem once_some {α : Type} {a b : Option α} {P : Prop} {x} (u : b = a ∨ a = none ∧ P) (e : a = some x) : b = some x :=
  u.elim (·.trans e) fun n => by simp [e] at n
theorem once_new {α : Type} {a b : Option α} {P : Prop} {x} (u : b = a ∨ a = none ∧ P) (e : b = some x) : a = some x ∨ P :=
  u.imp (·.symm.trans e) (·.2)

namespace Change
section
variable (c : Change C V s L h s' L' h')
include c
theorem suffix : s.ledger <:+ s'.ledger := let ⟨l, e, _⟩ := c.ledger; ⟨l, e.symm⟩
theorem legal : Legal C s'.ledger := c.lawful.legal
theorem before : Legal C s.ledger := c.legal.of_suffix c.suffix
theorem has {x} (m : s.ledger.Has x) : s'.ledger.Has x := m.mono c.suffix
theorem mem {e} (m : e ∈ s'.ledger) : e ∈ s.ledger ∨ tries e.1 ∨ V (.call e.1) := by
  obtain ⟨l, q, u⟩ := c.ledger
  rw [q] at m; exact (List.mem_append.1 m).symm.imp_right (u e)
theorem new {x} (n : New s s' x) (t : ¬ tries x := by simp [tries]) : V (.call x) :=
  let ⟨a, m⟩ := n.1; ((c.mem m).resolve_left fun m => n.2 ⟨a, m⟩).resolve_left t
theorem old {x} (m : s'.ledger.Has x) (v : ¬ V (.call x)) (t : ¬ tries x := by simp [tries]) : s.ledger.Has x :=
  by_contra fun n => v (c.new ⟨m, n⟩ t)
theorem mint {z a} (m : L.Has z a) : L'.Has z a := c.record.subset m
theorem gave {p d} (m : L.Gave p d) : L'.Gave p d := c.record.subset m
theorem turned {tr pid Y m} : L.Turned tr pid Y m → L'.Turned tr pid Y m :=
  fun ⟨a, b, d, e, f, u, v, w⟩ => ⟨a, b, d, e, f, c.gave u, c.gave v, c.gave w⟩
end
/-- The record grows. -/
theorem grow (w : Lawful C s.truth.tapes s.ledger) (r : L <:+ L') : Change C V s L h s L' h :=
  { record := r, ledger := ⟨[], rfl, by simp⟩, lawful := w, foul := id, tapes := rfl, fair := rfl, table := fun _ _ => id
    started := fun _ _ _ => ⟨id, .inl⟩, passed := fun _ _ _ => .inl rfl, late := fun _ => ⟨id, .inl⟩, live := fun _ => .inl rfl
    listed := fun _ => ⟨id, .inl⟩, entered := fun _ => ⟨id, .inl⟩, viewed := fun _ => ⟨id, .inl⟩, bound := fun _ _ => ⟨id, .inl⟩
    replied := fun _ _ => ⟨id, .inl⟩, opened := fun _ _ => ⟨id, .inl⟩, gated := fun _ _ _ => ⟨id, .inl⟩
    leaf := fun _ _ _ _ => .inl rfl, cm := fun _ _ _ => .inl rfl, padded := fun _ _ _ _ => .inl rfl, pool := fun _ _ => .inl rfl
    approved := fun _ _ => .inl rfl, begun := fun _ _ => ⟨id, .inl⟩, named := fun _ _ _ _ e _ _ => e
    att := fun _ _ _ _ => .inl rfl, salt := fun _ _ _ _ a e => ⟨a, e, rfl, rfl, .inl rfl⟩
    made := fun _ _ _ _ e => ⟨fun n => (n e).elim, fun n => (n.2 n.1).elim⟩, sd := fun _ _ _ => .inl rfl
    pad := fun _ _ _ _ => .inl rfl, cover := fun _ _ _ => .inl rfl, lock := fun _ _ => .inl rfl, pick := fun _ _ => .inl rfl
    msgs := fun _ => .inl, owner := fun _ _ => .inl rfl, held := fun _ _ => .inl rfl, ready := fun _ _ => .inl rfl }
theorem trans (c : Change C V s L h s' L' h') (c' : Change C V s' L' h' s'' L'' h'') : Change C V s L h s'' L'' h'' :=
  have e := c.suffix; have e' := c'.suffix
  { record := c.record.trans c'.record
    ledger := let ⟨l, q, u⟩ := c.ledger; let ⟨l', q', u'⟩ := c'.ledger
      ⟨l' ++ l, by rw [q', q, List.append_assoc], fun x m => (List.mem_append.1 m).elim (u' x) (u x)⟩
    lawful := c'.lawful, foul := c.foul ∘ c'.foul, tapes := c'.tapes.trans c.tapes, fair := c'.fair.trans c.fair
    table := fun z a m => c'.table z a (c.table z a m)
    started := fun _ _ _ => grows_trans (c.started ..) (c'.started ..), passed := fun _ _ _ => same_trans (c.passed ..) (c'.passed ..)
    late := fun _ => grows_trans (c.late _) (c'.late _), live := fun _ => once_trans (c.live _) (c'.live _)
    listed := fun _ => grows_trans (c.listed _) (c'.listed _), entered := fun _ => grows_trans (c.entered _) (c'.entered _)
    viewed := fun _ => grows_trans (c.viewed _) (c'.viewed _), bound := fun _ _ => grows_trans (c.bound ..) (c'.bound ..)
    replied := fun _ _ => grows_trans (c.replied ..) (c'.replied ..), opened := fun _ _ => grows_trans (c.opened ..) (c'.opened ..)
    gated := fun _ _ _ => grows_trans (c.gated ..) (c'.gated ..), leaf := fun _ _ _ _ => same_trans (c.leaf ..) (c'.leaf ..)
    cm := fun _ _ _ => same_trans (c.cm ..) (c'.cm ..), padded := fun _ _ _ _ => same_trans (c.padded ..) (c'.padded ..)
    pool := fun _ _ => same_trans (c.pool ..) (c'.pool ..), approved := fun _ _ => once_trans (c.approved ..) (c'.approved ..)
    begun := fun _ _ => grows_trans (c.begun ..) (c'.begun ..)
    named := fun i n r x q u m => c.named i n r x (c'.named i n r x q u (c.record.subset m)) u m
    att := fun pid b k j => same_trans
      ((c.att pid b k j).imp_right <| Or.imp (·.left e') <| Or.imp (·.imp fun _ n => n.left e') (·.imp fun _ n => n.left e'))
      ((c'.att pid b k j).imp_right <| Or.imp (·.right e) <| Or.imp (·.imp fun _ n => n.right e) (·.imp fun _ n => n.right e))
    salt := fun pid b k j a m =>
      let ⟨a', m', u, v, w⟩ := c.salt pid b k j a m; let ⟨a'', m'', u', v', w'⟩ := c'.salt pid b k j a' m'
      ⟨a'', m'', u'.trans u, v'.trans v, same_trans (w.imp_right (·.imp fun _ n => n.left e')) (w'.imp_right (·.imp fun _ n => n.right e))⟩
    made := fun pid b k j q => by
      rcases u : s'.truth.att pid b k j with _ | a
      · have n : ¬ New s s' (.leaf pid b k j) := fun n => (c.made pid b k j q).2 n u
        exact (c'.made pid b k j u).trans ⟨(·.right e), fun m => ⟨m.1, fun m' => n ⟨m', m.2⟩⟩⟩
      · obtain ⟨a', m, -⟩ := c'.salt pid b k j a u
        exact iff_of_true (by simp [Option.mem_def.1 m]) (((c.made pid b k j q).1 (by simp [u])).left e')
    sd := fun _ _ _ => same_trans ((c.sd ..).imp_right (·.left e')) ((c'.sd ..).imp_right (·.right e))
    pad := fun _ _ _ _ => same_trans ((c.pad ..).imp_right (·.imp fun _ n => n.left e')) ((c'.pad ..).imp_right (·.imp fun _ n => n.right e))
    cover := fun _ _ _ => once_trans (c.cover ..) (c'.cover ..)
    lock := fun _ _ => same_trans ((c.lock ..).imp_right (·.left e')) ((c'.lock ..).imp_right (·.right e))
    pick := fun _ _ => same_trans
      ((c.pick ..).imp_right fun ⟨ct, j, z, Y, n, q⟩ => ⟨ct, j, z, Y, n.left e', c'.legal.place_later e' q⟩)
      ((c'.pick ..).imp_right fun ⟨ct, j, z, Y, n, q⟩ => ⟨ct, j, z, Y, n.right e, q⟩)
    msgs := fun m u => (c'.msgs m u).elim (fun u => (c.msgs m u).imp_right fun ⟨ct, j, x, n⟩ => ⟨ct, j, x, n.left e'⟩)
      fun ⟨ct, j, x, n⟩ => .inr ⟨ct, j, x, n.right e⟩
    owner := fun _ _ => once_trans (c.owner ..) (c'.owner ..), held := fun _ _ => once_trans (c.held ..) (c'.held ..)
    ready := fun _ _ => once_trans (c.ready ..) (c'.ready ..) }
theorem mono (c : Change C V s L h s' L' h') (e : ∀ t, V t → V' t) : Change C V' s L h s' L' h' :=
  { c with
    ledger := let ⟨l, q, u⟩ := c.ledger; ⟨l, q, fun x m => (u x m).imp_right (e _)⟩
    started := fun _ _ _ => (c.started ..).imp_right fun u m => (u m).imp_right (e _)
    passed := fun _ _ _ => (c.passed ..).imp_right (e _)
    late := fun _ => (c.late _).imp_right fun u m => (u m).imp_right (e _)
    live := fun _ => (c.live _).imp_right (·.imp_right (e _))
    listed := fun _ => (c.listed _).imp_right fun u m => (u m).imp_right (·.imp fun _ => e _)
    entered := fun _ => (c.entered _).imp_right fun u m => (u m).imp_right (·.imp fun _ v => v.imp fun _ => e _)
    viewed := fun _ => (c.viewed _).imp_right fun u m => (u m).imp_right (·.imp fun _ => e _)
    bound := fun _ _ => (c.bound ..).imp_right fun u m => (u m).imp_right (e _)
    replied := fun _ _ => (c.replied ..).imp_right fun u m => (u m).imp_right (·.imp fun _ => e _)
    opened := fun _ _ => (c.opened ..).imp_right fun u m => (u m).imp_right (·.imp fun _ => e _)
    gated := fun _ _ _ => (c.gated ..).imp_right fun u m => (u m).imp_right (e _)
    leaf := fun _ _ _ _ => (c.leaf ..).imp_right (e _), cm := fun _ _ _ => (c.cm ..).imp_right (e _)
    padded := fun _ _ _ _ => (c.padded ..).imp_right (·.imp fun _ => e _)
    pool := fun _ _ => (c.pool ..).imp_right (e _), approved := fun _ _ => (c.approved ..).imp_right (·.imp_right (e _))
    begun := fun _ _ => (c.begun ..).imp_right fun u m => (u m).imp_right (e _)
    cover := fun _ _ _ => (c.cover ..).imp_right (·.imp_right (Or.imp (e _) (·.imp fun _ => e _)))
    owner := fun _ _ => (c.owner ..).imp_right (·.imp_right (e _)), held := fun _ _ => (c.held ..).imp_right (·.imp_right (e _))
    ready := fun _ _ => (c.ready ..).imp_right (·.imp_right (e _)) }
/-- Calls of oracles, guesses and reads. -/
theorem quiet (q : Quiet C s L s' L') (w : Lawful C s.truth.tapes s.ledger) : Change C V s L h s' L' h := by
  obtain ⟨B, l', f, t⟩ := s'
  obtain ⟨r, tb, bk, ⟨l, rfl, u⟩, rd, fl, tr⟩ := q
  dsimp only at *
  rw [bk, tr]
  exact { grow (V := V) (h := h) w r with
    ledger := ⟨l, rfl, fun e m => .inl (u e m)⟩, lawful := w.tried u rd, foul := fun x => fl ▸ x, table := tb
    att := fun _ _ _ _ => .inl rfl, salt := fun _ _ _ _ a e => ⟨a, e, rfl, rfl, .inl rfl⟩
    made := fun _ _ _ _ e => ⟨fun n => (n e).elim, fun ⟨⟨a, m⟩, n⟩ =>
      ((List.mem_append.1 m).elim (fun m => u _ m) fun m => n ⟨a, m⟩).elim⟩
    sd := fun _ _ _ => .inl rfl, pad := fun _ _ _ _ => .inl rfl, lock := fun _ _ => .inl rfl, pick := fun _ _ => .inl rfl
    msgs := fun _ => .inl }
/-- An allowed call of the inner game. -/
theorem push {x : Inner Γ} {t : Truth Γ} {pick} (a : x.Ans) (w : Lawful C s.truth.tapes s.ledger)
    (ok : s.ledger.Allows C s.truth.tapes pick x) (alt : Alters s.ledger x s.truth t) (v : tries x ∨ V (.call x)) (r : L <:+ L') :
    Change C V s L h { s with ledger := ⟨x, a⟩ :: s.ledger, truth := t } L' h := by
  have n {y} (e : x = y) (o : y.Once) : New s { s with ledger := ⟨x, a⟩ :: s.ledger, truth := t } y := by
    subst e; exact ⟨⟨a, List.mem_cons_self⟩, ok.fresh w.legal o⟩
  exact { grow (V := V) (h := h) w r with
    ledger := ⟨[⟨x, a⟩], rfl, by simpa using v⟩, lawful := alt.tapes ▸ w.cons a ok, tapes := alt.tapes, fair := alt.fair
    att := fun pid b k j => (alt.att pid b k j).imp_right <| Or.imp (fun e => n e trivial) fun ⟨_, _, _, _, _, _, u⟩ =>
      u.imp (·.imp fun _ e => n e trivial) (·.1.imp fun _ e => n e trivial)
    salt := fun pid b k j y m => by
      rcases alt.att pid b k j with e | e | ⟨y, y', e, e', u, u', z⟩
      · exact ⟨y, e.trans m, rfl, rfl, .inl rfl⟩
      · simp [(alt.made pid b k j e).1] at m
      · cases e.symm.trans m
        exact ⟨y', e', u, u', z.symm.imp (·.2) (·.imp fun _ e => n e trivial)⟩
    made := fun pid b k j q => ⟨fun m => by
        rcases alt.att pid b k j with e | e | ⟨y, y', e, -⟩
        exacts [(m (e.trans q)).elim, n e trivial, by simp [q] at e],
      fun m => (alt.made pid b k j ((has_cons.1 m.1).resolve_right m.2).symm).2⟩
    sd := fun _ _ _ => (alt.sd ..).imp_right fun e => n e trivial
    pad := fun _ _ _ _ => (alt.pad ..).imp_right (·.imp fun _ e => n e trivial)
    cover := fun _ _ _ => (alt.cover ..).imp_right (·.imp_right (Or.imp (fun e => by subst e; exact v.resolve_left id)
      (·.imp fun _ e => by subst e; exact v.resolve_left id)))
    lock := fun _ _ => (alt.lock ..).imp_right fun e => n e trivial
    pick := fun _ _ => (alt.pick ..).imp_right fun ⟨ct, j, z, Y, e, q⟩ => ⟨ct, j, z, Y, n e trivial, ok.place q⟩
    msgs := fun m u => (alt.msgs m u).imp_right fun ⟨ct, j, y, e⟩ => ⟨ct, j, y, n e trivial⟩ }
/-- A change of the book alone. The premises hold by `simp` or by their defaults for entries that stay. -/
theorem book {B : Book Γ} (w : Lawful C s.truth.tapes s.ledger)
    (table : ∀ z a, s.book.table z = some a → B.table z = some a := by exact fun _ _ e => e)
    (started : ∀ pid Y i, (s.book.started pid Y i → B.started pid Y i) ∧
      (B.started pid Y i → s.book.started pid Y i ∨ V (.start pid Y i)) := by exact fun _ _ _ => ⟨id, .inl⟩)
    (passed : ∀ pid Y i, B.passed pid Y i = s.book.passed pid Y i ∨ V (.pass pid Y i) := by exact fun _ _ _ => .inl rfl)
    (late : ∀ pid, (s.book.late pid → B.late pid) ∧ (B.late pid → s.book.late pid ∨ V (.late pid)) := by exact fun _ => ⟨id, .inl⟩)
    (live : ∀ pid, B.live pid = s.book.live pid ∨ s.book.live pid = none ∧ V (.live pid) := by exact fun _ => .inl rfl)
    (listed : ∀ c, (s.book.listed c → B.listed c) ∧ (B.listed c → s.book.listed c ∨ ∃ pid, V (.call (.list c pid))) :=
      by exact fun _ => ⟨id, .inl⟩)
    (entered : ∀ c, (s.book.entered c → B.entered c) ∧ (B.entered c → s.book.entered c ∨ ∃ pid b, V (.call (.content c pid b))) :=
      by exact fun _ => ⟨id, .inl⟩)
    (viewed : ∀ c, (s.book.viewed c → B.viewed c) ∧ (B.viewed c → s.book.viewed c ∨ ∃ x, V (.call (.view c x))) :=
      by exact fun _ => ⟨id, .inl⟩)
    (bound : ∀ c j, (s.book.bound c j → B.bound c j) ∧ (B.bound c j → s.book.bound c j ∨ V (.call (.bind c j))) :=
      by exact fun _ _ => ⟨id, .inl⟩)
    (replied : ∀ c j, (s.book.replied c j → B.replied c j) ∧
      (B.replied c j → s.book.replied c j ∨ ∃ x, V (.call (.reply c j x))) := by exact fun _ _ => ⟨id, .inl⟩)
    (opened : ∀ c j, (s.book.opened c j → B.opened c j) ∧
      (B.opened c j → s.book.opened c j ∨ ∃ x, V (.call (.opens c j x))) := by exact fun _ _ => ⟨id, .inl⟩)
    (gated : ∀ c j i, (s.book.gated c j i → B.gated c j i) ∧
      (B.gated c j i → s.book.gated c j i ∨ V (.call (.gate c j i))) := by exact fun _ _ _ => ⟨id, .inl⟩)
    (leaf : ∀ pid b k j, B.leaf pid b k j = s.book.leaf pid b k j ∨ V (.call (.leaf pid b k j)) := by exact fun _ _ _ _ => .inl rfl)
    (cm : ∀ pid b j, B.cm pid b j = s.book.cm pid b j ∨ V (.call (.commit pid b j)) := by exact fun _ _ _ => .inl rfl)
    (padded : ∀ pid b j k, B.padded pid b j k = s.book.padded pid b j k ∨ ∃ w, V (.call (.cells pid b k j w)) :=
      by exact fun _ _ _ _ => .inl rfl)
    (pool : ∀ i n, (B.desk i).pool n = (s.book.desk i).pool n ∨ V (.desk i n) := by exact fun _ _ => .inl rfl)
    (approved : ∀ i n, (B.desk i).approved n = (s.book.desk i).approved n ∨ (s.book.desk i).approved n = none ∧ V (.desk i n) :=
      by exact fun _ _ => .inl rfl)
    (begun : ∀ i n, (s.book.begun i n → B.begun i n) ∧ (B.begun i n → s.book.begun i n ∨ V (.desk i n)) :=
      by exact fun _ _ => ⟨id, .inl⟩)
    (named : ∀ i n r x, (B.desk i).pool n = some r → r.stage = .named x → ⟨.bytes, x⟩ ∈ L → (s.book.desk i).pool n = some r :=
      by exact fun _ _ _ _ e _ _ => e) :
    Change C V s L h { s with book := B } L h :=
  { grow (V := V) (h := h) w (List.suffix_rfl (l := L)) with
    table, started, passed, late, live, listed, entered, viewed, bound, replied, opened, gated, leaf, cm, padded, pool, approved,
    begun, named }
/-- A change of the ghost alone. -/
theorem ghost (w : Lawful C s.truth.tapes s.ledger)
    (owner : ∀ pid j, h'.owner pid j = h.owner pid j ∨ h.owner pid j = none ∧ V (.owner pid j) := by exact fun _ _ => .inl rfl)
    (held : ∀ pid j, h'.held pid j = h.held pid j ∨ h.held pid j = none ∧ V (.held pid j) := by exact fun _ _ => .inl rfl)
    (ready : ∀ pid j, h'.ready pid j = h.ready pid j ∨ h.ready pid j = none ∧ V (.ready pid j) := by exact fun _ _ => .inl rfl) :
    Change C V s L h s L h' :=
  { grow (V := V) (h := h) w (List.suffix_rfl (l := L)) with owner, held, ready }
/-- The last change of a step on a message: the run takes its new stage. -/
theorem restage (w : Lawful C s.truth.tapes s.ledger) (i : Party Γ) (n : ℕ) (Y : Layout Γ) (j : Place Γ) (u : Stage Γ) (P : Prop)
    (v : V (.desk i n)) (hu : ∀ x, u = .named x → ⟨.bytes, x⟩ ∈ L → (s.book.desk i).pool n = some ⟨Y, j, u⟩) :
    Change C V s L h { s with book := { s.book with
      desk := update s.book.desk i ((s.book.desk i).after n Y j u), begun := fun l m => s.book.begun l m ∨ P ∧ (l, m) = (i, n) } } L h := by
  refine book w (pool := fun i' n' => ?_) (approved := fun i' n' => .inl ?_)
    (begun := fun i' n' => ⟨.inl, Or.imp_right fun e => by cases e.2; exact v⟩) (named := fun i' n' r x e q m => ?_)
  · by_cases e : i' = i
    · subst e; by_cases e : n' = n
      · exact .inr (e ▸ v)
      · simp [Desk.after, e]
    · simp [e]
  · by_cases e : i' = i
    · subst e; simp [Desk.after]
    · simp [e]
  · by_cases e₁ : i' = i
    · subst e₁; by_cases e₂ : n' = n
      · subst e₂; simp only [update_self, Desk.after, Option.some.injEq] at e; subst e; exact hu x q m
      · simpa [Desk.after, e₂] using e
    · simpa [e₁] using e
end Change

/-! ## Blocks -/
section Blocks
variable {Y : Layout Γ} {j : Place Γ} {pid tr ct : Dig} {b : Serial}
theorem Unbound.frame (u : Unbound s Y j pid b) (c : Change C V s L h s' L' h')
    (off : ∀ ct, V (.call (.bind ct j)) → s'.ledger.place ct ≠ some (pid, b, Y) := by simp) : Unbound s' Y j pid b := fun ct e m => by
  by_cases o : s.ledger.Has (.bind ct j)
  · exact u ct ((place_now c.legal c.suffix (bind_place c.before o)).symm.trans e) o
  · exact off ct (c.new ⟨m, o⟩) e
theorem Leaves.frame {x} (u : Leaves s Y j pid b x) (c : Change C V s L h s' L' h')
    (off : ∀ k < Y.size, ¬ V (.call (.leaf pid b k j)) := by simp) : Leaves s' Y j pid b x :=
  ⟨u.1, fun k hk => ⟨c.has (u.2 k hk).1, (u.2 k hk).2.trans ((c.leaf ..).resolve_right (off k hk)).symm⟩⟩
theorem Twisted.frame (u : Twisted s L Y j pid tr b) (c : Change C V s L h s' L' h') : Twisted s' L' Y j pid tr b :=
  ⟨c.has u.1, fun k hk => let ⟨w, e, m⟩ := u.2 k hk; ⟨w, c.legal.twist_later c.suffix e, c.mint m⟩⟩
theorem Bound.frame (u : Bound s Y j pid b ct) (c : Change C V s L h s' L' h') : Bound s' Y j pid b ct :=
  ⟨c.legal.place_later c.suffix u.1, c.has u.2⟩
theorem Mute.frame (u : Mute s j ct) (c : Change C V s L h s' L' h')
    (off : ∀ vw, ∀ x ∈ s'.ledger.scene vw, x.ct = ct → ¬ V (.call (.respond vw j)) ∧ ∀ p, ¬ V (.call (.part vw j p)) := by simp) :
    Mute s' j ct := fun vw x e q => by
  refine ⟨fun m => ?_, fun p m => ?_⟩
  · have o := c.old m (off vw x e q).1
    obtain ⟨y, f, -⟩ := c.before.backed o
    cases (c.legal.scene_later c.suffix f).symm.trans e
    exact (u vw _ f q).1 o
  · have o := c.old m ((off vw x e q).2 p)
    obtain ⟨-, y, f, -⟩ := c.before.backed o
    cases (c.legal.scene_later c.suffix f).symm.trans e
    exact (u vw _ f q).2 p o
theorem Kappas.frame {m} (u : Kappas s pid j m) (c : Change C V s L h s' L' h') : Kappas s' pid j m :=
  fun n κ e => c.legal.got_later c.suffix (by exact trivial) (u n κ e)
/-- A block that the change does not touch. -/
theorem BlockOk.frame {u} (B : BlockOk g s L Y j pid tr b u) (c : Change C V s L h s' L' h')
    (off : ∀ x, V (.call x) → Ledger.spot s'.ledger x ≠ some (pid, b, j) :=
      by intro x v; cases x <;> first | (simp at v; done) | (intro e; cases e; done) | (revert v; simp [Ledger.spot])) : BlockOk g s' L' Y j pid tr b u := by
  have ub (u : Unbound s Y j pid b) : Unbound s' Y j pid b := u.frame c fun ct v e => off _ v (by simp [Ledger.spot, e])
  have lv {x} (u : Leaves s Y j pid b x) : Leaves s' Y j pid b x := u.frame c fun k _ v => off _ v rfl
  have sl {ct} (d : Bound s Y j pid b ct) (u : Mute s j ct) : Mute s' j ct := u.frame c fun vw x e q =>
    have := (d.frame c).1
    ⟨fun v => off _ v (by simp [Ledger.spot, Option.mem_def.1 e, q, this]),
      fun p v => off _ v (by simp [Ledger.spot, Option.mem_def.1 e, q, this])⟩
  cases u with
  | idle => exact ⟨B.1, ub B.2⟩
  | approved => exact ⟨B.1, B.2.1.frame c, sl B.2.1 B.2.2⟩
  | rooted => exact ⟨lv B.1, fun m => B.2.1 (c.old m fun v => off _ v rfl), ub B.2.2⟩
  | committed => exact ⟨lv B.1, B.2.1.frame c, B.2.2.1.trans ((c.cm ..).resolve_right fun v => off _ v rfl).symm, ub B.2.2.2⟩
  | bound =>
    obtain ⟨b₁, b₂, b₃, b₄, ⟨d, b₅, b₆⟩, b₇⟩ := B
    exact ⟨lv b₁, b₂.frame c, b₃.frame c, (c.replied ..).1 b₄, ⟨d, c.gave b₅, c.gave b₆⟩, fun k => scored_eq_none.2 fun y m =>
      scored_eq_none.1 (b₇ k) y (c.old m fun v => off _ v rfl)⟩
  | scored =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := B
    exact ⟨lv b₁, b₂.frame c, b₃.frame c, fun k m => b₄ k (c.old m fun v => off _ v (by simp [Ledger.spot, (b₃.frame c).1])),
      fun k y o e => let ⟨u, v, w⟩ := b₅ k y o e; ⟨u, c.legal.scored_later c.suffix v, w⟩⟩
  | proved =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, d, w, u, e₁, e₂, e₃, e₄⟩ := B
    exact ⟨b₁, b₂.frame c, b₃.frame c, sl b₃ b₄, b₅, c.legal.scored_later c.suffix b₆, b₇, c.legal.proved_later c.suffix b₈, d, w, u,
      c.mint e₁, fun n => c.mint (e₂ n), c.legal.weighed_later c.suffix e₃, (c.legal.folded_later c.suffix (by simp [e₄])).trans e₄⟩
  | used => trivial
/-- A run that the change does not touch. -/
theorem StageOk.frame {n u} (B : StageOk g s L h n Y j u) (c : Change C V s L h s' L' h')
    (off : ∀ pid ∈ pidOf u, (∀ x, V (.call x) → Ledger.about s'.ledger x ≠ some (pid, j)) ∧ ¬ V (.held pid j) ∧ ¬ V (.ready pid j) :=
      by
        refine fun _ _ => ⟨fun x v => ?_, by simp, by simp⟩
        cases x <;> first | (simp at v; done) | (intro e; cases e; done) | (revert v; simp [Ledger.about])) : StageOk g s' L' h' n Y j u := by
  have bl {pid tr b x} (e : pidOf u = some pid) (B : BlockOk g s L Y j pid tr b x) : BlockOk g s' L' Y j pid tr b x :=
    B.frame c fun x v q => (off pid e).1 x v (about_of_spot q)
  have rd {pid} (e : pidOf u = some pid) : h'.ready pid j = h.ready pid j := (c.ready ..).resolve_right fun v => (off pid e).2.2 v.2
  have ly {pid} := c.legal.layout_later (pid := pid) (v := Y) c.suffix
  cases u with
  | named x => exact ⟨c.record.subset B.1, fun i n' r e q => B.2 i n' r (c.named i n' r x e q B.1) q⟩
  | started pid =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := B
    refine ⟨once_some (c.owner ..) b₁, ly b₂, ((c.held ..).resolve_right fun v => (off pid rfl).2.1 v.2).trans b₃, (rd rfl).trans b₄,
      fun e m => ?_⟩
    rcases c.mem m with o | t | v
    · rw [about_later c.legal c.suffix ⟨_, o⟩]; exact b₅ e o
    · simp [about_tries t]
    · exact (off pid rfl).1 _ v
  | rooted x =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := B
    refine ⟨once_some (c.owner ..) b₁, ly b₂, once_some (c.held ..) b₃, (rd rfl).trans b₄, b₅.frame c, fun lst e m => ?_,
      fun b hb => ⟨bl rfl (b₇ b hb).1, (b₇ b hb).2⟩⟩
    have o := c.old m fun v => (off _ rfl).1 _ v (by simp [Ledger.about, e])
    obtain ⟨p, f, -⟩ := c.before.backed o
    cases (c.legal.listed_later c.suffix f).symm.trans e
    exact b₆ lst f o
  | tossed =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, e, k⟩ := B
    exact ⟨once_some (c.owner ..) b₁, ly b₂, once_some (c.held ..) b₃, (rd rfl).trans b₄, b₅.frame c, b₆, c.gave b₇,
      c.legal.listed_later c.suffix b₈, c.has b₉, c.tapes ▸ e, fun b hb => ⟨bl rfl (k b hb).1, (k b hb).2⟩⟩
  | ready =>
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, k⟩ := B
    exact ⟨once_some (c.owner ..) b₁, ly b₂, once_some (c.held ..) b₃, (rd rfl).trans b₄, b₅.frame c, b₆, c.turned b₇,
      fun b hb => bl rfl (k b hb)⟩
  | ended => trivial
theorem Owned.frame {i n} (o : Owned s h i n pid j) (c : Change C V s L h s' L' h') : Owned s' h' i n pid j :=
  ⟨once_some (c.owner ..) o.1, let ⟨Y, e, q⟩ := o.2; ⟨Y, c.legal.layout_later c.suffix e, q⟩⟩
/-- A run with a name owns its place. -/
theorem StageOk.owned {n u} (B : StageOk g s L h n Y j u) (e : pidOf u = some pid) :
    h.owner pid j = some n ∧ s.ledger.layout pid = some Y := by
  cases u <;> cases e <;> exact ⟨B.1, B.2.1⟩
theorem Owned.unique {i i' n n'} (o : Owned s h i n pid j) (o' : Owned s h i' n' pid j) : i = i' ∧ n = n' := by
  obtain ⟨a, Y, e, rfl⟩ := o; obtain ⟨a', Y', e', rfl⟩ := o'
  cases e.symm.trans e'; exact ⟨rfl, Option.some.inj (a.symm.trans a')⟩
end Blocks

/-! ## Runs -/
/-- The desks after a change for run `n` of party `i`. -/
theorem Desks.frame {i n} (D : Desks g C s L h) (c : Change C V s L h s' L' h') (f : For V s' h' i n)
    (own : ∀ r, (s'.book.desk i).pool n = some r → i ∉ C ∧ r.L.S r.j = i ∧ s'.book.begun i n ∧ 0 < r.L.blocks.val * r.L.size ∧
      StageOk g s' L' h' n r.L r.j r.stage)
    (approved : ∀ r, (s'.book.desk i).approved n = some r → (s.book.desk i).approved n = some r ∨
      s'.book.begun i n ∧ r.2.1.length < 256 := by exact fun _ e => .inl e) : Desks g C s' L' h' := by
  refine ⟨fun i' n' r e => ?_, fun i' n' r e => ?_⟩
  · by_cases q : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := q; exact own r e
    · have e' := ((c.pool i' n').resolve_right fun v => q (f.desk _ _ v)).symm.trans e
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := D.pool i' n' r e'
      refine ⟨a₁, a₂, (c.begun ..).1 a₃, a₄, a₅.frame c fun pid p => ?_⟩
      have k (o : Owned s' h' i n pid r.j) : False :=
        q (Owned.unique (Owned.frame ⟨(a₅.owned p).1, _, (a₅.owned p).2, a₂⟩ c) o)
      exact ⟨fun x v e => k (f.call x v _ e), fun v => k (f.held _ _ v), fun v => k (f.ready _ _ v)⟩
  · have k (e : (s.book.desk i').approved n' = some r) := (D.approved i' n' r e).imp_left (c.begun ..).1
    rcases once_new (c.approved i' n') e with e | v
    · exact k e
    · obtain ⟨rfl, rfl⟩ := f.desk _ _ v; exact (approved r e).elim k id
/-- The desks after a change for no run. -/
theorem Desks.still (D : Desks g C s L h) (c : Change C V s L h s' L' h')
    (off : (∀ x, V (.call x) → Ledger.about s'.ledger x = none) ∧ (∀ i n, ¬ V (.desk i n)) ∧
      ∀ pid j, ¬ V (.held pid j) ∧ ¬ V (.ready pid j) :=
      by refine ⟨fun x v => ?_, by simp, by simp⟩; cases x <;> first | (simp at v; done) | rfl) : Desks g C s' L' h' := by
  refine ⟨fun i n r e => ?_, fun i n r e => ?_⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := D.pool i n r (((c.pool i n).resolve_right (off.2.1 i n)).symm.trans e)
    exact ⟨a₁, a₂, (c.begun ..).1 a₃, a₄, a₅.frame c fun pid _ => ⟨fun x v => by simp [off.1 x v], off.2.2 _ _⟩⟩
  · exact (D.approved i n r ((once_new (c.approved i n) e).resolve_right (off.2.1 i n))).imp_left (c.begun ..).1
/-- The vault of a run that the change does not touch. -/
theorem VaultOk.frame {r v} (o : VaultOk s r v) (c : Change C V s L h s' L' h')
    (off : ∀ y ∈ r, ∀ pid ∈ pidOf y.stage, ∀ x, V (.call x) → Ledger.about s'.ledger x ≠ some (pid, y.j) :=
      by intro _ _ _ _ x v; cases x <;> first | (simp at v; done) | (intro e; cases e; done) | (revert v; simp [Ledger.about])) :
    VaultOk s' r v := by
  rcases r with _ | ⟨Y, j, u⟩
  · exact o
  have k (o : ∀ pid ∈ pidOf u, (∀ b k, v.att b k = s.truth.att pid b k j) ∧
      ∀ b, s.ledger.Has (.commit pid b j) → v.sd b = s.truth.sd pid b j) : ∀ pid ∈ pidOf u, (∀ b k, v.att b k = s'.truth.att pid b k j) ∧
      ∀ b, s'.ledger.Has (.commit pid b j) → v.sd b = s'.truth.sd pid b j := fun pid p => by
    have z := off _ rfl pid p
    refine ⟨fun b k => ((o pid p).1 b k).trans (Eq.symm ((c.att ..).resolve_right ?_)), fun b m => ?_⟩
    · rintro (n | ⟨_, n⟩ | ⟨_, n⟩) <;> exact z _ (c.new n) rfl
    · have m' := c.old m fun v => z _ v rfl
      exact ((o pid p).2 b m').trans ((c.sd ..).resolve_right fun n => n.2 m').symm
  cases u <;> first | exact o | exact k o
theorem desk_ext {d d' : Desk Γ} (a : ∀ n, d.pool n = d'.pool n) (b : ∀ n, d.approved n = d'.approved n) : d = d' := by
  cases d; cases d'; congr <;> funext n; exacts [a n, b n]
theorem log_started {w : Log (scheme Γ)} {i n x out y i' n' t} :
    (w.add (.step i n x out y)).Started i' n' t ↔ w.Started i' n' t ∨ i' = i ∧ n' = n ∧ x = .inl t := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  exact ⟨fun ⟨o, m, u⟩ => u.symm.imp (⟨o, m, ·⟩) fun u => ⟨u.1, u.2.1, u.2.2.1.symm⟩,
    fun u => u.elim (fun ⟨o, m, u⟩ => ⟨o, m, .inr u⟩) fun u => ⟨out, y, .inl ⟨u.1, u.2.1, u.2.2.symm, rfl, rfl⟩⟩⟩
/-- The real game after a step of run `n` of party `i`, with the new vault `v` of the run. -/
theorem Match.step {p part i n x out v} {c₀ : Config (scheme Γ)} (m : Match C s p part c₀) (D : Desks g C s L h)
    (c : Change C V s L h s' L' h') (f : For V s' h' i n) (hi : i ∉ C)
    (own : VaultOk s' ((s'.book.desk i).pool n) v)
    (begun : s'.book.begun i n ↔ s.book.begun i n ∨ x.isLeft)
    (approved : ∀ r, (s'.book.desk i).approved n = some r → (s.book.desk i).approved n = some r ∨
      x = .inl (.sign ⟨holding p, r.1, r.2, none⟩) := by exact fun _ e => .inl e) :
    Match C s' p part ⟨c₀.log.add (.step i n x out []),
      update c₀.state i { c₀.state i with desk := s'.book.desk i, vault := update (c₀.state i).vault n v },
      ⟨s'.truth.tapes, s'.truth.fair, s'.book.started, s'.book.passed⟩⟩ := by
  have ot {i' n'} (q : ¬ (i' = i ∧ n' = n)) : (s'.book.desk i').pool n' = (s.book.desk i').pool n' ∧
      (s'.book.desk i').approved n' = (s.book.desk i').approved n' :=
    ⟨(c.pool ..).resolve_right fun v => q (f.desk _ _ v), (c.approved ..).resolve_right fun v => q (f.desk _ _ v.2)⟩
  have vo {i' n' v} (q : ¬ (i' = i ∧ n' = n)) (o : VaultOk s ((s.book.desk i').pool n') v) :
      VaultOk s' ((s'.book.desk i').pool n') v := by
    rw [(ot q).1]
    refine o.frame c fun r e pid p x v z => ?_
    obtain ⟨-, a₂, -, -, a₅⟩ := D.pool i' n' r e
    exact q (Owned.unique (Owned.frame ⟨(a₅.owned p).1, _, (a₅.owned p).2, a₂⟩ c) (f.call x v _ z))
  refine ⟨m.pub, fun i' hi' => ?_, rfl, fun i' => ?_, fun i' n' => ?_, fun i' n' r e => ?_, fun i' n' y ⟨x', o, l, u, w⟩ => ?_⟩
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := m.state i' hi'
    by_cases e : i' = i
    · subst e
      simp only [update_self]
      refine ⟨a₁, a₂, trivial, fun n' => ?_⟩
      by_cases e : n' = n
      · subst e; simpa only [update_self] using own
      · rw [update_of_ne e]; exact vo (fun q => e q.2) (a₄ n')
    · simp only [update_of_ne e]
      exact ⟨a₁, a₂, a₃.trans (desk_ext (fun n' => (ot fun q => e q.1).1.symm) fun n' => (ot fun q => e q.1).2.symm),
        fun n' => vo (fun q => e q.1) (a₄ n')⟩
  · rw [← m.corrupt]; simp [Log.Corrupt, Log.add]
  · simp only [log_started, exists_or, ← m.begun]
    by_cases q : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := q
      rw [begun]; cases x <;> simp
    · exact ⟨fun u => .inl (((c.begun ..).2 u).resolve_right fun v => q (f.desk _ _ v)),
        fun u => u.elim (c.begun ..).1 fun ⟨_, u⟩ => (q ⟨u.1, u.2.1⟩).elim⟩
  · rw [log_started]
    by_cases q : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := q
      exact (approved r e).imp (m.approved _ _ r) fun e => ⟨rfl, rfl, e⟩
    · exact .inl (m.approved _ _ r ((ot q).2.symm.trans e))
  · rcases List.mem_cons.1 u with u | u
    · cases u; cases w
    · exact m.quiet i' n' y ⟨x', o, l, u, w⟩
/-- The real game after a change for no run, with the resources of the new state. -/
theorem Match.still {p part} {c₀ : Config (scheme Γ)} (m : Match C s p part c₀) (c : Change C V s L h s' L' h')
    (off : (∀ x, V (.call x) → Ledger.about s'.ledger x = none) ∧ ∀ i n, ¬ V (.desk i n) :=
      by refine ⟨fun x v => ?_, by simp⟩; cases x <;> first | (simp at v; done) | rfl) :
    Match C s' p part { c₀ with shared := ⟨s'.truth.tapes, s'.truth.fair, s'.book.started, s'.book.passed⟩ } := by
  have e (i) : s'.book.desk i = s.book.desk i := desk_ext (fun n => (c.pool ..).resolve_right (off.2 _ _))
    fun n => (c.approved ..).resolve_right fun v => off.2 _ _ v.2
  refine ⟨m.pub, fun i hi => ?_, rfl, m.corrupt, fun i n => ?_, fun i n r q => m.approved i n r (e i ▸ q), m.quiet⟩
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := m.state i hi
    exact ⟨a₁, a₂, e i ▸ a₃, fun n => e i ▸ (a₄ n).frame c fun _ _ _ _ x v => by simp [off.1 x v]⟩
  · exact Iff.trans ⟨fun u => ((c.begun ..).2 u).resolve_right (off.2 _ _), (c.begun ..).1⟩ (m.begun i n)
end Pingo.Game
