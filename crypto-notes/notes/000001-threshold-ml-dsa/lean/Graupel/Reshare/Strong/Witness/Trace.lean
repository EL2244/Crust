import Graupel.Reshare.Strong.Proof.Kept
import Graupel.Reshare.Strong.Witness.Spec
import Graupel.Witness.Resharing.ReleaseCounts
import Graupel.Witness.Strong.Release.Trace
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: what the log shows of each signing run, for any answers of the key stores -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_pure)
open Graupel.Control.Trace (Tread step_ran)
open Graupel.LastMessage (Stays Does)
open Graupel.Mirror (Made Did answers lists pickVal step_made step_did stays_grown put_run)
open Graupel.Reshare.Mirror (In Signs roleOf action_input action_sign step_signs)
open Graupel.Reshare.Control (inner Conf)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}

/-! ## One step -/
variable (F g) in
/-- Oracles answer by g and the hash is that of F. The key stores answer in any way. -/
def Exact : (x : Ask E L kem.CT) → x.Ans → Prop
  | .oracle z, y => y = g z | .hash x, y => y = F.hash x | .key _, _ => True
variable (F g) in
abbrev Ends (P : α → Prop) (p : Steps E L kem.CT α) : Prop := Does (Exact F g) (fun _ => True) P p
theorem ends_signing {P : α → Seen E → Prop} {p : Code E α} {l} (h : Stays (answers F.base (inner g)) lists P p l) :
    Ends F g (fun a => ∃ l', P a l') (p.via Reshare.signing) := by
  induction p generalizing l with
  | ret a => exact ⟨l, h⟩
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact ⟨trivial, fun y u => ih y (h y u)⟩
theorem stays_and {ok note} {P P' : α → Seen E → Prop} {p : Code E α} {l} (h : Stays ok note P p l) (h' : Stays ok note P' p l) :
    Stays ok note (fun a l => P a l ∧ P' a l) p l := by
  induction p generalizing l with
  | ret a => exact ⟨h, h'⟩
  | draw _ k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun y u => ih y (h y u) (h' y u)
theorem stays_leaves {ok note} {P : α → Prop} {p : Code E α} (h : Leaves P p) (l : Seen E) : Stays ok note (fun a _ => P a) p l := by
  induction p generalizing l with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b) _
  | ask x k ih => exact fun y _ => ih y (h y) _
theorem ends_leaves {P : α → Prop} {p : Steps E L kem.CT α} (h : Leaves P p) : Ends F g P p := by
  induction p with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨trivial, fun y _ => ih y (h y)⟩
theorem Ends.serve {Z σ : Type} {V : Z → Type} {G : (z : Z) → V z} {P : α → Prop} {p : Steps E L kem.CT α} (h : Ends F g P p)
    {H : (x : Ask E L kem.CT) → σ → Prog Z V (x.Ans × σ)} (u : ∀ x s, Sure G (H x s) fun y => Exact F g x y.1) (s) :
    Sure G (p.serve H s) fun y => P y.1 := by
  induction p generalizing s with
  | ret a => exact h
  | draw _ k ih => exact fun b _ => ih b (h b) s
  | ask x k ih => exact (u x s).bind fun y e => ih _ (h.2 _ e) _
/-- Steps W1 and W2 alone give their outputs. -/
structure Said (s : State E) (r : ℕ) (x : Input) (y : Output × State E) : Prop where
  first : ∀ v k k', y.1 = .openers v k k' → ∃ t view b kept rid I msg, x = .sign t.signers rid I msg ∧ I.Nonempty ∧
    s.batch rid = some (.ready t view b kept)
  second : ∀ z, y.1 = .valueShares z → (∃ t rid v m b kept, s.run r = .opened t rid v m b kept) ∧ ∃ t rid v live, y.2.run r = .told t rid v live
theorem step_said (s : State E) (r x) : Leaves (Said s r x) (Graupel.step s r x) := by
  unfold Graupel.step
  dsimp only
  split
  case h_5 =>
    split
    · split_ifs with u
      swap; · exact ⟨nofun, nofun⟩
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact ⟨fun _ _ _ _ => ⟨_, _, _, _, _, _, _, by rw [u.1], u.2.1, ‹_›⟩, nofun⟩
    · exact ⟨nofun, nofun⟩
  case h_6 e =>
    split_ifs
    rotate_left
    · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩
    refine leaves_bind (leaves_true _) fun _ _ => ?_
    split_ifs
    · exact ⟨nofun, nofun⟩
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨nofun, fun _ _ => ⟨⟨_, _, _, _, _, _, e⟩, _, _, _, _, put_run⟩⟩
  all_goals repeat' first
    | exact ⟨nofun, nofun⟩
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
/-- Each role of the machine has its own number. -/
def Roles (c : Core E L) : Prop := ∀ r, ∀ o ∈ roleOf (c.runs r), o.me.party = c.seat.2
theorem Roles.put {c : Core E L} (h : Roles c) (r) {z} (u : ∀ o ∈ roleOf z, o.me.party = c.seat.2) : Roles (c.put r z) := fun r' o m => by
  by_cases e : r' = r
  · subst e; exact u o (by simpa only [Core.put, update_self] using m)
  · exact h r' o (by simpa only [Core.put, update_of_ne e] using m)
theorem step_aside {c : Core E L} (roles : Roles c) (r) (x : In L kem) (h : ∀ y st, action c x = some (.sign y) → c.held ≠ some st) :
    Leaves (fun y => Roles y.2 ∧ (y.2.held = c.held ∨ c.held = none ∧ ∃ T N name share,
      y.2.held = some ⟨⟨c.seat.2, T, N, c.table, name, share, 0⟩, fun _ => .idle, fun _ => none⟩)) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact ⟨roles, .inl rfl⟩
  · next e =>
    cases held : c.held
    exacts [⟨roles, .inl held⟩, (h _ _ e held).elim]
  · next q _ =>
    split_ifs; swap; · exact ⟨roles, .inl rfl⟩
    cases role : c.role q; · exact ⟨roles, .inl rfl⟩
    refine Text.leaves_then (P := fun y => Roles y.2 ∧ y.2.held = c.held) ?_ fun _ e => ⟨e.1, .inl e.2⟩
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact ⟨roles.put r (by rintro _ ⟨⟩; exact congrArg Prod.snd (Out.role_seat role)), rfl⟩
  · refine Text.leaves_then (P := fun y => Roles y.2 ∧ (y.2.held = c.held ∨ c.held = none ∧ ∃ T N name share,
      y.2.held = some ⟨⟨c.seat.2, T, N, c.table, name, share, 0⟩, fun _ => .idle, fun _ => none⟩)) ?_ fun _ e => e
    unfold advance
    dsimp only
    split
    case h_7 => exact ⟨roles, .inl rfl⟩
    all_goals have me := roles r _ (congrArg roleOf ‹c.runs r = _›)
    case h_6 =>
      split_ifs with ok; swap; · exact ⟨roles.put r nofun, .inl rfl⟩
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact leaves_map _ fun _ => ⟨roles.put r nofun, .inr ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, _, _, _, _, by rw [me]⟩⟩
    all_goals repeat' first
      | exact ⟨roles.put r (by rintro _ ⟨⟩ <;> exact me), .inl rfl⟩
      | refine leaves_map _ fun _ => ⟨roles.put r (by rintro _ ⟨⟩ <;> exact me), .inl rfl⟩
      | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
/-- The machine s holds the table t, and its share names it. -/
def Fit (c : Core E L) (s : Seat L) (t : Table) : Prop := c.seat = s ∧ c.table = t ∧ Roles c ∧
  ∀ st ∈ c.held, st.secrets.id = s.2 ∧ st.secrets.table = t ∧ Signs st
variable (F g) in
/-- A step of signing on the held state, or a step that leaves all runs of signing as they are. -/
def Walk (c : Core E L) (r : ℕ) (x : In L kem) (y : Out.Moved E L kem.CT) (l l' : Seen E) : Prop := l ⊆ l' ∧ Trod F (inner g) c r x y l' ∧
  ((∃ s x' z μ, c.held = some s ∧ action c x = some (.sign x') ∧ y = (.inl z.1, { c with held := some z.2 }) ∧
      Did F.base μ s r x' z l' ∧ Made F.base (inner g) s r x' z l' ∧ Tread (inner g) s r x' z ∧ Said s r x' z) ∨
    y.1.isRight ∧ runs y.2 = runs c ∧ (y.2.held = c.held ∨ c.held = none))
theorem step_walk {c : Core E L} {s t} (fit : Fit c s t) (r) (x : In L kem) (l) :
    Ends F g (fun y => Fit y.2 s t ∧ ∃ l', Walk F g c r x y l l') (c.step r x) := by
  by_cases sign : ∃ y st, action c x = some (.sign y) ∧ c.held = some st
  · obtain ⟨y, st, e, held⟩ := sign
    have own := fit.2.2.2 st held
    simp only [Core.step, e, held, Option.elim]
    refine Does.map (ends_signing (stays_and (stays_and (stays_and (step_made (F := F.base) _ st r y l) (step_did (F := F.base) _ st r y l))
      (stays_and (step_ran st r y l) (stays_grown _ l l (List.Subset.refl _))))
      (stays_leaves (Out.leaves_and (step_said st r y) (step_signs own.2.2 r y)) l))) ?_
    rintro z ⟨l', ⟨⟨made, did⟩, ran, sub⟩, said, signs⟩
    refine ⟨⟨fit.1, fit.2.1, fit.2.2.1, ?_⟩, l', sub, .inl ⟨st, y, z, held, e, rfl, did.others, made⟩,
      .inl ⟨st, y, z, _, held, e, rfl, did, made, ran, said⟩⟩
    rintro _ ⟨⟩
    exact ⟨did.secrets ▸ own.1, did.secrets ▸ own.2.1, signs⟩
  have no (y st) (e : action c x = some (.sign y)) (held : c.held = some st) := sign ⟨y, st, e, held⟩
  refine ends_leaves ((Out.leaves_and (Out.leaves_and (step_still c r x no) (step_aside fit.2.2.1 r x no)) (Out.step_kept c r x)).mono ?_)
  rintro y ⟨⟨still, roles, held⟩, kept⟩
  refine ⟨⟨kept.seat.trans fit.1, kept.table.trans fit.2.1, roles, fun st m => ?_⟩, l, List.Subset.refl _, .inr still,
    .inr ⟨still.1, still.2.1, held.imp_right (·.1)⟩⟩
  rcases held with e | ⟨-, _, _, _, _, e⟩
  · exact fit.2.2.2 st (e ▸ m)
  · cases e.symm.trans m
    exact ⟨congrArg Prod.snd fit.1, fit.2.1, by constructor <;> simp⟩

/-! ## The log -/
/-- The request to the signers S in the committee of the machine s. -/
abbrev asked := @Reshare.Mirror.signs L kem
theorem asked_inj {pk s S msg rid I S' msg' rid' I'} (e : asked (L := L) (kem := kem) pk s S msg rid I = asked pk s S' msg' rid' I') :
    (rid, I) = (rid', I') := Sum.inr.inj (Sum.inl.inj (congrArg (·.aux) (Command.sign.inj (Sum.inl.inj e))))
section
variable (g) (w : Log (scheme F)) (i : Seat L) (r : ℕ) (t : Task) (rid : Digest)
/-- The log shows step W1 of the run. -/
def Began (v : Digest) (m : Bytes) : Prop := ∃ msg I k k',
  Event.step (S := scheme F) i r (asked w.pub.1.pk i t.signers msg rid I) (Sum.inl (Output.openers v k k')) [.release v] ∈ w.events ∧
  m = Graupel.Control.digestOf (inner g) w.pub.1.pk msg
/-- The log shows steps W1 and W2 of the run and the bodies, and these give the pick of each live attempt. -/
def Picked (live : ByAttempt (Graupel.Kept E × Pick)) : Prop := ∃ msg I v k k' o z b,
  Event.step (S := scheme F) i r (asked w.pub.1.pk i t.signers msg rid I) (Sum.inl (Output.openers v k k')) [.release v] ∈ w.events ∧
  Event.step (S := scheme F) i r (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) [] ∈ w.events ∧
  bodiesOf w i rid = some b ∧ ∀ a p, live a = some p →
    pickVal (inner g) w.pub.1.A (Graupel.Control.digestOf (inner g) w.pub.1.pk msg) t.signers rid b o a = some (some p.2)
variable {g w i r t rid} {e : Event (scheme F)}
theorem Began.more {v m} (h : Began g w i r t rid v m) : Began g (w.add e) i r t rid v m :=
  let ⟨msg, I, k, k', a, b⟩ := h; ⟨msg, I, k, k', .tail _ a, b⟩
theorem Picked.more {live} (h : Picked g w i r t rid live) (stable : Stable w (w.add e)) : Picked g (w.add e) i r t rid live :=
  let ⟨msg, I, v, k, k', o, z, b, a₁, a₂, a₃, a₄⟩ := h; ⟨msg, I, v, k, k', o, z, b, .tail _ a₁, .tail _ a₂, stable _ _ _ a₃, a₄⟩
end
variable (g) in
structure Traced (w : Log (scheme F)) (core : Seat L → Core E L) : Prop where
  kept : ∃ l, Kept (inner g) w core l
  fit : ∀ i, Fit (core i) i w.pub.1
  once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t'
  noted : ∀ i r x o n, Event.step i r x o n ∈ w.events → n = notes w.pub.1.pk o
  first : ∀ i r x v k k' n, Event.step (S := scheme F) i r x (Sum.inl (Output.openers v k k')) n ∈ w.events → ∃ S msg rid I,
    x = asked w.pub.1.pk i S msg rid I ∧ i.2 ∈ S ∧ I.Nonempty ∧ ∀ a ∈ I, ∃ s ∈ (core i).held, s.Spent rid a
  alone : ∀ i r S msg rid I v k k' n r' S' msg' I' v' j j' n',
    Event.step (S := scheme F) i r (asked w.pub.1.pk i S msg rid I) (Sum.inl (Output.openers v k k')) n ∈ w.events →
    Event.step (S := scheme F) i r' (asked w.pub.1.pk i S' msg' rid I') (Sum.inl (Output.openers v' j j')) n' ∈ w.events →
    ∀ a ∈ I, a ∈ I' → r = r'
  opened : ∀ i r t rid v m b kept, runs (core i) r = .opened t rid v m b kept → Began g w i r t rid v m
  told : ∀ i r t rid v live, runs (core i) r = .told t rid v live → Picked g w i r t rid live
  second : ∀ i r x z n, Event.step (S := scheme F) i r x (Sum.inl (Output.valueShares z)) n ∈ w.events →
    (∀ t rid v m b kept, runs (core i) r ≠ .opened t rid v m b kept) ∧
    (∃ x' v k k' n', Event.step (S := scheme F) i r x' (Sum.inl (Output.openers v k k')) n' ∈ w.events) ∧
    ∀ x' z' n', Event.step (S := scheme F) i r x' (Sum.inl (Output.valueShares z')) n' ∈ w.events → x' = x
variable {w : Log (scheme F)} {core : Seat L → Core E L}
theorem Traced.after (h : Traced g w core) {i r} {x : In L kem} {y : Out.Moved E L kem.CT} (ok : x.isLeft → ∀ t, ¬ w.Started i r t)
    (fit : Fit y.2 i w.pub.1) {l l'} (kept : Kept (inner g) w core l) (walk : Walk F g (core i) r x y l l') :
    Traced g (w.add (.step i r x y.1 (notes w.pub.1.pk y.1))) (update core i y.2) ∧
      Stable w (w.add (.step i r x y.1 (notes w.pub.1.pk y.1))) := by
  obtain ⟨sub, trod, d⟩ := walk
  obtain ⟨kept', stable⟩ := kept.after (n := notes w.pub.1.pk y.1) sub ok (fun s m => ((h.fit i).2.2.2 s m).2.1) trod
  refine ⟨?_, stable⟩
  generalize hw : w.add (.step i r x y.1 (notes w.pub.1.pk y.1)) = w' at kept' stable
  have ev : w'.events = .step i r x y.1 (notes w.pub.1.pk y.1) :: w.events := hw ▸ rfl
  have pub : w'.pub = w.pub := hw ▸ rfl
  generalize hc : update core i y.2 = core' at kept'
  have me : core' i = y.2 := hc ▸ update_self ..
  have off (j) (u : j ≠ i) : core' j = core j := hc ▸ update_of_ne u ..
  have run (j r') : runs (core' j) r' = runs (core j) r' ∨ j = i ∧ r' = r ∧ ∃ s x' z μ, (core i).held = some s ∧
      action (core i) x = some (.sign x') ∧ y.1 = .inl z.1 ∧ runs (core' j) r' = z.2.run r ∧ runs (core i) r = s.run r ∧
      Did F.base μ s r x' z l' ∧ Tread (inner g) s r x' z := by
    by_cases u : j = i
    swap; · exact .inl (by rw [off j u])
    subst u; rw [me]
    rcases d with ⟨s, x', z, μ, held, a, rfl, did, -, ran, -⟩ | ⟨-, e, -⟩
    swap; · exact .inl (congrFun e _)
    have old (r) : runs (core j) r = s.run r := by unfold runs; rw [held]; rfl
    by_cases v : r' = r
    exacts [.inr ⟨rfl, v, s, x', z, μ, held, a, rfl, by rw [v]; rfl, old _, did, ran⟩, .inl ((did.others _ v).trans (old _).symm)]
  have said {o} (u : y.1 = .inl o) : ∃ s x' z μ, (core i).held = some s ∧ action (core i) x = some (.sign x') ∧ z.1 = o ∧
      (core' i).held = some z.2 ∧ runs (core i) r = s.run r ∧ runs (core' i) r = z.2.run r ∧ Did F.base μ s r x' z l' ∧ Said s r x' z := by
    rcases d with ⟨s, x', z, μ, held, a, rfl, did, -, -, said⟩ | ⟨e, -⟩
    · exact ⟨s, x', z, μ, held, a, Sum.inl.inj u, me ▸ rfl, by unfold runs; rw [held]; rfl, me ▸ rfl, did, said⟩
    · rw [u] at e; cases e
  have spent (j rid a) (u : ∃ s ∈ (core j).held, s.Spent rid a) : ∃ s ∈ (core' j).held, s.Spent rid a := by
    by_cases v : j = i
    swap; · rwa [off j v]
    subst v; rw [me]
    obtain ⟨s, m, u⟩ := u
    rcases d with ⟨s', x', z, μ, held, -, rfl, did, -⟩ | ⟨-, -, e | e⟩
    · cases held.symm.trans m; exact ⟨_, rfl, did.spent _ _ u⟩
    · exact ⟨s, e ▸ m, u⟩
    · cases e.symm.trans m
  have seat : (core i).seat = i ∧ (core i).table = w.pub.1 := ⟨(h.fit i).1, (h.fit i).2.1⟩
  have new {v k k'} (u : y.1 = .inl (.openers v k k')) : ∃ S msg rid I, x = asked w.pub.1.pk i S msg rid I ∧ i.2 ∈ S ∧ I.Nonempty ∧
      ∀ a ∈ I, (¬ ∃ s ∈ (core i).held, s.Spent rid a) ∧ ∃ s ∈ (core' i).held, s.Spent rid a := by
    obtain ⟨s, x', z, μ, held, a, out, held', -, -, did, said⟩ := said u
    obtain ⟨t, _, _, _, rid, I, msg, rfl, some, ready⟩ := said.first _ _ _ out
    obtain ⟨_, _, _, _, e, taken⟩ := did.taken _ _ _ out
    cases e
    have own := (h.fit i).2.2.2 s held
    refine ⟨_, msg, rid, I, by rw [action_sign a, seat.1, seat.2], own.1 ▸ own.2.2.batch _ _ (fun _ => none) (.inr ⟨_, _, _, ready⟩), some,
      fun a m => ⟨fun ⟨_, n, q⟩ => (taken a m).1 (by cases held.symm.trans n; exact q), _, held', (taken a m).2⟩⟩
  have began {j r' x' v k k' n} (m : Event.step (S := scheme F) j r' x' (Sum.inl (Output.openers v k k')) n ∈ w.events) :
      ∃ t, w.Started j r' t := let ⟨_, _, _, _, e, _⟩ := h.first _ _ _ _ _ _ _ m; ⟨_, _, _, e ▸ m⟩
  refine ⟨⟨l', kept'⟩, fun j => ?_, ?_, fun j r' x₀ o n m => ?_, fun j r' x₀ v k k' n m => ?_,
    fun j r₁ S msg rid I v k k' n r₂ S' msg' I' v' q q' n' m m' a u u' => ?_, fun j r' t rid v m b kp u => ?_,
    fun j r' t rid v live u => ?_, fun j r' x₀ z n m => ?_⟩
  · rw [pub]; by_cases u : j = i
    exacts [u ▸ me ▸ fit, off j u ▸ h.fit j]
  · rintro j a t t' ⟨o, n, m⟩ ⟨o', n', m'⟩
    rcases List.mem_cons.1 (ev ▸ m) with e | z <;> rcases List.mem_cons.1 (ev ▸ m') with e' | z'
    · cases e; cases e'; rfl
    · cases e; exact (ok rfl _ ⟨_, _, z'⟩).elim
    · cases e'; exact (ok rfl _ ⟨_, _, z⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, z⟩ ⟨_, _, z'⟩
  · rw [pub]
    rcases List.mem_cons.1 (ev ▸ m) with e | m
    exacts [by cases e; rfl, h.noted _ _ _ _ _ m]
  · rw [pub]
    rcases List.mem_cons.1 (ev ▸ m) with e | m
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj e
      obtain ⟨S, msg, rid, I, a, b, c, d⟩ := new out.symm
      exact ⟨S, msg, rid, I, a, b, c, fun a m => (d a m).2⟩
    · obtain ⟨S, msg, rid, I, a, b, c, d⟩ := h.first _ _ _ _ _ _ _ m
      exact ⟨S, msg, rid, I, a, b, c, fun a m => spent _ _ _ (d a m)⟩
  · rw [pub] at m m'
    have clash {r₀ S₀ msg₀ I₀ v₀ k₀ k₀' n₀ S₁ msg₁ I₁ v₁ k₁ k₁'} (e : x = asked w.pub.1.pk i S₁ msg₁ rid I₁)
        (o : y.1 = .inl (.openers v₁ k₁ k₁'))
        (m : Event.step (S := scheme F) i r₀ (asked w.pub.1.pk i S₀ msg₀ rid I₀) (Sum.inl (Output.openers v₀ k₀ k₀')) n₀ ∈ w.events)
        (u₀ : a ∈ I₀) (u₁ : a ∈ I₁) : False := by
      obtain ⟨_, _, _, _, e', -, -, d⟩ := new o
      obtain ⟨_, _, _, _, e₀, -, -, d₀⟩ := h.first _ _ _ _ _ _ _ m
      cases asked_inj (e.symm.trans e'); cases asked_inj e₀
      exact (d a u₁).1 (d₀ a u₀)
    rcases List.mem_cons.1 (ev ▸ m) with e | m <;> rcases List.mem_cons.1 (ev ▸ m') with e' | m'
    · exact (Event.step.inj e).2.1.trans (Event.step.inj e').2.1.symm
    · obtain ⟨rfl, rfl, a, b, -⟩ := Event.step.inj e; exact (clash a.symm b.symm m' u' u).elim
    · obtain ⟨rfl, rfl, a, b, -⟩ := Event.step.inj e'; exact (clash a.symm b.symm m u u').elim
    · exact h.alone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m m' a u u'
  · have old (q : runs (core j) r' = .opened t rid v m b kp) : Began g w' j r' t rid v m := hw ▸ (h.opened _ _ _ _ _ _ _ _ q).more
    obtain q | ⟨rfl, rfl, s, x', z, μ, held, a, out, now, was, did, ran⟩ := run j r'
    · exact old (q.symm.trans u)
    obtain q | ⟨I, msg, k, k', rfl, o, rfl⟩ := ran.opened _ _ _ _ _ _ (now.symm.trans u)
    · exact old (was.trans (q.trans (now.symm.trans u)))
    refine ⟨msg, I, k, k', ?_, by rw [((h.fit j).2.2.2 s held).2.1, pub]⟩
    rw [ev, pub, action_sign a, seat.1, seat.2, out, o]; exact .head _
  · have old (q : runs (core j) r' = .told t rid v live) : Picked g w' j r' t rid live := by
      subst hw; exact (h.told _ _ _ _ _ _ q).more stable
    obtain q | ⟨rfl, rfl, s, x', z, μ, held, a, out, now, was, did, ran⟩ := run j r'
    · exact old (q.symm.trans u)
    obtain q | ⟨v₁, m, b, kp, o, z', q, rfl, o', picks⟩ := ran.told _ _ _ _ (now.symm.trans u)
    · exact old (was.trans (q.trans (now.symm.trans u)))
    obtain ⟨msg, I, k, k', a₁, rfl⟩ := h.opened _ _ _ _ _ _ _ _ (was.trans q)
    rw [Picked, pub, ev]
    refine ⟨msg, I, v₁, k, k', o, z', b, .tail _ a₁, ?_, stable _ _ _ (kept.opened _ _ _ _ _ _ _ _ (was.trans q)).1,
      by rw [((h.fit j).2.2.2 s held).2.1] at picks; exact picks⟩
    rw [action_input a ⟨nofun, nofun⟩, out, o']; exact .head _
  · have fresh {z₁} (o : y.1 = .inl (.valueShares z₁)) : (∃ t rid v m b kp, runs (core i) r = .opened t rid v m b kp) ∧
        ∃ t rid v live, runs (core' i) r = .told t rid v live := by
      obtain ⟨s, x', z, μ, -, -, out, -, was, now, -, said⟩ := said o
      exact was ▸ now ▸ said.second _ out
    rw [ev] at m ⊢
    rcases List.mem_cons.1 m with e | m
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj e
      obtain ⟨⟨_, _, _, _, _, _, was⟩, _, _, _, _, now⟩ := fresh out.symm
      obtain ⟨_, _, _, _, a, -⟩ := h.opened _ _ _ _ _ _ _ _ was
      refine ⟨fun _ _ _ _ _ _ q => (nomatch now.symm.trans q), ⟨_, _, _, _, _, .tail _ a⟩, fun x' z' n' m' => ?_⟩
      rcases List.mem_cons.1 m' with e' | m'
      exacts [(Event.step.inj e').2.2.1, ((h.second _ _ _ _ _ m').1 _ _ _ _ _ _ was).elim]
    obtain ⟨a, ⟨x₁, v, k, k', n₁, b⟩, c⟩ := h.second _ _ _ _ _ m
    refine ⟨fun t rid v m b' kp q => ?_, ⟨_, _, _, _, _, .tail _ b⟩, fun x' z' n' m' => ?_⟩
    · obtain u | ⟨rfl, rfl, s, x', z, μ, held, act, out, now, was, did, ran⟩ := run j r'
      · exact a _ _ _ _ _ _ (u.symm.trans q)
      obtain u | ⟨I, msg, _, _, rfl, -⟩ := ran.opened _ _ _ _ _ _ (now.symm.trans q)
      · exact a _ _ _ _ _ _ (was.trans (u.trans (now.symm.trans q)))
      · obtain ⟨t', u⟩ := began b
        exact ok (by rw [action_sign act]; rfl) t' u
    · rcases List.mem_cons.1 m' with e' | m'
      · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj e'
        obtain ⟨⟨_, _, _, _, _, _, was⟩, -⟩ := fresh out.symm
        exact (a _ _ _ _ _ _ was).elim
      · exact c _ _ _ m'
/-- One step under any host that gives exact answers. -/
theorem Traced.step (h : Traced g w core) {i r} {x : In L kem} (ok : x.isLeft → ∀ t, ¬ w.Started i r t) :
    Ends F g (fun y => Traced g (w.add (.step i r x y.1 (notes w.pub.1.pk y.1))) (update core i y.2) ∧
      Stable w (w.add (.step i r x y.1 (notes w.pub.1.pk y.1)))) ((core i).step r x) :=
  let ⟨l, kept⟩ := h.kept
  (step_walk (h.fit i) r x l).mono fun _ ⟨fit, _, walk⟩ => h.after ok fit kept walk
/-- The start of all runs. -/
theorem Traced.start (ek) (t : Table) (fit : ∀ i, Fit (core i) i t) (idle : ∀ i r, runs (core i) r = .idle)
    (none : ∀ i r, batches (core i) r = none) : Traced g (⟨(t, ek), C.toList.map .corrupt⟩ : Log (scheme F)) core := by
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := by simp
  exact ⟨⟨[], fun _ _ u => (u (idle ..)).elim, fun _ _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ m => (empty m).elim,
      fun _ _ _ u => (nomatch (idle ..).symm.trans u), fun _ _ _ _ _ _ u => (nomatch (none ..).symm.trans u),
      fun _ _ _ _ _ _ _ _ u => (nomatch (idle ..).symm.trans u), fun _ _ _ _ _ _ u => nomatch (idle ..).symm.trans u⟩,
    fit, fun _ _ _ _ ⟨_, _, m⟩ => (empty m).elim, fun _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ _ _ _ m => (empty m).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ _ _ _ _ u => (nomatch (idle ..).symm.trans u),
    fun _ _ _ _ _ _ u => (nomatch (idle ..).symm.trans u), fun _ _ _ _ _ m => (empty m).elim⟩
theorem Traced.cores (F' : Prims E L kem.CT) (ek) (t : Table) (x) :
    Traced g (⟨(t, ek), C.toList.map .corrupt⟩ : Log (scheme F)) (cores F' ek t x) := by
  refine .start ek t (fun s => ⟨rfl, rfl, nofun, fun st m => ?_⟩) (fun s r => ?_) fun s r => ?_
  · simp only [Reshare.cores] at m
    split_ifs at m <;> cases m
    exact ⟨rfl, rfl, by constructor <;> simp⟩
  · simp only [runs, Reshare.cores]; split_ifs <;> rfl
  · simp only [batches, Reshare.cores]; split_ifs <;> rfl
/-- One move of the real game. -/
theorem Traced.move {c : Conf F} (h : Traced g c.log fun s => (c.state s).1) (x) :
    Sure g ((model F).answer x c) fun r => Traced g r.2.log (fun s => (r.2.state s).1) ∧ Stable c.log r.2.log := by
  cases x with
  | oracle z => exact ⟨h, fun _ _ _ => id⟩
  | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨h, fun _ _ _ => id⟩)
  | ideal _ x => exact x.elim
  | step i r x =>
    rw [Model.answer]
    split_ifs with ok
    swap; · exact ⟨h, fun _ _ _ => id⟩
    have one := (h.step ok.2.2).serve (G := g) (H := answer F (c.state i).2.2 (c.state i).1.seat.2)
      (by rintro (_ | _ | _) _ <;> first | exact rfl | trivial) (c.state i).2.1
    refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y =>
      y.1.2 = notes c.log.pub.1.pk y.1.1 ∧ Traced g (c.log.add (.step i r x y.1.1 y.1.2)) (update (fun s => (c.state s).1) i y.2.1) ∧
        Stable c.log (c.log.add (.step i r x y.1.1 y.1.2))) (by rintro (_ | e); exacts [rfl, e.elim])
      (Sure.via (g := g) (fun _ => Graupel.Control.sure_call.2 rfl) (sure_map.2 (one.mono fun y u => ?_)))) ?_
    · have e : (c.state i).1.table = c.log.pub.1 := (h.fit i).2.1
      dsimp only
      rw [e]; exact ⟨rfl, u⟩
    rintro ⟨y, _⟩ ⟨⟨-, u⟩, rfl⟩
    refine ⟨?_, u.2⟩
    convert u.1 using 1
    funext s
    by_cases e : s = i
    · subst e; rw [update_self]; exact congrArg Prod.fst (dif_pos rfl)
    · rw [update_of_ne e]; exact congrArg Prod.fst (dif_neg e)
end Graupel.Reshare.Strong.Control
