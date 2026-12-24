import Graupel.Proof.LastMessage.MirLeft
import Graupel.Proof.Resharing.TopHost
import Graupel.Proof.Resharing.TopLog
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: what the log of the ideal game shows of each signing run -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under hashOf val_call)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Reshare.Runs
open Graupel.Mirror (Under)
open Graupel.Mirror (Did answers lists step_did stays_grown)
open Graupel.LastMessage (Stays)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β : Type}

theorem action_input {c : Core E L} {x : In L kem} {y : Input} (e : action c x = some (.sign y))
    (h : (∀ t, y ≠ .start t) ∧ ∀ S rid I msg, y ≠ .sign S rid I msg) : x = .inr (.inl y) := by
  rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | x | x
  case inl.sign.inl.inr => simp only [action] at e; split_ifs at e; cases e; exact (h.2 _ _ _ _ rfl).elim
  case inl.other.inl.inl => cases e; exact (h.1 _ rfl).elim
  case inr.inl => cases x <;> cases e <;> rfl
  all_goals first | cases e | (simp only [action] at e; split_ifs at e; cases e)
variable (F) in
/-- What a step does to the state of signing. -/
def Turned (μ : Table → Bytes → Bytes) (c : Core E L) (r : ℕ) (x : In L kem) (y : Out.Moved E L kem.CT) (l : Seen E) : Prop :=
  (∃ st x' z, c.held = some st ∧ action c x = some (.sign x') ∧ y = (.inl z.1, { c with held := some z.2 }) ∧
    Did F.base (μ st.secrets.table) st r x' z l) ∨
  y.1.isRight ∧ (y.2.held = c.held ∨ c.held = none ∧ ∀ st ∈ y.2.held, ∀ r, st.run r = .idle)
theorem step_calm (c : Core E L) (r) (x : In L kem) (h : ∀ y st, action c x = some (.sign y) → c.held ≠ some st) :
    Leaves (fun y => y.1.isRight ∧ (y.2.held = c.held ∨ c.held = none ∧ ∀ st ∈ y.2.held, ∀ r, st.run r = .idle)) (c.step r x) := by
  unfold Core.step
  dsimp only
  split
  · exact ⟨rfl, .inl rfl⟩
  · next e =>
    cases held : c.held
    exacts [⟨rfl, .inl held⟩, (h _ _ e held).elim]
  · split_ifs; swap; · exact ⟨rfl, .inl rfl⟩
    cases c.role _; · exact ⟨rfl, .inl rfl⟩
    refine Text.leaves_then (P := fun y => y.2.held = c.held) ?_ fun _ e => ⟨rfl, .inl e⟩
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact rfl
  · refine Text.leaves_then (P := fun y => y.2.held = c.held ∨ c.held = none ∧ ∀ st ∈ y.2.held, ∀ r, st.run r = .idle) ?_
      fun _ e => ⟨rfl, e⟩
    unfold advance
    dsimp only
    split
    case h_6 =>
      split_ifs with ok; swap; · exact .inl rfl
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact leaves_map _ fun _ => .inr ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, by rintro _ ⟨⟩ _; rfl⟩
    all_goals repeat' first
      | exact .inl rfl
      | refine leaves_map _ fun _ => .inl rfl
      | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
section
variable (μ : Bytes → Bytes) (w : Log (scheme F)) (core : Seat L → Core E L) (l : Seen E)
/-- The command of step W1 at the machine s. -/
abbrev signs (pk : PK) (s : Seat L) (S : Finset Party) (msg : Bytes) (rid : Digest) (I : Finset Attempt) : In L kem :=
  .inl (.sign ⟨⟨pk, committee s.1⟩, S.image (s.1, ·), msg, .inl (.inr (rid, I))⟩)
/-- Run r of the machine s opened commitments of the batch rid on the view v. -/
def Opening (s : Seat L) (r : ℕ) (t : Task) (rid v : Digest) : Prop := ∃ I msg v₀ k k',
  Event.step (S := scheme F) s r (signs w.pub.1.pk s t.signers msg rid I) (Sum.inl (Output.openers v k k')) [.release v] ∈ w.events ∧
    v = F.base.hash (.request v₀ I (μ msg)) ∧ .request v₀ I (μ msg) ∈ l
structure Shows : Prop where
  opened : ∀ s, ∀ st ∈ (core s).held, ∀ r t rid v m b kept, st.run r = .opened t rid v m b kept → Opening μ w l s r t rid v
  told : ∀ s, ∀ st ∈ (core s).held, ∀ r t rid v live, st.run r = .told t rid v live → ∃ v₁ o z, Opening μ w l s r t rid v₁ ∧
    Event.step (S := scheme F) s r (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) [] ∈ w.events ∧
    v = F.base.hash (.openers v₁ o) ∧ .openers v₁ o ∈ l
  spent : ∀ s r h S msg rid I v k k' n, Event.step (S := scheme F) s r (.inl (.sign ⟨h, S, msg, .inl (.inr (rid, I))⟩))
    (Sum.inl (Output.openers v k k')) n ∈ w.events → ∀ a ∈ I, ∃ st ∈ (core s).held, st.Spent rid a
  once : ∀ s r h S msg rid I v k k' n r' h' S' msg' I' v' j j' n',
    Event.step (S := scheme F) s r (.inl (.sign ⟨h, S, msg, .inl (.inr (rid, I))⟩)) (Sum.inl (Output.openers v k k')) n ∈ w.events →
    Event.step (S := scheme F) s r' (.inl (.sign ⟨h', S', msg', .inl (.inr (rid, I'))⟩)) (Sum.inl (Output.openers v' j j')) n' ∈
      w.events → ∀ a ∈ I, a ∈ I' → msg = msg'
end
theorem Shows.after {μ : Table → Bytes → Bytes} {w : Log (scheme F)} {core l l'} (h : Shows (μ w.pub.1) w core l) {s r} {x : In L kem}
    {y : Out.Moved E L kem.CT} (seat : (core s).seat = s) (table : (core s).table = w.pub.1)
    (own : ∀ st ∈ (core s).held, st.secrets.table = w.pub.1) (sub : l ⊆ l') (d : Turned F μ (core s) r x y l') :
    Shows (μ w.pub.1) (w.add (.step s r x y.1 (notes w.pub.1.pk y.1))) (update core s y.2) l' := by
  have old {j r' t rid v} (u : Opening (μ w.pub.1) w l j r' t rid v) :
      Opening (μ w.pub.1) (w.add (.step s r x y.1 (notes w.pub.1.pk y.1))) l' j r' t rid v :=
    let ⟨I, msg, v₀, k, k', a, b, m⟩ := u; ⟨I, msg, v₀, k, k', List.mem_cons_of_mem _ a, b, sub m⟩
  have run (j st) (m : st ∈ (update core s y.2 j).held) (r') : st.run r' = .idle ∨ (∃ st₀ ∈ (core j).held, st.run r' = st₀.run r') ∨
      j = s ∧ r' = r ∧ ∃ st₀ x' o, (core s).held = some st₀ ∧ action (core s) x = some (.sign x') ∧ y.1 = .inl o ∧
        Did F.base (μ w.pub.1) st₀ r x' (o, st) l' := by
    by_cases e : j = s
    swap; · rw [update_of_ne e] at m; exact .inr (.inl ⟨st, m, rfl⟩)
    subst e
    rw [update_self] at m
    rcases d with ⟨st₀, x', z, a, b, rfl, d⟩ | ⟨-, e | e⟩
    · cases m
      by_cases e : r' = r
      exacts [.inr (.inr ⟨rfl, e, st₀, x', z.1, a, b, rfl, own _ a ▸ d⟩), .inr (.inl ⟨st₀, a, d.others _ e⟩)]
    · exact .inr (.inl ⟨st, e ▸ m, rfl⟩)
    · exact .inl (e.2 st m r')
  have keep (j rid a) (u : ∃ st ∈ (core j).held, st.Spent rid a) : ∃ st ∈ (update core s y.2 j).held, st.Spent rid a := by
    by_cases e : j = s
    swap; · rwa [update_of_ne e]
    subst e
    rw [update_self]
    obtain ⟨st, m, u⟩ := u
    rcases d with ⟨st₀, x', z, b, -, rfl, d⟩ | ⟨-, e | e⟩
    · cases b.symm.trans m; exact ⟨_, rfl, d.spent _ _ u⟩
    · exact ⟨st, e ▸ m, u⟩
    · cases e.1.symm.trans m
  have new {hd S msg rid I v k k'} (a : x = .inl (.sign ⟨hd, S, msg, .inl (.inr (rid, I))⟩)) (b : y.1 = .inl (.openers v k k')) :
      ∀ a ∈ I, (¬ ∃ st ∈ (core s).held, st.Spent rid a) ∧ ∃ st ∈ (update core s y.2 s).held, st.Spent rid a := by
    rcases d with ⟨st₀, x', z, p, q, rfl, d⟩ | ⟨e, -⟩
    swap; · rw [b] at e; cases e
    obtain ⟨_, _, _, _, rfl, u⟩ := d.taken _ _ _ (Sum.inl.inj b)
    cases a.symm.trans (action_sign q)
    exact fun a m => ⟨fun ⟨_, n, z⟩ => (u a m).1 (by cases p.symm.trans n; exact z), _, by rw [update_self]; rfl, (u a m).2⟩
  refine ⟨fun j st m r' t rid v n b kept u => ?_, fun j st m r' t rid v live u => ?_, fun j r' hd S msg rid I v k k' n u a m => ?_,
    fun j r₁ hd S msg rid I v k k' n r₂ hd' S' msg' I' v' q q' n' u u' a m m' => ?_⟩
  · obtain z | ⟨st₀, m₀, z⟩ | ⟨rfl, rfl, st₀, x', o, p, q, out, d⟩ := run j st m r'
    · cases z.symm.trans u
    · exact old (h.opened _ _ m₀ _ _ _ _ _ _ _ (z.symm.trans u))
    obtain z | ⟨I, msg, v₀, k, k', rfl, rfl, a, b⟩ := d.opened _ _ _ _ _ _ u
    · exact old (h.opened _ _ p _ _ _ _ _ _ _ (z.trans u))
    refine ⟨I, msg, v₀, k, k', List.mem_cons.2 (.inl ?_), a, b⟩
    rw [action_sign q, out, seat, table]; rfl
  · obtain z | ⟨st₀, m₀, z⟩ | ⟨rfl, rfl, st₀, x', o, p, q, out, d⟩ := run j st m r'
    · cases z.symm.trans u
    · obtain ⟨v₁, o, q, a, b, z⟩ := h.told _ _ m₀ _ _ _ _ _ (z.symm.trans u)
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, z.1, sub z.2⟩
    obtain z | ⟨v₁, n, b, kept, o, e, z, rfl, rfl, a⟩ := d.told _ _ _ _ u
    · obtain ⟨v₁, o, q, a, b, z⟩ := h.told _ _ p _ _ _ _ _ (z.trans u)
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, z.1, sub z.2⟩
    refine ⟨v₁, o, e, old (h.opened _ _ p _ _ _ _ _ _ _ z), List.mem_cons.2 (.inl ?_), a⟩
    rw [action_input q ⟨nofun, nofun⟩, out]; rfl
  · rcases List.mem_cons.1 u with z | z
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact (new a'.symm b'.symm a m).2
    · exact keep _ _ _ (h.spent _ _ _ _ _ _ _ _ _ _ _ z a m)
  · rcases List.mem_cons.1 u with z | z <;> rcases List.mem_cons.1 u' with z' | z'
    · cases ((Event.step.inj z).2.2.1).trans (Event.step.inj z').2.2.1.symm; rfl
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact ((new a'.symm b'.symm a m).1 (h.spent _ _ _ _ _ _ _ _ _ _ _ z' a m')).elim
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z'
      exact ((new a'.symm b'.symm a m').1 (h.spent _ _ _ _ _ _ _ _ _ _ _ z a m)).elim
    · exact h.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z z' a m m'
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {s : Seat L}
variable (g κ) in
/-- The μ of a message under the public key of a table. -/
def muAt (t : Table) : Bytes → Bytes := muOf (fun y => (g.bare κ).ora (.H y)) t.pk
theorem val_stays {P : α → Seen E → Prop} (p : Code E α) (X) : ∀ l v, Stays (answers F.base (g.bare κ).ora) lists P p l.base →
    Hop.val (g.leftAsk κ k s) X (p.via signing) (l, v) ≤
      Hop.val (g.leftAsk κ k s) (fun y u => if P y u.1.base then X y u else 0) (p.via signing) (l, v) := by
  induction p with
  | ret a =>
    intro l v h
    show Hop.val _ _ (.ret a) _ ≤ Hop.val _ _ (.ret a) _
    rw [val_ret, val_ret, if_pos (show P a l.base from h)]
  | draw q f ih => exact fun l v h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b l v (h b)).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro l v h
    cases x <;> refine (val_ask ..).trans_le (le_of_le_of_eq (avg_le_avg fun r m => ?_) (val_ask ..).symm)
    · cases (PMF.mem_support_pure_iff ..).1 m; exact ih _ l v (h _ (g.cells_ora ..))
    · cases (PMF.mem_support_pure_iff ..).1 m; exact ih _ _ v (h _ rfl)
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ih _ l _ (h _ trivial)
theorem val_grown (p : Steps E L kem.CT α) (X) (l₀ : Trace E L) : ∀ u, Grown l₀ u.1 → Hop.val (g.leftAsk κ k s) X p u ≤
    Hop.val (g.leftAsk κ k s) (fun y u => if Grown l₀ u.1 then X y u else 0) p u := by
  induction p with
  | ret a => intro u h; rw [val_ret, val_ret, if_pos h]
  | draw q f ih => exact fun u h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b u h).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    refine fun u h => (val_ask ..).trans_le (le_of_le_of_eq (avg_le_avg fun r m => ih _ _ ?_) (val_ask ..).symm)
    have := g.ask_grown κ k s x u r m
    exact ⟨List.Subset.trans h.1 this.1, h.2.trans this.2⟩
theorem val_leaves {σ Q : Type} {R : Q → Type} {M : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {G : α → Prop} (h : Leaves G p) (X t) :
    Hop.val M X p t ≤ Hop.val M (fun y u => if G y then X y u else 0) p t := by
  induction p generalizing t with
  | ret y => rw [val_ret, val_ret, if_pos (show G y from h)]
  | draw q f ih => exact (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (h b) t).trans_eq (val_draw ..).symm)
  | ask x f ih => exact (val_ask ..).trans_le ((avg_le_avg fun r _ => ih r.1 (h r.1) r.2).trans_eq (val_ask ..).symm)
theorem val_le {σ Q : Type} {R : Q → Type} {M : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {X X' t}
    (h : ∀ y u, X y u ≤ X' y u) : Hop.val M X p t ≤ Hop.val M X' p t := avg_le_avg fun r _ => h r.1 r.2
theorem val_turned (c : Core E L) (r) (x : In L kem) (X l v) : Hop.val (g.leftAsk κ k s) X (c.step r x) (l, v) ≤
    Hop.val (g.leftAsk κ k s) (fun y u => if Turned F (g.muAt κ) c r x y u.1.base then X y u else 0) (c.step r x) (l, v) := by
  by_cases sign : ∃ y st, action c x = some (.sign y) ∧ c.held = some st
  · obtain ⟨y, st, e, held⟩ := sign
    simp only [Core.step, e, held, Option.elim]
    refine (val_map ..).trans_le (((val_stays _ _ l v (step_did ..)).trans (val_le fun z u => ?_)).trans_eq (val_map ..).symm)
    split_ifs with a b
    exacts [le_rfl, (b (.inl ⟨st, y, z, held, e, rfl, a⟩)).elim, zero_le, le_rfl]
  · refine (val_leaves (step_calm c r x fun y st e held => sign ⟨y, st, e, held⟩) ..).trans (val_le fun z u => ?_)
    split_ifs with a b
    exacts [le_rfl, (b (.inr a)).elim, zero_le, le_rfl]
/-- Each move of the ideal game keeps what the log shows. -/
theorem Rel.shows {moment a v H d site w P} (h : g.Rel κ k.2 a v H d site w P) (u : Shows (g.muAt κ a.log.pub.1) a.log a.core a.trace.base)
    (x : Move (scheme F)) (Φ) : avg ((g.leftGame moment κ).host x (a, (k.1, v), k.2)) Φ ≤
      avg ((g.leftGame moment κ).host x (a, (k.1, v), k.2)) fun r =>
        if Shows (g.muAt κ r.2.1.log.pub.1) r.2.1.log r.2.1.core r.2.1.trace.base then Φ r else 0 := by
  cases x with
  | oracle z => refine (left_oracle ..).trans_le (le_of_le_of_eq ?_ (left_oracle ..).symm); exact (if_pos u).ge
  | corrupt i => refine (left_corrupt ..).trans_le (le_of_le_of_eq ?_ (left_corrupt ..).symm); exact (if_pos u).ge
  | ideal _ x => exact x.elim
  | step s r x =>
    rw [left_step, left_step]
    split_ifs with ok
    swap; · rfl
    have hs : s ∉ C := fun m => ok.1 ((h.facts.corrupt s).2 m)
    refine (val_grown _ _ a.trace _ (.refl _)).trans ((val_turned ..).trans (val_le fun z t => ?_))
    split_ifs with b c e
    · rfl
    · exact (e (u.after (h.tidy.seat s) (h.tidy.table s) (fun st m => (h.ties.book.held s hs st m).2.2.2.1.trans h.pub.symm) c.1 b)).elim
    all_goals exact zero_le
end Tables
end Graupel.Reshare.Mirror
