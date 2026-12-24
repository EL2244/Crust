import Graupel.Proof.Resharing.LastMessageLeft
import Graupel.Proof.Strong.MirLeft
import Graupel.Reshare.Strong.Proof.Picks
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the log gives each machine's bodies and picks -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Mirror (Made pickVal step_made step_did)
open Graupel.Reshare.Mirror (In action_input action_sign)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}

/-! ## The bodies in the log -/
def commitAt (c : Seat L) (rid : Digest) : Event (scheme F) → Option ℕ
  | .step c' run _ (.inl (.commitments rid' _)) _ => if c' = c ∧ rid' = rid then some run else none
  | _ => none
def doneAt (c : Seat L) (run : ℕ) : Event (scheme F) → Option Bodies
  | .step c' run' (.inr (.inl (.bodies x))) (.inl .done) _ => if c' = c ∧ run' = run then some x else none
  | _ => none
def runOf (w : Log (scheme F)) (c : Seat L) (rid : Digest) : Option ℕ := w.events.findSome? (commitAt c rid)
theorem bodiesOf_eq (w : Log (scheme F)) (c rid) :
    bodiesOf w c rid = (runOf w c rid).bind fun run => w.events.findSome? (doneAt c run) := rfl
theorem commitAt_some {c rid ρ} {e : Event (scheme F)} (h : commitAt c rid e = some ρ) :
    ∃ x y n, e = .step c ρ x (Sum.inl (Output.commitments rid y)) n := by
  unfold commitAt at h; split at h
  · split_ifs at h with u; cases h; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, _, rfl⟩
  · cases h
theorem doneAt_some {c ρ b} {e : Event (scheme F)} (h : doneAt c ρ e = some b) : ∃ x n, e = .step c ρ x (Sum.inl Output.done) n := by
  unfold doneAt at h; split at h
  · split_ifs at h with u; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, rfl⟩
  · cases h
/-- Accepted bodies stay as the log shows them. -/
def Stable (w w' : Log (scheme F)) : Prop := ∀ i rid b, bodiesOf w i rid = some b → bodiesOf w' i rid = some b

/-! ## The runs and batches of signing -/
/-- A machine with no share has no run of signing and no batch. -/
def runs (c : Core E L) (r : ℕ) : Run E := c.held.elim .idle (·.run r)
def batches (c : Core E L) (rid : Digest) : Option (Batch E) := c.held.bind (·.batch rid)
variable (ora : (z : Oracle) → z.Ans)
structure Kept (w : Log (scheme F)) (core : Seat L → Core E L) (l : Seen E) : Prop where
  started : ∀ i r, runs (core i) r ≠ .idle → ∃ t, w.Started i r t
  commit : ∀ i r x rid y n, Event.step (S := scheme F) i r x (Sum.inl (Output.commitments rid y)) n ∈ w.events →
    (runs (core i) r = .bound rid ∨ runs (core i) r = .idle) ∧ (∃ t, w.Started i r t) ∧ batches (core i) rid ≠ none
  done : ∀ i r x n, Event.step (S := scheme F) i r x (Sum.inl Output.done) n ∈ w.events → runs (core i) r = .idle ∧ ∃ t, w.Started i r t
  bound : ∀ i r rid, runs (core i) r = .bound rid → runOf w i rid = some r
  ready : ∀ i rid t v b kept, batches (core i) rid = some (.ready t v b kept) → bodiesOf w i rid = some b
  opened : ∀ i r t rid v m b kept, runs (core i) r = .opened t rid v m b kept → bodiesOf w i rid = some b ∧
    ∃ v₀ I, v = F.base.hash (.request v₀ I m) ∧ .request v₀ I m ∈ l
  told : ∀ i r t rid v live, runs (core i) r = .told t rid v live → ∃ v₀ I m b o, bodiesOf w i rid = some b ∧
    .request v₀ I m ∈ l ∧ v = F.base.hash (.openers (F.base.hash (.request v₀ I m)) o) ∧ .openers (F.base.hash (.request v₀ I m)) o ∈ l ∧
    ∀ a k, live a = some k → pickVal ora w.pub.1.A m t.signers rid b o a = some (some k.2)
variable (F) in
/-- A step is a step of signing on the held state, or it changes no run of signing and no batch. -/
def Trod (c : Core E L) (r : ℕ) (x : In L kem) (y : Out.Moved E L kem.CT) (l : Seen E) : Prop :=
  (∃ s x' z, c.held = some s ∧ action c x = some (.sign x') ∧ y = (.inl z.1, { c with held := some z.2 }) ∧
    (∀ r' ≠ r, z.2.run r' = s.run r') ∧ Made F.base ora s r x' z l) ∨
  y.1.isRight ∧ runs y.2 = runs c ∧ batches y.2 = batches c
theorem step_still (c : Core E L) (r) (x : In L kem) (h : ∀ y st, action c x = some (.sign y) → c.held ≠ some st) :
    Leaves (fun y => y.1.isRight ∧ runs y.2 = runs c ∧ batches y.2 = batches c) (c.step r x) := by
  have same {c' : Core E L} (e : c'.held = c.held) : runs c' = runs c ∧ batches c' = batches c := by unfold runs batches; rw [e]; exact ⟨rfl, rfl⟩
  unfold Core.step
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · next e =>
    cases held : c.held
    exacts [⟨rfl, rfl, rfl⟩, (h _ _ e held).elim]
  · split_ifs; swap; · exact ⟨rfl, rfl, rfl⟩
    cases c.role _; · exact ⟨rfl, rfl, rfl⟩
    refine Text.leaves_then (P := fun y => y.2.held = c.held) ?_ fun _ e => ⟨rfl, same e⟩
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact rfl
  · refine Text.leaves_then (P := fun y => runs y.2 = runs c ∧ batches y.2 = batches c) ?_ fun _ e => ⟨rfl, e⟩
    unfold advance
    dsimp only
    split
    case h_6 =>
      split_ifs with ok; swap; · exact same rfl
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      refine leaves_map _ fun _ => ?_
      unfold runs batches
      rw [Option.isNone_iff_eq_none.1 ok.2.2.2]
      exact ⟨rfl, rfl⟩
    all_goals repeat' first
      | exact same rfl
      | refine leaves_map _ fun _ => same rfl
      | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
variable {ora} {w : Log (scheme F)} {core : Seat L → Core E L} {l l' : Seen E}
theorem Kept.after (h : Kept ora w core l) {i r n} {x : In L kem} {y : Out.Moved E L kem.CT} (sub : l ⊆ l')
    (ok : x.isLeft → ∀ t, ¬ w.Started i r t) (own : ∀ s ∈ (core i).held, s.secrets.table = w.pub.1) (trod : Trod F ora (core i) r x y l') :
    Kept ora (w.add (.step i r x y.1 n)) (update core i y.2) l' ∧ Stable w (w.add (.step i r x y.1 n)) := by
  obtain ⟨s, x', z, r₀, b₀, r₁, b₁, keep, d, e⟩ : ∃ (s : State E) (x' : Input) (z : Output × State E), runs (core i) = s.run ∧
      batches (core i) = s.batch ∧ runs y.2 = z.2.run ∧ batches y.2 = z.2.batch ∧ (∀ r' ≠ r, z.2.run r' = s.run r') ∧
      Made F.base ora s r x' z l' ∧ (y.1 = .inl z.1 ∧ action (core i) x = some (.sign x') ∧ s.secrets.table = w.pub.1 ∨
        y.1.isRight ∧ z = (.refused, s)) := by
    rcases trod with ⟨s, x', z, held, a, rfl, keep, d⟩ | ⟨a, b, c⟩
    · exact ⟨s, x', z, by unfold runs; rw [held]; rfl, by unfold batches; rw [held]; rfl, rfl, rfl, keep, d, .inl ⟨rfl, a, own s held⟩⟩
    · exact ⟨⟨⟨0, 0, 0, w.pub.1, 0, 0, 0⟩, runs (core i), batches (core i)⟩, .values fun _ => none, (.refused, _), rfl, rfl, b, c,
        fun _ _ => rfl, .refuse, .inr ⟨a, rfl⟩⟩
  clear trod own
  generalize hw : w.add (.step i r x y.1 n) = w'
  have ev : w'.events = .step i r x y.1 n :: w.events := hw ▸ rfl
  have pub : w'.pub = w.pub := hw ▸ rfl
  generalize hc : update core i y.2 = core'
  have me : runs (core' i) = z.2.run ∧ batches (core' i) = z.2.batch := by rw [← hc, update_self]; exact ⟨r₁, b₁⟩
  have off (j) (u : j ≠ i) : core' j = core j := hc ▸ update_of_ne u ..
  have out {o} (u : y.1 = .inl o) : z.1 = o := e.elim (fun v => Sum.inl.inj (v.1.symm.trans u)) fun v => by rw [u] at v; cases v.1
  have said (u : z.1 ≠ .refused) : y.1 = .inl z.1 ∧ action (core i) x = some (.sign x') ∧ s.secrets.table = w.pub.1 :=
    e.resolve_right fun v => u (v.2 ▸ rfl)
  have left (u : (∃ t, x' = .start t) ∨ ∃ S rid I m, x' = .sign S rid I m) : z = (.refused, s) ∨ ∃ t, x = .inl t := by
    refine e.symm.imp (·.2) fun v => ?_
    rcases u with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
    exacts [⟨_, Out.action_batch v.2.1⟩, ⟨_, action_sign v.2.1⟩]
  have run (j r') : runs (core' j) r' = runs (core j) r' ∨ j = i ∧ r' = r ∧ runs (core' j) r' = z.2.run r := by
    by_cases u : j = i
    · subst u; rw [me.1, r₀]
      by_cases v : r' = r
      exacts [.inr ⟨rfl, v, by rw [v]⟩, .inl (keep _ v)]
    · exact .inl (by rw [off j u])
  have grow {j r'} (u : ∃ t, w.Started j r' t) : ∃ t, w'.Started j r' t := let ⟨t, o, n, m⟩ := u; ⟨t, o, n, ev ▸ .tail _ m⟩
  have rest (u : runs (core i) r = .idle) (v : ∃ t, w.Started i r t) : z = (.refused, s) := by
    obtain q | q := d.idle (r₀ ▸ u)
    · exact q
    obtain q | ⟨t, rfl⟩ := left q
    · exact q
    · obtain ⟨t', v⟩ := v; exact (ok rfl t' v).elim
  have batch (j rid) (u : batches (core j) rid ≠ none) : batches (core' j) rid ≠ none := by
    by_cases v : j = i
    · subst v; rw [me.2]; exact d.batch _ (b₀ ▸ u)
    · rwa [off j v]
  have places (j rid ρ) (u : runOf w j rid = some ρ) : runOf w' j rid = some ρ := by
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, _, rfl⟩ := commitAt_some v
    unfold runOf; rw [ev]
    cases k : commitAt (F := F) j rid (.step i r x y.1 n) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some ρ' =>
      obtain ⟨_, _, _, q⟩ := commitAt_some k
      obtain ⟨rfl, -, -, o, -⟩ := Event.step.inj q
      exact ((h.commit _ _ _ _ _ _ m).2.2 (b₀ ▸ (d.commit _ _ (out o)).1)).elim
  have stable : Stable w w' := fun j rid b u => by
    rw [bodiesOf_eq] at u ⊢
    obtain ⟨ρ, a, u⟩ := Option.bind_eq_some_iff.1 u
    rw [places j rid ρ a, ev]
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, rfl⟩ := doneAt_some v
    cases k : doneAt (F := F) j ρ (.step i r x y.1 n) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some b' =>
      obtain ⟨_, _, q⟩ := doneAt_some k
      obtain ⟨rfl, rfl, -, o, -⟩ := Event.step.inj q
      obtain ⟨_, v, -⟩ := d.done (out o)
      cases (r₀ ▸ (h.done _ _ _ _ m).1 :).symm.trans v
  have begun (u : s.run r ≠ .idle) : ∃ t, w'.Started i r t := grow (h.started _ _ (r₀ ▸ u))
  refine ⟨⟨fun j r' u => ?_, fun j r' x₀ rid q n m => ?_, fun j r' x₀ n m => ?_, fun j r' rid u => ?_, fun j rid t v b kept u => ?_,
    fun j r' t rid v m b kept u => ?_, fun j r' t rid v live u => ?_⟩, stable⟩
  · obtain q | ⟨rfl, rfl, q⟩ := run j r'
    · exact grow (h.started _ _ (q ▸ u))
    by_cases v : s.run r' = .idle
    swap; · exact begun v
    obtain a | ⟨t, rfl⟩ := (d.idle v).elim .inl left
    · rw [a] at q; exact (u (q.trans v)).elim
    · exact ⟨t, y.1, n, by rw [ev]; exact .head _⟩
  · rcases List.mem_cons.1 (ev ▸ m) with k | k
    · obtain ⟨rfl, rfl, -, o, -⟩ := Event.step.inj k
      obtain ⟨-, early, a, b⟩ := d.commit _ _ (out o.symm)
      exact ⟨.inl (me.1 ▸ a), begun fun v => by rw [v] at early; exact early, me.2 ▸ b⟩
    · obtain ⟨a, b, c⟩ := h.commit _ _ _ _ _ _ k
      refine ⟨?_, grow b, batch _ _ c⟩
      obtain v | ⟨rfl, rfl, v⟩ := run j r' <;> rw [v]
      · exact a
      rcases a with a | a
      exacts [d.stay _ (r₀ ▸ a), .inr (by rw [rest a b]; exact r₀ ▸ a)]
  · rcases List.mem_cons.1 (ev ▸ m) with k | k
    · obtain ⟨rfl, rfl, -, o, -⟩ := Event.step.inj k
      obtain ⟨_, a, b⟩ := d.done (out o.symm)
      exact ⟨me.1 ▸ b, begun (a.trans_ne nofun)⟩
    · obtain ⟨a, b⟩ := h.done _ _ _ _ k
      refine ⟨?_, grow b⟩
      obtain v | ⟨rfl, rfl, v⟩ := run j r'
      · exact v.trans a
      · exact v.trans (by rw [rest a b]; exact r₀ ▸ a)
  · obtain v | ⟨rfl, rfl, v⟩ := run j r'
    · exact places _ _ _ (h.bound _ _ _ (v.symm.trans u))
    obtain q | ⟨_, q⟩ := d.bound _ (v.symm.trans u)
    · exact places _ _ _ (h.bound _ _ _ (r₀ ▸ q))
    · unfold runOf
      rw [ev, (said (q.trans_ne nofun)).1, q]
      exact (List.findSome?_cons ..).trans (by simp [commitAt])
  · by_cases v : j = i
    swap; · exact stable _ _ _ (h.ready _ _ _ _ _ _ (off j v ▸ u))
    subst v
    obtain ⟨_, q⟩ | ⟨o, q, rfl⟩ := d.ready _ _ _ _ _ (me.2 ▸ u)
    · exact stable _ _ _ (h.ready _ _ _ _ _ _ (b₀ ▸ q))
    · obtain ⟨a, b, -⟩ := said (o.trans_ne nofun)
      rw [bodiesOf_eq, places _ _ _ (h.bound _ _ _ (r₀ ▸ q)), ev, a, o, action_input b ⟨nofun, nofun⟩]
      exact (List.findSome?_cons ..).trans (by simp [doneAt])
  · have old (q : runs (core j) r' = .opened t rid v m b kept) : bodiesOf w' j rid = some b ∧
        ∃ v₀ I, v = F.base.hash (.request v₀ I m) ∧ .request v₀ I m ∈ l' :=
      (h.opened _ _ _ _ _ _ _ _ q).imp (stable _ _ _) fun ⟨v₀, I, a, k⟩ => ⟨v₀, I, a, sub k⟩
    obtain k | ⟨rfl, rfl, k⟩ := run j r'
    · exact old (k.symm.trans u)
    obtain q | ⟨v₀, _, I, q, a⟩ := d.opened _ _ _ _ _ _ (k.symm.trans u)
    · exact old (r₀ ▸ q.trans (k.symm.trans u))
    · exact ⟨stable _ _ _ (h.ready _ _ _ _ _ _ (b₀ ▸ q)), v₀, I, a⟩
  · rw [pub]
    have old (q : runs (core j) r' = .told t rid v live) : ∃ v₀ I m b o, bodiesOf w' j rid = some b ∧ HashInput.request v₀ I m ∈ l' ∧
        v = F.base.hash (.openers (F.base.hash (.request v₀ I m)) o) ∧ HashInput.openers (F.base.hash (.request v₀ I m)) o ∈ l' ∧
        ∀ a k, live a = some k → pickVal ora w.pub.1.A m t.signers rid b o a = some (some k.2) :=
      let ⟨v₀, I, m, b, o, a₁, a₂, a₃, a₄, a₅⟩ := h.told _ _ _ _ _ _ q; ⟨v₀, I, m, b, o, stable _ _ _ a₁, sub a₂, a₃, sub a₄, a₅⟩
    obtain k | ⟨rfl, rfl, k⟩ := run j r'
    · exact old (k.symm.trans u)
    obtain q | ⟨v₁, m, b, kept, o, q, a₁, a₂, a₃⟩ := d.told _ _ _ _ (k.symm.trans u)
    · exact old (r₀ ▸ q.trans (k.symm.trans u))
    obtain ⟨c, v₀, I, rfl, c'⟩ := h.opened _ _ _ _ _ _ _ _ (r₀ ▸ q)
    have table : s.secrets.table = w.pub.1 := e.elim (·.2.2) fun a => by
      rw [a.2] at k; cases q.symm.trans (k.symm.trans u)
    exact ⟨v₀, I, m, b, o, stable _ _ _ c, sub c', a₁, a₂, table ▸ a₃⟩
theorem Kept.start (ek) (t : Table) (x l) : Kept ora (⟨(t, ek), C.toList.map .corrupt⟩ : Log (scheme F)) (cores F ek t x) l := by
  have empty {i r x o n} : Event.step (S := scheme F) i r x o n ∉ C.toList.map (Event.corrupt (S := scheme F)) := by simp
  have idle (s r) : runs (cores F ek t x s) r = .idle := by simp only [runs, cores]; split_ifs <;> rfl
  have none (s r) : batches (cores F ek t x s) r = none := by simp only [batches, cores]; split_ifs <;> rfl
  exact ⟨fun _ _ u => (u (idle ..)).elim, fun _ _ _ _ _ _ m => (empty m).elim, fun _ _ _ _ m => (empty m).elim,
    fun _ _ _ u => (nomatch (idle ..).symm.trans u), fun _ _ _ _ _ _ u => (nomatch (none ..).symm.trans u),
    fun _ _ _ _ _ _ _ _ u => (nomatch (idle ..).symm.trans u), fun _ _ _ _ _ _ u => nomatch (idle ..).symm.trans u⟩
end Graupel.Reshare.Strong
