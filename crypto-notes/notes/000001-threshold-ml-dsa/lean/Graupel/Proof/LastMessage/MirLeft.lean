import Graupel.Proof.LastMessage.QuietTool
import Graupel.Proof.Top.MirTopStep
open Graupel.Proof
/-! # Graupel: what the log of the ideal game shows of each signing run -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α β : Type}
open Graupel.LastMessage (Stays)

/-! ## One step of a party -/
/-- Attempt a of the batch rid can no longer be opened. -/
def _root_.Graupel.State.Spent (s : State E) (rid : Digest) (a : Attempt) : Prop :=
  s.batch rid = some .dropped ∨ ∃ t v x kept, s.batch rid = some (.ready t v x kept) ∧ kept a = none
theorem spent_store {s : State E} {rid b} (h : ∀ a, s.Spent rid a → b = .dropped ∨ ∃ t v x kept, b = .ready t v x kept ∧ kept a = none)
    (rid' a) (u : s.Spent rid' a) : (s.store rid b).Spent rid' a := by
  unfold State.Spent State.store
  by_cases e : rid' = rid
  · subst e; simpa only [update_self, Option.some.injEq] using h a u
  · simp only [update_of_ne e]; exact u
variable (F) in
def answers (ora : (z : Oracle) → z.Ans) : (x : Call E) → x.Ans → Prop
  | .oracle z, r => r = ora z
  | .hash x, r => r = F.hash x
  | .prf .., _ => True
def lists : (x : Call E) → x.Ans → Seen E → Seen E | .hash x, _, l => x :: l | _, _, l => l
section
variable {ora : (z : Oracle) → z.Ans} {P : β → Seen E → Prop} {l : Seen E}
theorem stays_grown (p : Code E α) (l₀ : Seen E) : ∀ l, l₀ ⊆ l → Stays (answers F ora) lists (fun _ l' => l₀ ⊆ l') p l := by
  induction p with
  | ret a => exact fun _ h => h
  | draw _ k ih => exact fun l h b => ih b l h
  | ask x k ih => exact fun l h r _ => ih r _ (by cases x; exacts [h, List.subset_cons_of_subset _ h, h])
theorem stays_then {p : Code E α} {k : α → Code E β} (h : ∀ a l', l ⊆ l' → Stays (answers F ora) lists P (k a) l') :
    Stays (answers F ora) lists P (p >>= k) l := .bind ((stays_grown p l l (List.Subset.refl _)).mono h)
theorem stays_over {p : Code E α} {k : α → β} (h : ∀ a l', l ⊆ l' → P (k a) l') :
    Stays (answers F ora) lists P (k <$> p) l := stays_then h
theorem stays_hash {x} {k : Digest → Code E β} (h : Stays (answers F ora) lists P (k (F.hash x)) (x :: l)) :
    Stays (answers F ora) lists P (hash x >>= k) l := fun _ e => (e : _ = _) ▸ h
theorem stays_digest {pk m} {k : Bytes → Code E β} (h : Stays (answers F ora) lists P (k (muOf (fun y => ora (.H y)) pk m)) l) :
    Stays (answers F ora) lists P (digest shake pk m >>= k) l := fun _ e _ e' => by cases (e : _ = _); cases (e' : _ = _); exact h
end
variable (F) in
/-- What a step of run r on the input x leaves: the output and state y, and the list l of hashed inputs. -/
structure Did (μ : Bytes → Bytes) (s : State E) (r : ℕ) (x : Input) (y : Output × State E) (l : Seen E) : Prop where
  secrets : y.2.secrets = s.secrets
  others : ∀ r', r' ≠ r → y.2.run r' = s.run r'
  spent : ∀ rid a, s.Spent rid a → y.2.Spent rid a
  opened : ∀ t rid v m b kept, y.2.run r = .opened t rid v m b kept → s.run r = y.2.run r ∨ ∃ I msg v₀ k k',
    x = .sign t.signers rid I msg ∧ y.1 = .openers v k k' ∧ v = F.hash (.request v₀ I (μ msg)) ∧ .request v₀ I (μ msg) ∈ l
  told : ∀ t rid v live, y.2.run r = .told t rid v live → s.run r = y.2.run r ∨ ∃ v₁ m b kept o z,
    s.run r = .opened t rid v₁ m b kept ∧ x = .openers o ∧ y.1 = .valueShares z ∧ v = F.hash (.openers v₁ o) ∧ .openers v₁ o ∈ l
  taken : ∀ v k k', y.1 = .openers v k k' → ∃ S rid I msg, x = .sign S rid I msg ∧ ∀ a ∈ I, ¬ s.Spent rid a ∧ y.2.Spent rid a
section
variable {μ : Bytes → Bytes} {s : State E} {r : ℕ} {x : Input} {l : Seen E} {o : Output} {u : Run E}
theorem put_run : (s.put r u).run r = u := update_self ..
theorem Did.refuse : Did F μ s r x (.refused, s) l :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl, nofun⟩
theorem Did.put (a : ∀ t rid v m b kept, u ≠ .opened t rid v m b kept) (b : ∀ t rid v live, u ≠ .told t rid v live)
    (c : ∀ v k k', o ≠ .openers v k k') : Did F μ s r x (o, s.put r u) l :=
  ⟨rfl, fun _ e => update_of_ne e .., fun _ _ => id, fun _ _ _ _ _ _ e => (a _ _ _ _ _ _ (put_run.symm.trans e)).elim,
    fun _ _ _ _ e => (b _ _ _ _ (put_run.symm.trans e)).elim, fun _ _ _ e => (c _ _ _ e).elim⟩
theorem Did.store {rid w} (a : ∀ t rid v m b kept, u ≠ .opened t rid v m b kept) (b : ∀ t rid v live, u ≠ .told t rid v live)
    (c : ∀ v k k', o ≠ .openers v k k') (d : w = .dropped ∨ ∀ a, ¬ s.Spent rid a) : Did F μ s r x (o, (s.put r u).store rid w) l :=
  { Did.put (F := F) (μ := μ) (s := s) (r := r) (x := x) (l := l) a b c with
    spent := spent_store (s := s.put r u) fun i z => d.elim .inl fun d => (d i z).elim
    taken := fun _ _ _ e => (c _ _ _ e).elim }
end
theorem step_did (ora : (z : Oracle) → z.Ans) (s : State E) (r : ℕ) (x : Input) (l : Seen E) :
    Stays (answers F ora) lists (Did F (muOf (fun y => ora (.H y)) s.secrets.table.pk) s r x) (step s r x) l := by
  unfold step
  dsimp only
  split
  case h_3 =>
    split_ifs
    swap; · exact Did.put nofun nofun nofun
    refine stays_then fun y _ _ => ?_
    cases y
    · exact Did.put nofun nofun nofun
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => ?_
    split_ifs with u
    · refine stays_then fun _ _ _ => Did.store nofun nofun nofun (.inr fun a z => ?_)
      rcases z with z | ⟨_, _, _, _, z, -⟩ <;> cases u.2.symm.trans z
    · exact Did.put nofun nofun nofun
  case h_4 =>
    split
    · next e =>
      split_ifs
      · refine stays_over fun _ _ _ => Did.store nofun nofun nofun (.inr fun a z => ?_)
        rcases z with z | ⟨_, _, _, _, z, -⟩ <;> cases e.symm.trans z
      · exact Did.store nofun nofun nofun (.inl rfl)
    · exact Did.refuse
  case h_5 signers rid I msg _ =>
    split
    · next t view b kept e =>
      split_ifs with u
      swap; · exact Did.refuse
      refine stays_digest (stays_hash (stays_then fun y l' sub => ⟨rfl, fun _ e => update_of_ne e .., spent_store fun a z => ?_,
        fun _ _ _ _ _ _ z => .inr ?_, fun _ _ _ _ z => ?_, fun _ _ _ _ => ⟨_, _, _, _, rfl, fun a m => ⟨fun z => ?_, ?_⟩⟩⟩))
      · rcases z with z | ⟨_, _, _, _, z, k⟩ <;> cases e.symm.trans z
        exact .inr ⟨_, _, _, _, rfl, by simp only [k, ite_self]⟩
      · cases put_run.symm.trans z
        exact ⟨I, msg, view, _, _, by rw [u.1], rfl, rfl, sub List.mem_cons_self⟩
      · cases put_run.symm.trans z
      · rcases z with z | ⟨_, _, _, _, z, k⟩ <;> cases e.symm.trans z
        have := u.2.2 a m; rw [k] at this; cases this
      · exact .inr ⟨_, _, _, _, update_self .., if_pos m⟩
    · exact Did.refuse
  case h_6 e =>
    split_ifs
    rotate_left
    · exact Did.store nofun nofun nofun (.inl rfl)
    · exact Did.refuse
    refine stays_then fun _ _ _ => ?_
    split_ifs
    · exact Did.store nofun nofun nofun (.inl rfl)
    refine stays_hash (stays_over fun _ _ sub => ⟨rfl, fun _ e => update_of_ne e .., fun _ _ => id, fun _ _ _ _ _ _ z => ?_,
      fun _ _ _ _ z => .inr ?_, nofun⟩) <;> cases put_run.symm.trans z
    exact ⟨_, _, _, _, _, _, e, rfl, rfl, rfl, sub List.mem_cons_self⟩
  case h_1 =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      Did.put nofun nofun nofun, Did.refuse]
  case h_2 => split_ifs <;> exact Did.put nofun nofun nofun
  case h_7 =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_over fun _ _ _ => Did.put nofun nofun nofun,
      Did.store nofun nofun nofun (.inl rfl), Did.refuse]
  case h_8 => exact Did.refuse

/-! ## The log -/
namespace Ground
variable (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E)
/-- Run r of party i opened commitments of the batch rid on the view v. -/
def Opening (i : Party) (r : ℕ) (t : Task) (rid v : Digest) : Prop := ∃ I msg v₀ k k',
  let p : Secrets := (c.state i).secrets; let μ := muOf (fun y => G.ora (.H y)) p.table.pk msg
  Event.step (S := scheme F T N) i r (.inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, t.signers, msg, .inr (rid, I)⟩))
    (Output.openers v k k') [.release v] ∈ c.log.events ∧ v = F.hash (.request v₀ I μ) ∧ .request v₀ I μ ∈ l
structure Began : Prop where
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → G.Opening c l i r t rid v
  told : ∀ i r t rid v live, State.run (c.state i) r = .told t rid v live → ∃ v₁ o z, G.Opening c l i r t rid v₁ ∧
    Event.step (S := scheme F T N) i r (.inr (Input.openers o)) (Output.valueShares z) [] ∈ c.log.events ∧
    v = F.hash (.openers v₁ o) ∧ .openers v₁ o ∈ l
  spent : ∀ i r h S msg rid I v k k' n, Event.step (S := scheme F T N) i r (.inl (.sign ⟨h, S, msg, .inr (rid, I)⟩))
    (Output.openers v k k') n ∈ c.log.events → ∀ a ∈ I, State.Spent (c.state i) rid a
  once : ∀ i r h S msg rid I v k k' n r' h' S' msg' I' v' j j' n',
    Event.step (S := scheme F T N) i r (.inl (.sign ⟨h, S, msg, .inr (rid, I)⟩)) (Output.openers v k k') n ∈ c.log.events →
    Event.step (S := scheme F T N) i r' (.inl (.sign ⟨h', S', msg', .inr (rid, I')⟩)) (Output.openers v' j j') n' ∈ c.log.events →
    ∀ a ∈ I, a ∈ I' → msg = msg'
variable {G c l}
theorem input_openers {p} {x : Command types ⊕ Input} {o} (e : input p x = some (.openers o)) : x = .inr (.openers o) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  case inr => cases x <;> cases e; rfl
  all_goals cases e
theorem input_values {p} {x : Command types ⊕ Input} {o} (e : input p x = some (.values o)) : x = .inr (.values o) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  case inr => cases x <;> cases e; rfl
  all_goals cases e
theorem Began.after (h : G.Began c l) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E} (me : st i = y.2)
    (off : ∀ j, j ≠ i → st j = c.state j) (sub : l ⊆ l')
    (e : input (State.secrets (c.state i)) x = some x' ∨ y.1 = .refused)
    (d : Did F (muOf (fun y => G.ora (.H y)) (State.secrets (c.state i)).table.pk) (c.state i) r x' y l') :
    G.Began ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩ l' := by
  have old {j r' t rid v} (u : G.Opening c l j r' t rid v) :
      G.Opening ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩ l' j r' t rid v := by
    obtain ⟨I, msg, v₀, k, k', a, b, m⟩ := u
    have p : State.secrets (st j) = State.secrets (c.state j) := by
      by_cases z : j = i
      · subst z; rw [me]; exact d.secrets
      · rw [off j z]
    refine ⟨I, msg, v₀, k, k', ?_⟩
    dsimp only; rw [p]; exact ⟨List.mem_cons_of_mem _ a, b, sub m⟩
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨
      j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (d.others _ z')]
    · exact .inl (by rw [off j z])
  have keep (j rid a) (u : State.Spent (c.state j) rid a) : State.Spent (st j) rid a := by
    by_cases z : j = i
    · subst z; rw [me]; exact d.spent _ _ u
    · rwa [off j z]
  have new {hd S msg rid I v k k'} (a : x = .inl (.sign ⟨hd, S, msg, .inr (rid, I)⟩)) (b : y.1 = .openers v k k') :
      ∀ a ∈ I, ¬ State.Spent (c.state i) rid a ∧ y.2.Spent rid a := by
    obtain ⟨_, _, _, _, rfl, z⟩ := d.taken _ _ _ b
    cases a.symm.trans (input_sign (e.resolve_right (by rw [b]; nofun)))
    exact z
  refine ⟨fun j r' t rid v m b kept u => ?_, fun j r' t rid v live u => ?_, fun j r' hd S msg rid I v k k' n u a m => ?_,
    fun j r₁ hd S msg rid I v k k' n r₂ hd' S' msg' I' v' q q' n' u u' a m m' => ?_⟩
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · exact old (h.opened _ _ _ _ _ _ _ _ (z.symm.trans u))
    obtain w | ⟨I, msg, v₀, k, k', rfl, o, a, b⟩ := d.opened _ _ _ _ _ _ (z.symm.trans u)
    · exact old (h.opened _ _ _ _ _ _ _ _ (w.trans (z.symm.trans u)))
    refine ⟨I, msg, v₀, k, k', ?_⟩
    dsimp only; rw [me, d.secrets]
    refine ⟨List.mem_cons.2 (.inl ?_), a, b⟩
    rw [input_sign (e.resolve_right (by rw [o]; nofun)), o]; rfl
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · obtain ⟨v₁, o, q, a, b, w⟩ := h.told _ _ _ _ _ _ (z.symm.trans u)
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, w.1, sub w.2⟩
    obtain w | ⟨v₁, m, b, kept, o, q, w, rfl, out, a⟩ := d.told _ _ _ _ (z.symm.trans u)
    · obtain ⟨v₁, o, q, a, b, w⟩ := h.told _ _ _ _ _ _ (w.trans (z.symm.trans u))
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, w.1, sub w.2⟩
    refine ⟨v₁, o, q, old (h.opened _ _ _ _ _ _ _ _ w), List.mem_cons.2 (.inl ?_), a⟩
    rw [input_openers (e.resolve_right (by rw [out]; nofun)), out]; rfl
  · rcases List.mem_cons.1 u with z | z
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact (congrArg (State.Spent · rid a) me).mpr (new a'.symm b'.symm a m).2
    · exact keep _ _ _ (h.spent _ _ _ _ _ _ _ _ _ _ _ z a m)
  · rcases List.mem_cons.1 u with z | z <;> rcases List.mem_cons.1 u' with z' | z'
    · cases ((Event.step.inj z).2.2.1).trans (Event.step.inj z').2.2.1.symm; rfl
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact ((new a'.symm b'.symm a m).1 (h.spent _ _ _ _ _ _ _ _ _ _ _ z' a m')).elim
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z'
      exact ((new a'.symm b'.symm a m').1 (h.spent _ _ _ _ _ _ _ _ _ _ _ z a m)).elim
    · exact h.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z z' a m m'
theorem stays_left {P : α → Seen E → Prop} {p : Secrets} {a : Code E α} (h : Stays (answers F G.ora) lists P a l) :
    ∀ r ∈ (lawWith (G.left p) a l).support, P r.1 r.2 := by
  induction a generalizing l with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) r m
  | ask x k ih =>
    intro r m
    obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases x
    case prf => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact ih _ (h _ trivial) r m
    all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ih _ (h _ rfl) r m
/-- Each move of the ideal game keeps what the log shows. -/
theorem Began.move (h : G.Began c l) (x : Move (scheme F T N)) :
    ∀ r ∈ (G.leftGame.host x (c, l)).support, G.Began r.2.1 r.2.2 := by
  intro r m
  replace m := (congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | corrupt i => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [hosting] at m
    split_ifs at m
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
    obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (Hop.fixed_map ..)).mp m)
    cases e : input (State.secrets (c.state i)) x with
    | none =>
      rw [e] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact h.after (x' := .values fun _ => none) (y := (.refused, c.state i)) (update_self ..)
        (fun _ z => update_of_ne z ..) (List.Subset.refl _) (.inr rfl) .refuse
    | some x' =>
      rw [e] at u
      replace u := (congrArg (y ∈ PMF.support ·) (Up.fixed_serve ..)).mp u
      replace u := (congrArg (fun h => y ∈ (lawWith h _ l).support) (left_listing (G := G) _)).mp u
      exact h.after (update_self ..) (fun _ z => update_of_ne z ..) (stays_left (stays_grown _ l l (List.Subset.refl _)) y u)
        (.inl e) (stays_left (step_did ..) y u)
end Ground
end Graupel.Mirror
