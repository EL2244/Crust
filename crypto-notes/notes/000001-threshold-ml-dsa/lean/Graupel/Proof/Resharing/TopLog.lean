import Graupel.Proof.Resharing.SigFrame
import Graupel.Proof.Resharing.SigGrow
import Graupel.Proof.Resharing.TopRel
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the logs of both games, and the whole relation -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}

/-! ## The log -/
abbrev In (L : Line) (kem : Kem) := Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT
/-- A request to reshare started the run r of s. -/
def Began (w : Log (scheme F)) (s : Seat L) (r : ℕ) : Prop := ∃ h new aux, w.Started s r (.reshare h new aux)
section
variable (w : Log (scheme F)) (i : Seat L) (r : ℕ) (x : In L kem) (o o' : Output ⊕ Reply kem.CT) (n n' : List (Note (types L kem.EK)))
theorem blocks_add : blocks (w.add (.step i r x o n)) = blocks (w.add (.step i r x o' n')) := by
  rcases x with (_ | _ | _ | _ | ((_ | _) | _)) | _ <;> rfl
theorem requests_add : requests (w.add (.step i r x o n)) = requests w + asks x := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> exact Nat.add_comm ..
theorem started_add (j run t) : (w.add (.step i r x o n)).Started j run t → (w.add (.step i r x o' n')).Started j run t := by
  rintro ⟨a, b, m⟩
  rcases List.mem_cons.1 m with e | m
  · cases e; exact ⟨_, _, List.mem_cons_self ..⟩
  · exact ⟨a, b, List.mem_cons_of_mem _ m⟩
theorem attempts_add : attempts (w.add (.step i r x o n)) = attempts (w.add (.step i r x o' n')) :=
  Set.ext fun _ => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, started_add w i r x o o' n n' _ _ _ e, f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, started_add w i r x o' o n' n _ _ _ e, f⟩⟩
theorem blocks_le : blocks w ≤ blocks (w.add (.step i r x o n)) := Nat.le_add_left ..
theorem began_add {s r'} (h : Began w s r') : Began (w.add (.step i r x o n)) s r' :=
  let ⟨a, b, c, d, e, m⟩ := h; ⟨a, b, c, d, e, List.mem_cons_of_mem _ m⟩
variable {x} {c : Core E L}
theorem blocks_action {y} (e : action c x = some (.sign y)) : blocks w + y.size ≤ blocks (w.add (.step i r x o n)) := by
  by_cases z : y.size = 0
  · rw [z]; exact blocks_le ..
  cases y <;> first | exact (z rfl).elim | skip
  rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, _, _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | x | x
  case inl.other.inl.inl => cases e; exact (Nat.add_comm ..).le
  all_goals first | cases e | (cases x <;> cases e) | (simp only [action] at e; split_ifs at e; cases e)
theorem action_sign {S rid I msg} (e : action c x = some (.sign (.sign S rid I msg))) :
    x = .inl (.sign ⟨⟨c.table.pk, committee c.seat.1⟩, S.image (c.seat.1, ·), msg, .inl (.inr (rid, I))⟩) := by
  rcases x with (_ | ⟨_, _, _ | _⟩ | ⟨_, S', _, (_ | _) | _⟩ | _ | ((_ | _) | _)) | x | x
  case inl.sign.inl.inr =>
    simp only [action] at e
    split_ifs at e with h
    cases e
    have : (S'.image (·.2)).image (c.seat.1, ·) = S' := by
      rw [image_image]; exact (image_congr (g := id) fun s m => show (c.seat.1, s.2) = s from
        Prod.ext (h.2 s m).symm rfl).trans image_id
    rw [this, h.1]
  all_goals first | cases e | (cases x <;> cases e) | (simp only [action] at e; split_ifs at e; cases e)
end
variable (C) in
/-- What the log alone shows. -/
structure Facts (w : Log (scheme F)) : Prop where
  corrupt : ∀ s, w.Corrupt s ↔ s ∈ C
  noted : ∀ i r x o n, Event.step i r x o n ∈ w.events → n = notes w.pub.1.pk o
  once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t'
  released : ∀ i r x v o k n, Event.step i r x (Sum.inl (Output.openers v o k)) n ∈ w.events → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers
  stored : ∀ i r x t n, Event.step i r x (Sum.inr (Reply.stored t)) n ∈ w.events → Began w i r
  count : (attempts w).ncard ≤ 2 ^ 60
  cap : requests w ≤ 2 ^ 32
theorem Facts.add {w : Log (scheme F)} (h : Facts C w) {i r} {x : In L kem} {o : Output ⊕ Reply kem.CT} (ok : Allowed F w i r x)
    (opens : ∀ v a k, o = .inl (.openers v a k) → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers)
    (stores : ∀ t, o = .inr (.stored t) → Began w i r) : Facts C (w.add (.step i r x o (notes w.pub.1.pk o))) := by
  refine ⟨fun j => Iff.trans ?_ (h.corrupt j), fun j a b o n m => ?_, ?_, fun j a b v o k n m => ?_, fun j a b t n m => ?_,
    (congrArg _ (attempts_add ..)).trans_le ok.2.1.2.1, (requests_add ..).trans_le ((requests_add ..).symm.trans_le ok.2.1.2.2)⟩
  · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; rfl
    · exact h.noted _ _ _ _ _ m
  · rintro j a t t' ⟨o, n, m⟩ ⟨o', n', m'⟩
    rcases List.mem_cons.1 m with e | z <;> rcases List.mem_cons.1 m' with e' | z'
    · cases e; cases e'; rfl
    · cases e; exact (ok.2.2 rfl _ ⟨_, _, z'⟩).elim
    · cases e'; exact (ok.2.2 rfl _ ⟨_, _, z⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, z⟩ ⟨_, _, z'⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact opens _ _ _ rfl
    · exact h.released _ _ _ _ _ _ _ m
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact began_add _ _ _ _ _ _ (stores _ rfl)
    · exact began_add _ _ _ _ _ _ (h.stored _ _ _ _ _ m)

/-! ## Roles, and the line of the key -/
def roleOf : Stage L → Option (Role L)
  | .idle => none | .greeted o .. | .joined o _ | .added o .. | .weighed o .. | .listed o .. => some o
/-- The command that starts a run on the request q. -/
def order (pk : PK) (q : Request L) : Command (types L kem.EK) :=
  .reshare ⟨pk, committee q.old⟩ (committee q.new) (.inr (q.signers, q.handle))
theorem action_order {c : Core E L} {x : In L kem} {q} (e : action c x = some (.start q)) : x = .inl (order c.table.pk q) := by
  obtain ⟨h, new, aux, rfl⟩ := Out.action_start e
  rcases aux with _ | ⟨S, d⟩
  · cases e
  simp only [action] at e
  split_ifs at e with u
  cases e
  exact congrArg₂ (fun a b => Sum.inl (Command.reshare a b _)) u.1 u.2
/-- Each batch of the party names it as a signer. -/
structure Signs (st : State E) : Prop where
  run : ∀ r t a b c d, st.run r = .coinCommitted t a b c d ∨ (∃ e, st.run r = .coinOpened t a b c e) → st.secrets.id ∈ t.signers
  batch : ∀ rid t a, st.batch rid = some (.committed t a) ∨ (∃ b c e, st.batch rid = some (.ready t b c e)) → st.secrets.id ∈ t.signers
section
variable {st : State E} (h : Signs st)
include h
theorem Signs.put (r) {x : Run E} (u : ∀ t a b c d, x = .coinCommitted t a b c d ∨ (∃ e, x = .coinOpened t a b c e) →
    st.secrets.id ∈ t.signers := by rintro _ _ _ _ _ (e | ⟨_, e⟩) <;> cases e) : Signs (st.put r x) := by
  refine ⟨fun r' t a b c d e => ?_, h.batch⟩
  by_cases z : r' = r
  · subst z; simp only [State.put, update_self] at e; exact u t a b c d e
  · simp only [State.put, update_of_ne z] at e; exact h.run r' t a b c d e
theorem Signs.store (rid) {x : Batch E} (u : ∀ t a, x = .committed t a ∨ (∃ b c e, x = .ready t b c e) →
    st.secrets.id ∈ t.signers) : Signs (st.store rid x) := by
  refine ⟨h.run, fun r' t a e => ?_⟩
  by_cases z : r' = rid
  · subst z; simp only [State.store, update_self, Option.some.injEq] at e; exact u t a e
  · simp only [State.store, update_of_ne z] at e; exact h.batch r' t a e
theorem step_signs (r x) : Leaves (fun y => Signs y.2) (Graupel.step st r x) := by
  have drop (rid) : Signs ((st.put r .idle).store rid .dropped) := (h.put r).store rid (by rintro _ _ (e | ⟨_, _, _, e⟩) <;> cases e)
  have both {t : Task} (m : st.secrets.id ∈ t.signers) : (∀ k t' a, Batch.committed (E := E) t k = .committed t' a ∨
      (∃ b c e, Batch.committed (E := E) t k = .ready t' b c e) → st.secrets.id ∈ t'.signers) ∧ ∀ k l n t' a,
      Batch.ready (E := E) t k l n = .committed t' a ∨ (∃ b c e, Batch.ready (E := E) t k l n = .ready t' b c e) →
      st.secrets.id ∈ t'.signers := by
    constructor <;> intros <;> rename_i e <;> rcases e with e | ⟨_, _, _, e⟩ <;> cases e <;> exact m
  unfold Graupel.step
  dsimp only
  split
  case h_1 =>
    split_ifs with u; swap; · exact h
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact h.put r (by rintro _ _ _ _ _ (e | ⟨_, e⟩) <;> cases e; exact u.1)
  case h_2 e =>
    split_ifs; swap; · exact h.put r
    exact h.put r (by rintro _ _ _ _ d (z | ⟨_, z⟩) <;> cases z; exact h.run r _ _ _ _ _ (.inl e))
  all_goals repeat' first
    | exact h | exact h.put r | exact drop _
    | exact (h.put r).store _ ((both (h.run r _ _ _ _ 0 (.inr ⟨_, ‹_›⟩))).1 _)
    | exact (h.put r).store _ ((both (h.batch _ _ (fun _ => none) (.inr ⟨_, _, _, ‹_›⟩))).2 _ _ _)
    | with_reducible refine leaves_map _ fun _ => ?_
    | exact (h.put r).store _ ((both (h.batch _ _ _ (.inl ‹_›))).2 _ _ _)
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
end
/-- What a step does to the stages of its machine. -/
structure Stepped (c : Core E L) (r : ℕ) (x : In L kem) (y : Out.Moved E L kem.CT) : Prop where
  runs : ∀ r' ≠ r, y.2.runs r' = c.runs r'
  role : ∀ o ∈ roleOf (y.2.runs r), o ∈ roleOf (c.runs r) ∨ action c x = some (.start o.q)
  stored : ∀ t, y.1 = .inr (.stored t) → ∃ o d w p z, c.runs r = .listed o d w p z
  signs : ∀ st ∈ y.2.held, Signs st
theorem step_stepped (c : Core E L) (r) (x : In L kem) (ok : ∀ st ∈ c.held, Signs st) : Leaves (Stepped c r x) (c.step r x) := by
  have same : Stepped c r x (.inr .refused, c) := ⟨fun _ _ => rfl, fun _ => .inl, nofun, ok⟩
  unfold Core.step
  dsimp only
  split
  · exact same
  · cases e : c.held; · exact same
    exact Text.leaves_then (Text.leaves_via (step_signs (ok _ e) ..) _) fun y h =>
      ⟨fun _ _ => rfl, fun _ => .inl, nofun, fun _ m => by cases m; exact h⟩
  · rename_i q e
    split_ifs; swap; exact same
    cases c.role q; exact same
    refine Text.leaves_then (P := fun y => ∃ a b me s t, y = (.greeting a b, c.put r (.greeted ⟨q, me, s⟩ t a))) ?_ ?_
    · unfold greet
      iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact ⟨_, _, _, _, _, rfl⟩
    · rintro _ ⟨a, b, me, s, t, rfl⟩
      refine ⟨fun _ n => update_of_ne n .., fun o m => .inr ?_, nofun, ok⟩
      simp only [Prod.map, id, Core.put, update_self, roleOf, Option.mem_def, Option.some.injEq] at m
      rw [← m]; exact e
  · rename_i y _
    refine Text.leaves_then (P := fun y => (∀ r' ≠ r, y.2.runs r' = c.runs r') ∧
      (∀ o ∈ roleOf (y.2.runs r), o ∈ roleOf (c.runs r)) ∧ (∀ t, y.1 = .stored t → ∃ o d w p z, c.runs r = .listed o d w p z) ∧
      ∀ st ∈ y.2.held, Signs st) ?_
      fun y h => ⟨h.1, fun o m => .inl (h.2.1 o m), fun t e => h.2.2.1 t (Sum.inr.inj (show Sum.inr y.1 = _ from e)), h.2.2.2⟩
    unfold advance
    dsimp only
    split
    case h_7 => exact ⟨fun _ _ => rfl, fun _ => id, nofun, ok⟩
    all_goals
      have e := ‹c.runs r = _›
      repeat' first
        | exact ⟨fun _ n => update_of_ne n .., by simp [Core.put, roleOf, e],
            by first | exact fun _ _ => ⟨_, _, _, _, _, e⟩ | exact nofun, ok⟩
        | refine leaves_map _ fun _ => ⟨fun _ n => update_of_ne n .., by simp [Core.put, roleOf, e],
            by first | exact fun _ _ => ⟨_, _, _, _, _, e⟩ | exact nofun, by
              first | exact ok | (rintro _ ⟨⟩; constructor <;> simp)⟩
        | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
theorem paths_leaves {α : Type} {p : Steps E L kem.CT α} {Q : α → Prop} (h : Leaves Q p) {s} (a) : Paths F C s p a fun y _ => Q y := by
  induction p generalizing a with
  | ret => exact h
  | draw _ _ ih => exact fun y _ => ih y (h y) a
  | ask _ _ ih => exact fun y b _ => ih y (h y) b
/-- The holding of committee p. -/
abbrev holding (w : Log (scheme F)) (p : L.Place) : Threshold.Holding (types L kem.EK) := ⟨w.pub.1.pk, committee p⟩
/-- Runs began on the command of their request, and live shares belong to the key's line. -/
structure Lined (f : Flags L) (core : Seat L → Core E L) (w : Log (scheme F)) : Prop where
  roles : ∀ s r, ∀ o ∈ roleOf ((core s).runs r), w.Started s r (order w.pub.1.pk o.q)
  olds : ∀ x q j, (x, q, j) ∈ f.olds → ∃ r, w.Started (q.old, j) r (order w.pub.1.pk q)
  holders : ∀ s ∈ f.holders, (model F).Line w true (holding w 0) (holding w s.1)
variable (C) in
structure Corrupts (w : Log (scheme F)) : Prop where corrupt : ∀ s, w.Corrupt s ↔ s ∈ C
/-- The key was agreed to move to a committee that is not within the bound. -/
def Lost (w : Log (scheme F)) : Prop := ∃ h, (model F).Reach w true (holding w 0) h ∧ ¬ (model F).Fit w h
section
variable {w : Log (scheme F)} {f : Flags L} {core : Seat L → Core E L} {P : Past L} {l : Trace E L} {v : Vault L kem.CT}
  {q : Request L} {y : Number → Option Digest}
theorem Lost.add (h : Lost w) (i r x o n) : Lost (w.add (.step i r x o n)) := by
  obtain ⟨g, reach, unfit⟩ := h
  have bad (c) : (w.add (.step i r x o n)).Corrupt c ↔ w.Corrupt c :=
    ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  refine ⟨g, ?_, fun fit => unfit ?_⟩
  · clear unfit
    induction reach with
    | first => exact .first
    | next _ agreed ih =>
      obtain ⟨aux, agreed⟩ := agreed
      refine .next ih ⟨aux, le_trans agreed (card_le_card fun c m => ?_)⟩
      simp only [mem_filter, Out.honest_iff, not_not] at m ⊢
      exact ⟨m.1, m.2.imp (fun ⟨i, a, run, b⟩ => ⟨i, a, run, Out.started_add b⟩) (List.mem_cons_of_mem _)⟩
  · simpa only [Model.Fit, Out.honest_iff, bad] using fit
theorem Lost.exposed (h : Lost w) : ¬ (model F).Protects w (strictAt 4) (holding w 0) := fun p => by
  obtain ⟨g, reach, unfit⟩ := h
  refine unfit (p.2 g ?_)
  clear unfit
  induction reach with
  | first => exact .first
  | next _ agreed ih => exact .next ih agreed
theorem line_reach {g} (h : (model F).Line w true (holding w 0) g) : (model F).Reach w true (holding w 0) g := by
  induction h with
  | first => exact .first
  | next _ agreed _ _ ih => exact .next ih agreed
theorem Lined.line (h : Lined f core w) {s : Seat L} (live : f.Holds s) : (model F).Line w true (holding w 0) (holding w s.1) :=
  live.elim (fun e => e ▸ .first) (h.holders s)
/-- All honest old signers took the request up. -/
theorem Lined.agreed (h : Lined f core w) (facts : Corrupts C w) (ok : q.Admits) (all : f.Present C q y) :
    (model F).Agreed w true (holding w q.old) (committee q.new) := by
  have inj : Injective fun j : Party => ((q.old, j) : Seat L) := fun _ _ e => congrArg Prod.snd e
  refine ⟨.inr (q.signers, q.handle), le_trans (ok.2.1.trans_eq (card_image_of_injective _ inj).symm) (card_le_card fun c m => ?_)⟩
  obtain ⟨j, mj, rfl⟩ := mem_image.1 m
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, ok.1 j mj⟩, ?_⟩
  by_cases z : (q.old, j) ∈ C
  · exact .inr fun u => Out.honest_iff.1 u ((facts.corrupt _).2 z)
  · obtain ⟨x, -, m⟩ := all j mj z
    exact .inl ⟨_, rfl, h.olds _ _ _ m⟩
theorem Lined.source (h : Lined f core w) (alive : Alive F C f P core l v) (ok : q.Admits) (few : Tolerated C q.old)
    (all : f.Present C q y) : (model F).Line w true (holding w 0) (holding w q.old) := by
  obtain ⟨j, mj, good⟩ : ∃ j ∈ q.signers, (q.old, j) ∉ C := by
    by_contra no
    refine (few.trans_le ok.2.1).not_ge (card_le_card fun j m => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, q.old, rfl, ?_⟩, ok.1 j m⟩)
    exact not_not.1 fun z => no ⟨j, m, z⟩
  obtain ⟨x, -, m⟩ := all j mj good
  exact h.line (alive.olds _ _ _ m).2.1
/-- While the game is not lost, a request that was taken up names a tolerated committee. -/
theorem Lined.safe (h : Lined f core w) (facts : Facts C w) (alive : Alive F C f P core l v) (going : ¬ Lost w) (q y) (ok : q.Admits)
    (few : Tolerated C q.old) (all : f.Present C q y) : Tolerated C q.new := by
  have fit : (model F).Fit w (holding w q.new) :=
    not_not.1 fun z => going ⟨_, .next (line_reach (h.source alive ok few all)) (h.agreed ⟨facts.corrupt⟩ ok all), z⟩
  refine lt_of_le_of_lt (card_le_card_of_injOn (fun j => ((q.new, j) : Seat L)) (fun j m => ?_) fun _ _ _ _ e => congrArg Prod.snd e) fit
  obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 m)
  obtain ⟨p, e, z⟩ := (mem_filter.1 a).2
  exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, b⟩, fun u =>
    Out.honest_iff.1 u ((facts.corrupt _).2 (Fin.ext e ▸ z))⟩)
theorem Lined.after (h : Lined f core w) (facts : Facts C w) {table B B' P' l' v'} (book : Book F C P core l v table B)
    (alive : Alive F C f P core l v) (pub : w.pub.1 = table) {s r} {x : In L kem} {y : Out.Moved E L kem.CT}
    (step : Stepped (core s) r x y) (book' : Book F C P' (update core s y.2) l' v' table B') :
    Lined (f.after C (core s) r x y) (update core s y.2) (w.add (.step s r x y.1 (notes w.pub.1.pk y.1))) := by
  have roles (s' r') (o) (m : o ∈ roleOf ((update core s y.2 s').runs r')) :
      (w.add (.step s r x y.1 (notes w.pub.1.pk y.1))).Started s' r' (order w.pub.1.pk o.q) := by
    by_cases e : s' = s
    swap; · rw [update_of_ne e] at m; exact Out.started_add (h.roles _ _ o m)
    subst e
    rw [update_self] at m
    by_cases e : r' = r
    swap; · rw [step.runs r' e] at m; exact Out.started_add (h.roles _ _ o m)
    subst e
    rcases step.role o m with u | u
    · exact Out.started_add (h.roles _ _ o u)
    · rw [action_order u, (book.seat s').2, ← pub]; exact ⟨_, _, List.mem_cons_self⟩
  have olds (x' q j) (m : (x', q, j) ∈ f.olds) := (h.olds x' q j m).imp fun _ =>
    Out.started_add (e := .step s r x y.1 (notes w.pub.1.pk y.1))
  have holders (s') (m : s' ∈ f.holders) := Out.line_add (e := .step s r x y.1 (notes w.pub.1.pk y.1)) (h.holders s' m)
  have same : Lined f (update core s y.2) (w.add (.step s r x y.1 (notes w.pub.1.pk y.1))) := ⟨roles, olds, holders⟩
  unfold Flags.after
  rw [(book.seat s).1]
  split
  next u _ o tid n e₁ e₂ =>
    split_ifs with c; swap; · exact same
    refine ⟨roles, fun x' q j m => (List.mem_cons.1 m).elim (fun e => ?_) (olds _ _ _), holders⟩
    cases e
    have tie := book'.stage s r
    rw [update_self, e₂] at tie
    have seat : s = (o.q.old, s.2) := Prod.ext (congrArg Prod.fst (tie.1.2.2.1.trans (seat_old o.q c.1)) :) rfl
    exact ⟨r, seat ▸ roles s r o (by rw [update_self, e₂]; rfl)⟩
  next => split_ifs; exacts [⟨roles, olds, holders⟩, same]
  next t e₁ =>
    split_ifs with c; swap; · exact same
    refine ⟨roles, olds, fun s' m => (List.mem_cons.1 m).elim (fun e => ?_) (holders _)⟩
    subst e
    obtain ⟨o, d, vw, p, z, e⟩ := step.stored t e₁
    have tie := book.stage s' r
    rw [e] at tie c
    obtain ⟨o', d', _, j, me, -⟩ := book.view _ _ _ tie.2.1
    cases j.symm.trans tie.1
    obtain ⟨⟨-, ok, seat, role⟩, ⟨u, ran, -⟩, -⟩ := book.joined _ _ _ _ j
    obtain ⟨few, all, -⟩ := (alive.lives _ _ _ _ _ j ran).1 c
    rw [seat_new _ me] at seat
    rw [show s'.1 = o.q.new by rw [seat]]
    exact .next (c' := s') (Out.line_add (h.source alive ok few all)) (same.agreed ⟨fun c => Iff.trans
      ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩ (facts.corrupt c)⟩ ok all)
      (mem_filter.2 ⟨mem_univ _, by rw [seat], by rw [seat]; exact (role.resolve_left fun z => absurd z.1 (by omega)).2⟩)
      ⟨_, rfl, r, _, Out.started_add (h.roles _ _ o (by rw [e]; rfl)),
        _, _, _, List.mem_cons_self, by rw [e₁]; exact List.mem_singleton_self _⟩
  next => exact same
end
theorem after_veil (f f' : Flags L) (c : Core E L) (r) (x : In L kem) (y : Out.Moved E L kem.CT) :
    f.after C (c.veil f) r x (y.1, y.2.veil f') = f.after C c r x y := by
  have live : ((c.veil f).runs r).Live f.lives ↔ (c.runs r).Live f.lives := by
    show ((c.runs r).veil _).Live _ ↔ _
    unfold Stage.veil; split_ifs
    · cases c.runs r <;> rfl
    · rfl
  obtain ⟨o, c'⟩ := y
  have e : (c'.veil f').runs r = (c'.runs r).veil f'.lives := rfl
  unfold Flags.after
  simp only [e, live, show (c.veil f).seat = c.seat from rfl]
  generalize c'.runs r = z
  unfold Stage.veil
  by_cases h : z.Live f'.lives
  swap; · rw [if_neg h]
  rw [if_pos h]
  cases z <;> first
    | rfl
    | (rcases x with _ | _ | (_ | _ | _ | _ | _) <;> rcases o with _ | (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl)

/-! ## The relation -/
/-- The sharing with the handle h, with no keys of a member. -/
abbrev focus (B : Base' F C) (h : Digest) : Ground' F C := ⟨B, h, fun _ => none, fun _ x => x.dist.support_nonempty.choose⟩
/-- The entry e of the list of signing runs below stands for a step W1 in the log. -/
def Logged (B : Base' F C) (log : Log (scheme F)) (l : Seen E) (e : Party × Wide.Content (setup E C)) : Prop :=
  let rid := e.2.rid (links F C); let view := (links F C).hash (e.2.requestIn (links F C))
  ∃ (p : L.Place) (h : Digest) (t : Task) (msg : Bytes) (run : ℕ) (o : _) (k : _), (B.site h).1 = p.val ∧
    Event.step (S := scheme F) (p, e.1) run
      (.inl (.sign ⟨⟨B.table.pk, committee p⟩, t.signers.image (p, ·), msg, .inl (.inr (rid, e.2.tries))⟩))
      (Sum.inl (Output.openers view o k)) [.release view] ∈ log.events ∧
    (model F).Line log true (holding log 0) (holding log p) ∧
    e.2.mu = B.mu msg ∧ (focus B h).Batched l t rid e.2.toFixed ∧ (focus B h).Takes t
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine)
/-- The ideal game is in the state a with the stores v, the layer in the state H, and the game below in d and w. -/
structure Rel (f : Flags L) (a : Players F) (v : Vault L kem.CT) (H : Holding F) (d : Deep E C) (site : Digest → ℕ × Digest × ℕ)
    (w : Under E (L.t 0) (L.n 0) (bad C 0)) (P : Past L) : Prop where
  log : H.log = a.log
  vault : H.vault = v
  flags : H.flags = f
  core : ∀ s ∉ C, H.core s = (a.core s).veil f
  pub : a.log.pub.1 = (g.at' κ d site).table
  facts : Facts C a.log
  next : w.mem.next ≤ blocks a.log
  tidy : Out.Tidy C a
  lined : Lined f a.core a.log
  signs : ∀ s, ∀ st ∈ (a.core s).held, Signs st
  ties : g.Ties κ f P a.core a.trace v H.ghost d site w (Began a.log) (requests a.log)
  logged : ∀ e ∈ w.mem.log, Logged (g.at' κ d site) a.log a.trace.base e
variable {g κ} {a : Players F} {v v' : Vault L kem.CT} {H : Holding F} {d d' : Deep E C} {site site' : Digest → ℕ × Digest × ℕ}
  {w w' : Under E (L.t 0) (L.n 0) (bad C 0)} {P P' : Past L} {l l' : Trace E L} {f : Flags L}
theorem table_eq (e : d'.store.1.e = d.store.1.e) : (g.at' κ d' site').table = (g.at' κ d site).table :=
  congrArg (fun x => Table.above (Up.Held.added κ.table x)) e
theorem _root_.Graupel.Reshare.Mirror.Logged.later {log : Log (scheme F)} {e} (h : Logged (g.at' κ d site) log l.base e) (ev)
    (sub : l.base ⊆ l'.base) (same : d'.store.1.e = d.store.1.e) (sites : ∀ h t, .task h t ∈ l.base → site' h = site h) :
    Logged (g.at' κ d' site') (log.add ev) l'.base e := by
  obtain ⟨p, k, t, msg, run, o, z, a, m, line, mu, b, takes⟩ := h
  have st := sites k t b.2.2.1
  refine ⟨p, k, t, msg, run, o, z, (congrArg (·.1) st).trans a, table_eq (site := site) same ▸ List.mem_cons_of_mem _ m,
    Out.line_add line, mu.trans (congrArg (fun x => Hops.Core.muOf _ (Up.Held.added κ.table x).pk msg) same.symm),
    (Ground.Batched.grow (G := focus (g.at' κ d site) k) b same st).mono sub, ?_⟩
  unfold Ground.Takes Ground.target at takes ⊢
  dsimp only at takes ⊢
  rwa [st]
/-- After a step of the honest machine s. -/
theorem Rel.after (h : g.Rel κ f a v H d site w P) {s r} {x : In L kem} (ok : Allowed F a.log s r x)
    {y : Out.Moved E L kem.CT} {c : Core E L} {u : Ghost L} (step : Stepped (a.core s) r x y) (kept : Out.Kept (a.core s) r x y)
    (veil : c = y.2.veil (f.after C (a.core s) r x y))
    (others : ∀ s' ≠ s, (a.core s').veil (f.after C (a.core s) r x y) = (a.core s').veil f)
    (opens : ∀ v a k, y.1 = .inl (.openers v a k) → ∃ q, x = .inl (.sign q) ∧ s ∈ q.signers)
    (stores : ∀ t, y.1 = .inr (.stored t) → Began a.log s r) (same : d'.store.1.e = d.store.1.e)
    (next : w'.mem.next ≤ blocks (a.log.add (.step s r x (Sum.inr Reply.refused) [])))
    (ties : let w₁ := a.log.add (.step s r x y.1 (notes a.log.pub.1.pk y.1))
      g.Ties κ (f.after C (a.core s) r x y) P' (update a.core s y.2) l' v' u d' site' w' (Began w₁) (requests w₁))
    (logged : ∀ e ∈ w'.mem.log, Logged (g.at' κ d' site') (a.log.add (.step s r x y.1 (notes a.log.pub.1.pk y.1))) l'.base e) :
    g.Rel κ (f.after C (a.core s) r x y) (Out.after F a s r x y l') v' ⟨H.log.add (.step s r x y.1 (notes H.log.pub.1.pk y.1)),
      update H.core s c, u, v', f.after C (a.core s) r x y⟩ d' site' w' P' := by
  refine ⟨by rw [h.log]; rfl, rfl, rfl, fun j hj => ?_, h.pub.trans (table_eq same).symm, h.facts.add ok opens stores,
    next.trans_eq (blocks_add ..), h.tidy.after ok kept _, h.lined.after h.facts h.ties.book h.ties.alive h.pub step (table_eq same ▸ ties.book),
    fun j st m => ?_, ties, logged⟩
  swap
  · change st ∈ (update a.core s y.2 j).held at m
    by_cases e : j = s
    · subst e; rw [update_self] at m; exact step.signs st m
    · rw [update_of_ne e] at m; exact h.signs j st m
  show update H.core s c j = (update a.core s y.2 j).veil _
  by_cases e : j = s
  · subst e; rw [update_self, update_self, veil]
  · rw [update_of_ne e, update_of_ne e, h.core j hj, others j e]
end Tables
end Graupel.Reshare.Mirror
