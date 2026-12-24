import Graupel.Keygen.Joins.Statement.Flat
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Flat.Tamper.Seeds.Proof.Steps
/-! # The flat form after key generation: a step reads no seed and no key outside the committee -/
noncomputable section
namespace Graupel.Flat.Tamper.Joins
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mm mb bm)
open Graupel.Keygen.Links.Trim (Near Calm)
open Graupel.Flat.Witness (Conf ownStep answerWith carryLog carry_step carry_corrupt carry_started carry_allows)
open Seeds (Blind seat own_seed step_seed Plain plain_step)

/-! ## Programs with bounded calls and results -/
section
variable {Q α β γ : Type} {R : Q → Type} {G : Q → Prop} {P : α → Prop} {P' : β → Prop} {n : ℕ}
theorem near_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Near G P p) (hf : ∀ a, P a → Near G P' (f a)) : Near G P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem near_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop}, (∀ i, Near G (P i) (f i)) →
    Near G (fun y => ∀ i, P i (y i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, P, h => near_bind (h 0) fun _ a => near_bind (near_each (P := fun i => P i.succ) fun i => h i.succ) fun _ b =>
      Near.pure (Fin.cases a b)
theorem near_forEach {L : Fin n → Option β} {f : Fin n → β → Prog Q R α} (h : ∀ k, ∀ v ∈ L k, Near G P (f k v)) :
    Near G (fun y => ∀ k, ∀ v ∈ y k, P v) (forEach L f) := near_each (P := fun _ y => ∀ v ∈ y, P v) fun k => by
  cases e : L k with
  | none => exact fun _ => nofun
  | some v => exact near_bind (h k v e) fun _ u _ m => Option.some.inj m ▸ u
theorem calm_forEach {L : Fin n → Option β} {f : Fin n → β → Prog Q R α} (h : ∀ k, ∀ v ∈ L k, Calm G (f k v)) : Calm G (forEach L f) :=
  bind_pure (forEach L f) ▸ near_bind (near_forEach h) fun _ _ => Near.pure trivial
end

/-! ## The state of a party -/
variable {E : Evaluator} (N : ℕ)
/-- A call of the PRF names a place in the committee. -/
def Low : Flat.Call E → Prop | .prf j _ => j.val < N | _ => True
def Below (S : Finset Party) : Prop := ∀ j ∈ S, j.val < N
def RunBelow : Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. => Below N t.signers
  | .opened _ _ _ _ kept => ∀ a, ∀ x ∈ kept a, Below N x.1.1.signers
  | .told _ _ _ _ live => ∀ a, ∀ x ∈ live a, Below N x.1.1.signers
  | _ => True
def BatchBelow : Batch E → Prop
  | .sent _ kept => ∀ a, ∀ x ∈ kept a, Below N x.1.signers
  | .ready _ _ kept => ∀ a, ∀ x ∈ kept a, Below N x.1.1.signers
  | .dropped => True
/-- The party holds p, and all its tasks and attempts have their signers in the committee. -/
structure Inside (p : Secrets) (s : State E) : Prop where
  (same : s.secrets = p) (run : ∀ r, RunBelow N (s.run r)) (batch : ∀ rid, ∀ b ∈ s.batch rid, BatchBelow N b)
variable {N} {p : Secrets}
theorem Inside.put {s : State E} (h : Inside N p s) (r) {x} (hx : RunBelow N x) : Inside N p (s.put r x) :=
  ⟨h.same, fun r' => by
    show RunBelow N (update s.run r x r')
    rw [update_apply]; split_ifs
    exacts [hx, h.run r'], h.batch⟩
theorem Inside.store {s : State E} (h : Inside N p s) (rid) {b} (hb : BatchBelow N b) : Inside N p (s.store rid b) :=
  ⟨h.same, h.run, fun rid' b' e => by
    change update s.batch rid (some b) rid' = some b' at e
    rw [update_apply] at e; split_ifs at e
    exacts [Option.some.inj e ▸ hb, h.batch rid' b' e]⟩
section
variable (hp : p.id.val < N)
theorem calm_oracle (z) : Calm (Low N) (call (Flat.Call.oracle (E := E) z) : Code E _) := Near.call trivial
theorem calm_hash (z) : Calm (Low N) ((Acts.own (E := E) p).hash z) := Near.call trivial
theorem calm_top (z) : Calm (Low N) ((Acts.own (E := E) p).oracle z) := Near.call trivial
theorem calm_shake (z) : Calm (Low N) ((Acts.own (E := E) p).shake z) := Near.call trivial
theorem calm_pad {S} (hS : Below N S) (m x) : Calm (Low N) (pad (E := E) p S m x) :=
  Near.map (Near.each fun j => Near.ite (fun h => Near.call (hS j (mem_of_mem_erase h))) fun _ => trivial) fun _ => trivial
theorem calm_pick (A μ w) : Calm (Low N) (pick (Acts.own (E := E) p).shake A μ w) := by
  unfold pick firstPick
  exact Near.seq (Near.each fun _ => calm_shake _) fun _ => Near.seq (Near.each fun _ => Near.map (calm_shake _) fun _ => trivial) fun _ => trivial
theorem calm_digest (k m) : Calm (Low N) (digest (Acts.own (E := E) p).shake k m) := by
  unfold digest
  repeat' first | with_reducible refine Near.seq (calm_shake _) fun _ => ?_ | trivial
theorem calm_toss (t d L o) : Calm (Low N) ((Acts.own (E := E) p).toss t d L o) :=
  Near.seq (Near.each fun _ => Near.ite (fun _ => Near.map (calm_oracle _) fun _ => trivial) fun _ => trivial) fun _ =>
    Near.ite (fun _ => Near.map (calm_top _) fun _ => trivial) fun _ => trivial
include hp
theorem calm_coins (x u y) : Calm (Low N) (coins (E := E) p x u y) := Near.call hp
theorem calm_commit (t u d) : Calm (Low N) ((Acts.own (E := E) p).commit t u d) :=
  Near.seq (calm_coins hp ..) fun _ => Near.map (calm_oracle _) fun _ => trivial
variable {x : Place E} (hx : Below N x.signers)
include hx
theorem calm_body (t L) : Calm (Low N) ((Acts.own (E := E) p).body t L x) :=
  Near.seq (calm_coins hp ..) fun _ => Near.map (calm_pad hx ..) fun _ => trivial
theorem calm_key (c m W) : Calm (Low N) ((Acts.own (E := E) p).key x c m W) :=
  Near.seq (calm_coins hp ..) fun _ => Near.map (calm_pad hx ..) fun _ => trivial
theorem calm_tell (v a z r o) : Calm (Low N) ((Acts.own (E := E) p).tell p v a ((x, z), r, o)) :=
  Near.seq (calm_hash _) fun _ => Near.seq (calm_coins hp ..) fun _ => Near.map (calm_pad hx ..) fun _ => trivial
theorem calm_response (y m) : Calm (Low N) ((Acts.own (E := E) p).response x y m) := by
  dsimp only [Acts.own]
  unfold matrices
  with_reducible
    refine Near.seq (Near.seq (Near.each fun _ => ?_) fun _ => Near.seq ?_ fun _ => Near.pure trivial) fun _ =>
      Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_coins hp ..) fun _ => Near.seq (calm_pad hx ..) fun _ =>
      Near.seq (calm_pad hx ..) fun _ => Near.pure trivial
  exacts [calm_oracle _, calm_oracle _]
theorem calm_close (d I μ v a z r o v') : Calm (Low N) ((Acts.own (E := E) p).close p d I μ v a (((x, z), r, o), v')) :=
  Near.seq (calm_hash _) fun _ => Near.seq (Near.each fun _ => calm_hash _) fun _ => Near.seq (calm_hash _) fun _ =>
    Near.seq (calm_hash _) fun _ => Near.map (calm_response hp hx ..) fun _ => trivial
end
theorem step_near {s : State E} (h : Inside N p s) (hp : p.id.val < N) (hN : p.N = N) (r x) :
    Near (Low N) (fun y => Inside N p y.2) (ownStep s r x) := by
  have stop : Inside N p (s.put r .idle) := h.put r trivial
  have drop (rid) : Inside N p ((s.put r .idle).store rid .dropped) := stop.store rid trivial
  have hr := h.run r
  show Near _ _ (step (Acts.own s.secrets) s r x)
  unfold step
  dsimp only
  rw [h.same]
  split
  all_goals try rw [‹s.run r = _›] at hr
  · exact Near.ite (fun c => Near.seq (Near.sample _) fun _ => Near.seq (calm_hash _) fun _ => Near.seq (calm_commit hp ..) fun _ =>
      Near.pure (h.put r fun j hj => hN ▸ c.2.2 j hj)) fun _ => h
  · exact Near.ite (fun _ => h.put r hr) fun _ => stop
  · refine Near.ite (fun _ => stop) fun _ => Near.seq (calm_toss ..) fun y => ?_
    cases y with
    | none => exact stop
    | some y =>
      refine Near.seq (Near.each fun _ => Near.seq (calm_top _) fun _ => Near.map (calm_top _) fun _ => trivial) fun _ =>
        Near.seq (calm_hash _) fun _ => Near.seq (Near.mapM (fun _ => calm_hash _) _) fun _ => Near.seq (calm_hash _) fun _ =>
        Near.ite (fun _ => near_bind (near_forEach (P := fun v : Place E × Vec 5 Fq × Rounded => Below N v.1.signers) fun _ _ _ =>
            Near.map (calm_body hp (by exact hr) ..) fun _ => hr)
          fun y u => Near.pure ((h.put r (x := .bound _) trivial).store _ fun a v m => ?_)) fun _ => stop
      obtain ⟨w, m', rfl⟩ := Option.map_eq_some_iff.1 m
      exact u a w m'
  · split
    · have ht := h.batch _ _ ‹_›
      refine Near.ite (fun _ => Near.map (calm_hash _) fun _ => stop.store _ fun a v m => ?_) fun _ => drop _
      obtain ⟨w, m', rfl⟩ := Option.map_eq_some_iff.1 m
      exact ht a w m'
    · exact h
  · split
    · have ht := h.batch _ _ ‹_›
      rename_i kept _
      have taken {c : Prop} {_ : Decidable c} (a v) (m : v ∈ (if c then kept a else none)) : Below N v.1.1.signers := by
        split_ifs at m <;> first | exact ht a v m | exact nomatch m
      have left {c : Prop} {_ : Decidable c} (a v) (m : v ∈ (if c then none else kept a)) : Below N v.1.1.signers := by
        split_ifs at m <;> first | exact ht a v m | exact nomatch m
      exact Near.ite (fun _ => Near.seq (calm_digest ..) fun _ => Near.seq (calm_hash _) fun _ =>
        Near.seq (calm_forEach fun a v m => calm_key hp (taken a v m) ..) fun _ =>
        Near.pure ((h.put r (x := .opened ..) fun a v m => taken a v m).store _ fun a v m => left a v m)) fun _ => h
    · exact h
  · rename_i kept k _
    refine Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => Near.seq (calm_hash _) fun _ =>
      Near.seq (calm_forEach fun _ _ _ => calm_pick ..) fun c => ?_
    have live (a v) (m : v ∈ (do pure ((← kept a).1, ← k a, ← (c a).join) : Option (Kept E × Report × Pick))) : Below N v.1.1.signers := by
      simp only [Option.mem_def, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at m
      obtain ⟨y, e, _, _, _, _, rfl⟩ := m
      exact hr a y e
    exact Near.map (calm_forEach fun a v m => calm_tell hp (live a v m) ..) fun _ => h.put r live
  · rename_i live v' _
    refine Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => Near.seq (calm_hash _) fun _ =>
      Near.map (calm_forEach fun a v m => ?_) fun _ => stop
    simp only [Option.mem_def, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at m
    obtain ⟨y, e, _, _, rfl⟩ := m
    exact calm_close hp (hr a y e) ..
  · exact h
theorem step_keys (X : Acts (Flat.Call.Ans (E := E)) E) (p : Secrets) (k run batch r x) :
    step X ⟨{ p with keys := k }, run, batch⟩ r x = seat { p with keys := k } <$> step X ⟨p, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (mb ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (mm ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  have e₁ : X.tell { p with keys := k } = X.tell p := rfl
  have e₂ : X.close { p with keys := k } = X.close p := rfl
  unfold step
  dsimp only
  rw [e₁, e₂]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
variable (N) in
/-- The record with the seed s and no key outside the committee. -/
def recut (s : Key) (p : Secrets) : Secrets := { p with table := Seeds.seeded s p.table, keys := fun j => if j.val < N then p.keys j else 0 }
variable (N) in
def lift (s : Key) (u : State E) : State E := { u with secrets := recut N s u.secrets }
variable (blind : Blind E) (F : Primitives E) (s : Key)
include blind in
theorem moved_lift {u : State E} (h : Inside N p u) (hp : p.id.val < N) (hN : p.N = N) (r x) :
    (ownStep (lift N s u) r x).via (primitives F (recut N s p).keys) =
      (fun y => (y.1, lift N s y.2)) <$> (ownStep u r x).via (primitives (rehashed F) p.keys) := by
  obtain ⟨p', run, batch⟩ := u
  obtain rfl : p' = p := h.same
  rename' p' => p
  have near := step_near h hp hN r x
  have same := step_keys (Acts.own p) p p.keys run batch r x
  have e : ownStep (lift N s ⟨p, run, batch⟩) r x = seat (recut N s p) <$> ownStep (⟨p, run, batch⟩ : State E) r x := by
    refine (step_keys (Acts.own { p with table := Seeds.seeded s p.table }) { p with table := Seeds.seeded s p.table }
      (recut N s p).keys run batch r x).trans ?_
    rw [own_seed blind, step_seed blind, mm]
    rfl
  rw [e, Common.via_map, near.via (h := primitives F (recut N s p).keys) (h' := primitives F p.keys) fun
    | .oracle _, _ | .hash _, _ => rfl
    | .prf j y, l => congrArg (fun k => pure (F.prf k y)) (if_pos l),
    (plain_step ⟨p, run, batch⟩ r x).via_eq (f' := primitives (rehashed F) p.keys) (by
      rintro (z | y | _) h
      exacts [rfl, by cases y <;> first | rfl | exact h.elim, rfl])]
  refine Eq.trans ?_ (congrArg (fun q => _ <$> Prog.via _ q) same).symm
  refine Eq.trans (congrArg (fun q => _ <$> Prog.via _ q) same) ?_
  rw [Common.via_map, mm, mm]
  rfl

/-! ## The goal reads the events and the public key -/
variable {F} {G : Primitives E} {T : ℕ} (t : Table)
variable (F) in
/-- The events of w, under the table t. -/
def relog (w : Log (scheme G T N)) : Log (scheme F T N) := { carryLog F w with pub := t }
variable {t} {w : Log (scheme G T N)}
theorem relog_corrupt {i} : (relog F t w).Corrupt i ↔ w.Corrupt i := carry_corrupt
theorem relog_started {i r c} : (relog F t w).Started i r c ↔ w.Started i r c := carry_started
theorem relog_noted {i r n} : (relog F t w).Noted i r n ↔ w.Noted i r n := exists₃_congr fun _ _ _ => and_congr_left' carry_step
theorem relog_honest {h c} : (model F T N).Honest (relog F t w) h c ↔ (model G T N).Honest w h c := by
  simp only [Model.Honest, Log.Party, relog_corrupt, relog_noted]; rfl
theorem relog_enough {h P} : (model F T N).Enough (relog F t w) h P ↔ (model G T N).Enough w h P := by
  simp only [Model.Enough, relog_honest]
theorem relog_agreed {b h n} : (model F T N).Agreed (relog F t w) b h n ↔ (model G T N).Agreed w b h n := by
  simp only [Model.Agreed, Log.Party, relog_enough, relog_started]; rfl
theorem relog_released {y c r} : (relog F t w).Released y c r ↔ w.Released y c r := by
  simp only [Log.Released, Log.Party, relog_started, relog_noted]; rfl
theorem relog_line {b k k'} : (model F T N).Line (relog F t w) b k k' ↔ (model G T N).Line w b k k' := by
  have party {c h n} : (relog F t w).Party c (fun i => ∃ run aux, (relog F t w).Started i run (.reshare h n aux) ∧
      (relog F t w).Noted i run (.key h.key)) ↔ w.Party c fun i => ∃ run aux, w.Started i run (.reshare h n aux) ∧
      w.Noted i run (.key h.key) := by simp only [Log.Party, relog_started, relog_noted]; rfl
  exact ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih (relog_agreed.1 a) m (party.1 v),
    fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih (relog_agreed.2 a) m (party.2 v)⟩
theorem relog_protects (pk : t.pk = w.pub.pk) {b k} : (model F T N).Protects (relog F t w) b k ↔ (model G T N).Protects w b k := by
  have reach {k'} : (model F T N).Reach (relog F t w) b k k' ↔ (model G T N).Reach w b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih (relog_agreed.1 a),
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih (relog_agreed.2 a)⟩
  have given : (scheme F T N).given (relog F t w).pub k ↔ (scheme G T N).given w.pub k := by
    show k = ⟨t.pk, _⟩ ↔ k = ⟨w.pub.pk, _⟩
    rw [pk]
  simp only [Model.Protects, Log.Born, Model.Fit, Log.Party, reach, relog_honest, relog_started, relog_noted, given]; rfl
theorem relog_new {did a} : (model F T N).New (relog F t w) did true 4 a ↔ (model G T N).New w did true 4 a := by
  refine forall_congr' fun h => imp_congr relog_line (not_congr ?_)
  show (∃ r : Request types, _ ∧ _ ∧ _ ∧ _) ↔ ∃ r : Request types, _ ∧ _ ∧ _ ∧ _
  simp only [relog_enough, relog_honest, Log.Answered, relog_released, Bool.false_eq_true, false_imp_iff]
theorem padded_relog (a) (c : Conf F T N) (c' : Conf G T N) (e : c.log = relog F t c'.log) (pk : t.pk = c'.log.pub.pk) :
    unpadded F T N a c = unpadded G T N a c' := by
  unfold unpadded Model.valid
  rw [e]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun v => congrArg pure (propext (and_congr (and_congr_right' (relog_protects pk)) (forall₂_congr fun l r => ?_)))
  refine Iff.trans (iff_of_eq (congrArg (fun d => (model F T N).New _ d true 4 a) (funext₂ fun _ _ => propext ?_))) relog_new
  exact exists_congr fun _ => and_congr_right' (and_congr_right' relog_released)
end Graupel.Flat.Tamper.Joins
