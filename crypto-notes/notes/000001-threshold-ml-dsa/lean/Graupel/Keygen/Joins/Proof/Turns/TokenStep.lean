import Graupel.Keygen.Joins.Proof.Turns.CrewStep
/-! # Tokens: a step reads neither the seed of the table nor a key of a place outside the committee -/
noncomputable section
namespace Graupel.Keygen.Joins.Turning.Tokens
open Classical Finset Function Common Common.Threshold
open Links.Trim (Near Calm Low BatchBelow ite_map seq_map map_map)
open IdealKeygen (Blind seeded)
open Turns.Whole (old new among Extra Keyed Sizes)
variable {E : Evaluator} {α β γ : Type} (Z : Sizes)

theorem step_again (blind : Blind E) (s k) (p : Secrets) (s1 run batch r x) : Turns.Whole.step (E := E) Z ⟨again s k p, s1, run, batch⟩ r x =
    (fun y => (y.1, { y.2 with secrets := again s k p })) <$> Turns.Whole.step Z ⟨p, s1, run, batch⟩ r x := by
  obtain ⟨ev, rest⟩ := blind s p.table
  obtain ⟨va, re, sw⟩ := rest p.id
  let q := again s k p
  have e : (q.id = p.id ∧ q.T = p.T ∧ q.N = p.N ∧ q.handle = p.handle ∧ q.table.pk = p.table.pk ∧ q.table.A = p.table.A ∧
      q.table.ctResponse = p.table.ctResponse) ∧ coins (E := E) q = coins p ∧ pad (E := E) q = pad p ∧ phaseShare q = phaseShare p ∧
      lockValues q = lockValues p ∧ Turns.Whole.maskKeys (E := E) q = Turns.Whole.maskKeys p ∧
      Turns.Whole.gateValue (E := E) q = Turns.Whole.gateValue p ∧ Turns.Whole.approvalValue (E := E) q = Turns.Whole.approvalValue p ∧
      Turns.Whole.padResponse (E := E) q = Turns.Whole.padResponse p ∧ E.eval q.table = E.eval p.table ∧
      E.valueAt p.id q.table = E.valueAt p.id p.table ∧ E.rejectAt p.id q.table = E.rejectAt p.id p.table ∧
      E.switch p.id q.table = E.switch p.id p.table :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ev, va, re, sw⟩
  have e₁ : Turns.Whole.commitW (E := E) q = Turns.Whole.commitW p := by unfold Turns.Whole.commitW; simp only [e]; rfl
  have e₂ : shareValue (E := E) q = shareValue p := by unfold shareValue; simp only [e]
  have e₃ : Turns.Whole.shareLock (E := E) q = Turns.Whole.shareLock p := by
    unfold Turns.Whole.shareLock Evaluator.lockInput; simp only [e]; rfl
  have e₄ : Turns.Whole.shareResponse (E := E) Z q = Turns.Whole.shareResponse Z p := by
    unfold Turns.Whole.shareResponse; simp only [e]
  have up {β : Type} {a : Code E β} {b : Code E β} {f : β → β} (h : a = f <$> b) : old a = f <$> old b := h ▸ via_map ..
  show Turns.Whole.step Z ⟨q, s1, run, batch⟩ r x = (fun y : _ × Turns.Whole.State E => (y.1, { y.2 with secrets := q })) <$> _
  unfold Turns.Whole.step Turns.Whole.State.Alive
  simp only [e, e₁, e₂, e₃, e₄]
  dsimp only [q, again]
  split
  all_goals repeat' first
    | with_reducible refine ite_map ?_ ?_
    | with_reducible refine up ?_
    | with_reducible refine seq_map fun _ => ?_
    | with_reducible refine map_map fun _ => ?_
    | split
    | rfl

variable (N : ℕ)
def Good : Graupel.Call E ⊕ Extra → Prop
  | .inl x => Tame N x | .inr (.approval j _) | .inr (.prf j _) => j.val < N | .inr _ => True
def RunBelow : Turns.Whole.Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. | .opened t .. | .told t .. | .locked t .. => Links.Trim.Below N t | _ => True
/-- The state of party i names the committee, and all its tasks have their signers in it. -/
structure Inside (i : Party) (s : Turns.Whole.State E) : Prop where
  (id : s.secrets.id = i) (size : s.secrets.N = N) (run : ∀ r, RunBelow N (s.run r)) (batch : ∀ rid, ∀ b ∈ s.batch rid, BatchBelow N b)
variable {N}
theorem Inside.put {i} {s : Turns.Whole.State E} (h : Inside N i s) (r) {x} (hx : RunBelow N x) : Inside N i (s.put r x) :=
  ⟨h.id, h.size, fun r' => by
    show RunBelow N (update s.run r x r')
    rw [update_apply]; split_ifs
    exacts [hx, h.run r'], h.batch⟩
theorem Inside.store {i} {s : Turns.Whole.State E} (h : Inside N i s) (rid) {b} (hb : BatchBelow N b) : Inside N i (s.store rid b) :=
  ⟨h.id, h.size, h.run, fun rid' b' e => by
    change update s.batch rid (some b) rid' = some b' at e
    rw [update_apply] at e; split_ifs at e
    exacts [Option.some.inj e ▸ hb, h.batch rid' b' e]⟩
theorem good_old {P : α → Prop} {p : Code E α} (h : Near (Tame N) P p) : Near (Good N) P (old p) := near_via h fun _ u => Near.call u
theorem good_among {D : Finset Party} {f : Party → Turns.Whole.Code E Key} (h : ∀ j ∈ D, Calm (Good N) (f j)) : Calm (Good N) (among D f) :=
  Near.each fun j => Near.ite (fun m => Near.map (h j m) fun _ => trivial) fun _ => trivial
section
variable {p : Secrets} {S : Finset Party} (hp : p.id.val < N) (hS : ∀ j ∈ S, j.val < N) {n : ℕ}
theorem tame_oracle {z} (h : IdealKeygen.Seeding.Plain (E := E) (.oracle z)) : Calm (Tame N) (oracle (E := E) z) := Near.call ⟨trivial, h⟩
theorem tame_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ k v, Calm (Tame N) (f k v)) :
    Calm (Tame N) (forEach L f) := Near.each fun k => by
  cases L k with
  | none => trivial
  | some v => exact Near.map (h k v) fun _ => trivial
theorem tame_openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Calm (Tame N) (commit j o)) (L r) :
    Calm (Tame N) (openAll S commit L r) :=
  Near.map (Near.each fun j => Near.ite (fun _ => Near.map (h j _) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem tame_pick (A μ w) : Calm (Tame N) (pickChallenge (E := E) A μ w) :=
  Near.seq (Near.each fun _ => tame_shake _) fun _ => Near.seq (Near.each fun _ => Near.map (tame_shake _) fun _ => trivial) fun _ => trivial
include hp in
theorem tame_coins (x u y) : Calm (Tame N) (coins (E := E) p x u y) := Near.call ⟨hp, trivial⟩
include hS
theorem tame_pad (m x) : Calm (Tame N) (pad (E := E) p S m x) :=
  Near.map (Near.each fun j => Near.ite (fun h => Near.call ⟨hS j (mem_of_mem_erase h), trivial⟩) fun _ => trivial) fun _ => trivial
theorem good_pad (g x) : Calm (Good N) (Turns.Whole.padResponse (E := E) p S g x) :=
  Near.map (Near.each fun j => Near.ite (fun h => Near.call (hS j (mem_of_mem_erase h))) fun _ => trivial) fun _ => trivial
include hp
theorem tame_commitW (x rid a b) : Calm (Tame N) (Turns.Whole.commitW (E := E) p S x rid a b) :=
  Near.seq (tame_coins hp ..) fun _ => Near.seq (tame_coins hp ..) fun _ => Near.seq (tame_pad hS ..) fun _ =>
    Near.seq (tame_coins hp ..) fun _ => Near.seq (tame_oracle trivial) fun _ => Near.pure trivial
theorem tame_value (v a k) : Calm (Tame N) (shareValue (E := E) p S v a k) :=
  Near.seq (tame_hash _) fun _ => Near.seq (tame_coins hp ..) fun _ => Near.map (tame_pad hS ..) fun _ => trivial
theorem good_lock (rid v a k) : Calm (Good N) (Turns.Whole.shareLock (E := E) p S rid v a k) :=
  Near.seq (good_old (tame_hash _)) fun _ => Near.seq (good_old (Near.each fun _ => tame_hash _)) fun _ =>
    Near.seq (good_old (tame_hash _)) fun _ => Near.seq (good_old (Near.each fun _ => tame_oracle trivial)) fun _ =>
    Near.seq (Near.call hp) fun _ => Near.seq (good_old (tame_coins hp ..)) fun _ => Near.seq (good_old (tame_pad hS ..)) fun _ =>
    Near.pure trivial
theorem good_response (s1 v a k) : Calm (Good N) (Turns.Whole.shareResponse (E := E) Z p S s1 v a k) :=
  Near.ite (fun _ => Near.seq (Near.call trivial) fun _ => Near.map (good_pad hS ..) fun _ => trivial) fun _ =>
    Near.seq (good_old (tame_hash _)) fun _ => Near.seq (good_old (tame_coins hp ..)) fun _ => Near.map (good_pad hS ..) fun _ => trivial
end
theorem step_near {i} {s : Turns.Whole.State E} (h : Inside Z.N i s) (hi : i.val < Z.N) (r x) :
    Near (Good Z.N) (fun y => Inside Z.N i y.2) (Turns.Whole.step Z s r x) := by
  have hp : s.secrets.id.val < Z.N := h.id ▸ hi
  have stop : Inside Z.N i (s.put r .idle) := h.put r trivial
  have drop (rid) : Inside Z.N i ((s.put r .idle).store rid .dropped) := stop.store rid trivial
  have hr := h.run r
  unfold Turns.Whole.step
  dsimp only
  split
  all_goals try rw [‹s.run r = _›] at hr
  · exact Near.ite (fun c => good_old (Near.seq (Near.sample _) fun _ => Near.seq (tame_hash _) fun _ => Near.seq (tame_coins hp ..) fun _ =>
      Near.seq (tame_oracle trivial) fun _ => Near.pure (h.put r fun j hj => h.size ▸ c.2.2.2 j hj))) fun _ => h
  · exact Near.ite (fun _ => h.put r hr) fun _ => stop
  · refine Near.ite (fun _ => stop) fun _ => Near.seq (good_old (tame_openAll (fun _ _ => tame_oracle (by exact trivial)) ..)) fun y => ?_
    cases y with
    | none => exact stop
    | some y =>
      exact good_old (Near.seq (tame_oracle trivial) fun _ => Near.seq (Near.each fun _ => Near.seq (tame_oracle trivial) fun _ =>
        tame_oracle trivial) fun _ => Near.seq (tame_hash _) fun _ => Near.seq (Near.mapM (fun _ => tame_hash _) _) fun _ =>
        Near.seq (tame_hash _) fun _ => Near.ite (fun _ => Near.seq (tame_forEach fun _ _ => tame_commitW hp hr ..) fun _ =>
          Near.pure ((h.put r (x := .bound _) trivial).store _ hr)) fun _ => stop)
  · split
    · exact Near.ite (fun _ => Near.map (good_old (tame_hash _)) fun _ => stop.store _ (h.batch _ _ ‹_› :)) fun _ => drop _
    · exact h
  · exact Near.ite (fun c => Near.seq (good_old (tame_digest ..)) fun _ =>
      Near.map (good_among fun j m => Near.call (c.2.2.2.2 j m)) fun _ => h) fun _ => h
  · split
    swap; · exact h
    have ht := h.batch _ _ ‹_›
    refine Near.ite (fun c => Near.seq (good_old (tame_digest ..)) fun _ => Near.seq (Near.call trivial) fun _ =>
      Near.seq (Near.seq (good_among fun j m => Near.call ⟨ht j (mem_of_mem_erase m), trivial⟩) fun _ =>
        Near.map (good_among fun j m => Near.call (c.1.2 j (mem_sdiff.1 m).1)) fun _ => trivial) fun _ =>
      Near.seq (good_among fun j m => Near.call ⟨ht j (mem_of_mem_erase m), trivial⟩) fun _ => Near.seq (Near.each fun a => ?_) fun _ =>
      Near.pure ((h.put r (x := .opened ..) ht).store _ ht)) fun _ => h
    exact calm_elim fun _ => Near.map (Near.call trivial) fun _ => trivial
  · refine Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => good_old (Near.seq (tame_forEach fun _ _ =>
      Near.seq (tame_openAll (fun _ _ => tame_oracle (by exact trivial)) ..) fun y => ?_) fun _ => Near.ite (fun _ => drop _) fun _ =>
      Near.seq (tame_hash _) fun _ => Near.map (tame_forEach fun _ _ => tame_value hp hr ..) fun _ => h.put r hr)
    cases y with
    | none => trivial
    | some y => exact Near.map (tame_pick ..) fun _ => trivial
  · refine Near.ite (fun _ => h) fun _ => Near.ite (fun _ => drop _) fun _ => Near.seq (good_old (tame_hash _)) fun _ =>
      Near.seq (Near.each fun a => ?_) fun _ => Near.pure (h.put r hr)
    exact calm_elim fun _ => Near.map (good_lock hp hr ..) fun _ => trivial
  · refine Near.ite (fun _ => h) fun _ => ?_
    split
    · exact h
    · exact Near.ite (fun _ => Near.ite (fun _ => Near.map (good_response Z hp hr ..) fun _ => h.put r hr) fun _ => h.put r hr) fun _ => drop _
  · exact h
end Graupel.Keygen.Joins.Turning.Tokens
