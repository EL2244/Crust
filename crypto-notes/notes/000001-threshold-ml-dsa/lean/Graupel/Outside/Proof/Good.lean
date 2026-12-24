import Graupel.Outside.Proof.Values
/-! What B knows of a light signer, and the steps that keep it right -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
variable {Λ : Form} (g : (z : Oracle) → z.Ans) (x : Λ.W.Entries) (p : Secrets)

def blockOf (a : Attempt) : Fin 8 := ⟨a.val / 7, by omega⟩
def trueAt (u : Λ.State) (rid : Digest) (a : Attempt) : Λ.Block :=
  trueBlock g p.table (u.source rid (.block 0)).coin (blockOf a)
def Past (s : Graupel.State Λ.E) (rid : Digest) : Prop :=
  (∃ t view b kept, s.batch rid = some (.ready t view b kept)) ∨ s.batch rid = some .dropped
theorem Past.ne {s : Graupel.State Λ.E} {rid} (h : Past s rid) : s.batch rid ≠ none := by
  rcases h with ⟨_, _, _, _, h⟩ | h <;> simp [h]
def Rest (u : Λ.State) (rid : Digest) (a : Attempt) (k : Kept Λ.E) : Prop :=
  Λ.lists.ahead → k.block.2.1 = (trueAt g p u rid a).2.1
def RunGood (u : Λ.State) (v : Seen) (r : ℕ) : Run Λ.E → Prop
  | .idle => True
  | .coinCommitted t _ tid _ _ => tid = (Λ.named x).hash (.task p.handle t) ∧ v.task r = t
  | .coinOpened t _ tid _ L => tid = (Λ.named x).hash (.task p.handle t) ∧ v.task r = t ∧ v.list r = L
  | .bound rid => v.bound r = rid ∧ u.base.batch rid ≠ none
  | .opened t rid _ μ b kept => Past u.base rid ∧ v.bodies rid = b ∧ (∀ a, ∀ k ∈ kept a, Rest g p u rid a k) ∧
      ∃ I msg, v.request r = (t.signers, rid, I, msg) ∧ μ = digestOf g p.table.pk msg ∧ ∀ a, (kept a).isSome ↔ a ∈ I
  | .told _ rid _ live => Past u.base rid ∧ (∀ a, ∀ k ∈ live a, Rest g p u rid a k.1) ∧ (¬ Λ.lists.ahead →
      (v.request r).2.1 = rid ∧ v.live r = (fun a => (live a).map (·.2)) ∧
      ∀ a, ∀ k ∈ live a, u.kept r a = Λ.V.value p.table (trueAt g p u rid a).2.1 a.position k.2.2)
def BatchGood (u : Λ.State) (v : Seen) (rid : Digest) : Batch Λ.E → Prop
  | .committed _ kept => ∀ a, ∀ k ∈ kept a, Rest g p u rid a k.1
  | .ready _ _ b kept => v.bodies rid = b ∧ ∀ a, ∀ k ∈ kept a, Rest g p u rid a k
  | .dropped => True
structure Good (u : Λ.State) (v : Seen) : Prop where
  secrets : u.base.secrets = p
  entries : u.entries = x
  source : ∀ rid, ∃ t L coin, u.source rid = Query.mk t L coin
  runs : ∀ r, RunGood g x p u v r (u.base.run r)
  batches : ∀ rid, ∀ b ∈ u.base.batch rid, BatchGood g p u v rid b
variable {g x p} {u u' : Λ.State} {v v' : Seen} {r : ℕ}
theorem Good.named (h : Good g x p u v) (r rid) (e : Run.rid? (u.base.run r) = some rid) : u.base.batch rid ≠ none := by
  have := h.runs r
  rcases e' : u.base.run r with _ | _ | _ | _ | _ | _ <;> rw [e'] at e this <;> cases e
  exacts [this.2, this.1.ne, this.1.ne]
/-- The fields that B keeps by run agree off the run r. -/
def Off (r : ℕ) (v v' : Seen) : Prop := ∀ r' ≠ r, v'.task r' = v.task r' ∧ v'.list r' = v.list r' ∧ v'.bound r' = v.bound r' ∧
  v'.request r' = v.request r' ∧ v'.live r' = v.live r'
theorem Good.next (h : Good g x p u v) (secrets : u'.base.secrets = u.base.secrets) (entries : u'.entries = u.entries)
    (source : ∀ rid, ∃ t L coin, u'.source rid = Query.mk t L coin) (off : Off r v v')
    (others : ∀ r' ≠ r, u'.base.run r' = u.base.run r' ∧ u'.kept r' = u.kept r')
    (stays : ∀ rid, u.base.batch rid ≠ none → u'.base.batch rid ≠ none ∧ u'.source rid = u.source rid)
    (past : ∀ rid, Past u.base rid → Past u'.base rid ∧ v'.bodies rid = v.bodies rid)
    (run : RunGood g x p u' v' r (u'.base.run r))
    (batches : ∀ rid, ∀ b ∈ u'.base.batch rid, u.base.batch rid = some b ∨ BatchGood g p u' v' rid b) : Good g x p u' v' := by
  have at' (rid) (e : u.base.batch rid ≠ none) : trueAt g p u' rid = trueAt g p u rid := by
    funext a; simp only [trueAt, (stays rid e).2]
  have rest (rid) (e : u.base.batch rid ≠ none) : Rest g p u' rid = Rest g p u rid := by
    funext a k; simp only [Rest, at' rid e]
  refine ⟨secrets.trans h.secrets, entries.trans h.entries, source, fun r' => ?_, fun rid b hb => ?_⟩
  · by_cases e : r' = r
    · exact e ▸ run
    obtain ⟨o1, o2, o3, o4, o5⟩ := off r' e
    have := h.runs r'
    rw [(others r' e).1]
    rcases e' : u.base.run r' with _ | _ | _ | ⟨rid⟩ | ⟨t, rid, _⟩ | ⟨t, rid, _⟩ <;> rw [e'] at this <;>
      simp only [RunGood, o1, o2, o3, o4, o5] at this ⊢
    · exact this
    · exact this
    · exact ⟨this.1, (stays rid this.2).1⟩
    · rw [(past rid this.1).2, rest rid this.1.ne]; exact ⟨(past rid this.1).1, this.2⟩
    · rw [rest rid this.1.ne, at' rid this.1.ne, (others r' e).2]; exact ⟨(past rid this.1).1, this.2⟩
  · rcases batches rid b hb with e | e
    · have := h.batches rid b e
      have ne : u.base.batch rid ≠ none := by simp [e]
      rcases b with _ | _ | _ <;> simp only [BatchGood, rest rid ne] at this ⊢
      · exact this
      · rw [(past rid (.inl ⟨_, _, _, _, e⟩)).2]; exact this
    · exact e
theorem off_refl (r) (v : Seen) : Off r v v := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- A step that writes the run r alone. -/
theorem Good.put (h : Good g x p u v) {y : Run Λ.E} {kept took} (off : Off r v v') (bodies : v'.bodies = v.bodies)
    (k : ∀ r' ≠ r, kept r' = u.kept r')
    (run : RunGood g x p { u with base := u.base.put r y, kept := kept, took := took } v' r y) :
    Good g x p { u with base := u.base.put r y, kept := kept, took := took } v' :=
  h.next rfl rfl h.source off (fun r' e => ⟨update_of_ne e .., k r' e⟩) (fun _ e => ⟨e, rfl⟩)
    (fun _ e => ⟨e, by rw [bodies]⟩) (by simpa only [State.put, update_self] using run) fun _ _ e => .inl e
theorem Good.stop (h : Good g x p u v) (took) : Good g x p { u with base := u.base.put r .idle, took := took } v :=
  h.put (off_refl r v) rfl (fun _ _ => rfl) trivial
/-- A step that ends the run r and drops a batch that exists. -/
theorem Good.drop (h : Good g x p u v) {rid} : Good g x p { u with base := (u.base.put r .idle).store rid .dropped } v := by
  refine h.next rfl rfl h.source (off_refl r v) (fun r' e => ⟨update_of_ne e .., rfl⟩) (fun rid' e => ⟨?_, rfl⟩)
    (fun rid' e => ⟨?_, rfl⟩) (by simp only [State.put, State.store, update_self]; trivial) fun rid' b e => ?_
  all_goals by_cases c : rid' = rid
  · subst c; simp [State.store]
  · simpa only [State.store, State.put, update_of_ne c] using e
  · subst c; exact .inr (update_self ..)
  · simpa only [Past, State.store, State.put, update_of_ne c] using e
  · subst c; simp only [State.store, update_self, Option.mem_def, Option.some.injEq] at e; subst e; exact .inr trivial
  · exact .inl (by simpa only [State.store, State.put, update_of_ne c, Option.mem_def] using e)

/-- B's notes, read on the input of the step. -/
def afterOn (v : Seen) (r : ℕ) (live : ByAttempt Pick) : Input → Output → Seen
  | .start t, .coinCommitment _ => { v with task := update v.task r t }
  | .coinCommitments L, .coinOpener _ => { v with list := update v.list r L }
  | _, .commitments rid _ => { v with bound := update v.bound r rid }
  | .bodies x, .done => { v with bodies := update v.bodies (v.bound r) x }
  | .sign S rid I msg, .openers .. => { v with request := update v.request r (S, rid, I, msg) }
  | _, .valueShares _ => { v with live := update v.live r live }
  | _, _ => v
theorem after_eq {c : Command types ⊕ Input} {y : Input} (h : input p c = some y) (live o n) :
    v.after r live c (some (o, n)) = afterOn v r live y o := by
  rcases c with (_ | _ | ⟨h', S, msg, _ | ⟨rid, I⟩⟩ | _ | _ | _) | c
  any_goals cases h
  · simp only [input] at h; split_ifs at h; cases h; cases o <;> rfl
  · cases o <;> rfl
  · cases c <;> cases h <;> cases o <;> rfl
theorem after_refused (live c n) : v.after r live c (some (.refused, n)) = v := by
  rcases c with (_ | _ | ⟨h', S, msg, _ | ⟨rid, I⟩⟩ | _ | _ | _) | c <;> first | rfl | cases c <;> rfl
theorem after_none (live c) : v.after r live c none = v := by
  rcases c with (_ | _ | ⟨h', S, msg, _ | ⟨rid, I⟩⟩ | _ | _ | _) | c <;> first | rfl | cases c <;> rfl
theorem afterOn_refused (live y) : afterOn v r live y .refused = v := by cases y <;> rfl
theorem afterOn_dropped (live y) : afterOn v r live y .dropped = v := by cases y <;> rfl
end Graupel.Outside
