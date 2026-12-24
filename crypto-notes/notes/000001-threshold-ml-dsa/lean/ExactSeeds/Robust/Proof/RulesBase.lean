import ExactSeeds.Robust.Statement.Simulator
import ExactSeeds.Proof.RulesBase
/-! # The steps of the parties' bookkeeping

One relation lists what an ask can change in the state of the game, for any values behind the engine. The states that these
steps reach from the start are the ground of all invariants. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_serve)

section Moves
variable {Γ : Profile} {τ : Type}
/-- The state with a new memory at party `i`. -/
def put (st : State Γ τ) (i : Fin Γ.N) (p : Local Γ) : State Γ τ := { st with party := update st.party i p }
def joinAt (p : Local Γ) (b : ℕ) (r : BatchReq Γ.N) : Local Γ :=
  { p with
    joined := update p.joined b (some true)
    hold := fun k x => if x ∈ partsOf r k ∧ x.1 ≠ b then .locked b else p.hold k x }
def startAt (p : Local Γ) (r : Request Γ) : Local Γ :=
  { p with
    ready := fun a => if a ∈ r.attempts then false else p.ready a
    hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
    runs := p.runs ++ [⟨r, [], true⟩] }
/-- The memory after the reply `x` to the view `v` of run `n`, where `e` gives `c t₀`. -/
def replyAt (p : Local Γ) (n : ℕ) (r : Request Γ) (e : ℕ → Vec 6 ℤ) (v : List Reply) (x : Reply) : Local Γ :=
  let q := p.act n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))
  { q with refused := ((List.range r.attempts.length).filter (r.Refuses e v x)).map (⟨r, v ++ [x], ·⟩) ++ q.refused }
def auditAt (p : Local Γ) (l : List (Refusal Γ)) : Local Γ := { p with audits := l :: p.audits }
def dropAt (p : Local Γ) (k : Item) (x : Name) : Local Γ := { p with hold := update p.hold k (update (p.hold k) x .gone) }
def restartAt (p : Local Γ) : Local Γ :=
  { p with
    hold := fun _ _ => .gone, ready := fun _ => false, refused := []
    joined := fun b => (p.joined b).map fun _ => false
    runs := p.runs.map fun x => { x with live := false } }
/-- The attempts of `as` that are not settled settle on `m`. -/
def settleAll (as : List Name) (m : Bytes) (st : State Γ τ) (l : List Bytes) (z : τ) : State Γ τ :=
  { st with settled := fun a => if a ∈ as ∧ st.settled a = none then some m else st.settled a, signed := l, values := z }
/-- The list `l` of signed messages after such a step. -/
def SignedAfter (as : List Name) (m : Bytes) (st : State Γ τ) (l : List Bytes) : Prop :=
  ∀ x, x ∈ l ↔ x ∈ st.signed ∨ (x = m ∧ ∃ a ∈ as, st.settled a = none)
/-- The request of batch `b`. -/
def reqOf (st : State Γ τ) (b : ℕ) : Option (BatchReq Γ.N) := (st.batches[b]?).map (·.req)
def Going (st : State Γ τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.going = true
def Passed (st : State Γ τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.passed = true
def Spoiled (st : State Γ τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.spoiled = true
/-- An attempt of batch `b` names the part `x`. -/
def Names (st : State Γ τ) (b : ℕ) (k : Item) (x : Name) : Prop := ∃ r, reqOf st b = some r ∧ x ∈ partsOf r k
/-- `x` is the part of kind `k` of the attempt `a`. -/
def PartOf (st : State Γ τ) (k : Item) (a x : Name) : Prop := ∃ r, reqOf st a.1 = some r ∧ (partsOf r k)[a.2]? = some x
/-- `x` is a new item of kind `k` of its batch. -/
def Makes (st : State Γ τ) (k : Item) (x : Name) : Prop := ∃ r, reqOf st x.1 = some r ∧ x.2 < newOf r k
/-- `a` is an attempt of its batch. -/
def IsAttempt (st : State Γ τ) (a : Name) : Prop := ∃ r, reqOf st a.1 = some r ∧ a.2 < r.attempts.length
end Moves

variable {Γ : Profile} (C : Finset (Fin Γ.N)) (cap : ℕ) {τ : Type}
  (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ) (T : Name → τ → Tops)
/-- The step at a view, where `E` gives `c t₀` from the request and the first reply. -/
def stepAt (r : Request Γ) (v : List Reply) : Step := r.step (E r v.head?) v
/-- A party with the view `v` may take the reply `x`, where `T` gives the true value of Top. -/
def Allowed (st : State Γ τ) (r : Request Γ) (v : List Reply) (x : Reply) : Prop :=
  ∀ k a g, stepAt E r v = .reveal k a g → x = .pass → MayPass C st r v k a (T (r.name a) st.values)
/-- Batch `b` may go on. -/
def MayGo (st : State Γ τ) (b : ℕ) (B : Batch Γ.N) : Prop :=
  st.batches[b]? = some B ∧ B.going = false ∧ 2 * Γ.f + 1 ≤ #B.req.prep ∧
    (∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) ∧ st.count + B.req.attempts.length ≤ cap
/-- The test that each look at Shift or Mark passes. -/
def MayLook (st : State Γ τ) (r : Request Γ) (v : List Reply) (a : ℕ) : Prop :=
  2 * Γ.f + 1 ≤ #r.O ∧ Sent C st r v ∧ a < r.attempts.length ∧ ∃ y, st.owner y = some (r.name a)
/-- The views at which Shift runs on a side. -/
def ShiftAt (st : State Γ τ) (r : Request Γ) (v : List Reply) (a : ℕ) : Bool → Prop
  | false => ∃ w, v = [.tops w]
  | true => ∃ w s φ, v = [.tops w, .shifts s, .marks φ] ∧ φ a = 0 ∧ ∃ y, (r, [.tops w, .shifts s], a, .marks y) ∈ st.seen
/-- The views at which Mark runs on a side. -/
def MarkAt (v : List Reply) (a : ℕ) : Bool → Prop
  | false => ∃ w s, v = [.tops w, .shifts s]
  | true => ∃ w s φ s', v = [.tops w, .shifts s, .marks φ, .shifts s'] ∧ φ a = 0
/-- What a party's step at the view `v` adds to the values shown. -/
def Adds (r : Request Γ) (v : List Reply) (l : List (Request Γ × List Reply × ℕ × Val)) : Prop :=
  l = [] ∨ ∃ a y, l = [(r, v, a, .residues y)] ∧ ((∃ g, stepAt E r v = .low a g) ∨ ∃ g D, stepAt E r v = .band a g D)

/-- One ask that is not refused and changes the state. Shown values and the state behind the values are arbitrary. -/
inductive Next (st : State Γ τ) : State Γ τ → Prop
  | approve i msg : Next st (put st i { st.party i with approves := msg :: (st.party i).approves })
  | name r : Next st { st with batches := st.batches ++ [⟨r, false, false, false⟩] }
  | join i b B : st.batches[b]? = some B → i ∉ C → MayJoin st i b B.req → Next st (put st i (joinAt (st.party i) b B.req))
  | go b B z : MayGo C cap st b B → Next st { st with
      batches := st.batches.set b { B with going := true }, count := st.count + B.req.attempts.length
      owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x
      values := z }
  | spoil b r z : st.batches[b]? = some ⟨r, true, false, false⟩ →
      Next st { st with batches := st.batches.set b ⟨r, true, true, false⟩, values := z }
  | verdict i b B (pass : Bool) : st.batches[b]? = some B → i ∉ C → (st.party i).joined b = some true →
      (pass → B.going ∧ !B.spoiled) → Next st { put st i ((st.party i).verdict b B.req pass) with
        batches := st.batches.set b { B with passed := B.passed || pass } }
  | start i r : i ∉ C → MayStart st i r → ¬ Quorum C (put st i (startAt (st.party i) r)) r →
      Next st (put st i (startAt (st.party i) r))
  | fire i r l z : i ∉ C → MayStart st i r → Quorum C (put st i (startAt (st.party i) r)) r →
      SignedAfter r.attempts r.msg st l → Next st (settleAll r.attempts r.msg (put st i (startAt (st.party i) r)) l z)
  | shift r v a side named y z : MayLook C st r v a → ShiftAt st r v a side → Next st { st with
      seen := (r, v, a, .shifts y) :: st.seen, values := z
      errors := update st.errors (r.name a) (update (st.errors (r.name a)) side (some ((st.errors (r.name a) side).getD named))) }
  | mark r v a side y z : MayLook C st r v a → MarkAt v a side → st.errors (r.name a) side ≠ none →
      Next st { st with seen := (r, v, a, .marks y) :: st.seen, values := z }
  | reply i n r v x l gv z : (st.party i).runs[n]? = some ⟨r, v, true⟩ → i ∉ C → Allowed C E T st r v x → Adds E r (v ++ [x]) l →
      Next st { put st i (replyAt (st.party i) n r (E r (v ++ [x]).head?) v x) with seen := l ++ st.seen, given := gv, values := z }
  | audit i l : i ∉ C → (st.party i).MayAudit l → Next st (put st i (auditAt (st.party i) l))
  | closeRun i n x : (st.party i).runs[n]? = some x → x.live → Next st (put st i ((st.party i).closeRun n x))
  | closeAttempt i a : (st.party i).ready a → Next st (put st i ((st.party i).close [a]))
  | drop i k x : (st.party i).hold k x = .free → Next st (put st i (dropAt (st.party i) k x))
  | restart i : Next st (put st i (restartAt (st.party i)))
/-- The step keeps the true value of Top on settled attempts. -/
def Steady (st st' : State Γ τ) : Prop := ∀ a, st.settled a ≠ none → T a st'.values = T a st.values
/-- The states that steady steps reach from the start. -/
inductive Reach : State Γ τ → Prop
  | start x : Reach (State.start x)
  | step {st st'} : Reach st → Next C cap E T st st' → Steady T st st' → Reach st'

/-! ## The host takes these steps -/

/-- `c~` and `c` for each attempt of a request, under the function `H`, from the first reply. -/
def chalOf (H : Bytes → Out) (pk : Online.Key) (r : Request Γ) : Option Reply → ℕ → Bytes × Chal
  | some (.tops w1) => fun a => if a < r.attempts.length then
      let ct := take 48 (H (take 64 (H (take 64 (H (PK.of pk.1 pk.2).encode) ++ r.msg)) ++ w1Encode (w1 a)))
      (ct, sampleInBall (H ct)) else ([], 0)
  | _ => fun _ => ([], 0)
/-- `c t₀` for each attempt of a request. -/
def hintOf (H : Bytes → Out) (pk : Online.Key) (r : Request Γ) (o : Option Reply) (a : ℕ) : Vec 6 ℤ :=
  scale (chalOf H pk r o a).2 (low pk.2)

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {ρ : Rule} (up : (y : Q₀) → Prog Q R (R₀ y))
  {hash : Bytes → Prog Q R Out} {H : Bytes → Out} (pk : Online.Key) (val : Values Q R Γ.N ρ τ)
theorem challenges_eq (hH : ∀ x, hash x = pure (H x)) (r : Request Γ) (v : List Reply) :
    challenges hash pk r v = pure (chalOf H pk r v.head?) := by
  obtain rfl : hash = fun x => pure (H x) := funext hH
  rcases v with _ | ⟨x, v⟩
  · rfl
  cases x <;> try rfl
  simp only [challenges, digest, challengeOf, pure_bind, each_pure, map_pure, List.head?_cons, chalOf]
  congr 1
theorem step_snoc (r : Request Γ) (v : List Reply) (x : Reply) : r.step (E r (v ++ [x]).head?) v = stepAt E r v := by
  cases v <;> rfl
theorem leaves_settle (r : Request Γ) (st : State Γ τ) : Leaves
    (fun s => ∃ l z, SignedAfter r.attempts r.msg st l ∧ s = settleAll r.attempts r.msg st l z) (settle Γ ρ val r st) := by
  unfold settle
  generalize r.attempts = as
  induction as generalizing st with
  | nil => exact ⟨st.signed, st.values, fun x => by simp, by simp [settleAll]⟩
  | cons a as ih =>
    rw [List.foldlM_cons]
    split_ifs with h
    · rw [bind_assoc]
      refine leaves_then fun z => ?_
      rw [pure_bind]
      refine leaves_mono (ih _) ?_
      rintro s ⟨l, z', hl, rfl⟩
      refine ⟨l, z', fun x => ?_, ?_⟩
      · rw [hl x]; simp only [List.mem_cons, exists_eq_or_imp, h, true_or, and_true]; tauto
      · simp only [settleAll, State.mk.injEq, and_true, true_and]
        funext b
        by_cases e : b = a
        · subst e; simp [h]
        · simp [e]
    · rw [pure_bind]
      refine leaves_mono (ih _) ?_
      rintro s ⟨l, z', hl, rfl⟩
      refine ⟨l, z', fun x => ?_, ?_⟩
      · rw [hl x]; simp [h]
      · simp only [settleAll, State.mk.injEq, and_true, true_and]
        funext b
        by_cases e : b = a
        · subst e; simp [h]
        · simp [e]
/-- Each answer of the host keeps the state or takes a step. -/
theorem host_next (hH : ∀ x, hash x = pure (H x)) (x : Q₀ ⊕ Ask Γ ρ) (st : State Γ τ) :
    Leaves (fun r => r.2 = st ∨ Next C cap (hintOf H pk) val.top st r.2) (host Γ ρ C cap up hash pk val x st) := by
  rcases x with y | ask
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => .inl rfl
  cases ask with
  | approve i msg => exact .inr (.approve i msg)
  | name r => exact .inr (.name r)
  | join i b =>
    simp only [host]; split
    · split_ifs with h
      · exact .inr (.join i b _ ‹_› h.1 h.2)
      · exact .inl rfl
    · exact .inl rfl
  | go b z named =>
    simp only [host]; split
    · split_ifs with h
      · exact leaves_then fun z => .inr (.go b _ z ⟨‹_›, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      · exact .inl rfl
    · exact .inl rfl
  | spoil b =>
    simp only [host]; split
    · exact leaves_then fun z => .inr (.spoil b _ _ ‹_›)
    · exact .inl rfl
  | verdict i b pass =>
    simp only [host]; split
    · split_ifs with h
      · exact .inr (.verdict i b _ pass ‹_› h.1 h.2.1 h.2.2)
      · exact .inl rfl
    · exact .inl rfl
  | start i r =>
    simp only [host]
    by_cases h : i ∉ C ∧ MayStart st i r
    · rw [if_pos h]
      by_cases f : Quorum C (put st i (startAt (st.party i) r)) r
      · refine (congrArg _ (if_pos f)).mpr (leaves_map (leaves_settle val r _) ?_)
        rintro s ⟨l, z, hl, rfl⟩
        exact .inr (.fire i r l z h.1 h.2 f hl)
      · exact (congrArg _ (if_neg f)).mpr (.inr (.start i r h.1 h.2 f))
    · rw [if_neg h]; exact .inl rfl
  | top a => simp only [host]; split_ifs <;> exact .inl rfl
  | look r v a named =>
    simp only [host, challenges_eq pk hH, pure_bind]
    by_cases h : MayLook C st r v a
    · refine (congrArg _ (if_pos h)).mpr ?_
      split
      · exact leaves_then fun z => .inr (.shift r _ a false named _ _ h ⟨_, rfl⟩)
      · split_ifs with e
        · exact leaves_then fun z => .inr (.mark r _ a false _ _ h ⟨_, _, rfl⟩ e)
        · exact .inl rfl
      · split_ifs with e
        · exact leaves_then fun z => .inr (.shift r _ a true named _ _ h ⟨_, _, _, rfl, e⟩)
        · exact .inl rfl
      · split_ifs with e e'
        · exact leaves_then fun z => .inr (.mark r _ a true _ _ h ⟨_, _, _, _, rfl, e⟩ e')
        · exact .inl rfl
        · exact .inl rfl
      · exact .inl rfl
    · exact (congrArg _ (if_neg h)).mpr (.inl rfl)
  | reply i n x =>
    simp only [host, challenges_eq pk hH, pure_bind]
    split
    · rename_i r v hr
      by_cases hi : i ∈ C
      · rw [if_pos hi]; exact .inl rfl
      rw [if_neg hi]
      refine (Classical.em _).elim (fun ha => (congrArg _ (if_pos ha)).mpr ?_) fun ha => (congrArg _ (if_neg ha)).mpr (.inl rfl)
      · have ha : Allowed C (hintOf H pk) val.top st r v x := fun k a g e => by
          rw [← step_snoc _ r v x] at e
          have e' : r.step (fun a => scale (chalOf H pk r (v ++ [x]).head? a).2 (low pk.2)) v = _ := e
          rwa [e'] at ha
        have nx := fun l gv z => Next.reply (cap := cap) i n r v x l gv z hr hi ha
        split
        · rename_i a g e
          exact leaves_then fun z => .inr (nx [_] st.given _ (.inr ⟨a, _, rfl, .inl ⟨g, e⟩⟩))
        · rename_i a g D e
          exact .inr (nx [_] st.given st.values (.inr ⟨a, _, rfl, .inr ⟨g, D, e⟩⟩))
        · exact leaves_then fun z => .inr (nx [] _ _ (.inl rfl))
        · exact .inr (nx [] st.given st.values (.inl rfl))
    · exact .inl rfl
  | audit i l =>
    simp only [host]; split_ifs with h
    · exact .inr (.audit i l h.1 h.2)
    · exact .inl rfl
  | audited O l => simp only [host]; split_ifs <;> exact .inl rfl
  | closeRun i n =>
    simp only [host]; split
    · split_ifs with h
      · exact .inr (.closeRun i n _ ‹_› h)
      · exact .inl rfl
    · exact .inl rfl
  | closeAttempt i a =>
    simp only [host]; split_ifs with h
    · exact .inr (.closeAttempt i a h)
    · exact .inl rfl
  | drop i k x =>
    simp only [host]; split_ifs with h
    · exact .inr (.drop i k x h)
    · exact .inl rfl
  | restart i => exact .inr (.restart i)
end Host
end ExactSeeds.Robust.Proof
