import ExactSeeds.Statement.Simulator
import Common.Tools.Prog
/-! # The steps of the parties' bookkeeping

One relation lists what an ask can change in the state of the game, for any values behind the engine. The states that these
steps reach from the start are the ground of all invariants. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

section Moves
variable {N : ℕ} {τ : Type}
/-- The state with a new memory at party `i`. -/
def put (st : State N τ) (i : Fin N) (p : Local N) : State N τ := { st with party := update st.party i p }
def joinAt (p : Local N) (b : ℕ) (r : BatchReq N) : Local N :=
  { p with
    joined := update p.joined b (some true)
    hold := fun k x => if x ∈ partsOf r k ∧ x.1 ≠ b then .locked b else p.hold k x }
def startAt (Γ : Profile) (p : Local N) (r : RunReq N) : Local N :=
  { p with
    ready := fun a => if a ∈ r.attempts then false else p.ready a
    hold := fun k x => if k = .gate ∧ x ∈ r.gates then .locked p.runs.length else p.hold k x
    runs := p.runs ++ [⟨r, !Γ.approval || r.again, [], true⟩] }
def approvedAt (p : Local N) (n : ℕ) (r : RunReq N) (v : List Reply) : Local N :=
  { p with runs := p.runs.set n ⟨r, true, v, true⟩, tokens := (r.msg, r.O, r.S) :: p.tokens }
def dropAt (p : Local N) (k : Item) (x : Name) : Local N := { p with hold := update p.hold k (update (p.hold k) x .gone) }
def restartAt (p : Local N) : Local N :=
  { p with
    tokens := [], hold := fun _ _ => .gone, ready := fun _ => false
    joined := fun b => (p.joined b).map fun _ => false
    runs := p.runs.map fun x => { x with live := false } }
/-- The attempts of `as` that are not settled settle on `m`. -/
def settleAll (as : List Name) (m : Bytes) (st : State N τ) (l : List Bytes) (z : τ) : State N τ :=
  { st with settled := fun a => if a ∈ as ∧ st.settled a = none then some m else st.settled a, signed := l, values := z }
/-- The list `l` of signed messages after such a step. -/
def SignedAfter (as : List Name) (m : Bytes) (st : State N τ) (l : List Bytes) : Prop :=
  ∀ x, x ∈ l ↔ x ∈ st.signed ∨ (x = m ∧ ∃ a ∈ as, st.settled a = none)
/-- The request of batch `b`. -/
def reqOf (st : State N τ) (b : ℕ) : Option (BatchReq N) := (st.batches[b]?).map (·.req)
def Going (st : State N τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.going = true
def Passed (st : State N τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.passed = true
def Spoiled (st : State N τ) (b : ℕ) : Prop := ∃ B, st.batches[b]? = some B ∧ B.spoiled = true
/-- An attempt of batch `b` names the part `x`. -/
def Names (st : State N τ) (b : ℕ) (k : Item) (x : Name) : Prop := ∃ r, reqOf st b = some r ∧ x ∈ partsOf r k
/-- `x` is the part of kind `k` of the attempt `a`. -/
def PartOf (st : State N τ) (k : Item) (a x : Name) : Prop := ∃ r, reqOf st a.1 = some r ∧ (partsOf r k)[a.2]? = some x
/-- `x` is a new item of kind `k` of its batch. -/
def Makes (st : State N τ) (k : Item) (x : Name) : Prop := ∃ r, reqOf st x.1 = some r ∧ x.2 < newOf r k
/-- `a` is an attempt of its batch. -/
def IsAttempt (st : State N τ) (a : Name) : Prop := ∃ r, reqOf st a.1 = some r ∧ a.2 < r.attempts.length
end Moves

variable (Γ : Profile) (C : Finset (Fin Γ.N)) (cap : ℕ) {τ : Type}
  (E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ) (T : Name → τ → Tops)
/-- The step at a view, where `E` gives `c t₀` from the request and the first reply. -/
def stepAt (r : RunReq Γ.N) (v : List Reply) : Step := step Γ r (E r v.head?) v
/-- A party with the view `v` may take the reply `x`, where `T` gives the true value of Top. -/
def Allowed (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (x : Reply) : Prop :=
  ∀ k a g, stepAt Γ E r v = .verdict k a g → x = .pass → MayPass Γ C st r v k a (T (r.attempts.getD a default) st.values)
/-- The start of a run settles its attempts. -/
def Fires (st : State Γ.N τ) (r : RunReq Γ.N) : Prop :=
  if Γ.approval then r.again = true else Started Γ C st (if Γ.fixed then r.S else r.O) r
/-- Batch `b` may go on. -/
def MayGo (st : State Γ.N τ) (b : ℕ) (B : Batch Γ.N) : Prop :=
  st.batches[b]? = some B ∧ B.going = false ∧ #B.req.prep = Γ.M ∧
    (∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) ∧ st.count + B.req.attempts.length ≤ cap
/-- The test that each look at Shift or Mark passes. -/
def MayLook (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (a : ℕ) : Prop :=
  #r.O = Γ.T ∧ Sent Γ C st r v ∧ a < r.attempts.length ∧ ∃ y, st.owner y = r.attempts[a]?
/-- The views at which Shift runs on a side. -/
def ShiftAt (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (a : ℕ) : Bool → Prop
  | false => ∃ w, v = [.tops w]
  | true => ∃ w s φ, v = [.tops w, .shifts s, .marks φ] ∧ φ a = 0 ∧ ∃ y, (r, [.tops w, .shifts s], a, .marks y) ∈ st.seen
/-- The views at which Mark runs on a side. -/
def MarkAt (v : List Reply) (a : ℕ) : Bool → Prop
  | false => ∃ w s, v = [.tops w, .shifts s]
  | true => ∃ w s φ s', v = [.tops w, .shifts s, .marks φ, .shifts s'] ∧ φ a = 0
/-- What a party's step at the view `v` adds to the values shown. -/
def Adds (st : State Γ.N τ) (r : RunReq Γ.N) (v : List Reply) (l : List (RunReq Γ.N × List Reply × ℕ × Val)) : Prop :=
  l = [] ∨ ∃ a y, l = [(r, v, a, .residues y)] ∧
    ((∃ g, stepAt Γ E r v = .low a g ∧ ∀ k, Shows Γ C st r v k) ∨ ∃ g D, stepAt Γ E r v = .band a g D)

/-- One ask that is not refused and changes the state. Shown values and the state behind the values are arbitrary. -/
inductive Next (st : State Γ.N τ) : State Γ.N τ → Prop
  | approve i msg : Next st (put st i { st.party i with approves := msg :: (st.party i).approves })
  | name r : Next st { st with batches := st.batches ++ [⟨r, false, false, false⟩] }
  | join i b B : st.batches[b]? = some B → i ∉ C → MayJoin Γ st i b B.req → Next st (put st i (joinAt (st.party i) b B.req))
  | go b B z : MayGo Γ C cap st b B → Next st { st with
      batches := st.batches.set b { B with going := true }, count := st.count + B.req.attempts.length
      owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x
      values := z }
  | spoil b r z : st.batches[b]? = some ⟨r, true, false, false⟩ →
      Next st { st with batches := st.batches.set b ⟨r, true, true, false⟩, values := z }
  | verdict i b B (pass : Bool) : st.batches[b]? = some B → i ∉ C → (st.party i).joined b = some true →
      (pass → B.going ∧ !B.spoiled) → Next st { put st i ((st.party i).verdict b B.req pass) with
        batches := st.batches.set b { B with passed := B.passed || pass } }
  | start i r : i ∉ C → MayStart Γ st i r → ¬ Fires Γ C (put st i (startAt Γ (st.party i) r)) r →
      Next st (put st i (startAt Γ (st.party i) r))
  | fire i r l z : i ∉ C → MayStart Γ st i r → Fires Γ C (put st i (startAt Γ (st.party i) r)) r →
      SignedAfter r.attempts r.msg st l → Next st (settleAll r.attempts r.msg (put st i (startAt Γ (st.party i) r)) l z)
  | approved i n r v l z : (st.party i).runs[n]? = some ⟨r, false, v, true⟩ → i ∉ C → Started Γ C st r.S r →
      SignedAfter r.attempts r.msg st l → Next st (settleAll r.attempts r.msg (put st i (approvedAt (st.party i) n r v)) l z)
  | shift r v a side named y z : MayLook Γ C st r v a → ShiftAt Γ st r v a side → Next st { st with
      seen := (r, v, a, .shifts y) :: st.seen, values := z
      errors := update st.errors (r.attempts.getD a default) (update (st.errors (r.attempts.getD a default)) side
        (some ((st.errors (r.attempts.getD a default) side).getD named))) }
  | mark r v a side y z : MayLook Γ C st r v a → MarkAt v a side → st.errors (r.attempts.getD a default) side ≠ none →
      Next st { st with seen := (r, v, a, .marks y) :: st.seen, values := z }
  | reply i n r v x l gv z : (st.party i).runs[n]? = some ⟨r, true, v, true⟩ → i ∉ C → Allowed Γ C E T st r v x →
      Adds Γ C E (put st i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x])))) r (v ++ [x]) l →
      Next st { put st i ((st.party i).act Γ n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x]))) with
        seen := l ++ st.seen, given := gv, values := z }
  | closeRun i n x : (st.party i).runs[n]? = some x → x.live → Next st (put st i ((st.party i).closeRun Γ n x))
  | closeAttempt i a : (st.party i).ready a → Next st (put st i ((st.party i).close Γ [a]))
  | drop i k x : (st.party i).hold k x = .free → Next st (put st i (dropAt (st.party i) k x))
  | restart i : Next st (put st i (restartAt (st.party i)))
/-- The step keeps the true value of Top on settled attempts. -/
def Steady (st st' : State Γ.N τ) : Prop := ∀ a, st.settled a ≠ none → T a st'.values = T a st.values
/-- The states that steady steps reach from the start. -/
inductive Reach : State Γ.N τ → Prop
  | start x : Reach (State.start x)
  | step {st st'} : Reach st → Next Γ C cap E T st st' → Steady Γ T st st' → Reach st'

/-! ## The host takes these steps -/

section Leaves
variable {Q α β : Type} {R : Q → Type}
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p)
    (hk : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact hk a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_then {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hk : ∀ a, Leaves P' (k a)) :
    Leaves P' (p >>= k) := leaves_bind (leaves_all (fun _ => trivial) p) fun a _ => hk a
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  have := leaves_bind (k := pure) hp h
  rwa [bind_pure] at this
theorem leaves_map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p)
    (h : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := leaves_bind hp h
/-- An invariant of a host's state holds at the end of each served run. -/
theorem leaves_serve {Q' σ : Type} {R' : Q' → Type} {I : σ → Prop} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (hI : ∀ x s, I s → Leaves (fun y => I y.2) (h x s)) (p : Prog Q' R' α) {s : σ} (hs : I s) :
    Leaves (fun y => I y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b hs
  | ask x _ ih => exact leaves_bind (hI x s hs) fun a ha => ih a.1 ha
end Leaves

/-- `c~` and `c` for each attempt of a request, under the function `H`, from the first reply. -/
def chalOf (H : Bytes → Out) (pk : Online.Key) (r : RunReq Γ.N) : Option Reply → ℕ → Bytes × Chal
  | some (.tops w1) => fun a => if a < r.attempts.length then
      let ct := take 48 (H (take 64 (H (take 64 (H (PK.of pk.1 pk.2).encode) ++ r.msg)) ++ w1Encode (w1 a)))
      (ct, sampleInBall (H ct)) else ([], 0)
  | _ => fun _ => ([], 0)
/-- `c t₀` for each attempt of a request. -/
def hintOf (H : Bytes → Out) (pk : Online.Key) (r : RunReq Γ.N) (o : Option Reply) (a : ℕ) : Vec 6 ℤ :=
  scale (chalOf Γ H pk r o a).2 (low pk.2)

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {ρ : Rule} (up : (y : Q₀) → Prog Q R (R₀ y))
  {hash : Bytes → Prog Q R Out} {H : Bytes → Out} (pk : Online.Key) (val : Values Q R Γ.N ρ τ)
theorem challenges_eq (hH : ∀ x, hash x = pure (H x)) (r : RunReq Γ.N) (v : List Reply) :
    challenges Γ hash pk r v = pure (chalOf Γ H pk r v.head?) := by
  obtain rfl : hash = fun x => pure (H x) := funext hH
  rcases v with _ | ⟨x, v⟩
  · rfl
  cases x <;> try rfl
  simp only [challenges, digest, challengeOf, pure_bind, each_pure, map_pure, List.head?_cons, chalOf]
  congr 1
theorem step_snoc (r : RunReq Γ.N) (v : List Reply) (x : Reply) :
    step Γ r (E r (v ++ [x]).head?) v = stepAt Γ E r v := by cases v <;> rfl
theorem leaves_settle (r : RunReq Γ.N) (st : State Γ.N τ) : Leaves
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
theorem host_next (hH : ∀ x, hash x = pure (H x)) (x : Q₀ ⊕ Ask Γ.N ρ) (st : State Γ.N τ) :
    Leaves (fun r => r.2 = st ∨ Next Γ C cap (hintOf Γ H pk) val.top st r.2) (host Γ ρ C cap up hash pk val x st) := by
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
    by_cases h : i ∉ C ∧ MayStart Γ st i r
    · rw [if_pos h]
      by_cases f : Fires Γ C (put st i (startAt Γ (st.party i) r)) r
      · refine (congrArg _ (if_pos f)).mpr (leaves_map (leaves_settle Γ val r _) ?_)
        rintro s ⟨l, z, hl, rfl⟩
        exact .inr (.fire i r l z h.1 h.2 f hl)
      · exact (congrArg _ (if_neg f)).mpr (.inr (.start i r h.1 h.2 f))
    · rw [if_neg h]; exact .inl rfl
  | approved i n =>
    simp only [host]; split
    · split_ifs with h
      · refine leaves_map (leaves_settle Γ val _ _) ?_
        rintro s ⟨l, z, hl, rfl⟩
        exact .inr (.approved i n _ _ l z ‹_› h.1 h.2 hl)
      · exact .inl rfl
    · exact .inl rfl
  | top a => simp only [host]; split_ifs <;> exact .inl rfl
  | look r v a named =>
    simp only [host, challenges_eq Γ pk hH, pure_bind]
    by_cases h : MayLook Γ C st r v a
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
    simp only [host, challenges_eq Γ pk hH, pure_bind]
    split
    · rename_i r v hr
      by_cases hi : i ∈ C
      · rw [if_pos hi]; exact .inl rfl
      rw [if_neg hi]
      refine (Classical.em _).elim (fun ha => (congrArg _ (if_pos ha)).mpr ?_) fun ha => (congrArg _ (if_neg ha)).mpr (.inl rfl)
      · have ha : Allowed Γ C (hintOf Γ H pk) val.top st r v x := fun k a g e => by
          rw [← step_snoc Γ _ r v x] at e
          have e' : step Γ r (fun a => scale (chalOf Γ H pk r (v ++ [x]).head? a).2 (low pk.2)) v = _ := e
          rwa [e'] at ha
        have nx := fun l gv z => Next.reply (cap := cap) i n r v x l gv z hr hi ha
        split
        · rename_i a g e
          refine leaves_then fun z => .inr (nx _ st.given _ ?_)
          split_ifs with s
          · exact .inr ⟨a, _, rfl, .inl ⟨g, e, s⟩⟩
          · exact .inl rfl
        · rename_i a g D e
          exact .inr (nx [_] st.given st.values (.inr ⟨a, _, rfl, .inr ⟨g, D, e⟩⟩))
        · exact leaves_then fun z => .inr (nx [] _ _ (.inl rfl))
        · exact .inr (nx [] st.given st.values (.inl rfl))
    · exact .inl rfl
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
end ExactSeeds.Proof
