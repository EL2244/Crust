import ExactSeeds.Proof.RulesApprovals
import ExactSeeds.Witness.Keys
/-! # Witnesses: messages get signed, and approval needs the bound on corrupt parties -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Function Common Protocol Proof ManyKeys
namespace Book

section Play
variable {τ : Type} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ}
  {up : (y : Empty) → Prog Empty (fun _ => Unit) Unit} {hash : Bytes → Prog Empty (fun _ => Unit) Out} {pk : Online.Key}
  {val : Values Empty (fun _ => Unit) Γ.N ρ τ} {st : State Γ.N τ} {b : ℕ} {B : Batch Γ.N} {i : Fin Γ.N}
/-- The adversary that makes these asks in order. -/
def play : List (Ask Γ.N ρ) → Prog (Empty ⊕ Ask Γ.N ρ) (Two (fun _ => Unit) fun _ => Answer ρ) Unit
  | [] => pure ()
  | x :: l => call (R := Two (fun _ => Unit) fun _ : Ask Γ.N ρ => Answer ρ) (Sum.inr x) >>= fun _ => play l
/-- Each state in which the program can leave the host meets `P`. -/
def Does {α : Type} (P : State Γ.N τ → Prop) (p : Prog Empty (fun _ => Unit) (α × State Γ.N τ)) : Prop :=
  Leaves (fun r => P r.2) p
theorem play_cons {x l} {P : State Γ.N τ → Prop} {P' : Unit × State Γ.N τ → Prop}
    (h : Does P (host Γ ρ C cap up hash pk val (.inr x) st))
    (k : ∀ s, P s → Leaves P' ((play l).serve (host Γ ρ C cap up hash pk val) s)) :
    Leaves P' ((play (x :: l)).serve (host Γ ρ C cap up hash pk val) st) := leaves_bind h fun r => k r.2
theorem not_both {α : Type} {P P' : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Leaves P p) (h' : Leaves P' p)
    (k : ∀ a, P a → ¬ P' a) : False := by
  induction p with
  | ret a => exact k a h h'
  | draw l _ ih => exact let ⟨b, _⟩ := l.support_nonempty; ih b (h b) (h' b)
  | ask x => exact x.elim
theorem does_approve {m} : Does (· = put st i { st.party i with approves := m :: (st.party i).approves })
    (host Γ ρ C cap up hash pk val (.inr (.approve i m)) st) := rfl
theorem does_name {r} : Does (· = { st with batches := st.batches ++ [⟨r, false, false, false⟩] })
    (host Γ ρ C cap up hash pk val (.inr (.name r)) st) := rfl
theorem does_join (hb : st.batches[b]? = some B) (hi : i ∉ C) (m : MayJoin Γ st i b B.req) :
    Does (· = put st i (joinAt (st.party i) b B.req)) (host Γ ρ C cap up hash pk val (.inr (.join i b)) st) := by
  simp only [host, hb]; rw [if_pos ⟨hi, m⟩]; rfl
theorem does_go {z} (m : MayGo Γ C cap st b B) : Does (fun s => s.party = st.party ∧ s.settled = st.settled ∧
    s.batches = st.batches.set b { B with going := true }) (host Γ ρ C cap up hash pk val (.inr (.go b z 0)) st) := by
  simp only [host, m.1]; rw [if_pos ⟨m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2, fun _ _ => ⟨le_rfl, by simp⟩⟩]
  exact leaves_then fun _ => ⟨rfl, rfl, rfl⟩
theorem does_pass (hb : st.batches[b]? = some B) (hi : i ∉ C) (j : (st.party i).joined b = some true) (g : B.going = true)
    (s : B.spoiled = false) : Does (fun y => y.party = update st.party i ((st.party i).verdict b B.req true) ∧
      y.settled = st.settled ∧ y.batches = st.batches.set b { B with passed := true })
      (host Γ ρ C cap up hash pk val (.inr (.verdict i b true)) st) := by
  simp only [host, hb]; rw [if_pos ⟨hi, j, by simp [g, s]⟩]; exact ⟨rfl, rfl, by simp⟩
theorem does_start {r a} (hi : i ∉ C) (m : MayStart Γ st i r) (ha : a ∈ r.attempts) (n : st.settled a = none ∨ r.msg ∈ st.signed) :
    Does (fun y => y.party = update st.party i (startAt Γ (st.party i) r) ∧ y.batches = st.batches ∧
      (y.settled a = none ∨ r.msg ∈ y.signed) ∧ (Fires Γ C y r → r.msg ∈ y.signed))
      (host Γ ρ C cap up hash pk val (.inr (.start i r)) st) := by
  simp only [host]; rw [if_pos ⟨hi, m⟩]
  by_cases f : Fires Γ C (put st i (startAt Γ (st.party i) r)) r
  · refine (congrArg _ (if_pos f)).mpr (leaves_map (leaves_settle Γ val r _) ?_)
    rintro s ⟨l, z, hl, rfl⟩
    have : r.msg ∈ l := (hl _).2 (n.symm.imp_right fun n => ⟨rfl, a, ha, n⟩)
    exact ⟨rfl, rfl, .inr this, fun _ => this⟩
  · exact (congrArg _ (if_neg f)).mpr ⟨rfl, rfl, n, fun k => (f k).elim⟩
theorem verdict_gate {N : ℕ} (p : Local N) {r : BatchReq N} {x : Name} (l : x.2 < r.gates) :
    (p.verdict x.1 r true).hold .gate x = .free := by simp [Local.verdict, newOf, partsOf, l]
theorem mem_startAt (p : Local Γ.N) (r : RunReq Γ.N) (a : Γ.approval = false) : ⟨r, true, [], true⟩ ∈ (startAt Γ p r).runs := by
  simp [startAt, a]
end Play

/-- A run of all three holders on the one attempt and gate of the batch, with the first two as approvers. -/
def oneRun (m : Bytes) : RunReq 3 := ⟨m, univ, {0, 1}, [(0, 0)], [(0, 0)], false⟩
theorem mayStart {τ : Type} {st : State 3 τ} {i : Fin 3} {m g s p} (hb : st.batches = [⟨oneBatch, g, s, p⟩])
    (r : (st.party i).ready (0, 0) = true) (f : (st.party i).hold .gate (0, 0) = .free)
    (a : i ≠ 2 → m ∈ (st.party i).approves) : MayStart three st i (oneRun m) := by
  refine ⟨mem_univ _, rfl, subset_univ _, rfl, by simp [oneRun], by simp [oneRun], by simp [oneRun], by simp [oneRun],
    by simpa [oneRun] using r, by simpa [oneRun] using f, ⟨univ, subset_univ _, fun x hx => ?_⟩, fun k => a ?_, by simp [oneRun]⟩
  · obtain rfl : x = (0, 0) := by simpa [oneRun] using hx
    exact ⟨_, by rw [hb]; rfl, rfl, rfl⟩
  · rintro rfl; exact absurd k (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
variable {τ : Type} {ρ : Rule} {up : (y : Empty) → Prog Empty (fun _ => Unit) Unit}
  {hash : Bytes → Prog Empty (fun _ => Unit) Out} {pk : Online.Key} {val : Values Empty (fun _ => Unit) 3 ρ τ}
/-- One holder is corrupt. The second approves, both honest holders pass the batch and start the run. -/
def signing (z : ρ.Z) (m : Bytes) : List (Ask 3 ρ) := [.approve 1 m, .name oneBatch, .join 1 0, .join 2 0, .go 0 z 0,
  .verdict 1 0 true, .verdict 2 0 true, .start 1 (oneRun m), .start 2 (oneRun m)]
theorem signing_signs (z : ρ.Z) (m : Bytes) (x : τ) : Leaves (fun r => m ∈ r.2.signed ∧ (r.2.party (2 : Fin 3)).approves = [])
    ((play (Γ := three) (signing z m)).serve (host three ρ ({0} : Finset (Fin 3)) 1 up hash pk val) (State.start x)) := by
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have all : ∀ j : Fin 3, j ∉ ({0} : Finset (Fin 3)) → j = 1 ∨ j = 2 := by decide
  refine play_cons does_approve ?_; rintro _ rfl
  refine play_cons does_name ?_; rintro _ rfl
  refine play_cons (does_join rfl h1 (mayJoin _ _ rfl)) ?_; rintro _ rfl
  refine play_cons (does_join rfl h2 (mayJoin _ _ rfl)) ?_; rintro _ rfl
  refine play_cons (does_go ⟨rfl, rfl, rfl, fun j _ k => ?_, le_rfl⟩) ?_
  · rcases all j k with rfl | rfl <;> exact Option.some_ne_none true
  rintro s ⟨p, t, b⟩
  refine play_cons (does_pass (by rw [b]; rfl) h1 (by rw [p]; rfl) rfl rfl) ?_; rintro s ⟨p', t', b'⟩
  refine play_cons (does_pass (by rw [b', b]; rfl) h2 (by rw [p', p]; rfl) rfl rfl) ?_; rintro s ⟨p'', t'', b''⟩
  rw [p', p] at p''; rw [b', b] at b''
  refine play_cons (does_start (a := (0, 0)) h1 (mayStart b'' (by rw [p'']; rfl) ?_ fun _ => by rw [p'']; exact .head _)
    (.head _) (.inl (by rw [t'', t', t]; rfl))) ?_
  · rw [p'']; exact verdict_gate _ (x := (0, 0)) (r := oneBatch) Nat.one_pos
  rintro s ⟨q, c, n, -⟩
  refine play_cons (does_start (a := (0, 0)) h2 (mayStart (c.trans b'') (by rw [q, p'']; rfl) ?_ fun k => (k rfl).elim)
    (.head _) n) ?_
  · rw [q, p'']; exact verdict_gate _ (x := (0, 0)) (r := oneBatch) Nat.one_pos
  rintro s ⟨q', -, -, f⟩
  refine ⟨f fun j _ k => ⟨⟨oneRun m, true, [], true⟩, ?_, rfl⟩, by rw [q', q, p'']; rfl⟩
  rw [q', q]
  rcases all j k with rfl | rfl <;> exact mem_startAt (Γ := three) _ _ rfl
/-- Two holders are corrupt and approve. The third passes the batch and starts the run as a helper. -/
def helping (z : ρ.Z) (m : Bytes) : List (Ask 3 ρ) :=
  [.name oneBatch, .join 2 0, .go 0 z 0, .verdict 2 0 true, .start 2 (oneRun m)]
theorem helping_signs (z : ρ.Z) (m : Bytes) (x : τ) : Leaves (fun r => m ∈ r.2.signed ∧ (r.2.party (2 : Fin 3)).approves = [])
    ((play (Γ := three) (helping z m)).serve (host three ρ ({0, 1} : Finset (Fin 3)) 1 up hash pk val) (State.start x)) := by
  have h2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have all : ∀ j : Fin 3, j ∉ ({0, 1} : Finset (Fin 3)) → j = 2 := by decide
  refine play_cons does_name ?_; rintro _ rfl
  refine play_cons (does_join rfl h2 (mayJoin _ _ rfl)) ?_; rintro _ rfl
  refine play_cons (does_go ⟨rfl, rfl, rfl, fun j _ k => ?_, le_rfl⟩) ?_
  · obtain rfl := all j k; exact Option.some_ne_none true
  rintro s ⟨p, t, b⟩
  refine play_cons (does_pass (by rw [b]; rfl) h2 (by rw [p]; rfl) rfl rfl) ?_; rintro s ⟨p', t', b'⟩
  rw [p] at p'; rw [b] at b'
  refine play_cons (does_start (a := (0, 0)) h2 (mayStart b' (by rw [p']; rfl) ?_ fun k => (k rfl).elim)
    (.head _) (.inl (by rw [t', t]; rfl))) ?_
  · rw [p']; exact verdict_gate _ (x := (0, 0)) (r := oneBatch) Nat.one_pos
  rintro s ⟨q, -, -, f⟩
  refine ⟨f fun j _ k => ⟨⟨oneRun m, true, [], true⟩, ?_, rfl⟩, by rw [q, p']; rfl⟩
  obtain rfl := all j k
  rw [q]; exact mem_startAt (Γ := three) _ _ rfl
/-- The forger that lets one honest holder approve the empty message, and then signs it under the hash that repeats a byte. -/
def oneVote (e : Rho → Mat) (z : ρ.Z) : Forger (.plain byFirst e) three ρ := fun pk =>
  play (Γ := three) (signing z []) >>= fun _ => pure ([], sigOf (pk.1.1 0))
theorem oneVote_ends (e : Rho → Mat) (z : ρ.Z) (a : Rho × Mat) (s : Pair) {P : Prop → Prop}
    {t : (Bytes × Sig) × State 3 (Held ρ) → Prop}
    (h : ∀ σ st, [] ∈ st.signed → (st.party (2 : Fin 3)).approves = [] → P (a.1 0 = a.1 0 ∧ t (([], σ), st))) :
    Leaves P ((oneVote e z (a, image a.2 s)).serve (hostOf (Γ := three) (.plain byFirst e) ρ ({0} : Finset (Fin 3)) 1 a s)
      (State.start (Held.empty ρ)) >>= fun x => accepts (World.plain byFirst e).hash 55 (.of a (image a.2 s)) x.1.1 x.1.2 >>=
        fun ok => pure (ok ∧ t x)) := by
  refine (congrArg (Leaves P) ((congrArg (· >>= _) (serve_seq ..)).trans (bind_assoc ..))).mpr
    (leaves_bind (signing_signs z [] _) fun r k => ?_)
  show Leaves P (accepts (World.plain byFirst e).hash 55 (.of a (image a.2 s)) [] (sigOf (a.1 0)) >>=
    fun ok => pure (ok ∧ t (([], sigOf (a.1 0)), r.2)))
  rw [accepts_sigOf]
  exact h _ _ k.1 k.2
theorem mem_votes {Γ : Profile} {ρ : Rule} {C P : Finset (Fin Γ.N)} {st : State Γ.N (Held ρ)} {m}
    (h : ∀ j ∉ C, m ∈ (st.party j).approves → j ∈ P) : Approvals.votes Γ ρ C st m ≤ #P :=
  card_le_card fun j hj => h j (mem_filter.1 hj).2.1 (mem_filter.1 hj).2.2
theorem play_budget {Γ : Profile} {ρ : Rule} {k : ℕ} (l : List (Ask Γ.N ρ)) (h : ∀ x ∈ l, Approvals.long k x = false) :
    Approvals.Budget (Approvals.long k) (play l) 0 l.length := by
  induction l with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons x l ih =>
    have := ih fun y hy => h y (.tail _ hy)
    exact ⟨⟨le_rfl, fun _ => this.1⟩, ⟨Nat.le_add_left .., fun _ => this.2⟩,
      ⟨by simp [h x (.head _)], fun _ => (Nat.zero_sub _).symm ▸ this.3⟩⟩
end Book
open Book

/-- Witness: under a valid profile of three holders with one corrupt, a message that an honest holder approves counts as signed. -/
theorem approved_signed (H : Bytes → Out) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    three.Valid ∧ #({0} : Finset (Fin 3)) ≤ three.f ∧ Leaves (fun r => m ∈ r.2.signed)
      ((play (Γ := three) (signing z m)).serve (host three ρ ({0} : Finset (Fin 3)) 1 (fun y => call y)
        (LowerBounds.Exact.fixedHash H) (a, image a.2 s) (trueValues 3 ρ three.σ a.2 s)) (State.start (Held.empty ρ))) :=
  ⟨three_valid, le_rfl, Proof.leaves_mono (signing_signs ..) fun _ => And.left⟩
/-- Control: with more than `f` corrupt holders a message counts as signed that no honest holder has approved. -/
theorem approved_needs_bound : ¬ ∀ (H : Bytes → Out) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (α : Type) (B : Prog (Empty ⊕ Ask Γ.N ρ) (Two (fun _ => Unit) fun _ => Answer ρ) α), Γ.Valid →
    Leaves (fun r : α × State Γ.N (Held ρ) => ∀ m ∈ r.2.signed, ∃ j, j ∉ C ∧ m ∈ (r.2.party j).approves)
      (B.serve (host Γ ρ C cap (fun y => call (R := fun _ : Empty => Unit) y) (LowerBounds.Exact.fixedHash H) (a, image a.2 s)
        (trueValues Γ.N ρ Γ.σ a.2 s)) (State.start (Held.empty ρ))) := fun h =>
  not_both (helping_signs (ρ := plainRule) () [] _) (h 0 three plainRule _ 1 0 0 _ _ three_valid) fun r k e => by
    obtain ⟨j, hj, a⟩ := e [] k.1
    obtain rfl := (by decide : ∀ j : Fin 3, j ∉ ({0, 1} : Finset (Fin 3)) → j = 2) j hj
    simp [k.2] at a
/-- Control: the count of approvals cannot be raised. With two approvers and one corrupt holder, a forger wins on a message that
fewer than two honest holders approved, and loses the ordinary game. -/
theorem votes_tight (e : Rho → Mat) (ρ : Rule) (z : ρ.Z) :
    (World.plain byFirst e).Pr (Approvals.oneKey _ three ρ ({0} : Finset (Fin 3)) 1 2 (oneVote e z)) = 1 ∧
    (World.plain byFirst e).Pr (game _ three ρ ({0} : Finset (Fin 3)) 1 false (oneVote e z)) = 0 := by
  refine ⟨pr_one _ fun rho s => oneVote_ends e z (rho, e rho) s fun _ st _ h => ⟨rfl, ?_⟩,
    le_antisymm (Env.pr_le_ofReal _ le_rfl ?_) (Env.pr_nonneg _ _)⟩
  · refine lt_of_le_of_lt (mem_votes (Γ := three) fun j a b => ?_) (by decide : #({1} : Finset (Fin 3)) < 2)
    rcases (by decide : ∀ j : Fin 3, j ∉ ({0} : Finset (Fin 3)) → j = 1 ∨ j = 2) j a with rfl | rfl
    · exact mem_singleton_self _
    · exact absurd b (by rw [h]; exact List.not_mem_nil)
  · rw [Env.law_true, ENNReal.ofReal_zero]
    refine mean_le _ fun t _ => mean_le _ fun r hr => (ind_neg (lawWith_leaves (P := fun P : Prop => ¬ P) ?_ t r hr)).le
    exact fun rho s => oneVote_ends e z (rho, e rho) s (P := fun P : Prop => ¬ P) fun _ _ h _ k => k.2 h
/-- Witness: the adversary that gets a message signed makes no oracle call and nine asks, on requests with one attempt. -/
theorem signing_budget (ρ : Rule) (z : ρ.Z) (m : Bytes) :
    Approvals.Budget (Approvals.long 1) (play (Γ := three) (signing z m)) 0 9 :=
  play_budget (Γ := three) _ fun x hx => (Bool.not_eq_true' _).mp
    (List.all_eq_true.1 (show (signing z m).all (fun x => !Approvals.long 1 x) = true from rfl) x hx)
end ExactSeeds.Witness
