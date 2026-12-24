import Graupel.Witness.RunGame
/-! # Graupel: what each step of an honest party gives on honest inputs, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {β γ : Type} {n : ℕ} {g : (z : Oracle) → z.Ans} {keys : Party → Key}

/-! ## Routines -/
theorem sure_oracle (z : Oracle) : Sure (answers F g keys) (oracle z) (· = g z) := rfl
theorem sure_shake (x : Bytes) : Sure (answers F g keys) (shake x) (· = g (.H x)) := rfl
theorem sure_hash (x : HashInput E) : Sure (answers F g keys) (hash x) (· = F.hash x) := rfl
theorem second {α : Type} (a : α) (b : β) (c : γ) : (a, b, c).2.1 = b := rfl
theorem forEach_eq {L : Fin n → Option β} {f : Fin n → β → Code E γ} {φ : Fin n → β → γ}
    (h : ∀ a, ∀ v ∈ L a, Sure (answers F g keys) (f a v) (· = φ a v)) :
    Sure (answers F g keys) (forEach L f) (· = fun a => (L a).map (φ a)) := sure_each_eq fun a => by
  cases e : L a
  exacts [rfl, sure_map.2 ((h a _ e).mono fun _ => congrArg some)]
theorem forEach_some {L : Fin n → Option β} {f : Fin n → β → Code E γ} {P : Fin n → γ → Prop}
    (h : ∀ a v, Sure (answers F g keys) (f a v) (P a)) :
    Sure (answers F g keys) (forEach L f) fun y => ∀ a, (y a).isSome = (L a).isSome ∧ ∀ w ∈ y a, P a w := by
  refine sure_each (P := fun a (y : Option γ) => y.isSome = (L a).isSome ∧ ∀ w ∈ y, P a w) fun a => ?_
  cases L a
  exacts [⟨rfl, nofun⟩, sure_map.2 ((h a _).mono fun _ u => ⟨rfl, fun _ e => Option.some.inj e ▸ u⟩)]
/-- The streams that the openers r give. -/
def streamsOf (S : Finset Party) (v : Party → Opener → Digest × β) (r : ByParty Opener) (j : Party) : Option β :=
  if j ∈ S then some (v j ((r j).getD 0)).2 else none
theorem sure_openAll {S : Finset Party} {commit : Party → Opener → Code E (Digest × β)} {v L r}
    (h : ∀ j o, Sure (answers F g keys) (commit j o) (· = v j o)) (fit : ∀ j ∈ S, L j = some (v j ((r j).getD 0)).1) :
    Sure (answers F g keys) (openAll S commit L r) (· = some (streamsOf S v r)) := by
  refine sure_map.2 ((sure_each_eq (v := fun j => if j ∈ S then some (v j ((r j).getD 0)) else none) fun j => ?_).mono ?_)
  · split_ifs
    exacts [sure_map.2 ((h ..).mono fun _ => congrArg some), rfl]
  · rintro _ rfl
    rw [if_pos fun j m => by simp [m, fit j m]]
    exact congrArg some (funext fun j => by by_cases m : j ∈ S <;> simp [streamsOf, m])
theorem sure_commitW (p S string rid a) (b : E.Block) : Sure (answers F g keys) (commitW p S string rid a b) fun v =>
    v.2.1 = (g (.wCommit rid a p.id v.1.opener)).1 := by
  unfold commitW
  with_reducible refine sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => ?_
  exact Sure.next (sure_oracle _) (sure_pure.2 (second ..))
variable (g) in
def digestOf (pk : PK) (msg : Bytes) : Bytes := take 64 (g (.H (take 64 (g (.H pk.encode)) ++ msg)))
theorem sure_digest (pk msg) : Sure (answers F g keys) (digest shake pk msg) (· = digestOf g pk msg) := rfl
variable (F keys) in
def gates (i : Party) (S : Finset Party) (view : Digest) (towards : Party → Party) : ByParty Key := fun j =>
  (if j ∈ S.erase i then some () else none).map fun _ => F.prf (keys j) (.gate (min i j) (max i j) view (towards j))
variable (F g keys) in
def maskOf (i : Party) (S : Finset Party) (view : Digest) (a : Attempt) : Opener :=
  g (.gate view i (((List.finRange 128).filterMap (gates F keys i S view fun _ => i)).foldl xor 0) a)
theorem sure_gated (p : Secrets) (S view r) : Sure (answers F g keys) (gated p S view r)
    (· = (fun a => (r a).map (xor · (maskOf F g keys p.id S view a)), gates F keys p.id S view id)) := by
  unfold gated
  refine Sure.next (v := gates F keys p.id S view fun _ => p.id) (forEach_eq fun _ _ _ => sure_ask _) ?_
  refine Sure.next (v := gates F keys p.id S view id) (forEach_eq fun _ _ _ => sure_ask _) ?_
  exact Sure.image (forEach_eq fun _ _ _ => Sure.image (sure_ask _))
variable (g) in
def pickOf (A : Mat) (μ : Bytes) (w : Rounded) : Option Pick :=
  let o (j : Fin 16) : Out := g (.H (rankedPoints A μ w j)); let c (j : Fin 16) := sampleInBall (g (.H (take 48 (o j))))
  (firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j)
theorem sure_pick (A μ w) : Sure (answers F g keys) (pickChallenge A μ w) (· = pickOf g A μ w) := by
  delta pickChallenge
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_shake _) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => Sure.image (sure_shake _)) (sure_pure.2 ?_)
  delta pickOf
  with_reducible rfl
variable (g) in
/-- The challenge of attempt a, for the bodies x and the openers o. -/
def chosen (A : Mat) (μ : Bytes) (S : Finset Party) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Option Pick := pickOf g A μ ((x a).1 - ∑ j ∈ S, (streamsOf S (fun j o => g (.wCommit rid a j o)) (o a) j).getD 0)

/-! ## Steps -/
variable {s : State E} {r : ℕ} {t : Task} {string : Seed} {tid rid view : Digest} {o : Opener} {L : ByParty Digest} {x : Bodies}
theorem step_start (run : s.run r = .idle)
    (ok : s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N)
    (e : tid = F.hash (.task s.secrets.handle t)) :
    Sure (answers F g keys) (step s r (.start t)) fun y => ∃ u : Seed × Opener, let c := (g (.coinCommit tid s.secrets.id u.2)).1
      y = (.coinCommitment c, s.put r (.coinCommitted t u.1 tid u.2 c)) := by
  subst e; unfold step; simp only [run]; rw [if_pos ok]
  exact fun u _ => ⟨(u, _), rfl⟩
theorem step_commitments {c} (run : s.run r = .coinCommitted t string tid o c) (ok : On (· ∈ t.signers) L ∧ L s.secrets.id = some c) :
    Sure (answers F g keys) (step s r (.coinCommitments L)) (· = (.coinOpener o, s.put r (.coinOpened t string tid o L))) := by
  unfold step; simp only [run]; rw [if_pos ok]; rfl
variable (F g) in
/-- The identifier of the batch. -/
def batchId (table : Table) (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Digest :=
  let coin := g (.coin tid L (t.signers.sort.map fun j => (streamsOf t.signers (fun j o => g (.coinCommit tid j o)) o j).getD 0))
  F.hash (.blocks (F.hash (.batch tid L coin)) ((List.ofFn fun b : Fin (t.extra + 1) =>
    E.eval table (g (.streams (g (.blockId coin (b.castLE t.extra.2)))))).map fun b => F.hash (.block b)))
theorem step_openers {o' : ByParty Opener} (run : s.run r = .coinOpened t string tid o L)
    (ok : On (· ∈ t.signers) o' ∧ o' s.secrets.id = some o)
    (fit : ∀ j ∈ t.signers, L j = some (g (.coinCommit tid j ((o' j).getD 0))).1)
    (passes : ∀ id, E.passes (E.eval s.secrets.table (g (.streams id)))) (new : ∀ d, s.batch d = none)
    (e : rid = batchId F g s.secrets.table t tid L o') :
    Sure (answers F g keys) (step s r (.coinOpeners o')) fun y => ∃ k : ByAttempt (Kept E × Digest × Rounded),
      y = (.commitments rid fun a => (k a).map (·.2),
        (s.put r (.bound rid)).store rid (.committed t fun a => (k a).map fun v => (v.1, v.2.1))) ∧
      ∀ a, ((k a).isSome ↔ t.Has a) ∧ ∀ v ∈ k a, v.2.1 = (g (.wCommit rid a s.secrets.id v.1.opener)).1 := by
  subst e; unfold step; simp only [run]; rw [if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) fit) ?_
  dsimp only
  with_reducible refine Sure.next (sure_oracle _) (Sure.next (sure_each_eq fun _ => Sure.next (sure_oracle _) (sure_oracle _)) ?_)
  with_reducible refine Sure.next (sure_hash _) (Sure.next (sure_mapM (fun _ => sure_hash _) _) (Sure.next (sure_hash _) ?_))
  rw [if_pos ⟨List.forall_mem_ofFn_iff.2 fun _ => passes _, new _⟩]
  refine (forEach_some fun a b => sure_commitW _ _ _ _ a b).bind fun k h => ⟨k, rfl, fun a => ⟨?_, (h a).2⟩⟩
  rw [(h a).1, Task.Has, isSome_getElem?, List.length_ofFn]
  omega
theorem step_bodies {kept} (run : s.run r = .bound rid) (batch : s.batch rid = some (.committed t kept))
    (ok : ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧
      (kept a).elim ((x a).1 = 0) fun v => (x a).2 s.secrets.id = some v.2) :
    Sure (answers F g keys) (step s r (.bodies x))
      (· = (.done, (s.put r .idle).store rid (.ready t (F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)))) := by
  unfold step; simp only [run, batch]; rw [if_pos ok]; rfl
theorem step_sign {kept I msg μ view'} (run : s.run r = .idle) (batch : s.batch rid = some (.ready t view x kept))
    (ok : I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome) (e : μ = digestOf g s.secrets.table.pk msg)
    (e' : view' = F.hash (.request view I μ)) :
    Sure (answers F g keys) (step s r (.sign t.signers rid I msg)) (· = (.openers view' (fun a =>
        ((if a ∈ I then kept a else none).map (·.opener)).map (xor · (maskOf F g keys s.secrets.id t.signers view' a)))
        (gates F keys s.secrets.id t.signers view' id),
      (s.put r (.opened t rid view' μ x fun a => if a ∈ I then kept a else none)).store rid
        (.ready t view x fun a => if a ∈ I then none else kept a))) := by
  subst e' e; unfold step; simp only [run, batch]; rw [if_pos ⟨trivial, ok⟩]
  with_reducible exact Sure.next (sure_digest ..) (Sure.next (sure_hash _) (Sure.next (sure_gated ..) (sure_pure.2 rfl)))
theorem step_opened {μ kept} {o : Attempt → ByParty Opener} (run : s.run r = .opened t rid view μ x kept) (alive : s.Alive rid)
    (ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener)
    (fit : ∀ a, (kept a).isSome → ∀ j ∈ t.signers, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (answers F g keys) (step s r (.openers o)) fun y => ∃ view' live, y.2 = s.put r (.told t rid view' live) ∧
      ∀ a, (live a).isSome ↔ (kept a).isSome ∧ (chosen g s.secrets.table.A μ t.signers rid x o a).isSome := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (forEach_eq (φ := fun a _ => some (chosen g s.secrets.table.A μ t.signers rid x o a))
    fun a v m => Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a (Option.isSome_of_mem m))) ?_) ?_
  · delta chosen
    dsimp only
    with_reducible exact Sure.image (sure_pick ..)
  rw [if_neg (by rintro ⟨a, e⟩; cases h : kept a <;> simp [h] at e)]
  refine sure_skip fun view' => sure_map.2 (sure_all _ fun _ => ⟨view', _, rfl, fun a => ?_⟩)
  dsimp only
  cases kept a <;> cases chosen g s.secrets.table.A μ t.signers rid x o a <;> simp
theorem step_told {live} {v : ByAttempt (Fin P4)} (run : s.run r = .told t rid view live) (alive : s.Alive rid)
    (ok : On (fun a => (live a).isSome) v) :
    Sure (answers F g keys) (step s r (.values v)) fun y => ∃ u, y.1 = .responseShares u ∧ On (fun a => (v a).isSome) u := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  refine sure_skip fun _ => sure_map.2 ((forEach_some (P := fun _ _ => True) fun _ _ => sure_all _ fun _ => trivial).mono
    fun u h => ⟨u, rfl, fun a => ?_⟩)
  have := ok a
  rw [(h a).1]
  cases e : live a <;> cases e' : v a <;> simp [e, e'] at this ⊢
end Graupel.Control
