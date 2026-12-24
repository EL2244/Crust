import Ogive.Statement.Three.Clerk
/-! # Three signers: the books of the vault

The vault notes what each party has sent. From these notes it reads when a content is complete, when a list opens, when a stage closes and when a release
happens (Lemmas 1 and 3 of proofs/ogive.md). No such test reads a digest after a Claim. -/
noncomputable section
namespace Ogive.Three.Front
open Classical Finset Function Common
variable {Γ : Setting}

/-- A public call at the point of a Commit, with its answer. -/
structure Read (Γ : Setting) where (pid : Hash) (a K : ℕ) (i : Γ.Party) (sd : Salt) (x : Hash × Pads Γ)
structure Opened (Γ : Setting) where (K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash)
/-- A Score: the request, pb, d₂, the coin, the places covered with this stage, the stage with the values o that the vault fixed, and the tables. -/
structure Scored (Γ : Setting) where (rq : Request Γ) (pb d₂ : Hash) (coin : Fin 3 → Key) (done : ℕ) (st : Stage Γ) (T : Tables Γ)
/-- A closed stage: its digest, the stage with the true values o of all groups, and the index of its first pass. -/
structure Closed (Γ : Setting) where (d : Hash) (st : Stage Γ) (first : Option ℕ)
/-- A Release: the request, pb, the half and the keys. -/
structure Gave (Γ : Setting) where (n : ℕ) (told : Counts Γ) (pb : Hash) (z : Resp) (keys : Fin 3 → Key)
/-- The known pieces with the vector t, the tossed pools, the number in the core of the first attempt of a pool, the number of tossed attempts, public calls at
points of Commit, and by party what Commit drew, Opens, Lists, Scores in order, Releases and seals that are open. live holds the verdicts of an opened list. -/
structure Books (Γ : Setting) where
  (key : Option ((Γ.Party → Pair) × Vec 6 Fq)) (pools : Hash → Option (Pool Γ)) (base : Hash → ℕ) (tosses : ℕ) (asked : List (Read Γ))
  (sent : Γ.Party × Hash × ℕ → Option (ℕ × Hash × Pads Γ)) (opens : Γ.Party × Hash × ℕ → Option (Opened Γ))
  (lists : Γ.Party × Hash → Option (Listed (Ask .three Γ))) (live : Hash → Option (List Bool)) (stages : Γ.Party × Hash → List (Scored Γ))
  (closed : Hash → List (Closed Γ)) (gave : Γ.Party × Hash → Option (Gave Γ)) (sealed : Γ.Party × Hash → Option Key)
def Books.start : Books Γ :=
  ⟨none, fun _ => none, 0, 0, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => [], fun _ => [], fun _ => none, fun _ => none⟩
/-- The values that stand at points of the hash with names. -/
abbrev Written (Γ : Setting) := (x : Point .three Γ) → Option x.Ans
def put (w : Written Γ) (l : List ((x : Point .three Γ) × x.Ans)) : Written Γ := l.foldr (fun y w => update w y.1 (some y.2)) w
/-- The honest places of a set. -/
def honest (S : Seats Γ) : List (Fin 3) := (List.finRange 3).filter (S · ≠ Γ.u)
variable (β : Books Γ)
/-- The pool as the party i holds it. -/
def Books.seat (i : Γ.Party) (pid : Hash) : Option (Pool Γ) := (β.pools pid).map fun P => { P with p := if h : ∃ p, P.S p = i then h.choose else 0 }
/-- The list d₁ of the party i, with its pool. -/
def Books.at (i : Γ.Party) (d₁ : Hash) : Option (Listed (Ask .three Γ) × Pool Γ) := do let l ← β.lists (i, d₁); pure (l, ← β.seat i l.pid)
/-- The call, if it is at the point of a Commit. -/
def reads : (z : Ora .three Γ) → z.Reply → List (Read Γ) | .inr (.inl (.commit pid a K i sd)), x => [⟨pid, a, K, i, sd, x⟩] | _, _ => []
section
variable (S : Seats Γ) (pid : Hash) (a K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap)
/-- All honest parties have sent Open on this content. -/
def Books.Complete : Prop := ∀ l, S l ≠ Γ.u → ∃ o ∈ β.opens (S l, pid, a), o.K = K ∧ o.cm = cm ∧ o.sum = sum
/-- A preimage of cm l among the public calls. -/
def Books.found (l : Fin 3) : Option (Read Γ) := β.asked.find? fun y => y.pid = pid ∧ y.a = a ∧ y.K = K ∧ y.i = S l ∧ y.x.1 = cm l
/-- What Commit sent at an honest place, and the pads at the place of u. -/
def Books.strings (l : Fin 3) : Fin 64 → Γ.ρ.Half :=
  ((if S l = Γ.u then (β.found S pid a K cm l).map (·.x.2) else (β.sent (S l, pid, a)).map (·.2.2)).bind (padsOf K)).getD 0
/-- The sums that open under the answers x at the points of Commit, if these pass (B2). -/
def sums (x : Fin 3 → Hash × Pads Γ) : Option (Fin 64 → Vec 6 Fq) := if ∀ l, (x l).1 = cm l ∧ (padsOf K (x l).2).isSome then
    some fun t => Γ.ρ.opened (sum t - Form.three.add fun l => (padsOf K (x l).2).getD 0 t) else none
end
section
variable (S : Seats Γ) (d₁ : Hash)
/-- All honest parties have answered List on d₁. -/
def Books.Opens : Prop := ∀ l, S l ≠ Γ.u → (β.lists (S l, d₁)).isSome
/-- The request on the track of rq for the place l: it tells the true values of the group that l lacks, from the last closed stage c. -/
def expected (c : Option (Closed Γ)) (l : Fin 3) : Request Γ → Request Γ | .later n kit _ => .later n kit (c.elim 0 (·.st.o (l + 1))) | rq => rq
/-- The stage number t closes: the stages before it closed with no pass, and all honest parties have sent Score for it on true Claims. -/
def Books.Closes (t : ℕ) (rq : Request Γ) : Prop := (β.closed d₁).length = t ∧ (∀ c ∈ (β.closed d₁).getLast?, c.first = none) ∧
  ∀ l, S l ≠ Γ.u → (β.stages (S l, d₁))[t]?.map (·.rq) = some (expected (β.closed d₁).getLast? l rq)
/-- All honest parties have sent Release on the first pass of the closed stage c, which is their last one. -/
def Books.Releases (n : ℕ) (c : Closed Γ) : Prop := (β.closed d₁).getLast? = some c ∧ c.first = some (n - 1) ∧
  ∀ l, S l ≠ Γ.u → (β.stages (S l, d₁)).length = (β.closed d₁).length ∧ ∃ y ∈ β.gave (S l, d₁), y.n = n ∧ y.told = c.st.o (l + 1)
/-- The true values o of the stage number t: those of the leaders for hidden groups, and else o. -/
def Books.shown (t : ℕ) (o : Fin 3 → Counts Γ) (g : Fin 3) : Counts Γ := if Hidden S g then (β.stages (S g, d₁))[t]?.elim 0 (·.st.o g) else o g
/-- The keys that the honest places other than l sent for l. -/
def Books.keysFor (l : Fin 3) : Key := ∑ q with q ≠ l ∧ S q ≠ Γ.u, (β.gave (S q, d₁)).elim 0 (·.keys l)
end
/-- The index in the stage of the first pass. -/
def firstOf (live : List Bool) (places : List (ℕ × Attempt × Pick)) : Option ℕ := places.findIdx? fun y => live[y.1]? = some true
/-- The input of a true Claim in case I. The pieces of the hidden group follow from the claimed bits. -/
def claimAt (P : Pool Γ) (c : Closed Γ) (claimed : Word) (n : ℕ) : Point .three Γ :=
  let pc (g : Fin 3) : Word := if Hidden P.S g then 0 else below n fun m => P.more.named.piece (c.st.kit + m) g (∑ g, c.st.o g m + Γ.ρ.lo)
  .claim c.d c.st.o n claimed (update pc (last P.S) (claimed + ∑ g, pc g))
/-- What the place p adds to the word. -/
def share (p : Fin 3) (o : Fin 3 → Counts Γ) (T : Tables Γ) : Word := ∑ k, (T.1 k (o (p + 1) k) + T.2 k)
/-- Tables cut to a stage of s places. -/
def cut (s : ℕ) (x : Tables Γ) : Tables Γ := (below s fun k y => clip s k (x.1 k y), below s fun k => clip s k (x.2 k))
/-- The tables T with pads that set the word up to the first pass. -/
def mend (s : ℕ) (first : Option ℕ) (word : Word) (T : Tables Γ) : Tables Γ :=
  (T.1, below s fun k e => T.2 k e + if e = k ∧ ∀ m ∈ first, k.val ≤ m then word k + if first = some k.val then 1 else 0 else 0)
/-- The coin, d₂, the places covered so far and pb at the start of a Score. -/
def begin (d₁ : Hash) (before : Option (Scored Γ)) : Request Γ → Three.Code Γ ((Fin 3 → Key) × Hash × ℕ × Hash)
  | .first _ _ coin => (fun d₂ => (coin, d₂, 0, d₁)) <$> H (.opened d₁ coin)
  | _ => pure (before.elim (0, 0, 0, 0) fun e => (e.coin, e.d₂, e.done, e.pb))
/-- μ and d₁. -/
def naming (pk : PK) (r : Ask .three Γ) (places : List Attempt) : Three.Code Γ (Bytes × Hash) := do
  let mu ← digest fips pk r.msg
  pure (mu, ← H (.list r.pid r.S r.approvers r.w mu (places.map fun x => (x.j, x.ct))))
end Ogive.Three.Front
