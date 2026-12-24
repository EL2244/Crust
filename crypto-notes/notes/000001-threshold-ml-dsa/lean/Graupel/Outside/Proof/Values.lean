import Graupel.Outside.Proof.Cases
/-! The values of the parties' code on fixed oracles -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval noDraw_pure noDraw_call noDraw_bind
  noDraw_map noDraw_each noDraw_via)

section Quiet
variable {E : Evaluator} {β γ : Type} {n : ℕ}
theorem quiet_ite {Z α : Type} {V : Z → Type} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') :
    NoDraw (if c then p else p') := by split_ifs <;> assumption
theorem quiet_elim {Z α : Type} {V : Z → Type} {o : Option β} {p : Prog Z V α} {f : β → Prog Z V α} (h : NoDraw p)
    (h' : ∀ b, NoDraw (f b)) : NoDraw (o.elim p f) := by cases o; exacts [h, h' _]
theorem quiet_oracle (z) : NoDraw (oracle z : Code E _) := noDraw_call _
theorem quiet_shake (x) : NoDraw (shake x : Code E _) := noDraw_call _
theorem quiet_hash (x) : NoDraw (Graupel.hash x : Code E _) := noDraw_call _
theorem quiet_coins (p s u x) : NoDraw (coins p s u x : Code E _) := noDraw_call _
theorem quiet_forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, NoDraw (f a v)) : NoDraw (forEach L f) :=
  noDraw_each fun a => quiet_elim (noDraw_pure _) fun v => noDraw_map _ (h a v)
theorem quiet_pad (p S m x) : NoDraw (pad p S m x : Code E _) :=
  noDraw_map _ (noDraw_each fun _ => quiet_ite (noDraw_call _) (noDraw_pure _))
theorem quiet_openAll {S} {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, NoDraw (commit j o)) (L r) :
    NoDraw (openAll S commit L r) := noDraw_map _ (noDraw_each fun _ => quiet_ite (noDraw_map _ (h ..)) (noDraw_pure _))
theorem quiet_commitW (p S s rid a) (b : E.Block) : NoDraw (commitW p S s rid a b) := by
  unfold commitW
  dsimp only
  repeat' with_reducible first
    | exact quiet_coins .. | exact quiet_pad .. | exact quiet_oracle _ | exact quiet_hash _ | exact noDraw_pure _ | exact quiet_shake _
    | refine noDraw_bind ?_ fun _ => ?_ | refine noDraw_each fun _ => ?_ | refine noDraw_map _ ?_
theorem quiet_gated (p S view r) : NoDraw (gated p S view r : Code E _) := by
  unfold gated
  exact noDraw_bind (quiet_forEach fun _ _ => noDraw_call _) fun _ => noDraw_bind (quiet_forEach fun _ _ => noDraw_call _)
    fun _ => noDraw_map _ (quiet_forEach fun _ _ => noDraw_map _ (quiet_oracle _))
theorem quiet_pick (A μ w) : NoDraw (pickChallenge A μ w : Code E _) := by
  unfold pickChallenge
  repeat' with_reducible first
    | exact quiet_coins .. | exact quiet_pad .. | exact quiet_oracle _ | exact quiet_hash _ | exact noDraw_pure _ | exact quiet_shake _
    | refine noDraw_bind ?_ fun _ => ?_ | refine noDraw_each fun _ => ?_ | refine noDraw_map _ ?_
theorem quiet_digest (pk msg) : NoDraw (digest shake pk msg : Code E _) := fun _ _ => trivial
theorem quiet_mapM {Z : Type} {V : Z → Type} {f : β → Prog Z V γ} (h : ∀ b, NoDraw (f b)) (l : List β) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => noDraw_pure _
theorem eval_mapM {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : β → Prog Z V γ) (l : List β) :
    eval g (l.mapM f) = l.map fun b => eval g (f b) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, eval_bind, eval_bind, eval_pure, ih]; rfl
theorem eval_forEach (g : (c : Call E) → c.Ans) (L : Fin n → Option β) (f : Fin n → β → Code E γ) :
    eval g (forEach L f) = fun a => (L a).map fun v => eval g (f a v) := by
  unfold forEach; rw [eval_each]; funext a; cases L a
  exacts [rfl, eval_map ..]
end Quiet

variable {Λ : Form} {α β : Type}
theorem quiet_toss (t tid L o) : NoDraw (toss (Λ := Λ) t tid L o) :=
  noDraw_bind (quiet_openAll (fun _ _ => quiet_oracle _) ..) fun | none => noDraw_pure _ | some _ => noDraw_map _ (quiet_oracle _)
theorem quiet_picks (A S rid μ x) (k : ByAttempt β) (o) : NoDraw (picks (Λ := Λ) A S rid μ x k o) := by
  unfold picks
  with_reducible refine quiet_forEach fun _ _ => noDraw_bind (quiet_openAll (fun _ _ => quiet_oracle _) _ _) fun v => ?_
  cases v
  · exact noDraw_pure _
  · dsimp only
    with_reducible exact noDraw_map _ (quiet_pick _ _ _)
theorem quiet_value (p S view a s ct) : NoDraw (shareValueOn (Λ := Λ) p S view a s ct) := by
  unfold shareValueOn
  dsimp only
  repeat' with_reducible first
    | exact quiet_coins .. | exact quiet_pad .. | exact quiet_oracle _ | exact quiet_hash _ | exact noDraw_pure _ | exact quiet_shake _
    | refine noDraw_bind ?_ fun _ => ?_ | refine noDraw_each fun _ => ?_ | refine noDraw_map _ ?_
theorem quiet_response (p S rid view a k ctv ctb) : NoDraw (shareResponseOn (Λ := Λ) p S rid view a k ctv ctb) := by
  obtain ⟨⟨kept, ctilde, c⟩, v'⟩ := k
  unfold shareResponseOn
  dsimp only
  repeat' with_reducible first
    | exact quiet_coins .. | exact quiet_pad .. | exact quiet_oracle _ | exact quiet_hash _ | exact noDraw_pure _ | exact quiet_shake _
    | refine noDraw_bind ?_ fun _ => ?_ | refine noDraw_each fun _ => ?_ | refine noDraw_map _ ?_
theorem value_eq (p S view a) (k : Kept Λ.E × Pick) : shareValue p S view a k =
    shareValueOn p S view a k.1.string (Λ.V.value p.table k.1.block.2.1 a.position k.2.2) := rfl
theorem response_eq (p S rid view a) (k : (Kept Λ.E × Pick) × Fin P4) : shareResponse p S rid view a k =
    shareResponseOn p S rid view a k (Λ.V.value p.table k.1.1.block.2.1 a.position k.1.2.2)
      (Λ.V.reject p.table k.1.1.block.2.1 a.position (rangeOf k.2)) := rfl
theorem quiet_up {p : Graupel.Code Λ.E α} (h : NoDraw p) : NoDraw (up p) := noDraw_via h fun _ => noDraw_call _
theorem quiet_vouched (s w) : NoDraw (vouched (Λ := Λ) s w) :=
  noDraw_map _ (noDraw_each fun _ => quiet_ite (quiet_elim (noDraw_pure _) fun _ => noDraw_call _) (noDraw_pure _))
theorem quiet_blocksPass (i t sid y) : NoDraw (blocksPass (Λ := Λ) i t sid y) :=
  noDraw_map _ (noDraw_each fun _ => noDraw_map _ (quiet_vouched ..))
theorem quiet_ctsPass (s y) : NoDraw (ctsPass (Λ := Λ) s y) :=
  noDraw_map _ (noDraw_each fun _ => quiet_elim (noDraw_pure _) fun _ => quiet_vouched ..)
theorem quiet_blocks (table x) : NoDraw (Λ.blocks table x) :=
  noDraw_map _ (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_call _)
theorem quiet_output (table l) : ∀ x, NoDraw (Λ.output table l x)
  | .block _ | .verdict .. => noDraw_pure _
  | .value .. => noDraw_map _ (noDraw_call _)
theorem quiet_check (table i v r x y) : NoDraw (check (Λ := Λ) table i v r x y) := by
  unfold check
  cases x <;> try exact noDraw_pure _
  · exact noDraw_bind (quiet_up (quiet_hash _)) fun _ => noDraw_bind (quiet_up (quiet_hash _)) fun _ =>
      noDraw_bind (quiet_up (quiet_toss ..)) fun
      | none => noDraw_pure _
      | some _ => noDraw_bind (quiet_up (quiet_hash _)) fun _ => noDraw_bind (quiet_blocksPass ..) fun _ => noDraw_pure _
  · exact quiet_ite (noDraw_pure _) (noDraw_bind (quiet_up (quiet_digest _ _)) fun _ => noDraw_bind (quiet_up (quiet_picks ..))
      fun _ => noDraw_bind (quiet_ctsPass ..) fun _ => noDraw_pure _)
  · exact quiet_ite (noDraw_pure _) (noDraw_bind (quiet_ctsPass ..) fun _ => noDraw_pure _)

/-! ## Answers -/
variable (g : (z : Oracle) → z.Ans) (x : Λ.W.Entries) (keys : Party → Key) (test : Λ.Test → Prop)
/-- The answers to the calls of Graupel's party, and to those of a light signer. -/
def φ : (c : Call Λ.E) → c.Ans
  | .oracle z => g z | .hash y => (Λ.named x).hash y | .prf j y => Λ.prf (keys j) y
def ψ : (c : Call Λ.E ⊕ Λ.Test) → Two Call.Ans (fun _ => Prop) c | .inl c => φ g x keys c | .inr c => test c
theorem eval_up (p : Graupel.Code Λ.E α) : eval (ψ g x keys test) (up p) = eval (φ g x keys) p := eval_via _ _ p
theorem eval_hash (y) : eval (φ g x keys) (Graupel.hash y) = (Λ.named x).hash y := rfl
theorem eval_oracle (z) : eval (φ g x keys) (oracle z) = g z := rfl
/-- The values that do not read the keys. -/
def opensAll (S : Finset Party) (v : Party → Opener → Digest × β) (L : ByParty Digest) (r : ByParty Opener) :
    Option (Party → Option β) :=
  let y (j : Party) := if j ∈ S then some (v j ((r j).getD 0)) else none
  if ∀ j ∈ S, (y j).map (·.1) = L j then some fun j => (y j).map (·.2) else none
theorem eval_openAll (S) (commit : Party → Opener → Graupel.Code Λ.E (Digest × β)) (L r) :
    eval (φ g x keys) (openAll S commit L r) = opensAll S (fun j o => eval (φ g x keys) (commit j o)) L r := by
  unfold openAll opensAll
  rw [eval_map, eval_each]
  have e : (fun j => eval (φ g x keys) (if j ∈ S then some <$> commit j ((r j).getD 0) else pure none)) =
      fun j => if j ∈ S then some (eval (φ g x keys) (commit j ((r j).getD 0))) else none := by
    funext j; split_ifs; exacts [eval_map .., rfl]
  rw [e]
def tossed (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Option Digest :=
  (opensAll t.signers (fun j o => g (.coinCommit tid j o)) L o).map fun pieces =>
    g (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
theorem eval_toss (t tid L o) : eval (φ g x keys) (toss t tid L o) = tossed g t tid L o := by
  unfold toss tossed
  rw [eval_bind, eval_openAll]
  rw [show (fun j o => eval (φ g x keys) (oracle (.coinCommit tid j o))) = fun j o => g (.coinCommit tid j o) from rfl]
  cases opensAll t.signers (fun j o => g (.coinCommit tid j o)) L o <;> rfl
def pickOf (A : Mat) (μ : Bytes) (w : Rounded) : Option Pick :=
  let o (j : Fin 16) : Out := g (.H (rankedPoints A μ w j)); let c (j : Fin 16) := sampleInBall (g (.H (take 48 (o j))))
  (firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j)
theorem eval_pick (A μ w) : eval (φ g x keys) (pickChallenge A μ w) = pickOf g A μ w := by
  delta pickChallenge
  with_reducible rw [eval_bind, eval_bind, eval_pure, eval_each, eval_each]
  simp only [eval_map]
  delta pickOf
  rfl
def picked (A : Mat) (S : Finset Party) (rid : Digest) (μ : Bytes) (b : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) :
    Option (Option Pick) := (opensAll S (fun j o => g (.wCommit rid a j o)) (b a).2 (o a)).map fun streams =>
  pickOf g A μ ((b a).1 - ∑ j ∈ S, (streams j).getD 0)
theorem eval_picks (A S rid μ b) (k : ByAttempt β) (o) : eval (φ g x keys) (picks A S rid μ b k o) =
    fun a => (k a).map fun _ => picked g A S rid μ b o a := by
  unfold picks picked
  rw [eval_forEach]
  funext a; congr 1; funext _
  rw [eval_bind, eval_openAll]
  rw [show (fun j o => eval (φ g x keys) (oracle (.wCommit rid a j o))) = fun j o => g (.wCommit rid a j o) from rfl]
  cases opensAll S (fun j o => g (.wCommit rid a j o)) (b a).2 (o a)
  · rfl
  · dsimp only
    rw [eval_map, eval_pick]; rfl
def digestOf (pk : PK) (msg : Bytes) : Bytes := take 64 (g (.H (take 64 (g (.H pk.encode)) ++ msg)))
theorem eval_digest (pk msg) : eval (φ g x keys) (digest shake pk msg) = digestOf g pk msg := rfl
/-- The challenge of a pick is that of its hash. -/
theorem pick_challenge {A μ w k} (h : pickOf g A μ w = some k) : k.2 = sampleInBall (g (.H (List.ofFn k.1))) := by
  unfold pickOf at h
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only
  generalize g (.H (rankedPoints A μ w j)) = o
  have e : take 48 o = List.ofFn fun i : Fin 48 => o (i.castLE (by decide)) := by
    apply List.ext_getElem
    · simp only [take, List.length_take, List.length_ofFn]; rfl
    · intro n h1 h2; simp only [take, List.getElem_take, List.getElem_ofFn]; rfl
  rw [e]
/-- The verdicts of the added tests. -/
def Vouches (s : Vouched Λ.V) (words : Member → Option Λ.W.Word) : Prop :=
  let ok (e : Member) := e ∈ Λ.lists.members ∧ ∃ w ∈ words e, test (e, s, w)
  Λ.lists.n₁ ≤ #{e ∈ Λ.lists.outside | ok e} ∧ Λ.lists.n₂ ≤ #{e ∈ Λ.lists.inside | ok e}
theorem eval_vouched (s w) : eval (ψ g x keys test) (vouched s w) = Vouches test s w := by
  unfold vouched Vouches
  rw [eval_map, eval_each]
  have e : (fun e : Member => eval (ψ g x keys test) (if e ∈ Λ.lists.members then (w e).elim (pure False)
      fun v => call (Sum.inr (e, s, v)) else pure False)) = fun e => e ∈ Λ.lists.members ∧ ∃ v ∈ w e, test (e, s, v) := by
    funext e; split_ifs with h
    · cases w e <;> simp [h]; rfl
    · simp [h]
  rw [e]
  dsimp only
  congr!
def BlocksPass (i : Party) (t : Task) (sid : Digest) (y : Λ.Added) : Prop := ∀ b : Fin (t.extra + 1),
  Vouches test (.block sid (b.castLE t.extra.2) (givenOf t y b).digests) (givenOf t y b).words ∧ (givenOf t y b).Meets i t
theorem eval_blocksPass (i t sid y) : eval (ψ g x keys test) (blocksPass i t sid y) = BlocksPass test i t sid y := by
  unfold blocksPass BlocksPass givenOf
  rw [eval_map, eval_each]; simp only [eval_map, eval_vouched]
def CtsPass (string : ByAttempt (Digest × Digest → Vouched Λ.V)) (y : Λ.Added) : Prop :=
  ∀ a, ∀ s ∈ string a, Vouches test (s (Λ.both (y.cts a).ct)) (y.cts a).words
theorem eval_ctsPass (s y) : eval (ψ g x keys test) (ctsPass s y) = CtsPass test s y := by
  unfold ctsPass CtsPass
  rw [eval_map, eval_each]
  refine propext (forall_congr' fun a => ?_)
  cases s a
  · simp
  · simp [eval_vouched]
/-- The true blocks. -/
def trueBlock (table : Table) (coin : Digest) (b : Fin 8) : Λ.Block := Λ.V.eval table (g (.streams (g (.blockId coin b))))
theorem eval_blocks (table) (q : Query) : eval g (Λ.blocks table q) =
    List.ofFn fun b : Fin (q.t.extra + 1) => trueBlock g table q.coin (b.castLE q.t.extra.2) := by
  unfold Form.blocks; rw [eval_map, eval_each]; rfl
end Graupel.Outside
