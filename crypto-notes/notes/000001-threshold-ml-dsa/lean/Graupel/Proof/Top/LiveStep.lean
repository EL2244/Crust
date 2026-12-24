import Graupel.Proof.Top.LivePlan
import Graupel.Witness.RunStep
open Common
/-! # Graupel: the exact values of an honest party's steps, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans}

/-! ## Routines -/
theorem sure_pad (p : Secrets) (S m x) : Sure (answers F g p.keys) (pad p S m x) (· = padValue F p S m x) := by
  refine sure_map.2 ((sure_each_eq (v := fun j => if j ∈ S.erase p.id then
    F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m x) else 0) fun j => ?_).mono ?_)
  · split_ifs
    exacts [sure_ask _, rfl]
  · rintro _ rfl; rfl
variable (F) in
def coin (p : Secrets) (string : Seed) (u : Use) (x : Context) : u.Coins := F.prf (p.keys p.id) (.coins p.id string u x)
theorem sure_coins (p : Secrets) (string u x) : Sure (answers F g p.keys) (coins p string u x) (· = coin F p string u x) := rfl
variable (F) in
def nonceShare (p : Secrets) (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) : Pair :=
  let x := readNonce a.position fun j => phaseShare p S (E.ctNonce b j)
  (fun i => smudge E .wide q (x (i.castAdd _)) (coin F p string .wideNoise ⟨rid, a, 0⟩ i),
    fun i => smudge E .narrow q (x (i.natAdd _)) (coin F p string .narrowNoise ⟨rid, a, 0⟩ i))
variable (F g) in
def committed (p : Secrets) (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) :
    Kept E × Digest × Rounded :=
  let y := nonceShare F p S string rid a b; let r := coin F p string .wOpener ⟨rid, a, 0⟩; let c := g (.wCommit rid a p.id r)
  (⟨string, b, modq y.1, r⟩, c.1, c.2 + round14 (_root_.Common.image p.table.A y + padValue F p S .w ⟨rid, a, 0⟩))
theorem sure_committed (p S string rid a) (b : E.Block) :
    Sure (answers F g p.keys) (commitW p S string rid a b) (· = committed F g p S string rid a b) := by
  unfold commitW
  with_reducible refine Sure.next (sure_coins ..) (Sure.next (sure_coins ..) (Sure.next (sure_pad ..) (Sure.next (sure_coins ..)
    (Sure.next (sure_oracle _) (sure_pure.2 ?_)))))
  delta committed nonceShare
  with_reducible rfl
theorem committed_fits (p S string rid a) (b : E.Block) : (committed F g p S string rid a b).2.1 =
    (g (.wCommit rid a p.id (committed F g p S string rid a b).1.opener)).1 := by
  delta committed
  exact second ..
variable (F) in
def valueOf (p : Secrets) (S : Finset Party) (view : Digest) (a : Attempt) (k : Kept E × Pick) : ValueShare :=
  let ct := E.valueAt p.id p.table k.1.block a.position k.2.2; let x : Context := ⟨view, a, F.hash (.ciphertext ct)⟩
  smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare p S ct) 0) (coin F p k.1.string .valueNoise x 0) + padValue F p S .value x
theorem sure_value (p S view a) (k : Kept E × Pick) :
    Sure (answers F g p.keys) (shareValue p S view a k) (· = valueOf F p S view a k) := by
  unfold shareValue
  with_reducible refine Sure.next (sure_hash _) (Sure.next (sure_coins ..) ((Sure.image (sure_pad ..)).mono fun _ e => e.trans ?_))
  delta valueOf
  with_reducible rfl
variable (F g) in
def responseOf (p : Secrets) (S : Finset Party) (rid view : Digest) (a : Attempt) (k : (Kept E × Pick) × Fin P4) :
    LockShare × ResponseShare :=
  let kept := k.1.1; let c := k.1.2.2; let v' := k.2
  let ctv := E.valueAt p.id p.table kept.block a.position c
  let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table kept.block a.position c v' j)
  let ct' := p.table.ctResponse c
  let x : Context := ⟨view, a, F.hash (.lock (F.hash (.ciphertext ctv)) fun j => F.hash (.half (ct j).2))⟩
  let x' : Context := ⟨view, a, F.hash (.ciphertext ct')⟩
  let B (j : Fin 5) : LockMatrix := g (.lockMatrix rid a k.1.2.1 (lockTag j v'))
  let uk := coin F p kept.string .unlock x
  (fun π => if π.val < lockPlaces #S then smudge E .lock (2 ^ 11) (lockValues p S B ct π) (coin F p kept.string .lockNoise x π) +
      encodeString S p.id uk π + padValue F p S .lock x π else 0,
    fun i => (2 ^ 8 * (kept.y i).val : ℕ) + smudge E .flood (2 ^ 8 * q) (coefficients (phaseShare p S ct') (i.castLE (by decide)))
      (coin F p kept.string .responseNoise x' i) + g (.zMask rid a p.id uk) i + padValue F p S .response x' i)
theorem sure_response (p S rid view a) (k : (Kept E × Pick) × Fin P4) :
    Sure (answers F g p.keys) (shareResponse p S rid view a k) (· = responseOf F g p S rid view a k) := by
  obtain ⟨⟨kept, ct, c⟩, v'⟩ := k
  unfold shareResponse
  dsimp only
  with_reducible refine Sure.next (sure_hash _) (Sure.next (sure_each_eq fun _ => sure_hash _) ?_)
  with_reducible refine Sure.next (sure_hash _) (Sure.next (sure_hash _) (Sure.next (sure_each_eq fun _ => sure_oracle _)
    (Sure.next (sure_coins ..) (Sure.next (sure_coins ..) (Sure.next (sure_coins ..) (Sure.next (sure_oracle _)
    (Sure.next (sure_pad ..) (Sure.next (sure_pad ..) (sure_pure.2 ?_)))))))))
  delta responseOf
  with_reducible rfl
variable (g) in
def offsetOf (A : Mat) (μ : Bytes) (w : Rounded) : Option (Fin 8192 × Pick) :=
  let o (j : Fin 16) : Out := g (.H (rankedPoints A μ w j)); let c (j : Fin 16) := sampleInBall (g (.H (take 48 (o j))))
  (firstGood c).map fun j => (rankedOffset A w j, fun i => o j (i.castLE (by decide)), c j)
theorem sure_offset {keys} (A μ w) : Sure (answers F g keys) (pickOffset A μ w) (· = offsetOf g A μ w) := by
  delta pickOffset
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_shake _) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => Sure.image (sure_shake _)) (sure_pure.2 ?_)
  delta offsetOf
  with_reducible rfl
theorem pickOf_eq (A μ w) : pickOf g A μ w = (offsetOf g A μ w).map (·.2) := by
  delta pickOf offsetOf
  simp only [Option.map_map, Function.comp_def]
theorem firstGood_good {c : Fin 16 → Challenge} {j} (h : firstGood c = some j) : GoodChallenge (c j) := by
  simpa using List.find?_some h
theorem firstGood_some {c : Fin 16 → Challenge} (h : GoodChallenge (c 0)) : (firstGood c).isSome :=
  List.find?_isSome.2 ⟨0, List.mem_finRange _, by simpa using h⟩
theorem take_short (o : Out) : List.ofFn (fun i : Fin 48 => o (i.castLE (by decide))) = take 48 o :=
  List.ext_getElem (by simp only [take, List.length_ofFn, List.length_take]; rfl) fun i _ _ => by
    simp only [take, List.getElem_ofFn, List.getElem_take]; rfl
/-- The pick is good, and it is the hash of the high part at its offset. -/
theorem offsetOf_spec {A μ w k ct c} (h : offsetOf g A μ w = some (k, ct, c)) : GoodChallenge c ∧
    List.ofFn ct = take 48 (g (.H (μ ++ w1Encode (highPart A w k)))) ∧ c = sampleInBall (g (.H (List.ofFn ct))) := by
  obtain ⟨j, e, u⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨e1, u'⟩ := Prod.mk.inj u
  obtain ⟨e2, e3⟩ := Prod.mk.inj u'
  subst e1 e2 e3
  refine ⟨firstGood_good e, take_short _, ?_⟩
  rw [take_short]

/-! ## Steps -/
variable {s : State E} {r : ℕ} {t : Task} {string : Seed} {tid rid view : Digest} {o : Opener} {L : ByParty Digest} {x : Bodies}
variable (g) in
/-- The blocks of the batch. -/
def blocksOf (E : Evaluator) (table : Table) (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : List E.Block :=
  let coin := g (.coin tid L (t.signers.sort.map fun j => (streamsOf t.signers (fun j o => g (.coinCommit tid j o)) o j).getD 0))
  List.ofFn fun b : Fin (t.extra + 1) => E.eval table (g (.streams (g (.blockId coin (b.castLE t.extra.2)))))
theorem step_blocks {o' : ByParty Opener} {blocks} (run : s.run r = .coinOpened t string tid o L)
    (ok : On (· ∈ t.signers) o' ∧ o' s.secrets.id = some o)
    (fit : ∀ j ∈ t.signers, L j = some (g (.coinCommit tid j ((o' j).getD 0))).1) (new : ∀ d, s.batch d = none)
    (e : rid = batchId F g s.secrets.table t tid L o') (e' : blocks = blocksOf g E s.secrets.table t tid L o') :
    Sure (answers F g s.secrets.keys) (step s r (.coinOpeners o')) (· =
      let k (a : Attempt) := blocks[a.val / 7]?.map (committed F g s.secrets t.signers string rid a)
      if ∀ b ∈ blocks, E.passes b then (.commitments rid fun a => (k a).map (·.2),
        (s.put r (.bound rid)).store rid (.committed t fun a => (k a).map fun v => (v.1, v.2.1))) else (.dropped, s.put r .idle)) := by
  subst e e'; unfold step; simp only [run]; rw [if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) fit) ?_
  dsimp only
  with_reducible refine Sure.next (sure_oracle _) (Sure.next (sure_each_eq fun _ => Sure.next (sure_oracle _) (sure_oracle _)) ?_)
  with_reducible refine Sure.next (sure_hash _) (Sure.next (sure_mapM (fun _ => sure_hash _) _) (Sure.next (sure_hash _) ?_))
  by_cases pass : ∀ b ∈ blocksOf g E s.secrets.table t tid L o', E.passes b
  · rw [if_pos ⟨pass, new _⟩, if_pos pass]
    exact Sure.next (forEach_eq fun a b _ => sure_committed _ _ _ _ a b) rfl
  · rw [if_neg fun u => pass u.1, if_neg pass]; rfl
theorem step_values {μ kept} {o : Attempt → ByParty Opener} (run : s.run r = .opened t rid view μ x kept) (alive : s.Alive rid)
    (ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener)
    (fit : ∀ a, (kept a).isSome → ∀ j ∈ t.signers, (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1) :
    Sure (answers F g s.secrets.keys) (step s r (.openers o)) (· =
      let live (a : Attempt) := (kept a).bind fun k => (chosen g s.secrets.table.A μ t.signers rid x o a).map (k, ·)
      let view' := F.hash (.openers view o)
      (.valueShares fun a => (live a).map (valueOf F s.secrets t.signers view' a), s.put r (.told t rid view' live))) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (forEach_eq (φ := fun a _ => some (chosen g s.secrets.table.A μ t.signers rid x o a))
    fun a v m => Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a (Option.isSome_of_mem m))) ?_) ?_
  · delta chosen
    dsimp only
    with_reducible exact Sure.image (sure_pick ..)
  rw [if_neg (by rintro ⟨a, e⟩; cases h : kept a <;> simp [h] at e)]
  refine Sure.next (sure_hash _) (sure_map.2 ((forEach_eq fun a v _ => sure_value _ _ _ a v).mono ?_))
  rintro _ rfl
  have e a : (do pure (← kept a, ← ((kept a).map fun _ => some (chosen g s.secrets.table.A μ t.signers rid x o a)).join.join)) =
      (kept a).bind fun k => (chosen g s.secrets.table.A μ t.signers rid x o a).map (k, ·) := by
    cases kept a <;> cases chosen g s.secrets.table.A μ t.signers rid x o a <;> rfl
  simp only [e]
theorem step_responses {live} {v : ByAttempt (Fin P4)} (run : s.run r = .told t rid view live) (alive : s.Alive rid)
    (ok : On (fun a => (live a).isSome) v) :
    Sure (answers F g s.secrets.keys) (step s r (.values v)) fun y => y.1 = .responseShares fun a =>
      ((live a).bind fun k => (v a).map (k, ·)).map (responseOf F g s.secrets t.signers rid (F.hash (.values view v)) a) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  refine Sure.next (sure_hash _) (sure_map.2 ((forEach_eq fun a k _ => sure_response _ _ _ _ a k).mono ?_))
  rintro _ rfl
  refine congrArg _ (funext fun a => congrArg _ ?_)
  cases live a <;> cases v a <;> rfl

/-! ## A batch whose blocks fail -/
/-- The party holds no batch, and its runs 0 and 1 are idle. -/
def Stuck (s : State E) : Prop := s.run 0 = .idle ∧ s.run 1 = .idle ∧ ∀ d, s.batch d = none
theorem step_stuck {keys y} (h : Stuck s) (run : s.run r = .idle) (hy : ∀ t, y ≠ .start t) :
    Sure (answers F g keys) (step s r y) fun z => z.2 = s := by
  unfold step
  cases y <;> simp only [run, h.2.2] <;> first | exact (hy _ rfl).elim | rfl
variable {T N : ℕ}
theorem answer_stuck (w : Conf F T N) (i : types.Id) {run : ℕ} {x : Command types ⊕ (scheme F T N).In} (hr : run = 0 ∨ run = 1) (hx : ∀ p t, input p x ≠ some (.start t)) :
    Sure g ((model F T N).answer (.step i run x) w) fun r => ∀ j, Stuck (w.state j) → Stuck (r.2.state j) := by
  by_cases stuck : Stuck (w.state i)
  swap
  · rw [Model.answer]
    split_ifs
    · refine sure_skip fun _ => sure_skip fun _ => fun j u => ?_
      have ne : j ≠ i := fun e => stuck (e ▸ u)
      exact (congrArg Stuck (dif_neg ne)).mpr u
    · exact fun _ u => u
  have idle : State.run (w.state i) run = .idle := by rcases hr with rfl | rfl; exacts [stuck.1, stuck.2.1]
  by_cases ok : ¬ w.log.Corrupt i ∧ (model F T N).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)
  swap
  · rewrite [Model.answer, if_neg ok]; exact fun _ u => u
  cases e : input (State.secrets (w.state i)) x with
  | some x' =>
    refine (answer_step ok e (step_stuck stuck idle fun t u => hx _ t (u ▸ e))).mono ?_
    rintro r ⟨_, a, -, -, b⟩ j u
    by_cases ne : j = i
    · subst ne; exact (show r.2.state j = w.state j from a) ▸ u
    · exact b j ne ▸ u
  | none =>
    rw [Model.answer, if_pos ok]
    refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => y.2 = w.state i)
      (by rintro (_ | e); exacts [rfl, e.elim]) (Sure.via (g := g) (fun _ => sure_call.2 rfl) ?_)) ?_
    · rw [e]; rfl
    · rintro ⟨⟨_, _⟩, _⟩ ⟨rfl, rfl⟩ j u
      by_cases ne : j = i
      · subst ne; exact (congrArg Stuck (dif_pos rfl)).mpr u
      · exact (congrArg Stuck (dif_neg ne)).mpr u
theorem round_stuck {run x} (hr : run = 0 ∨ run = 1) (hx : ∀ p t, input p x ≠ some (.start t)) (l : List Party) (w : Conf F T N) :
    Plays g (Control.round F T N run x l) w fun r => ∀ j, Stuck (w.state j) → Stuck (r.2.state j) := by
  induction l generalizing w with
  | nil => exact fun _ u => u
  | cons i l ih => exact Sure.bind (answer_stuck w i hr hx) fun r a => Plays.map (Sure.mono (ih r.2) fun _ b j u => b j (a j u))
end Graupel.Live
