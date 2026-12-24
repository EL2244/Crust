import Graupel.Flat.Witness.Run.Plan
/-! # Flat Graupel: the exact values of a party's steps, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all sure_ask sure_pure sure_call sure_skip sure_each sure_each_eq sure_mapM)
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {β γ : Type} {n : ℕ}

/-! ## Routines -/
section
variable {Z : Type} {V : Z → Type} {G : (z : Z) → V z}
theorem forEach_eq {L : Fin n → Option β} {f : Fin n → β → Prog Z V γ} {φ : Fin n → β → γ}
    (h : ∀ a, ∀ v ∈ L a, Sure G (f a v) (· = φ a v)) : Sure G (forEach L f) (· = fun a => (L a).map (φ a)) :=
  sure_each_eq fun a => by
    cases e : L a
    exacts [rfl, sure_map.2 ((h a _ e).mono fun _ => congrArg some)]
variable {H : Bytes → Prog Z V Out} (hH : ∀ y, Sure G (H y) (· = hashAt g y))
include hH
theorem sure_digest (pk msg) : Sure G (digest H pk msg) (· = digestOf g pk msg) := (hH _).next ((hH _).next rfl)
theorem sure_pick (A μ w) : Sure G (pick H A μ w) (· = (offsetOf g A μ w).map (·.2)) := by
  delta pick firstPick
  with_reducible refine Sure.next (sure_each_eq fun _ => hH _) ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => Sure.image (hH _)) (sure_pure.2 ?_)
  delta offsetOf
  simp only [Option.map_map, Function.comp_def]
omit hH
theorem sure_matrices {up : (z : Inner) → Prog Z V z.Ans} (h : ∀ z, Sure G (up z) (· = g (.inl (.inner z)))) (τ id c r v') :
    Sure G (matrices up τ id c r v') (· = matricesOf g τ id c r v') := by
  unfold matrices
  exact (sure_each_eq (v := (matricesOf g τ id c r v').1) fun _ => h _).next ((h _).next (sure_pure.2 rfl))
end
theorem sure_pad (p : Secrets) (S m x) : Sure (answers F g p.keys) (pad p S m x) (· = padValue F p S m x) := by
  refine sure_map.2 ((sure_each_eq (v := fun j => if j ∈ S.erase p.id then
    F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m x) else 0) fun j => ?_).mono ?_)
  · split_ifs
    exacts [sure_ask _, rfl]
  · rintro _ rfl; rfl
variable (F) in
def coinOf (p : Secrets) (string : Seed) (u : Use) (x : Context) : u.Coins := F.prf (p.keys p.id) (.coins p.id string u x)
theorem sure_coins (p : Secrets) (string u x) : Sure (answers F g p.keys) (coins p string u x) (· = coinOf F p string u x) := rfl

/-! ## The values of acts -/
/-- The values of the four acts that send shares. -/
structure Values (E : Evaluator) where
  body : Task → ByParty Digest → Place E → Vec 5 Fq × Rounded
  key : Place E → Context → Bytes → Rounded → KeyShare
  value : Place E → Context → Report → Pick → ValueShare
  response : Place E → Vec 5 Fq → Mark → LockShare × ResponseShare
variable (F g) in
/-- The acts X toss the coin as the party's own acts do, and their shares have the values V. -/
structure Gives (p : Secrets) (X : Acts (Call.Ans (E := E)) E) (V : Values E) : Prop where
  oracle : ∀ z, Sure (answers F g p.keys) (X.oracle z) (· = g (.inl z))
  hash : ∀ x, Sure (answers F g p.keys) (X.hash x) (· = F.hash x)
  commit : ∀ t string tid, Sure (answers F g p.keys) (X.commit t string tid)
    (· = (coinOf F p string .opener ⟨tid, 0, 0⟩, (g (.inr ((tid, p.id), coinOf F p string .opener ⟨tid, 0, 0⟩))).1))
  reveal : ∀ t tid L o, Sure (answers F g p.keys) (X.reveal t tid L o) (· = o)
  test : ∀ tid j o, Sure (answers F g p.keys) (X.test tid j (g (.inr ((tid, j), o))).1 o) (· = some (g (.inr ((tid, j), o))).2)
  body : ∀ t L x, Sure (answers F g p.keys) (X.body t L x) (· = V.body t L x)
  key : ∀ x c msg W, Sure (answers F g p.keys) (X.key x c msg W) (· = V.key x c msg W)
  value : ∀ x c r o, Sure (answers F g p.keys) (X.value x c r o) (· = V.value x c r o)
  response : ∀ x y m, Sure (answers F g p.keys) (X.response x y m) (· = V.response x y m)
variable (F) in
/-- The noisy values that a party forms from x. -/
def noised (p : Secrets) (y : Place E) (m : Masked) (c : Context) (x : Fin m.size → ZQ) : Fin m.size → ℤ :=
  noisy E (p.origin y) m x (coinOf F p y.string (.noise m) c)
variable (F) in
def nonceShare (p : Secrets) (x : Place E) : Pair :=
  halved (noised F p x .w x.first (nonceValues E p.table x.block x.k x.signers p.id p.share))
variable (F g) in
/-- The values of the party's own acts. -/
def ownValues (p : Secrets) : Values E where
  body _ _ x := (modq (nonceShare F p x).1, round14 (Common.image p.table.A (nonceShare F p x) + padValue F p x.signers .w x.first))
  key x c _ _ i := noised F p x .key c (keyValues E x.block x.k x.signers p.id p.share) i + padValue F p x.signers .key c i
  value x c _ o := noised F p x .value c (valueValues x.signers p.id p.share
    (E.value p.id p.table.toTable x.block x.k o.2)) 0 + padValue F p x.signers .value c
  response x y m := let B := matricesOf g x.name x.id m.pick.1 m.report m.value
    (fun π => if π.val < lockLength #x.signers then noised F p x .lock m.lock (lockValues E x.block x.k x.signers p.id
        p.share B.1 B.2 (E.products p.table x.block x.k p.id m.pick.2 m.report m.value)) π + padValue F p x.signers .lock m.lock π
      else 0,
    fun i => (2 ^ 8 * (y i).val : ℕ) + noised F p x .response m.response
      (responseValues E p.table x.block x.k x.signers p.id p.share m.pick.2) i + padValue F p x.signers .response m.response i)
theorem own_gives (p : Secrets) : Gives F g p (Acts.own p) (ownValues F g p) where
  oracle _ := rfl
  hash _ := rfl
  commit _ _ _ := rfl
  reveal _ _ _ _ := rfl
  test _ _ _ := if_pos rfl
  body _ _ x := by
    delta Acts.own ownValues nonceShare noised halved
    dsimp only
    with_reducible exact Sure.next (sure_coins ..) (Sure.image (sure_pad ..))
  key x c _ _ := by
    delta Acts.own ownValues noised
    dsimp only
    with_reducible exact Sure.next (sure_coins ..) (Sure.image (sure_pad ..))
  value x c _ o := by
    delta Acts.own ownValues noised
    dsimp only
    with_reducible exact Sure.next (sure_coins ..) (Sure.image (sure_pad ..))
  response x y m := by
    delta Acts.own ownValues noised
    dsimp only
    with_reducible refine Sure.next (sure_matrices (g := g) (fun _ => ?_) ..) (Sure.next (sure_coins ..) (Sure.next (sure_coins ..)
      (Sure.next (sure_pad ..) (Sure.next (sure_pad ..) (sure_pure.2 ?_)))))
    · exact rfl
    · with_reducible rfl
/-- Another test of the reported key leaves the values as they are. -/
theorem Gives.fits {p X V} (h : Gives F g p X V) (φ : Report → Prop) : Gives F g p { X with fits := φ } V :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-! ## Steps -/
variable {X : Acts (Call.Ans (E := E)) E} {V : Values E} {s : State E} {r : ℕ} {t : Task} {string : Seed} {tid rid view : Digest}
  {o : Opener} {L : ByParty Digest} {I : Finset Attempt} {μ : Bytes} (hX : Gives F g s.secrets X V)
include hX
theorem step_start (run : s.run r = .idle)
    (ok : s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N) :
    Sure (answers F g s.secrets.keys) (step X s r (.start t)) fun y => ∃ u : Seed,
      let tid := F.hash (.task s.secrets.handle t); let o := coinOf F s.secrets u .opener ⟨tid, 0, 0⟩
      let c := (g (.inr ((tid, s.secrets.id), o))).1
      y = (.coinCommitment c, s.put r (.coinCommitted t u tid o c)) := by
  unfold step; simp only [run]; rw [if_pos ok]
  exact fun u _ => (hX.hash _).next ((hX.commit ..).next ⟨u, rfl⟩)
theorem step_commitments {c} (run : s.run r = .coinCommitted t string tid o c) (ok : On (· ∈ t.signers) L ∧ L s.secrets.id = some c) :
    Sure (answers F g s.secrets.keys) (step X s r (.coinCommitments L))
      (· = (.coinOpener o, s.put r (.coinOpened t string tid o L))) := by
  unfold step; simp only [run]; rw [if_pos ok]; exact (hX.reveal ..).image
omit hX
variable (g) in
/-- The coin of a batch. -/
def coinAt (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Digest :=
  g (.inl (.label (.coin tid L (t.signers.sort.map fun j => (g (.inr ((tid, j), (o j).getD 0))).2))))
variable (g) in
/-- The identifier and the streams of block b. -/
def namedAt (coin : Digest) (b : Fin 8) : Seed × Streams :=
  (g (.inl (.label (.blockId coin b))), g (.inl (.label (.streams (g (.inl (.label (.blockId coin b))))))))
variable (g E) in
/-- The blocks of a batch, in the build of party i. -/
def blocksAt (i : Party) (table : Table) (t : Task) (coin : Digest) : List ((Seed × Streams) × E.Block) :=
  List.ofFn fun b : Fin (t.extra + 1) =>
    (namedAt g coin (b.castLE t.extra.2), E.eval i table.toTable (namedAt g coin (b.castLE t.extra.2)).2)
variable (F) in
/-- The identifier of a batch. -/
def batchId (tid : Digest) (L : ByParty Digest) (coin : Digest) (blocks : List ((Seed × Streams) × E.Block)) : Digest :=
  F.hash (.blocks (F.hash (.batch tid L coin)) (blocks.map fun b => F.hash (.block b.2)))
/-- Attempt a of a batch. -/
def placeAt (t : Task) (string : Seed) (rid : Digest) (blocks : List ((Seed × Streams) × E.Block)) (a : Attempt) :
    Option (Place E) := blocks[a.val / 7]?.map fun b => ⟨t.signers, string, (rid, a), b.1.1, b.1.2, b.2⟩
include hX
theorem step_openers {o' : ByParty Opener} {blocks} (run : s.run r = .coinOpened t string tid o L)
    (ok : On (· ∈ t.signers) o' ∧ o' s.secrets.id = some o)
    (fit : ∀ j ∈ t.signers, L j = some (g (.inr ((tid, j), (o' j).getD 0))).1) (new : ∀ d, s.batch d = none)
    (e' : blocks = blocksAt E g s.secrets.id s.secrets.table t (coinAt g t tid L o'))
    (e : rid = batchId F tid L (coinAt g t tid L o') blocks) :
    Sure (answers F g s.secrets.keys) (step X s r (.coinOpeners o')) (· =
      let x := placeAt t string rid blocks
      if ∀ b ∈ blocks, E.passes b.2 then (.bodies rid fun a => (x a).map fun x => (V.body t L x).2,
        (s.put r (.bound rid)).store rid (.sent t fun a => (x a).map fun x => (x, (V.body t L x).1)))
      else (.dropped, s.put r .idle)) := by
  subst e e'; unfold step; simp only [run]; rw [if_neg (not_not.2 ok)]
  have toss : Sure (answers F g s.secrets.keys) (X.toss t tid L o') (· = some (coinAt g t tid L o')) := by
    unfold Acts.toss
    refine Sure.next (sure_each_eq (v := fun j => if j ∈ t.signers then some (g (.inr ((tid, j), (o' j).getD 0))).2 else none)
      fun j => ?_) ?_
    · split_ifs with m
      · rw [fit j m]; exact hX.test ..
      · rfl
    · rw [if_pos fun j m => by simp [m]]
      refine (hX.oracle _).image.mono fun _ e => e.trans (congrArg (fun l => some (g (.inl (.label (.coin tid L l))))) ?_)
      exact List.map_congr_left fun j m => by simp [(mem_sort _).1 m]
  with_reducible refine Sure.next toss ?_
  dsimp only
  with_reducible refine Sure.next (sure_each_eq (v := fun b => namedAt g (coinAt g t tid L o') (b.castLE t.extra.2))
    fun _ => Sure.next (hX.oracle _) ?_) ?_
  · exact (hX.oracle _).image
  with_reducible refine Sure.next (hX.hash _) (Sure.next (sure_mapM (fun _ => hX.hash _) _) (Sure.next (hX.hash _) ?_))
  by_cases pass : ∀ b ∈ blocksAt E g s.secrets.id s.secrets.table t (coinAt g t tid L o'), E.passes b.2
  · rw [if_pos ⟨pass, new _⟩, if_pos pass]
    refine Sure.next (forEach_eq fun a b _ => (hX.body ..).image) (sure_pure.2 ?_)
    simp only [placeAt, Option.map_map, Function.comp_def]
    rfl
  · rw [if_neg fun u => pass u.1, if_neg pass]; rfl
theorem step_sums {kept W} (run : s.run r = .bound rid) (batch : s.batch rid = some (.sent t kept)) (ok : ∀ a, ¬ t.Has a → W a = 0) :
    Sure (answers F g s.secrets.keys) (step X s r (.sums W)) (· = (.done,
      (s.put r .idle).store rid (.ready t (F.hash (.sums rid t W)) fun a => (kept a).map (·, W a)))) := by
  unfold step; simp only [run, batch]; rw [if_pos ok]; exact (hX.hash _).image
theorem step_sign {kept msg view'} (run : s.run r = .idle) (batch : s.batch rid = some (.ready t view kept))
    (ok : I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome) (e : μ = digestOf g s.secrets.table.pk msg)
    (e' : view' = F.hash (.request view I μ)) :
    Sure (answers F g s.secrets.keys) (step X s r (.sign t.signers rid I msg)) (· =
      (.keyShares fun a => (if a ∈ I then kept a else none).map fun x => V.key x.1.1 ⟨view', a, 0⟩ msg x.2,
        (s.put r (.opened rid I μ view' fun a => if a ∈ I then kept a else none)).store rid
          (.ready t view fun a => if a ∈ I then none else kept a))) := by
  subst e' e; unfold step; simp only [run, batch]; rw [if_pos ⟨trivial, ok⟩]
  with_reducible refine Sure.next (sure_digest (g := g) (fun _ => ?_) ..) (Sure.next (hX.hash _)
    (Sure.next (forEach_eq fun _ _ _ => hX.key ..) (sure_pure.2 rfl)))
  exact hX.oracle _
omit hX
variable (g) in
/-- The attempts that have a good challenge for the reports k. -/
def liveAt (table : Table) (μ : Bytes) (kept : ByAttempt (Kept E × Rounded)) (k : ByAttempt Report) :
    ByAttempt (Kept E × Report × Pick) := fun a => (kept a).bind fun x => (k a).bind fun r =>
  (offsetOf g table.A μ (unmasked table.wMatrix x.2 r.key)).map fun o => (x.1, r, o.2)
variable (F) in
/-- The share of v for one attempt. -/
def toldAt (V : Values E) (p : Secrets) (view : Digest) (a : Attempt) (x : Kept E × Report × Pick) : ValueShare :=
  V.value x.1.1 ⟨view, a, F.hash (.ciphertext (E.value p.id p.table.toTable x.1.1.block a.position x.2.2.2))⟩ x.2.1 x.2.2
variable (F) in
/-- The mark of the last message on one attempt. -/
def markAt (p : Secrets) (rid : Digest) (I : Finset Attempt) (μ : Bytes) (view : Digest) (a : Attempt)
    (x : Kept E × Report × Pick) (v' : Fin P4) : Mark :=
  ⟨rid, I, μ, ⟨view, a, F.hash (.lock (F.hash (.ciphertext (E.value p.id p.table.toTable x.1.1.block a.position x.2.2.2)))
    fun n => F.hash (.half (E.products p.table x.1.1.block a.position p.id x.2.2.2 x.2.1 v' n).2))⟩,
    ⟨view, a, F.hash (.ciphertext (p.table.ctResponse x.2.2.2))⟩, x.1.1.streams, x.2.2, x.2.1, v'⟩
include hX
theorem step_keys {kept k} (run : s.run r = .opened rid I μ view kept) (alive : s.Alive rid)
    (ok : On (· ∈ I) k ∧ ∀ a, ∀ y ∈ k a, X.fits y) :
    Sure (answers F g s.secrets.keys) (step X s r (.keys k)) (· =
      let live := liveAt g s.secrets.table μ kept k; let view' := F.hash (.keys view k)
      (.valueShares fun a => (live a).map (toldAt F V s.secrets view' a), s.put r (.told rid I μ view' live))) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  with_reducible refine Sure.next (hX.hash _) (Sure.next (forEach_eq fun _ _ _ => sure_pick (g := g) (fun _ => ?_) ..) ?_)
  · exact hX.oracle _
  refine sure_map.2 ((forEach_eq (φ := toldAt F V s.secrets (F.hash (.keys view k))) fun a v _ =>
    (hX.hash _).next (hX.value ..)).mono ?_)
  rintro _ rfl
  have e : (fun a => (do pure ((← kept a).1, ← k a, ← (((do pure (← kept a, ← k a) : Option _)).map fun x =>
      (offsetOf g s.secrets.table.A μ (unmasked s.secrets.table.wMatrix x.1.2 x.2.key)).map (·.2)).join) : Option _)) =
      liveAt g s.secrets.table μ kept k := funext fun a => by
    unfold liveAt
    cases kept a <;> cases k a <;> try rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.join_some]
    cases offsetOf .. <;> rfl
  rw [← e]
omit hX in
theorem step_unfit {kept k keys} (run : s.run r = .opened rid I μ view kept) (alive : s.Alive rid)
    (bad : ¬ (On (· ∈ I) k ∧ ∀ a, ∀ y ∈ k a, X.fits y)) :
    Sure (answers F g keys) (step X s r (.keys k)) (· = (.dropped, (s.put r .idle).store rid .dropped)) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_pos bad]; rfl
theorem step_values {live} {v : ByAttempt (Fin P4)} (run : s.run r = .told rid I μ view live) (alive : s.Alive rid)
    (ok : On (fun a => (live a).isSome) v) :
    Sure (answers F g s.secrets.keys) (step X s r (.values v)) (· = (.responseShares fun a => (live a).bind fun x =>
      (v a).map fun v' => let m := markAt F s.secrets rid I μ (F.hash (.values view v)) a x v'
        (m, V.response x.1.1 x.1.2 m), s.put r .idle)) := by
  unfold step; simp only [run]; rw [if_neg (not_not.2 alive), if_neg (not_not.2 ok)]
  refine Sure.next (hX.hash _) (sure_map.2 ((forEach_eq (φ := fun a x =>
    let m := markAt F s.secrets rid I μ (F.hash (.values view v)) a x.1 x.2; (m, V.response x.1.1.1 x.1.1.2 m))
    fun a x _ => ?_).mono ?_))
  · obtain ⟨⟨⟨y, z⟩, k, o⟩, v'⟩ := x
    unfold Acts.close
    dsimp only
    with_reducible refine Sure.next (hX.hash _) (Sure.next (sure_each_eq fun _ => hX.hash _) (Sure.next (hX.hash _)
      (Sure.next (hX.hash _) ((hX.response ..).image.mono fun _ e => e.trans ?_))))
    delta markAt
    with_reducible rfl
  · rintro _ rfl
    refine congrArg (fun y => (Output.responseShares y, _)) (funext fun a => ?_)
    cases live a <;> cases v a <;> rfl
omit hX
/-- An idle run refuses each message. -/
theorem step_idle {keys y} (run : s.run r = .idle) (hy : ∀ t, y ≠ .start t) (none : ∀ S rid I msg, y = .sign S rid I msg →
    s.batch rid = none) : Sure (answers F g keys) (step X s r y) (· = (.refused, s)) := by
  unfold step
  cases y <;> simp only [run] <;> first | exact (hy _ rfl).elim | rfl | (rw [none _ _ _ _ rfl]; rfl)
end Graupel.Flat.Witness
