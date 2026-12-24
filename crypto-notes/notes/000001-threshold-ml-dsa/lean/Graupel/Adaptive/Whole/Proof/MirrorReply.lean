import Graupel.Adaptive.Whole.Proof.MirrorPlan
/-! # The answers below the layer front, at fixed tables -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory Dealt Ground Stem Top Toss Tools Place At Live Content Fixed Handle Slot Try Seeds handle plain pair)
variable {E : Evaluator} (D : Data) (κ : Dealt) (P : Setting E)

def own (z : Ground) : Prog _ Low z.Ans := call (Sum.inr z)
def prf (x : PrfInput) : Prog _ Low x.Ans := call (Sum.inl (Keyed.Call.eval (pair x) x rfl))
def tools : Tools Low Gate.Record :=
  { up z := own (.top z), «seal» z := own (.seal z), toss z := own (.coin z), prf := prf
    other k x := call (Sum.inl (Keyed.Call.ask k x)), key h := call (Sum.inl (Keyed.Call.show h))
    gate := Gate.realHost (fun e => prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) fun z => own (.mask z) }
/-- The answer to a request. -/
def ans (x : Wide.Call E) (m : Memory E) (γ : Gate.Record) : x.Reply × Memory E × Gate.Record :=
  eval D.low ((plain P κ tools).serve P x (m, γ))
theorem reply_eq (F : Primitives E) (T N rel) (x : Wide.Call E) (s : Floor E) :
    reply F T N rel D κ (.inl x) s = ans D κ ⟨F, T, N, table κ⟩ x s.1 s.2 := by
  show (_, _) = _
  erw [eval_map]
  rfl

/-! ## Values -/
def Data.top (z : Top) : z.Ans engine := D.ground (.top z)
def Data.H (x : Bytes) : Out := D.top (.inl (.inl (.inl (.h x))))
def Data.seal (st : Stem) (o : Opener) : Digest × Digest × Rounded := D.ground (.seal (st, o))
def Data.key (x : PrfInput) : x.Ans := D.prf (D.K (pair x)) x
def Data.rd (z : Place) : z.Ans := D.key (.coins z.j z.string z.u z.x)
def Data.opC (j : Party) (s : Seed) (tid : Digest) : Opener := D.rd ⟨j, s, .coinOpener, ⟨tid, 0, 0⟩⟩
def Data.opW (j : Party) (s : Seed) (rid : Digest) (a : Attempt) : Opener := D.rd ⟨j, s, .wOpener, ⟨rid, a, 0⟩⟩
def Data.pad (k : Masked) (x : Context) (S : Finset Party) (i : Party) : k.Pad :=
  ∑ j, let v := if j ∈ S.erase i then D.key (.pad (min i j) (max i j) k x) else 0; if i < j then v else -v
def Data.mu (pk : PK) (msg : Bytes) : Bytes := take 64 (D.H (take 64 (D.H pk.encode) ++ msg))
def Data.passes (st : Stem) (c : Digest) (o : Opener) : Option (Digest × Rounded) :=
  if (D.seal st o).1 = c then some (D.seal st o).2 else none
def Data.value (e : Gate.Edge) : Key := D.key (.gate e.1.1 e.1.2 e.2.1 e.2.2)
def Data.kappa (d : Digest) (i : Party) (S : Finset Party) : Key :=
  ((List.finRange 128).filterMap fun j => if j ∈ S.erase i then some (D.value (Gate.edgeOf d i j)) else none).foldl xor 0
def Data.nonce (u : At E) : Pair := eval D.low (u.nonce P tools.read (κ.2 u.j))
def Data.steer (μ : Bytes) (w : Rounded) : Option Pick := eval D.low (Up.steer tools.up P.T.A μ w)
def Data.streams (coin : Digest) (nb : Fin 8) : Fin (nb + 1) → Streams := eval D.low (Up.streams tools.up coin nb)
@[simp] theorem eval_read (z : Place) : eval D.low (tools.read z) = D.rd z := rfl
@[simp] theorem eval_prf (x : PrfInput) : eval D.low (tools.prf x) = D.key x := rfl
@[simp] theorem eval_seal (z) : eval D.low (tools.seal z) = D.seal z.1 z.2 := rfl
theorem eval_ite {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prop) [Decidable c] (p q : Prog Z V α) :
    eval g (if c then p else q) = if c then eval g p else eval g q := apply_ite ..
@[simp] theorem eval_pad (k x S i) : eval D.low (tools.pad k x S i) = D.pad k x S i := by
  simp only [Tools.pad, eval_map, eval_each, eval_ite, eval_pure, Data.pad]; rfl
theorem eval_digest (pk msg) : eval D.low (digest (Up.hashing tools.up) pk msg) = D.mu pk msg := rfl
theorem eval_tests (stem L o) (γ : Gate.Record) : ∀ l : List Party, eval D.low ((plain P κ tools).tests stem L o l γ) =
    (fun k => if k ∈ l then D.passes (stem k) ((L k).getD 0) ((o k).getD 0) else none, γ)
  | [] => by simp [Wide.Code.tests]
  | k :: l => by
    have e : eval D.low ((plain P κ tools).test (stem k) ((L k).getD 0) ((o k).getD 0) γ) =
      (D.passes (stem k) ((L k).getD 0) ((o k).getD 0), γ) := rfl
    simp only [Wide.Code.tests, eval_bind, eval_map, e, eval_tests stem L o γ l]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j = k
    · subst h; simp
    · simp [h]
/-- The record of the gate after a message. -/
def _root_.Graupel.Falls.Gate.Record.send (s : Gate.Record) (d : Digest) (i : Party) (S : Finset Party) (I : Finset Attempt)
    (r : Attempt → Opener) : Gate.Record :=
  let s := { s with sent := (d, i) :: s.sent, bad := s.bad || decide ((d, i) ∈ s.sent) }
  let s := if ∃ j ∈ S.erase i, ¬ s.read (Gate.edgeOf d i j) then
      { s with star := update s.star d (update (s.star d) i (some (S, fun a => if a ∈ I then some (r a) else none))) }
    else { s with bad := s.bad || decide (∃ a ∈ I, s.freed d i a ≠ some (r a)) }
  (S.erase i).sort.foldl (fun s j => s.show (Gate.edgeOf d j i)) s
def _root_.Graupel.Falls.Gate.Record.free (s : Gate.Record) (d : Digest) (i : Party) (a : Attempt) (o : Opener) : Gate.Record :=
  { s with freed := update s.freed d (update (s.freed d) i (update (s.freed d i) a (some o))), bad := s.bad || (s.freed d i a).isSome }
/-- The message of step W1. -/
def Data.gated (d : Digest) (i : Party) (S : Finset Party) (I : Finset Attempt) (r : Attempt → Opener) : ByAttempt Opener × ByParty Key :=
  (fun a => if a ∈ I then some (xor (r a) (D.ground (.mask (d, i, D.kappa d i S, a)))) else none,
    fun j => if j ∈ S.erase i then some (D.value (Gate.edgeOf d j i)) else none)
theorem eval_send (d i S I r γ) : eval D.low (tools.gate (.send d i S I r) γ) = (D.gated d i S I r, γ.send d i S I r) := by
  have e : eval D.low (each 128 fun j => if j ∈ S.erase i then some <$> prf (.gate (Gate.edgeOf d i j).1.1 (Gate.edgeOf d i j).1.2
      (Gate.edgeOf d i j).2.1 (Gate.edgeOf d i j).2.2) else pure none) = fun j => if j ∈ S.erase i then some (D.value (Gate.edgeOf d i j)) else none := by
    simp only [eval_each, eval_ite, eval_map, eval_pure]; rfl
  simp only [tools, Gate.realHost, eval_bind]
  rw [e]
  simp only [eval_each, eval_ite, eval_map, eval_pure]
  rfl

/-! ## The answers, request by request -/
variable (m : Memory E) (γ : Gate.Record)
theorem ans_coin (j s t) : ans D κ P (.coin j s t) m γ = match handle none m.next with
    | some (_ : Handle) => if m.Free j ∧ m.slot j s = none ∧ j ∈ t.signers ∧ P.n ≤ #t.signers ∧ m.next + t.extra < caps.blocks then
        let c := (D.seal (.coin (P.tid t) j) (D.opC j s (P.tid t))).1
        (some c, { m with
          next := m.next + t.extra + 1, slot := update m.slot j (update (m.slot j) s (some ⟨t, m.next, c, none, none⟩))
          tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) }, γ)
      else (none, m, γ)
    | none => (none, m, γ) := by
  simp only [ans, Wide.Code.serve]; split <;> simp only [eval_ite, eval_map, eval_pure, *] <;> rfl
theorem ans_reveal (j s L) : ans D κ P (.reveal j s L) m γ = match m.slot j s with
    | some y => match handle none y.no with
      | some (h : Handle) => if m.Free j ∧ y.L = none ∧ ¬ m.opened h ∧ On (· ∈ y.t.signers) L ∧ L j = some y.c then
          (some (D.opC j s (P.tid y.t)), { m with
            slot := update m.slot j (update (m.slot j) s (some { y with L := some L })), listed := (y.t, L) :: m.listed
            opener := update m.opener h (some (D.opC j s (P.tid y.t))), opened := update m.opened h true }, γ)
        else (none, m, γ)
      | none => (none, m, γ)
    | none => (none, m, γ) := by
  simp only [ans, Wide.Code.serve]; split
  · split <;> simp only [eval_ite, eval_bind, eval_tests, eval_pure, *] <;> rfl
  · simp only [*]; rfl
/-- The batch that the openers o give on the list L. -/
def Data.tossed (t : Task) (L : ByParty Digest) (o : ByParty Opener) : Option (Fixed E) :=
  let r (k : Party) := D.passes (.coin (P.tid t) k) ((L k).getD 0) ((o k).getD 0)
  if ∀ k ∈ t.signers, (r k).isSome then
    let coin := D.ground (.coin (P.tid t, L, t.signers.sort.map fun k => ((r k).getD 0).1))
    some ⟨t, L, coin, List.ofFn fun b => E.eval P.T (D.streams coin t.extra b)⟩
  else none
theorem ans_toss (j s o) {t no own L} (h : m.slot j s = some ⟨t, no, own, some L, none⟩) (f : m.Free j) :
    ans D κ P (.toss j s o) m γ = (D.tossed P t L o, (D.tossed P t L o).elim m fun B =>
      { m with slot := update m.slot j (update (m.slot j) s (some ⟨t, no, own, some L, some B⟩)) }, γ) := by
  simp only [ans, Wide.Code.serve, h, if_pos f, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, Data.tossed]
  have e (k) (hk : k ∈ t.signers) : (if k ∈ t.signers then D.passes (.coin (P.tid t) k) ((L k).getD 0) ((o k).getD 0) else none) =
    D.passes (.coin (P.tid t) k) ((L k).getD 0) ((o k).getD 0) := if_pos hk
  rw [if_congr (forall₂_congr fun k hk => by rw [e k hk]) rfl rfl]
  split_ifs
  · rw [List.map_congr_left fun k hk => by rw [e k ((Finset.mem_sort _).1 hk)]]; rfl
  · rfl
theorem ans_bind (j s) : ans D κ P (.bind j s) m γ = ((), ((m.slot j s).bind (·.B)).elim m fun B =>
      if m.Free j ∧ (∀ b ∈ B.blocks, E.passes b) ∧ ∀ B', (m.bound j B').isSome → B'.rid P ≠ B.rid P then
        { m with bound := update m.bound j (update (m.bound j) B (some s)) } else m, γ) := rfl
/-- The commitment and the body of an attempt. -/
def Data.fixes (u : At E) : Digest × Rounded := let c := D.seal (.w (u.B.rid P) u.a u.j) (D.opW u.j u.s (u.B.rid P) u.a)
  (c.1, c.2.2 + round14 (Common.image P.T.A (D.nonce κ P u) + D.pad .w ⟨u.B.rid P, u.a, 0⟩ u.B.t.signers u.j))
theorem ans_fix (j B) (a : Attempt) {s y b} {h : Handle} (h1 : m.bound j B = some s) (h2 : m.slot j s = some y) (h3 : B.blocks[a.val / 7]? = some b)
    (h4 : handle (some a.position) (y.no + a / 7) = some h) (f : m.Free j) (n : (m.tries j B a).fixed = none) :
    ans D κ P (.fix j B a) m γ = (some (D.fixes κ P ⟨j, s, B, a, b⟩),
      m.put j B a { m.tries j B a with fixed := some (b, (D.fixes κ P ⟨j, s, B, a, b⟩).1) }, γ) := by
  simp only [ans, Wide.Code.serve, h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_pos (And.intro f n), eval_map]
  simp only [plain, eval_bind, eval_pure]; erw [eval_pad D .w]; rfl
theorem ans_ask (j B x I msg) (g : m.Free j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧
      On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2) :
    ans D κ P (.ask j B x I msg) m γ = (some (D.mu P.T.pk msg), { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then
        { m.tries j B a with asked := some (⟨B, x, I, D.mu P.T.pk msg⟩, msg) } else m.tries j B a) }, γ) := by
  simp only [ans, Wide.Code.serve, if_pos g, eval_map]; rfl
/-- The test of the rules for fixing w. -/
def Settles (W : Content E) (a : Attempt) : Prop := let H := W.t.signers \ m.book.marked
  a ∈ W.I ∧ m.settled W.toFixed a = none ∧ H.Nonempty ∧ (∀ k ∈ H, (m.tries k W.toFixed a).asked.map (·.1) = some W) ∧
    (∀ i ∈ m.falling, m.Bare i) ∧ m.count < caps.tries
theorem ans_settle (W a) : ans D κ P (.settle W a) m γ = ((), if Settles m W a then { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ m.book.marked))), count := m.count + 1
      book := m.book.all (Wide.Input.name P) Wide.Input.set (.w W.toFixed a), mus := W.μ :: m.mus } else m, γ) := by
  by_cases h : Settles m W a
  · rw [if_pos h]; simp only [ans, Wide.Code.serve]; erw [if_pos h, eval_map]; rfl
  · rw [if_neg h]; simp only [ans, Wide.Code.serve]; erw [if_neg h]; rfl
theorem ans_bare (j s) : ans D κ P (.bare j s) m γ = match (do let y ← m.slot j s; let h ← handle none y.no; pure (y, h)) with
    | some (y, (h : Handle)) => if m.falling = some j ∧ ¬ m.opened h then ((), { m with
        opener := update m.opener h (some (D.opC j s (P.tid y.t))), opened := update m.opened h true }, γ) else ((), m, γ)
    | none => ((), m, γ) := by
  simp only [ans, Wide.Code.serve]; split <;> simp only [eval_ite, eval_map, eval_pure, *] <;> rfl
theorem ans_unseal (j B a) : ans D κ P (.unseal j B a) m γ = match m.at' j B a with
    | some (u, h, _) => let H := (m.settled B a).getD ∅
      if ¬ m.opened h ∧ (j ∈ H ∨ m.falling = some j) then let o := (m.opener h).getD (D.opW u.j u.s (u.B.rid P) u.a)
        ((), { m with
          opener := update m.opener h (some o), opened := update m.opened h true
          book := if j ∈ H then m.book else (B.t.signers.erase j).sort.foldl
            (fun b k => b.edge (Wide.Input.name P) Wide.Input.set (.w, ⟨B.rid P, a, 0⟩) (min j k) (max j k)) m.book },
          (m.tries j B a).asked.elim γ fun w => γ.free (w.1.view P) j a o)
      else ((), m, γ)
    | none => ((), m, γ) := by
  simp only [ans, Wide.Code.serve]; split
  · rename_i u h c e
    simp only [eval_ite, eval_bind, eval_pure, e]
    split_ifs <;> first | rfl | (cases m.opener h <;> cases (m.tries j B a).asked <;> rfl)
  · rename_i e; simp only [e]; rfl
theorem ans_emit (j W) {s} (h : m.bound j W.toFixed = some s) (g : m.Free j ∧ W.I.Nonempty ∧
      ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent) :
    ans D κ P (.emit j W) m γ = let r a := if a ∈ W.I then D.opW j s (W.rid P) a else 0
      (some (D.gated (W.view P) j W.t.signers W.I r), { m with tries := update m.tries j (update (m.tries j) W.toFixed fun a =>
        if a ∈ W.I then { m.tries j W.toFixed a with sent := true } else m.tries j W.toFixed a) },
        γ.send (W.view P) j W.t.signers W.I r) := by
  simp only [ans, Wide.Code.serve, h, if_pos g, eval_map]
  simp only [plain, eval_bind]
  erw [eval_send, eval_each]
  simp only [eval_ite]; rfl
/-- What step W2 gives for one attempt, where r is the party's own opener. -/
def Data.steered (j : Party) (W : Content E) (a : Attempt) (o : Seeds) (r : Opener) : Option (Option Pick) :=
  let t (k : Party) := D.passes (.w (W.rid P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0)
  if (∀ k ∈ W.t.signers, (t k).isSome) ∧ o a j = some r then
    some (D.steer P W.μ ((W.x a).1 - ∑ k ∈ W.t.signers, ((t k).getD 0).2)) else none
theorem ans_steer (j a o) {u h own msg} {W : Content E} (h1 : m.at' j W.toFixed a = some (u, h, own))
    (h2 : (m.tries j W.toFixed a).asked = some (W, msg)) (g : m.Free j ∧ (m.tries j W.toFixed a).sent ∧ (m.tries j W.toFixed a).steered = none)
    (c : (W.x a).2 j = some own) {r} (hr : (m.opener h).getD (D.opW u.j u.s (u.B.rid P) u.a) = r) :
    ∃ m', (m' = m ∨ m' = { m with opener := update m.opener h (some r) }) ∧ ans D κ P (.steer j W.toFixed a o) m γ =
      (D.steered P j W a o r, (D.steered P j W a o r).elim m' fun p => m'.put j W.toFixed a { m.tries j W.toFixed a with steered := some (o, p) }, γ) := by
  have e (k) (hk : k ∈ W.t.signers) : (if k ∈ W.t.signers then D.passes (.w (W.rid P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0) else none) =
    D.passes (.w (W.rid P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0) := if_pos hk
  simp only [ans, Wide.Code.serve, h1, h2, if_pos g, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, Data.steered, eval_map, c,
    and_true]
  rw [if_congr (forall₂_congr fun k hk => by rw [e k hk]) rfl rfl]
  have o' : eval D.low ((m.opener h).elim ((plain P κ tools).unseal h u γ) fun r => pure (r, γ)) = (r, γ) := by
    rw [← hr]; cases m.opener h <;> rfl
  by_cases t : ∀ k ∈ W.t.signers, (D.passes (.w (W.rid P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0)).isSome
  · refine ⟨_, .inr rfl, ?_⟩
    rw [if_pos t, o']
    by_cases q : o a j = some r
    · rw [if_pos q, if_pos ⟨t, q⟩, sum_congr rfl fun k hk => by rw [e k hk]]; rfl
    · rw [if_neg q, if_neg fun z => q z.2]; rfl
  · exact ⟨_, .inl rfl, by rw [if_neg t, if_neg fun z => t z.1]; rfl⟩
/-- The messages of steps W2 and W3. -/
def Data.told (y : Live E) : ValueShare :=
  eval D.low (y.value P tools.read (κ.2 y.j)) + D.pad .value ((y.onValue P).context P) y.W.t.signers y.j
def Data.closed (y : Live E) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : LockShare × ResponseShare :=
  (Wide.cut y.B.t.signers (eval D.low (y.lock P tools.read tools.up (κ.2 y.j) v' l') + D.pad .lock ((y.onLock P v' l').context P) y.W.t.signers y.j),
    eval D.low (y.response P tools.read tools.up (κ.2 y.j) v' l') + D.pad .response ((y.onResponse P v').context P) y.W.t.signers y.j)
theorem ans_tell (j B a) {y} (h : m.live j B a = some y) (g : m.Free j ∧ ¬ (m.tries j B a).told) :
    ans D κ P (.tell j B a) m γ = (some (D.told κ P y), { m.put j B a { m.tries j B a with told := true } with
      book := m.book.send (Wide.Input.name P) Wide.Input.set (y.onValue P) j }, γ) := by
  simp only [ans, Wide.Code.serve, h, if_pos g, eval_map]
  simp only [plain, eval_bind, eval_map]; erw [eval_pad D .value]; rfl
/-- The memory after a lock was given. -/
def note (B : Fixed E) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) : Memory E := (plain P κ tools).note m B a H μ l'
theorem ans_close (j B a v') {y l'} (h : m.live j B a = some y) (hl : v' a = some l')
    (g : m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none) :
    ans D κ P (.close j B a v') m γ = let x := y.onLock P v' l'
      let b := (m.book.send (Wide.Input.name P) Wide.Input.set (y.onResponse P v') j).send (Wide.Input.name P) Wide.Input.set x j
      let m' := { m.put j B a { m.tries j B a with closed := some (v', l') } with book := b }
      (some (D.closed κ P y v' l'), if b.Last Wide.Input.set x j then note κ P m' B a (b.honest Wide.Input.set x) y.W.μ l' else m', γ) := by
  simp only [ans, Wide.Code.serve, h, hl, if_pos g, eval_map]
  simp only [plain, eval_bind, eval_pure]; erw [eval_pad D .lock, eval_pad D .response]; rfl
theorem ans_mark (i) (g : m.Free i ∧ #m.book.marked + 1 < P.n) :
    ans D κ P (.mark i) m γ = (some (κ.2 i), { m with book := m.book.mark i, falling := some i }, γ) := by
  simp only [ans, Wide.Code.serve, if_pos g, eval_map]; rfl
theorem ans_sync (j B a k) : ans D κ P (.sync j B a k) m γ = match m.falling, m.input P j B a k with
    | some i, some x => let H := m.book.honest Wide.Input.set x
      if x ∈ m.book.seen ∧ i ∈ H ∧ (H.erase i).Nonempty ∧ (k = .lock → ∀ z ∈ m.input P j B a .response, i ∉ m.book.honest Wide.Input.set z) then
        let m' := { m with book := m.book.drop Wide.Input.set x i }
        ((), match x with
          | .lock W _ v' .. => if i ∉ m.book.sent x ∧ m.book.Last Wide.Input.set x i then
              note κ P m' B a (H.erase i) W.μ ((v' a).getD 0) else m'
          | _ => m', γ)
      else ((), m, γ)
    | _, _ => ((), m, γ) := by
  simp only [ans, Wide.Code.serve]; split
  · simp only [eval_ite, eval_map, eval_pure, *]; rfl
  · split <;> first | rfl | simp_all
theorem ans_finish {i} (h : m.falling = some i) (g : m.Bare i ∧ ∀ x ∈ m.book.seen, i ∉ m.book.honest Wide.Input.set x)
    (k : ∀ p, ∀ y ∈ m.keys p, y = D.K p) : ans D κ P .finish m γ = let K j := D.K (min i j, max i j)
      (some K, { m with falling := none, keys := fun p =>
        if p.1 = i ∧ i ≤ p.2 then some (K p.2) else if p.2 = i ∧ p.1 ≤ i then some (K p.1) else m.keys p }, γ) := by
  have e (j) : eval D.low ((m.keys (min i j, max i j)).elim ((plain P κ tools).key (min i j, max i j)) pure) = D.K (min i j, max i j) := by
    cases q : m.keys (min i j, max i j)
    · rfl
    · exact k _ _ q
  simp only [ans, Wide.Code.serve, h, if_pos g, eval_map, eval_each, e]
end Graupel.Falls.Mirror
