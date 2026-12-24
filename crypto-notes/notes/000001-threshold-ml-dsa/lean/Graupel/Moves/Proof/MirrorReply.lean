import Graupel.Moves.Proof.MemoryGood
import Graupel.Moves.Proof.MirrorPlan
/-! # Across resharing: the answers below the layer front, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (eval_ite)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory Stem Top Place At Live Content Fixed Handle Slot Try Seeds Job Edge Pads handle part)
variable {E : Evaluator} {L : Line} {kem : Kem}

/-! ## Values -/
namespace Data
variable (D : Data L kem) (P : Setting E)
def H (x : Bytes) : Out := D.top (.inl (.inl (.inl (.h x))))
def «seal» (st : Stem) (o : Opener) : Digest × Digest × Rounded := D.tab (.seal (st, o))
def rd (z : Place L) : z.Ans := D.tab (.place z)
def opC (c : L.Place) (j : Party) (s : Seed) (tid : Digest) : Opener := D.rd ⟨c, j, s, .coinOpener, ⟨tid, 0, 0⟩⟩
def opW (c : L.Place) (j : Party) (s : Seed) (rid : Digest) (a : Attempt) : Opener := D.rd ⟨c, j, s, .wOpener, ⟨rid, a, 0⟩⟩
def mu (pk : PK) (msg : Bytes) : Bytes := take 64 (D.H (take 64 (D.H pk.encode) ++ msg))
def passes (st : Stem) (c : Digest) (o : Opener) : Option (Digest × Rounded) := if (D.seal st o).1 = c then some (D.seal st o).2 else none
def nonce (u : At E L) (f : RQ) : Pair := eval D.ground (u.nonce P look f)
def steer (μ : Bytes) (w : Rounded) : Option Pick := eval D.ground (Up.steer (up (L := L)) P.T.A μ w)
def streams (coin : Digest) (nb : Fin 8) : Fin (nb + 1) → Streams := eval D.ground (Up.streams (up (L := L)) coin nb)
def weights (rid : Digest) (x : ByParty Digest) : Weights := fun l k => (D.oracles (.inr (rid, x)) l k).val - 128
/-- The present value of a pad and of a gate value below. -/
def edge (b : Base L) (c : L.Place) (z : Edge) : Pads := (b.pads (c, z)).getD (D.tab (.pad c z))
def value (b : Base L) (e : Gate.Edge) : Key := (b.values e).getD (D.ground (.inl (.inl e)))
/-- The present value below at an input of the PRF in committee c. -/
def below (b : Base L) (c : L.Place) : (x : PrfInput) → x.Ans
  | .pad i j k x => part k (D.edge b c ((k, x), i, j))
  | .gate i j d t => D.value b ((i, j), d, t)
  | .coins i s u x => D.rd ⟨c, i, s, u, x⟩
end Data
/-- The values that a party reads under its key with each other party. -/
abbrev Keyed := Party → (x : PrfInput) → x.Ans
def Keyed.pad (K : Keyed) (k : Masked) (x : Context) (S : Finset Party) (i : Party) : k.Pad :=
  ∑ j, let v := if j ∈ S.erase i then K j (.pad (min i j) (max i j) k x) else 0; if i < j then v else -v
/-- The pads of i at one name, and its gate values on one view, are those of K. -/
def Data.Pads (D : Data L kem) (b : Base L) (K : Keyed) (c : L.Place) (k : Masked) (x : Context) (S : Finset Party) (i : Party) : Prop :=
  ∀ j ∈ S.erase i, D.below b c (.pad (min i j) (max i j) k x) = K j (.pad (min i j) (max i j) k x)
def Data.Gates (D : Data L kem) (b : Base L) (K : Keyed) (d : Digest) (S : Finset Party) (i : Party) : Prop :=
  ∀ j ∈ S.erase i, ∀ t ∈ [i, j], D.value b ((min i j, max i j), d, t) = K j (.gate (min i j) (max i j) d t)
variable (D : Data L kem) (P : Setting E) (κ : Up.Keys engine)
@[simp] theorem eval_look (z : Place L) : eval D.ground (look z) = D.rd z := rfl
theorem eval_pad (b : Base L) {K : Keyed} (x : Wide.Input E L) {i} (u : i ∈ x.set) (h : D.Pads b K x.batch.t.c x.masked (x.context P) x.set i) :
    part x.masked (eval D.ground (b.pads.pad P x i)) = K.pad x.masked (x.context P) x.set i := by
  have e (k) (z) : eval D.ground (b.pads.read (Q := Latch) (R := Latch.Ans) k z) = D.edge b k z := by
    unfold Wide.Given.read Data.edge; cases b.pads (k, z) <;> rfl
  simp only [Wide.Given.pad, Up.among, eval_map, eval_each, eval_ite, eval_pure, e, Keyed.pad, u, true_and]
  have lin (k : Masked) (f : Party → Pads) : part k (∑ j, f j) = ∑ j, part k (f j) := by
    cases k <;> simp only [Wide.part, Prod.fst_sum, Prod.snd_sum]
  rw [lin]
  refine sum_congr rfl fun j _ => ?_
  by_cases c : j ∈ x.set.erase i
  · rw [if_pos c, if_pos c, ← h j c]; unfold Up.signed
    split_ifs <;> cases x <;> rfl
  · rw [if_neg c, if_neg c]; unfold Up.signed
    split_ifs <;> cases x <;> rfl
theorem eval_tests (stem l o) (b : Base L) : ∀ ks : List Party, eval D.ground ((flat P κ).tests stem l o ks b) =
    (fun k => if k ∈ ks then D.passes (stem k) ((l k).getD 0) ((o k).getD 0) else none, b)
  | [] => by simp [Wide.Code.tests]
  | k :: ks => by
    have e : eval D.ground ((flat P κ).test (stem k) ((l k).getD 0) ((o k).getD 0) b) =
      (D.passes (stem k) ((l k).getD 0) ((o k).getD 0), b) := rfl
    simp only [Wide.Code.tests, eval_bind, eval_map, e, eval_tests stem l o b ks]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j = k
    · subst h; simp
    · simp [h]
/-- The message of step W1. -/
def Data.gated (K : Keyed) (d : Digest) (i : Party) (S : Finset Party) (I : Finset Attempt) (r : Attempt → Opener) :
    ByAttempt Opener × ByParty Key :=
  let κ := ((List.finRange 128).filterMap fun j => if j ∈ S.erase i then some (K j (.gate (min i j) (max i j) d i)) else none).foldl xor 0
  (fun a => if a ∈ I then some (xor (r a) (D.ground (.inl (.inr (d, i, κ, a))))) else none,
    fun j => if j ∈ S.erase i then some (K j (.gate (min i j) (max i j) d j)) else none)
theorem eval_send (d i S I r) (b : Base L) : eval D.ground (gate (.send d i S I r) b) =
    (D.gated (fun _ => D.below b 0) d i S I r, { b with gate := b.gate.send d i S I r }) := by
  have v (e) : eval D.ground ((b.values e).elim (call (R := Ground.Ans (L := L)) (Sum.inl (Sum.inl e))) pure) = D.value b e := by
    unfold Data.value; cases b.values e <;> rfl
  have e (f : Party → Gate.Edge) : eval D.ground (each 128 fun j => if j ∈ S.erase i then some <$> (b.values (f j)).elim
      (call (R := Ground.Ans (L := L)) (Sum.inl (Sum.inl (f j)))) pure else pure none) =
      fun j => if j ∈ S.erase i then some (D.value b (f j)) else none := by simp only [eval_each, eval_ite, eval_map, eval_pure, v]
  simp only [gate, Gate.realHost, eval_bind, eval_map]
  rw [e, e]
  simp only [eval_each, eval_ite, eval_map, eval_pure]
  refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
  simp only [Data.gated, Data.below, Gate.edgeOf, min_comm j, max_comm j]
theorem gated_eq {b : Base L} {K : Keyed} {d S i} (h : D.Gates b K d S i) (I r) :
    D.gated (fun _ => D.below b 0) d i S I r = D.gated K d i S I r := by
  have e (t : Party → Party) (u : ∀ j, t j ∈ [i, j]) : (fun j => if j ∈ S.erase i then some (D.below b 0 (.gate (min i j) (max i j) d (t j))) else none) =
      fun j => if j ∈ S.erase i then some (K j (.gate (min i j) (max i j) d (t j))) else none := funext fun j => by
    split_ifs with c; exacts [congrArg some (h j c _ (u j)), rfl]
  unfold Data.gated
  rw [e (fun _ => i) (by simp), e (fun j => j) (by simp)]
/-- The batch that the openers o give on the list l. -/
def Data.tossed (t : Job L) (l : ByParty Digest) (o : ByParty Opener) : Option (Fixed E L) :=
  let r (k : Party) := D.passes (.coin (P.tid t) k) ((l k).getD 0) ((o k).getD 0)
  if ∀ k ∈ t.signers, (r k).isSome then
    let coin := D.tab (.coin (P.tid t, l, t.signers.sort.map fun k => ((r k).getD 0).1))
    some ⟨t, l, coin, List.ofFn fun b => E.eval P.T (D.streams coin t.extra b)⟩
  else none
/-- The commitment and the body of an attempt, for the share f. -/
def Data.fixes (K : Keyed) (f : RQ) (u : At E L) : Digest × Rounded :=
  let c := D.seal (.w (u.B.rid P) u.a u.j) (D.opW u.B.t.c u.j u.s (u.B.rid P) u.a)
  (c.1, c.2.2 + round14 (Common.image P.T.A (D.nonce P u f) + K.pad .w ⟨u.B.rid P, u.a, 0⟩ u.B.t.signers u.j))
/-- What step W2 gives for one attempt, where r is the party's own opener. -/
def Data.steered (j : Party) (W : Content E L) (a : Attempt) (o : Seeds) (r : Opener) : Option (Option Pick) :=
  let t (k : Party) := D.passes (.w (W.rid P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0)
  if (∀ k ∈ W.t.signers, (t k).isSome) ∧ o a j = some r then
    some (D.steer P W.μ ((W.x a).1 - ∑ k ∈ W.t.signers, ((t k).getD 0).2)) else none
/-- The messages of steps W2 and W3. -/
def Data.told (K : Keyed) (f : RQ) (y : Live E L) : ValueShare :=
  eval D.ground (y.value P look f) + K.pad .value ((y.onValue P).context P) y.W.t.signers y.j
def Data.closed (K : Keyed) (f : RQ) (y : Live E L) (v' : ByAttempt (Fin P4)) (l' : Fin P4) : LockShare × ResponseShare :=
  (Wide.cut y.B.t.signers (eval D.ground (y.lock P look up f v' l') + K.pad .lock ((y.onLock P v' l').context P) y.W.t.signers y.j),
    eval D.ground (y.response P look up f v' l') + K.pad .response ((y.onResponse P v').context P) y.W.t.signers y.j)
/-- The test of the rules for fixing w. -/
def Settles (m : Memory E L) (W : Content E L) (a : Attempt) : Prop := let H := W.t.signers \ (m.book W.t.c).marked
  a ∈ W.I ∧ m.settled W.toFixed a = none ∧ H.Nonempty ∧ (∀ k ∈ H, (m.tries k W.toFixed a).asked.map (·.1) = some W) ∧
    (∀ i ∈ m.falling, m.Bare i) ∧ m.count < caps.tries

/-! ## The answers, request by request -/
namespace World
variable (G : World E L kem) (m : Memory E L) (b : Base L)
theorem ans_ora (z : Oracle) : G.ask m b (.ora z) = (G.D.oracle z, m, b) := by cases z <;> rfl
theorem ans_coin (j s t) : G.ask m b (.coin j s t) = match handle none m.next with
    | some (_ : Handle) => if m.Free t.c j ∧ m.held (t.c, j) = some t.name ∧ m.slot j s = none ∧ j ∈ t.signers ∧ L.t t.c ≤ #t.signers ∧
          m.next + t.extra < caps.blocks then
        let c := (G.D.seal (.coin (G.P.tid t) j) (G.D.opC t.c j s (G.P.tid t))).1
        (some c, { m with
          next := m.next + t.extra + 1, slot := update m.slot j (update (m.slot j) s (some ⟨t, m.next, c, none, none⟩))
          tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ G.P.tid t' = G.P.tid t) }, b)
      else (none, m, b)
    | none => (none, m, b) := by
  simp only [ask, Wide.Code.serve]; split <;> simp only [eval_ite, eval_map, eval_pure, *] <;> rfl
theorem ans_reveal (j s l) : G.ask m b (.reveal j s l) = match m.slot j s with
    | some y => match handle none y.no with
      | some (h : Handle) => if m.Free y.t.c j ∧ y.l = none ∧ ¬ m.opened h ∧ On (· ∈ y.t.signers) l ∧ l j = some y.c then
          (some (G.D.opC y.t.c j s (G.P.tid y.t)), { m with
            slot := update m.slot j (update (m.slot j) s (some { y with l := some l })), listed := (y.t, l) :: m.listed
            opener := update m.opener h (some (G.D.opC y.t.c j s (G.P.tid y.t))), opened := update m.opened h true }, b)
        else (none, m, b)
      | none => (none, m, b)
    | none => (none, m, b) := by
  simp only [ask, Wide.Code.serve]; split
  · split <;> simp only [eval_ite, eval_bind, eval_tests, eval_pure, *] <;> rfl
  · simp only [*]; rfl
theorem ans_toss (j s o) {t no own l} (h : m.slot j s = some ⟨t, no, own, some l, none⟩) (f : m.Free t.c j) :
    G.ask m b (.toss j s o) = (G.D.tossed G.P t l o, (G.D.tossed G.P t l o).elim m fun B =>
      { m with slot := update m.slot j (update (m.slot j) s (some ⟨t, no, own, some l, some B⟩)) }, b) := by
  simp only [ask, Wide.Code.serve, h, if_pos f, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, Data.tossed]
  have e (k) (hk : k ∈ t.signers) : (if k ∈ t.signers then G.D.passes (.coin (G.P.tid t) k) ((l k).getD 0) ((o k).getD 0) else none) =
    G.D.passes (.coin (G.P.tid t) k) ((l k).getD 0) ((o k).getD 0) := if_pos hk
  rw [if_congr (forall₂_congr fun k hk => by rw [e k hk]) rfl rfl]
  split_ifs
  · rw [List.map_congr_left fun k hk => by rw [e k ((Finset.mem_sort _).1 hk)]]; rfl
  · rfl
theorem ans_bind (j s) : G.ask m b (.bind j s) = ((), ((m.slot j s).bind (·.B)).elim m fun B =>
      if m.Free B.t.c j ∧ (∀ b ∈ B.blocks, E.passes b) ∧ ∀ B', (m.bound j B').isSome → B'.rid G.P ≠ B.rid G.P then
        { m with
          bound := update m.bound j (update (m.bound j) B (some s))
          bad := m.bad || decide (∃ k B', (m.bound k B').isSome ∧ B' ≠ B ∧ B'.rid G.P = B.rid G.P) } else m, b) := rfl
theorem ans_fix (j B) (a : Attempt) {s y c} {h : Handle} {K : Keyed} (h1 : m.bound j B = some s) (h2 : m.slot j s = some y)
    (h3 : B.blocks[a.val / 7]? = some c) (h4 : handle (some a.position) (y.no + a / 7) = some h) (f : m.Free B.t.c j)
    (n : (m.tries j B a).fixed = none) (u : j ∈ B.t.signers) (p : G.D.Pads b K B.t.c .w ⟨B.rid G.P, a, 0⟩ B.t.signers j) :
    G.ask m b (.fix j B a) = let r := G.D.fixes G.P K (b.s.share (B.t.c, j)) ⟨j, s, B, a, c⟩
      (some r, m.put j B a { m.tries j B a with fixed := some (c, r.1) }, b) := by
  simp only [ask, Wide.Code.serve, h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_pos (And.intro f n), eval_map]
  simp only [flat, eval_bind, eval_pure, Data.fixes]
  erw [← eval_pad G.D G.P b (.w B a) u p]; rfl
theorem ans_ask (j B x I msg) (g : m.Free B.t.c j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧
      On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2) :
    G.ask m b (.ask j B x I msg) = (some (G.D.mu G.P.T.pk msg), { m with tries := update m.tries j (update (m.tries j) B fun a => if a ∈ I then
        { m.tries j B a with asked := some (⟨B, x, I, G.D.mu G.P.T.pk msg⟩, msg) } else m.tries j B a) }, b) := by
  simp only [ask, Wide.Code.serve, if_pos g, eval_map]; rfl
theorem ans_settle (W a) : G.ask m b (.settle W a) = ((), if Settles m W a then { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ (m.book W.t.c).marked)))
      count := m.count + 1, book := m.booked W.t.c (·.all (Wide.Input.name G.P) Wide.Input.set (.w W.toFixed a))
      mus := W.μ :: m.mus } else m, b) := by
  by_cases h : Settles m W a
  · rw [if_pos h]; simp only [ask, Wide.Code.serve]; erw [if_pos h, eval_map]; rfl
  · rw [if_neg h]; simp only [ask, Wide.Code.serve]; erw [if_neg h]; rfl
theorem ans_bare (j s) : G.ask m b (.bare j s) = match (do let y ← m.slot j s; let h ← handle none y.no; pure (y, h)) with
    | some (y, (h : Handle)) => if m.falling = some (y.t.c, j) ∧ ¬ m.opened h then ((), { m with
        opener := update m.opener h (some (G.D.opC y.t.c j s (G.P.tid y.t))), opened := update m.opened h true }, b) else ((), m, b)
    | none => ((), m, b) := by
  simp only [ask, Wide.Code.serve]; split <;> simp only [eval_ite, eval_map, eval_pure, *] <;> rfl
theorem ans_unseal (j B a) : G.ask m b (.unseal j B a) = match m.at' j B a with
    | some (u, h, _) => let H := (m.settled B a).getD ∅
      if ¬ m.opened h ∧ (j ∈ H ∨ m.falling = some (B.t.c, j)) then let o := (m.opener h).getD (G.D.opW u.B.t.c u.j u.s (u.B.rid G.P) u.a)
        ((), { m with
          opener := update m.opener h (some o), opened := update m.opened h true
          book := if j ∈ H then m.book else m.reads G.P j B a },
          (m.tries j B a).asked.elim b fun w => { b with gate := b.gate.free (w.1.view G.P) j a o })
      else ((), m, b)
    | none => ((), m, b) := by
  simp only [ask, Wide.Code.serve]; split
  · rename_i u h c e
    simp only [eval_ite, eval_bind, eval_pure, e]
    split_ifs <;> first | rfl | (cases m.opener h <;> cases (m.tries j B a).asked <;> rfl)
  · rename_i e; simp only [e]; rfl
theorem ans_emit (j W) {s} (h : m.bound j W.toFixed = some s) (g : m.Free W.t.c j ∧ W.I.Nonempty ∧
      ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent) :
    G.ask m b (.emit j W) = let r a := if a ∈ W.I then G.D.opW W.t.c j s (W.rid G.P) a else 0
      (some (G.D.gated (fun _ => G.D.below b 0) (W.view G.P) j W.t.signers W.I r), { m with
        tries := update m.tries j (update (m.tries j) W.toFixed fun a =>
          if a ∈ W.I then { m.tries j W.toFixed a with sent := true } else m.tries j W.toFixed a) },
        { b with gate := b.gate.send (W.view G.P) j W.t.signers W.I r }) := by
  simp only [ask, Wide.Code.serve, h, if_pos g, eval_map]
  simp only [flat, eval_bind]
  erw [eval_send, eval_each]
  simp only [eval_ite]; rfl
theorem ans_steer (j a o) {u h own msg} {W : Content E L} (h1 : m.at' j W.toFixed a = some (u, h, own))
    (h2 : (m.tries j W.toFixed a).asked = some (W, msg))
    (g : m.Free W.t.c j ∧ (m.tries j W.toFixed a).sent ∧ (m.tries j W.toFixed a).steered = none)
    (c : (W.x a).2 j = some own) {r} (hr : (m.opener h).getD (G.D.opW u.B.t.c u.j u.s (u.B.rid G.P) u.a) = r) :
    ∃ m', (m' = m ∨ m' = { m with opener := update m.opener h (some r) }) ∧ G.ask m b (.steer j W.toFixed a o) =
      (G.D.steered G.P j W a o r, (G.D.steered G.P j W a o r).elim m' fun p =>
        m'.put j W.toFixed a { m.tries j W.toFixed a with steered := some (o, p) }, b) := by
  have e (k) (hk : k ∈ W.t.signers) : (if k ∈ W.t.signers then G.D.passes (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0) else none) =
    G.D.passes (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0) := if_pos hk
  simp only [ask, Wide.Code.serve, h1, h2, if_pos g, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, Data.steered, eval_map, c,
    and_true]
  rw [if_congr (forall₂_congr fun k hk => by rw [e k hk]) rfl rfl]
  have o' : eval G.D.ground ((m.opener h).elim ((flat G.P G.κ).unseal h u b) fun r => pure (r, b)) = (r, b) := by
    rw [← hr]; cases m.opener h <;> rfl
  by_cases t : ∀ k ∈ W.t.signers, (G.D.passes (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) ((o a k).getD 0)).isSome
  · refine ⟨_, .inr rfl, ?_⟩
    rw [if_pos t, o']
    by_cases q : o a j = some r
    · rw [if_pos q, if_pos ⟨t, q⟩, sum_congr rfl fun k hk => by rw [e k hk]]; rfl
    · rw [if_neg q, if_neg fun z => q z.2]; rfl
  · exact ⟨_, .inl rfl, by rw [if_neg t, if_neg fun z => t z.1]; rfl⟩
theorem ans_tell (j B a) {y} {K : Keyed} (h : m.live j B a = some y) (g : m.Free B.t.c j ∧ ¬ (m.tries j B a).told) (u : y.j ∈ y.W.t.signers)
    (p : G.D.Pads b K y.W.t.c .value ((y.onValue G.P).context G.P) y.W.t.signers y.j) :
    G.ask m b (.tell j B a) = (some (G.D.told G.P K (b.s.share (y.B.t.c, y.j)) y), { m.put j B a { m.tries j B a with told := true } with
      book := m.booked B.t.c (·.send (Wide.Input.name G.P) Wide.Input.set (y.onValue G.P) j) }, b) := by
  simp only [ask, Wide.Code.serve, h, if_pos g, eval_map]
  simp only [flat, eval_bind, eval_map, Data.told]; erw [← eval_pad G.D G.P b (y.onValue G.P) u p]; rfl
/-- The memory after a lock was given. -/
def note (B : Fixed E L) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) : Memory E L := (flat G.P G.κ).note m B a H μ l'
theorem ans_close (j B a v') {y l'} {K : Keyed} (h : m.live j B a = some y) (hl : v' a = some l')
    (g : m.Free B.t.c j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none) (u : y.j ∈ y.W.t.signers)
    (p : G.D.Pads b K y.W.t.c .response ((y.onResponse G.P v').context G.P) y.W.t.signers y.j)
    (p' : G.D.Pads b K y.W.t.c .lock ((y.onLock G.P v' l').context G.P) y.W.t.signers y.j) :
    G.ask m b (.close j B a v') = let x := y.onLock G.P v' l'
      let k := ((m.book B.t.c).send (Wide.Input.name G.P) Wide.Input.set (y.onResponse G.P v') j).send (Wide.Input.name G.P) Wide.Input.set x j
      let m' := { m.put j B a { m.tries j B a with closed := some (v', l') } with book := update m.book B.t.c k }
      (some (G.D.closed G.P K (b.s.share (y.B.t.c, y.j)) y v' l'),
        if k.Last Wide.Input.set x j then G.note m' B a (k.honest Wide.Input.set x) y.W.μ l' else m', b) := by
  simp only [ask, Wide.Code.serve, h, hl, if_pos g, eval_map]
  simp only [flat, eval_bind, eval_pure, Data.closed]
  erw [← eval_pad G.D G.P b (y.onLock G.P v' l') u p', ← eval_pad G.D G.P b (y.onResponse G.P v') u p]; rfl
theorem ans_mark (i : Seat L) (g : m.Free i.1 i.2 ∧ #(m.book i.1).marked + 1 < L.t i.1) :
    G.ask m b (.mark i) = (some (b.s.share i), { m with book := m.booked i.1 (·.mark i.2), falling := some i }, { b with r := b.r.fall i }) := by
  simp only [ask, Wide.Code.serve, if_pos g, eval_map]; rfl
theorem ans_sync (j B a k) : G.ask m b (.sync j B a k) = match m.falling, m.input G.P j B a k with
    | some (r, i), some x => let H := (m.book r).honest Wide.Input.set x
      if r = B.t.c ∧ x ∈ (m.book r).seen ∧ i ∈ H ∧ (H.erase i).Nonempty ∧
          (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ (m.book r).honest Wide.Input.set z) then
        let m' := { m with book := m.booked r (·.drop Wide.Input.set x i) }
        ((), match x with
          | .lock W _ v' .. => if i ∉ (m.book r).sent x ∧ (m.book r).Last Wide.Input.set x i then
              G.note m' B a (H.erase i) W.μ ((v' a).getD 0) else m'
          | _ => m', b)
      else ((), m, b)
    | _, _ => ((), m, b) := by
  simp only [ask, Wide.Code.serve]; split
  · simp only [eval_ite, eval_map, eval_pure, *]; rfl
  · split <;> first | rfl | simp_all
theorem ans_finish : G.ask m b .finish = ((), if ∀ i ∈ m.falling, m.Bare i ∧ ∀ x ∈ (m.book i.1).seen, i.2 ∉ (m.book i.1).honest Wide.Input.set x
    then { m with falling := none } else m, b) := rfl
theorem ask_step (x : Wide.Call E L) : Wide.Step G.P m (G.ask m b x).2.1 := by
  have all {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {q : α → Prop} {p : Prog Z V α} (h : Leaves q p) : q (eval g p) := by
    induction p with
    | ret a => exact h
    | draw d k ih => exact ih _ (h _)
    | ask z k ih => exact ih _ (h _)
  exact all _ (Wide.serve_step G.P _ x m b)
end World
/-- The values below fit themselves. -/
theorem Data.pads_self (b : Base L) (c k x S i) : D.Pads b (fun _ => D.below b c) c k x S i := fun _ _ => rfl
end Graupel.Reshare.Moves.Mirror
