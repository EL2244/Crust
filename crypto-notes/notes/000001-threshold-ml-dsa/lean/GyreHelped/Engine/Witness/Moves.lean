import Common.Laws
import GyreHelped.Engine.Statement.Claims
/-! # What the engine's game takes, counts as signed and counts as a win

The witnesses under `Witness/Relay` play single courses. These claims hold on each state. -/
set_option exponentiation.threshold 400
noncomputable section
namespace GyreHelped.Engine.Witness.Moves
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L)

/-- With helpers apart from holders, the rules take each set of up to `h` corrupt helpers and each set of fewer than `T` corrupt holders. -/
theorem any_sets (h : Setup.Ok { p with Ch := ∅, Cs := ∅ }) (apart : p.settingA = false) (a : #p.Ch ≤ p.h) (b : #p.Cs < p.T) : p.Ok :=
  let ⟨g, t, n, m, _, _, l, d, _, e⟩ := h; ⟨g, t, n, m, a, b, l, d, by simp [apart], e⟩
/-- A message is signed in a run only if all honest signers of one attempt of this run began on it. -/
theorem signed_by_all (r m) (h : s.Signed r m) : ∃ a : Name p, a.1.rid.run = r ∧ ∀ j ∈ a.1.req.signers, j ∉ p.Cs → s.msg1 a j = some m :=
  let ⟨a, e, _, h⟩ := h; ⟨a, e, fun j x y => h j (mem_sdiff.2 ⟨x, y⟩)⟩
/-- **The last test.** A valid signature wins in a born run on each message that is not signed there, up to both caps. -/
theorem last_test (count n) : ∃ wins : Prop → Run p → Bytes → State p L → Prop,
    (∀ 𝒜, game H expandA sl count n 𝒜 = do
      let y ← play H expandA sl 𝒜
      let pk := keyOf expandA y.2.2 y.2.1 y.1.1
      pure (wins (← accepts (Layer.W H expandA).hash 55 (PK.of pk.1 pk.2) y.1.2.1 y.1.2.2) y.1.1 y.1.2.1 y.2.1)) ∧
    ∀ (ok : Prop) r m s, ok → r ∈ s.born → ¬ s.Signed r m → s.born.length ≤ count → (∀ r' ∈ s.born, (s.lanes r').length ≤ n) → wins ok r m s := by
  refine ⟨fun ok r m s => ok ∧ r ∈ s.born ∧ ¬ s.Signed r m ∧ s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n, fun _ => ?_,
    fun _ _ _ _ a b c d e => ⟨a, b, c, d, e⟩⟩
  unfold game
  congr! 8
variable {Q : Type} {R : Q → Type}
/-- An honest helper with a key starts a batch below the cap on processes. A signer takes a label once each honest sender has sent it. -/
theorem taken (j r t o i lab named) :
    (helperKey expandA sl ω s j r = some o → j ∉ p.Ch → s.batches.length < p.procs →
      Leaves (·.1 = some s.batches.length) (answer (Q := Q) (R := R) H expandA sl ω (.start j r t) s)) ∧
    (s.nonces[(lab.req.nonces i).val]? = some (i, true) → i ∉ p.Cs → lab.req.Rules → i ∈ lab.req.signers →
      (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) → lab.rid.run ∈ s.born → (holderKey expandA sl ω s i lab.rid.run).isSome →
      Leaves (·.1 = true) (answer (Q := Q) (R := R) H expandA sl ω (.accept i lab named) s)) := by
  refine ⟨fun a b c => ?_, fun a b c d e f g => ?_⟩
  · simp only [answer, answerWith, a, if_pos (And.intro b c)]
    rfl
  · simp only [answer, answerWith, a, if_pos (And.intro b (And.intro trivial (And.intro c d)))]
    rw [if_pos ⟨e, f, g⟩]
    rfl
/-- Round 1 on a live lane of a taken label shows the signer's padded share, on each message. -/
theorem first_round (a j msg named d) (t : s.took a j = some named) (live : a.pub = some (false, d)) (h : j ∉ p.Cs) (new : s.msg1 a j = none) :
    Prod.fst <$> answer (Q := Q) (R := R) H expandA sl ω (.round1 a j msg) s =
      shareOf a j named >>= fun sh => (fun pads => some (sh.2.2.1 + pads j)) <$> ask (.pad1 (a, msg)) := by
  simp [answer, answerWith, t, live, h, new]
/-- A sender that passed its batch hands off each unspent group that a request in the rules names, and each message shows. -/
theorem handed (n rq named x a ns outs key) (b : s.batches[n]? = some x) (c : x.party = .inl a) (d : x.nonces = some ns)
    (e : x.signAt expandA ω x.view = .pass outs) (f : helperKey expandA sl ω s a x.run = some key)
    (h : rq.Rules ∧ a ∈ rq.senders ∧ ∀ g ∈ rq.groups, g < x.task.val ∧ (n, g) ∉ s.spent) :
    let out (g : ℕ) : Option (Circuit.Out p.κ Fq) := if h : g < x.task.val then some (outs ⟨g, h⟩) else none
    let lab : Label p := ⟨⟨x.run, x.task, ns⟩, rq, rq.groups.map fun g => ((out g).map pubOf).getD fun _ => (true, 0)⟩
    ∃ v : ℕ → Layer.Share L p.N, Prod.fst <$> answer (Q := Q) (R := R) H expandA sl ω (.handoff n rq named) s = (rq.groups.mapM fun g =>
      Deal.handoffSent rq.signers (v g) <$> each p.N fun j => if j ∈ rq.signers then (if j ∈ p.Cs then pure (named g j) else ask (.stream lab g a j)) else pure 0) ∧
      ∀ g o, out g = some o → (v g).1 = o.xi ∧ (v g).2.1 = o.x ∧ (v g).2.2.1 = Layer.packE o.e := by
  intro out lab
  apply Exists.intro
  constructor
  · simp only [answer, answerWith, b, c, d, e, f, if_pos h, bind_pure_comp, Functor.map_map, id_map']
    congr! 3
  · intro g o k
    simp only [out] at k
    simp [k]
/-- On each table of the oracles, a signer's share is formed from the value that the adversary names at each corrupt sender, and from the
table's stream at each honest one. -/
theorem named_streams (a : Name p) (j named) (g : (z : Q ⊕ Oracle p L) → Two R Oracle.Reply z) : fixed g (shareOf a j named) = .pure
    (Deal.handoffHeld a.1.req.senders (fun b => if b ∈ p.Ch then named a.2.1 b else g (.inr (.stream a.1 a.2.1 b j))) a.2.2) := by
  have all {n} {β γ : Type} (f : Fin n → Act p L Q R β) (v : Fin n → β) (h : ∀ b (k : β → Act p L Q R γ), fixed g (f b >>= k) = fixed g (k (v b)))
      (k : (Fin n → β) → Act p L Q R γ) : fixed g (each n f >>= k) = fixed g (k v) := by
    induction n with
    | zero => exact congrArg (fun x => fixed g (k x)) (Subsingleton.elim ..)
    | succ n ih =>
      simp only [each, bind_assoc, pure_bind]
      rw [h, ih _ (fun i => v i.succ) fun i => h i.succ]
      exact congrArg (fun x => fixed g (k x)) (Fin.cons_self_tail v)
  rw [shareOf, all _ fun b => if b ∈ a.1.req.senders then (if b ∈ p.Ch then named a.2.1 b else g (.inr (.stream a.1 a.2.1 b j))) else 0]
  · exact congrArg PMF.pure (sum_congr rfl fun b x => by simp only [if_pos x])
  · intro b k
    split_ifs <;> rfl
/-- A call of `G` counts once, and a request for a nonce counts in none of the four counts. At `2^128` coins and `2^64` batches and runs, luck is under `2^-238`. -/
theorem counts (x i out) : Bounded (p := p) (L := L) (.ask (.oracle x) fun _ => .ask (.nonce i) fun _ => .ret out) 0 1 0 0 ∧
    (p.N ≤ 1024 → luck p (2 ^ 128) (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 238) := by
  refine ⟨by simp [Bounded, Prog.Calls], fun h => ?_⟩
  have h : (p.N : ℝ) ≤ 1024 := by exact_mod_cast h
  simp only [luck, Setup.eps, q]
  push_cast
  linarith
end GyreHelped.Engine.Witness.Moves
