import Potluck.Spec.Binding
import Potluck.Spec.BlackBoxV3
import Potluck.Spec.Counters
import Potluck.Spec.QuantumSign
import Potluck.Spec.Statement
import Potluck.Spec.StaticGame
import Potluck.Spec.StaticStatement
import Potluck.Spec.UnmodifiedDirect
import Faest.Spec.IdealForgery
import Faest.Spec.QStatement
import Faest.Spec.QIdealSanity
import Faest.Spec.Separation
import Rep3.Spec.Callers
import Shamir.Spec.Composition
import Rep3.Spec.Example
import Rep3.Spec.Streams
import Shamir.Spec.RealGame
import Shamir.Spec.Packed
import Faest.Spec.QNoCounter
import Test.Toy
/-! Rules of the definitions that nothing else fixes, or whose edit only exhausts the proof of a listed statement. Every commented theorem is false for a row of mutants.txt or
applies a result at numbers that the edited result no longer covers. -/
namespace Faest.Pins
open Prog hiding pure bind

variable (C : Ctx) (H : Query → C.Ans)

/-! ## Signers and verifiers -/

/-- A short string is padded with zeros. -/
theorem ofBits_pads : ofBits 8 [true] = 1 := by decide

/-- Both words of the IV wrap around, with no carry. -/
theorem ivAdd_wraps : Ctx.ivAdd 0xffffffff_00000000_00000000_ffffffff 1 1 = 0 := by decide

/-- The identifiers of FAEST′ count the rows of Table 3.2. -/
theorem vid_rows (s : ParamSet) (T b) : (faest s T b).vid.toNat = 1 + 256 * (1 + List.idxOf s
    [.f128s, .f128f, .f192s, .f192f, .f256s, .f256f, .em128s, .em128f, .em192s, .em192f, .em256s, .em256f]) := by
  cases s <;> simp +decide [Ctx.vid, faest, ParamSet.params, ParamSet.row, Params.k, Params.nD]

/-- FAEST-EM does not call `H₀`. -/
theorem em_without_h0 (em : C.P.em = true) (iv) : (C.uhash iv).AtMost (fun _ => true) 0 := by simp [Ctx.uhash, em, AtMost]

/-- Parsing needs the exact length. -/
theorem parse_length (P : Params) (l : Bits) : (Signature.parse P l).isSome ↔ l.length = P.sigLen := by
  simp [Signature.parse]

section
variable (c : C.Key) (last : ∀ x, (H ⟨.H23, x⟩).setWidth _ = c)
include last

theorem run_last (x : Bits) : run H (C.hash .H23 x C.P.lam) = c := last x

/-- If the last hash is the constant `c`, the verifiers accept exactly if the third challenge is `c` and passes both checks. -/
theorem verify_checks (pk msg σ) :
    run H (C.verify pk msg σ) = (C.grindOk σ.ch3 && C.openingOk (σ.ch3.setWidth _) σ.nodes.toList && c == σ.ch3) ∧
    run H (C.verify' pk msg σ) = (C.grindOk σ.ch3 && C.openingOk (σ.ch3.setWidth _) σ.nodes.toList && c == σ.ch3) := by
  cases a : C.grindOk σ.ch3 <;> cases b : C.openingOk (σ.ch3.setWidth _) σ.nodes.toList <;>
    simp [Ctx.verify, Ctx.verify', bind, pure, run_bind, run, a, b, run_last C H c last]

/-- If that constant is admissible, the signers take the counter 0. -/
theorem counter_zero (ok : C.admissible c) (k pk msg ρ) :
    (run H (C.sign k pk msg ρ)).map (·.ctr) = some 0 ∧ (run H (C.sign' k pk msg ρ)).map (·.ctr) = some 0 := by
  have e : 2 ^ 32 = (2 ^ 32 - 1) + 1 := rfl
  constructor
  · simp only [Ctx.sign, bind, pure, run_bind]
    rw [e, Ctx.grind]
    simp [run_bind, run, ok, run_last C H c last]
  · simp only [Ctx.sign', Ctx.finish, Ctx.challenge, bind, pure, run_bind]
    rw [e, Ctx.grind']
    simp [run_bind, run, ok, run_last C H c last, Ctx.assemble]
end

/-! ## Reductions and assumption games, on the scheme of `Test/Toy.lean` -/

/-- A forger that tests no valid key gives the inverters none, although the key is easy to find. -/
theorem inverters_do_not_search :
    let A : toy.Forger := fun _ => .pure ([], .read _ [])
    let pk : PK toy.P := ⟨0, 0x40⟩
    toy.validKey pk 0x40 ∧ ¬toy.validKey pk (roll (fun q : Empty => q.elim) (toy.inverterCapped A pk) 0) ∧
      ¬toy.validKey pk (roll (fun q : Empty => q.elim) (toy.sufInverterCapped A pk) 0) := by decide +kernel

/-- Both worlds of the tree game draw the IV. -/
theorem tree_iv_drawn : (roll ones (toy.treeReal (.tree 0 0)) 9).ivpre = 9 ∧ (roll ones (toy.treeIdeal (.tree 0 0)) 9).ivpre = 9 := by
  decide +kernel

/-- From the real world of the tree game, the reduction computes the signer's `ũ` and `ã` for the same root and IV. -/
theorem real_tree_is_signers :
    let H (q : Query) : toy.Ans := if q.tag = .H3 then 0x0102 else 3
    let t := roll H (toy.treeBody 4 ⟨0, 4⟩ 3 3 3 3 (roll H (toy.treeReal (.tree 3 3)) 1)) 3
    (roll H (toy.sign 4 ⟨0, 4⟩ [] 0) 0).map (fun σ => (σ.ut.toList, σ.a.toList)) = some (t.ut.toList, t.a.toList) := by decide +kernel

/-- The verifier accepts a simulated signature. -/
theorem simulated_signature_verifies :
    (roll ones (toy.simGame (fun _ => .query (.sign [] 0) fun σ => .pure ([], σ.getD (.read _ []))) ⟨0, 4⟩) 3).1.2.2 = true := by
  decide +kernel

/-- A call that fails after a measurement is seen. -/
theorem failure_after_measurement (b : Bool) :
    probQROM (m := 1) (d := 1) (QProg.untilFailure (fun _ _ => true) (.measure (fun _ => b) fun _ => .query ⟨.H0, []⟩ fun _ => .pure ())) = 1 := by
  revert b; decide +kernel

/-- The simulator of the oracle finds no key before it has seen the cipher. -/
theorem simulator_starts_blind : (roll (S := Sig.empty.cipher 8 128) (fun | .inr _ => 0) (toy.simBrk (S := Sig.empty) 1 0 (.inl (.inr ⟨0, 0, 0, 0, 0⟩)) []) 0).1 = some none := by
  decide +kernel

/-- The quantum simulator recovers the masks from the transcript that they give. -/
theorem unmask_recovers :
    let m : Vector toy.K 10 := .ofFn fun j => ⟨.ofNat 8 (37 * j + 11)⟩
    let Δ : toy.K := ⟨6⟩
    let a := toy.owfProve ⟨0, 4⟩ 4 (.ofFn fun i => Δ * (toy.bitsToField 9)[i]) m (m.map (Δ * ·)) 5
    let t : toy.Transcript := ⟨0, 0, 0, default, default, toy.voleHash 7 (toy.bitsToField 9) m, default, 4 ^^^ 9, a[0],
      .ofFn fun j => a.getD (j + 1) 0, default, [], []⟩
    (toy.unmask ⟨0, 4⟩ 4 ⟨0, .replicate _ 0, .replicate _ 0, []⟩ Δ 7 5 t).toList = m.toList := by decide +kernel

/-! ## Protocols -/

/-- A session identifier serves one presignature, and only signers answer Round 2. -/
theorem refusals (G : Group) (k pk share keys) (s : G.State) (sid : G.Sid) :
    (sid ∈ s.seen → ∀ x c, G.oracles k pk share keys (.presign sid x c) s = .pure (.refused, s)) ∧
    ∀ i, i ∉ sid.signers → ∀ msg a m, G.oracles k pk share keys (.round2 sid i msg a m) s = .pure (.refused, s) := by
  refine ⟨fun h _ _ => by simp [Group.oracles, h, pure], fun i h _ _ _ => ?_⟩
  simp only [Group.oracles]
  split <;> simp [h, pure]

/-- Different requests give different inputs to the PRF. -/
theorem masks_differ {G : Group} (E : Static.Setup G) (lbl r r' ij) (h : Static.pairMask E lbl r ij = Static.pairMask E lbl r' ij) :
    r = r' := by
  simp only [Static.pairMask, ask, Prog.query.injEq, Static.PrfQ.mask.injEq, Prod.mk.injEq] at h
  exact h.1.2.2.1

/-- The three uses of a stream in a step take different bits. -/
theorem uses_apart (op : Rep3.Three.Op) (j) : op.start j .main + op.need j .main ≤ op.start j .pad ∧
    op.start j .pad + op.need j .pad ≤ op.start j .keys := by
  simp [Rep3.Three.Op.start]

/-- A message of the wrong length stops a party. -/
theorem wrong_length_stops :
    (∀ α (op : Rep3.Three.Op) i x y (k : _ → _ → Rep3.Proc α), ∃ p q v w f, op.round i x y k = .round p q v w f ∧
      ∀ a b, a.length ≠ (op.sizeToNext (i + 2)).getD 0 → f a b = .stop) ∧
    ∀ n (G : Shamir.Committee n) (m : Shamir.Member G) k op ops l, ∃ p w f, m.steps k (op :: ops) l = .round p w f ∧
      ∀ got, G.wellFormed op m.i got = false → f got = .stop :=
  ⟨fun _ _ _ _ _ _ => ⟨_, _, _, _, _, rfl, fun _ _ h => ite_eq_right fun e => h e.1⟩,
   fun _ _ _ _ _ _ _ => ⟨_, _, _, rfl, fun _ h => by simp [h]⟩⟩

/-! ## Games -/

/-- A certain event has probability 1 under each mixture of fixed and random hashes. -/
theorem certain_event {m : Nat} (H : Query → BitVec m) : probWith H (.pure true) = 1 ∧ BlackBox.probMixed H (.pure true) = 1 ∧
    BlackBox.V3.prob5 H (.pure true) = 1 ∧ Rep3.E2E.quantumProb (d := 1) H (.pure true) = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [Rep3.E2E.quantumProb, qProbWith, QProg.lift, QProg.weight, lift, expect, id]
  decide +kernel

/-- With a chosen `ρ`, a valid signature wins without a query. After one, it wins for another message, or if it is new. -/
theorem chosen_rho_games (msg msg' ρ σ) :
    let valid := probROM (C.keyGen.bind fun kp => (C.verify kp.2 msg σ).bind .pure)
    let (k, pk) := run H C.keyGen
    let A : C.Forger := fun _ => .query (.sign msg' ρ) fun _ => .pure (msg, σ)
    C.advEUF (fun _ => .pure (msg, σ)) = valid ∧ C.advSUF (fun _ => .pure (msg, σ)) = valid ∧
    run H (C.eufGame A) = (run H (C.verify pk msg σ) && !decide (msg = msg')) ∧
    run H (C.sufGame A) = (run H (C.verify pk msg σ) && !decide (msg = msg' ∧ some σ = run H (C.sign k pk msg' ρ))) := by
  simp [Ctx.advEUF, Ctx.advSUF, Ctx.eufGame, Ctx.sufGame, Ctx.realOracles, simulate, bind, pure, run_bind, run, Prog.bind]

/-- The forger sees the whole public part of a presignature and, once it is finished, its coefficients. -/
theorem presignature_shown (k pk msg) (p : C.Presig) :
    (let r := run H (C.preOracles k pk .pre {}); r.2.presigs.map (·.pub) = [r.1]) ∧
    (run H (C.preOracles k pk (.fin 0 msg) { presigs := [p] })).1.map (·.1) = some p.a := by
  simp [Ctx.preOracles, bind, pure, run_bind, run]

/-- Any two different messages count against binding. -/
theorem binding_any_messages (pk msg msg' σ) : run H (Binding.game C (.pure (pk, msg, msg', σ))) =
    (msg != msg' && run H (C.verifyBits' pk msg σ) && run H (C.verifyBits' pk msg' σ)) := by
  simp [Binding.game, bind, pure, run_bind, run]

/-- A key found after a signature counts. -/
theorem key_after_signature (msg ρ k) : run H (BlackBox.V3.keyGame C fun _ => .query (.sign msg ρ) fun _ => .pure k) =
    C.validKey (run H C.keyGen).2 k := by
  simp [BlackBox.V3.keyGame, Ctx.preOracles, simulate, bind, pure, run_bind, run]

/-- The verifier with a wider counter hashes the bits that the forger names. -/
theorem wide_counter_hashed (e msg σ) (hi : BitVec e) : run H (BlackBox.V3.wideSufGame C e fun _ => .pure (msg, σ, hi)) =
    run H (BlackBox.V3.renamed (BlackBox.V3.widen hi) (C.verifyBits (run H C.keyGen).2 msg σ)) := by
  simp [BlackBox.V3.wideSufGame, simulate, bind, pure, run_bind, run]

/-- An opened tree shows the node keys that the verifier computes. -/
theorem opened_shows_keys (O E mu δ) : let r := run H (C.opened O E (.tree mu δ))
    r.2.1 = (C.withE E).openedKeys (run H (C.hash .H4 (C.zH4 r.1.ivpre mu) 128)) δ r.1.nodes := by
  simp [Ctx.opened, bind, pure, run_bind, run]

/-- The environment of the MPC sees the effect of each action at once. -/
theorem environment_sees (n a b w₁ w₂) (test₁ : _ → Bool) (test₂ : _ → Bool) :
    Rep3.interact (.query a fun v => .pure (test₁ v)) w₁ = .pure (test₁ (w₁ [a])) ∧
    Shamir.interact (n := n) (.query b fun v => .pure (test₂ v)) w₂ = .pure (test₂ (w₂ [b]), [b]) := ⟨rfl, rfl⟩

/-- The adversary of the three-party MPC sees the length of every message. -/
theorem lengths_seen {α : Type} (N : Rep3.Net α) (corrupt i j) :
    ((N.view corrupt).messages i j).map (·.length) = (N.sent i j).map (·.length) := by
  simp only [Rep3.Net.view]
  split <;> simp

/-- A member that does not sign uses none of the budget of sessions. -/
theorem helpers_start_nothing (D : Shamir.E2E.Scenario) (b nonce i) (proper : b.proper = true) (h : i ∉ b.signers) :
    D.starting [] b nonce i = some [] := by
  simp [Shamir.E2E.Scenario.starting, proper, h]

/-- Two digests in a session are allowed by rule (c) if all three parties are in each quorum. -/
theorem rule_c (votes : List (Group.Vote (Rep3.trio C))) (sid) (three : sid.signers.length = 3)
    (one : ∀ v ∈ votes, ∀ w ∈ votes, v.party = w.party → v.req.mu = w.req.mu)
    (all : ∀ v ∈ votes, ((Rep3.trio C).members v.req.Q).length = 3) : Rep3.E2E.Coordinated votes sid :=
  .inr ⟨fun v a w b => one v (List.mem_filter.1 a).1 w (List.mem_filter.1 b).1,
    .inr fun v a => by rw [three, all v (List.mem_filter.1 a).1]; decide⟩

/-- The composition asks for no smaller error than it names. -/
theorem realised_at (D : Shamir.E2E.Scenario) (M ε)
    (h : ∀ job pk, (D.frame job).Realises (D.protocol job pk) (D.program job pk) (M job pk) ε) : D.Realised M ε :=
  fun job pk _ => h job pk

/-! ## The search for a counter -/

/-- A hash under which a challenge is admissible exactly if bit `i` of the counter is set. -/
def late (i : Nat) (q : Query) : toy.Ans := if q.inp.reverse.getD (31 - i) false then 0 else -1

/-- The search hashes the counter, and takes the next one after a rejection. -/
theorem next_counter : (run (late 1) (toy.grind 0 [] 3 0)).map (·.2) = some 2 := by decide +kernel

theorem run_grind (ch2 a left first) : (run H (C.grind ch2 a left first)).isSome ↔
    ∃ c < left, C.Admits H (C.z3 ch2 a (.ofNat 32 (first + c))) := by
  induction left generalizing first with
  | zero => simp [Ctx.grind, run]
  | succ n ih =>
    simp only [Ctx.grind, Ctx.hash, run_bind, run, ask, Nat.exists_lt_succ_left, Ctx.Admits, Nat.add_zero]
    split <;> simp_all [run, Ctx.Admits, Nat.add_assoc, Nat.add_comm 1]

theorem late_admits {i : Nat} (h : i < 32) (ch2 a c) : toy.Admits (late i) (toy.z3 ch2 a c) ↔ c.getLsbD i := by
  have : (toy.z3 ch2 a c).reverse.getD (31 - i) false = c.getLsbD i := by
    simp [Ctx.z3, toBits, List.getElem?_append_left, show 31 - i < 32 by omega, show 31 - (31 - i) = i by omega, h]
  simp only [Ctx.Admits, late, this]
  cases c.getLsbD i <;> decide +kernel

/-- The signer tries all counters. -/
theorem all_counters_tried (h : C.HasCounters H) (k pk msg ρ) : (run H (C.sign k pk msg ρ)).isSome := by
  simp only [Ctx.sign, bind, pure, run_bind]
  split
  · rename_i none
    obtain ⟨c, ok⟩ := h _ _
    have := (run_grind C H _ _ (2 ^ 32) 0).2 ⟨c.toNat, c.isLt, by simpa using ok⟩
    rw [none] at this
    cases this
  · rfl

theorem always_bind {S α β} {p : Prog S α} {f : α → Prog S β} {P Q} (h : p.Always P) (k : ∀ a, P a → (f a).Always Q) :
    (p.bind f).Always Q := by
  induction p with
  | pure => exact k _ h
  | unif _ _ ih => exact fun i => ih i (h i)
  | query _ _ ih => exact fun i => ih i (h i)

theorem always_true {S α} (p : Prog S α) : p.Always fun _ => True := by
  induction p <;> simp_all [Always]

theorem samples_le {S} : ∀ n, (C.sampleUntil (S := S) n).Always (·.length ≤ n)
  | 0 => Nat.le_refl 0
  | n + 1 => always_bind (always_true _) fun _ _ => by
    split
    · exact Nat.le_add_left 1 n
    · exact always_bind (samples_le n) fun _ h => Nat.succ_le_succ h

theorem run_programs_nothing {S α} (ro) (p : Prog C.O α) (st) : (C.run (S := S) ro p st).Always (·.2.prog = st.prog) := by
  induction p generalizing st with
  | pure => rfl
  | unif _ _ ih => exact fun i => ih i st
  | query q k ih =>
    refine always_bind (P := (·.2.prog = st.prog)) ?_ fun r h => h ▸ ih _ _
    unfold Ctx.logged
    split
    · rfl
    · exact always_bind (always_true _) fun _ _ => rfl

/-- The simulator for strong forgeries programs at most one point for each counter. -/
theorem one_point_per_counter (pk msg ρ st) :
    (C.sufSign pk msg ρ st).Always fun r => r.2.prog.length ≤ 2 ^ 32 + st.prog.length := by
  refine always_bind (run_programs_nothing C _ _ _) fun r h => ?_
  dsimp only
  split
  · exact h ▸ Nat.le_add_left ..
  · refine always_bind (samples_le C _) fun l few => always_bind (always_true _) fun _ _ =>
      always_bind (run_programs_nothing C _ _ _) fun r' h' => ?_
    simp only [pure, Always, List.length_append, List.length_map, List.length_zipIdx, h', h]
    omega

/-! ## Budgets and values -/

/-- These budgets count the calls that they name. -/
theorem calls_counted {G : Group} (q : Query) (msg x key c m) :
    Ctx.WQ.isSignOf msg (.ro q) = false ∧ isPrpRO q.tag (.ro q) = true ∧ Unmodified.Call.isRun (G := G) (.ro q) = false ∧
    Unmodified.PrfQ.isPrf (.prf x) = true ∧ Static.PrfQ.isCoins (G := G) (.coins key c) = true ∧
    Static.PrfQ.isMask (G := G) (.mask key m) = true :=
  ⟨rfl, decide_eq_true rfl, rfl, rfl, rfl, rfl⟩

/-- A distinguisher that makes no call has no advantage against the PRF of direct signing. -/
theorem idle_against_prf (b) : Unmodified.advPrf C H (.pure b) = 0 := by
  simp only [Unmodified.advPrf, lift]
  grind

/-- The statements with an ideal cipher cover `2^64` signatures. -/
theorem ideal_range (P) (h : ForIdeal P) (s T b det strong A Q t) (ok : (faest s T b).TablesOK)
    (bounded : (faest s T b).IBounded A Q (2 ^ 64) t) : P s (faest s T b) det strong A Q (2 ^ 64) t :=
  h s T b ok det strong A Q _ t bounded (Nat.le_refl _)

/-- The list of quantum reductions holds the six that end in a forgery and the two that look for the key. -/
theorem quantum_reductions (P) (h : ForQReductions P) (n) :
    (∀ fin, fin = Ctx.finEuf ∨ fin = Ctx.finSuf → P _ Ctx.famRand fin ∧ P _ Ctx.famPunct fin ∧ P _ Ctx.famFixed fin) ∧
    P _ (fun D B => D.famPick B n) Ctx.finBit ∧ P _ Ctx.famFind Ctx.finBit :=
  ⟨fun fin e => ⟨h.1 _ (by simp) fin (by simpa), h.1 _ (by simp) fin (by simpa), h.1 _ (by simp) fin (by simpa)⟩,
    h.2 n _ (by simp), h.2 n _ (by simp)⟩

theorem any_calls {S : Sig} {α : Type} {p : Prog S α} {n : Nat} (h : p.AtMost (fun _ => true) n) {P} : p.AtMost P n := by
  have mono : ∀ (p : Prog S α) n, p.AtMost P n → p.AtMost P (n + 1) := fun p => by
    induction p with
    | pure => exact fun _ _ => trivial
    | unif _ _ ih => exact fun _ h i => ih i _ (h i)
    | query q k ih =>
      intro n h
      by_cases e : P q <;> simp only [AtMost, e, ite_true, Bool.false_eq_true, ite_false] at h ⊢
      · exact ⟨by omega, fun r => by have := ih r _ (h.2 r); rwa [Nat.sub_add_cancel h.1] at this⟩
      · exact fun r => ih r _ (h r)
  induction p generalizing n with
  | pure => trivial
  | unif _ _ ih => exact fun i => ih i (h i)
  | query q k ih =>
    by_cases e : P q <;> simp only [AtMost, e, ite_true, Bool.false_eq_true, ite_false] at h ⊢
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact fun r => by have := mono _ _ (ih r (h.2 r)); rwa [Nat.sub_add_cancel h.1] at this

/-- A classical forger with `n` calls of any kind is within each budget at `n`. -/
theorem budgets_allow_all (G : Group) (n : Nat) :
    (∀ A : C.PreForger, (∀ pk, (A pk).AtMost (fun _ => true) n) → C.PreBounded A (fun _ => n) n n) ∧
    (∀ A : G.Forger, (∀ pk, (A pk).AtMost (fun _ => true) n) → G.Bounded A ⟨fun _ => n, n, n, n, n, n⟩) ∧
    ∀ A : Static.Forger G, (∀ pk x, (A pk x).AtMost (fun _ => true) n) → Static.Bounded A ⟨fun _ => n, n, n, n, n, n⟩ :=
  ⟨fun _ h pk => ⟨fun _ => any_calls (h pk), any_calls (h pk), any_calls (h pk)⟩,
   fun _ h pk => ⟨fun _ => any_calls (h pk), any_calls (h pk), any_calls (h pk), any_calls (h pk), any_calls (h pk), any_calls (h pk)⟩,
   fun _ h pk x => ⟨fun _ => any_calls (h pk x), any_calls (h pk x), any_calls (h pk x), any_calls (h pk x), any_calls (h pk x),
     any_calls (h pk x)⟩⟩

/-- The heuristic value for AES is at least the success of Grover's search. -/
theorem generic_covers_grover (N p : Nat) : (p : Rat) ^ 2 / 2 ^ C.P.lam ≤ Quantum.Sign.generic C N p := by
  have a : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
  have b : 0 ≤ (p : Rat) ^ 2 := Rat.pow_nonneg Rat.natCast_nonneg
  have c : (0 : Rat) ≤ N := Rat.natCast_nonneg
  simp only [Quantum.Sign.generic, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (by grind) a

/-- The example's value for the single signer allows the success `2^-48` of a key search with `2^80` calls. -/
theorem example_allows_search (D : Rep3.E2E.Scenario) (M strong A c) (h : D.Assumed M strong A c)
    (search : probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger M A))) ≤ 1 / 2 ^ 48) : D.Assumed M strong A := by
  refine ⟨h.1, fun qs qp _ => Rat.le_trans search ?_, h.2.2⟩
  have : ((2 ^ 80 : Nat) : Rat) ≤ D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) := Rat.natCast_le_natCast.2 (by unfold Ctx.total; omega)
  show _ ≤ 28 * (D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) : Rat) / 2 ^ 128
  generalize (D.C.total (2 ^ 64) (2 ^ 80) (qs + qp) : Rat) = t at this ⊢
  grind

/-- Its value for collisions allows the success `2^-96` of a birthday search on both the digest and the inner state of SHAKE128. -/
theorem example_allows_birthday (D : Rep3.E2E.Scenario) (M strong A)
    (ctr : Rep3.E2E.advCtr D.counter (1 / 2 ^ 11) (D.distinguisher M strong A) ≤ 0)
    (pre : probWith D.H (D.C.preGame strong (Static.reduction D.setup (D.forger M A))) ≤ 0)
    (prf : Static.advPrf (G := Rep3.trio D.C) D.H D.prf (Static.experiment D.setup strong (D.forger M A)) ≤ 0)
    (birthday : probWith D.H (D.C.collisionGame (Static.collisionFinder D.setup (D.forger M A))) ≤ 1 / 2 ^ 96) : D.Assumed M strong A := by
  have t (n) : ((2 ^ 80 : Nat) : Rat) ≤ D.C.total (2 ^ 64) (2 ^ 80) n := Rat.natCast_le_natCast.2 (by unfold Ctx.total; omega)
  have sq := Rat.mul_le_mul_of_nonneg_left (t (2 ^ 32)) (Rat.natCast_nonneg (a := D.C.total (2 ^ 64) (2 ^ 80) (2 ^ 32)))
  refine ⟨fun _ _ => Rat.le_trans ctr ?_, fun qs qp _ => Rat.le_trans pre ?_, Rat.le_trans birthday ?_, Rat.le_trans prf ?_⟩
  · have := t (2 ^ 32); grind
  · have := t (qs + qp); grind
  · have := t (2 ^ 32); grind
  · have := t (2 ^ 32); grind

/-- A distinguisher that reads no stream has no advantage against permutations. -/
theorem no_stream_no_advantage (counter : Nat → BitVec 128) (b : Bool) : Rep3.E2E.advPerm counter (.pure b) = 0 := by
  show max 0 (_ - _) = _
  rw [show (Prog.pure b).lift _ = Prog.pure b from rfl, show (Prog.pure b).lift _ = Prog.pure b from rfl, Rat.sub_self]; rfl

/-- Nor has a quantum one. -/
theorem no_stream_no_quantum_advantage {m d : Nat} (H : Query → BitVec m) (counter : Nat → BitVec 128) (b : Bool) :
    Rep3.E2E.quantumAdvPerm (d := d) H counter (.pure b) = 0 := by
  show max 0 (_ - _) = _
  rw [show (QProg.pure b).lift _ = QProg.pure b from rfl, show (QProg.pure b).lift _ = QProg.pure b from rfl, Rat.sub_self]; rfl

/-- An opening fits its room. -/
theorem opening_is_packed (plan) : Shamir.Packed plan (fun _ => 0) [] [.opening []] :=
  ⟨nofun, .inr ⟨Nat.dvd_zero _, .inr rfl⟩, (by decide : 0 + 128 * 33 ≤ 2 ^ 39), trivial⟩

/-- A rare event has probability at most `2^-2600`. -/
theorem rare_is_rare {d} (e : QProg C.O C.P.M d Bool) (h : C.Rare e) : probQROM e ≤ 1 / 2 ^ 2600 :=
  Rat.le_trans h.2 (by decide +kernel)

/-- For 128f, `2^64 − 1` signatures and presignatures cost `27 · 2^-54`. -/
theorem statistical_cost (s T b n t f r) (h : s = .f128f) :
    Group.epsAll ⟨faest s T b, n, t, f, r⟩ 0 ⟨fun _ => 0, 0, 2 ^ 63, 2 ^ 63 - 1, 0, 0⟩ = 27 / 2 ^ 54 := by
  subst h
  simp only [Group.epsAll, show (faest .f128f T b).P = ParamSet.f128f.params from rfl]
  decide +kernel

/-- A1 carries a bound of the class with no slack and no statistical term. -/
theorem prg_without_slack (h : TermsInClass) (s T b t) (ok : (faest s T b).TablesOK) :
    ∃ R, ∀ det Q qs t', (faest s T b).Relativises R ⟨0, 0, 4, 0, 0, 0, t + 1⟩ det Q qs t' :=
  (h s T b t _ (by simp) ok).imp fun _ h => h.1

/-- For EM-128f, `2^40` calls for at most `2^10` blocks each and `2^40` cipher calls in superposition give an advantage of at most `2^-40`. -/
theorem mu_figure (h : QIdealMUPerm) (T b d n) (B : (faest .em128f T b).QAdv (faest .em128f T b).MuSig d Bool) :
    let C := faest .em128f T b
    B.Calls (2 ^ 40) 0 → B.Asks C.isNew (2 ^ 40) → B.Asks (C.badNew n) 0 → B.Asks (C.longNew (2 ^ 10)) 0 →
    C.qicmProb B C.muReal - C.qicmProb B (fun _ => C.muPerm) ≤ 1 / 2 ^ 40 := fun calls new bad long => by
  have := (h _ T b d B _ _ _ n _ 128 4 calls new bad long (by decide) (by decide) (by decide)).1 (1 / 2 ^ 52) (by decide +kernel)
  simp only [Ctx.qepsMu, Ctx.deltaK, show (faest .em128f T b).P.lam = 128 from rfl] at this
  exact Rat.le_trans (this (by decide +kernel)).1 (by decide +kernel)

end Faest.Pins
