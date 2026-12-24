import Sylvanite.Witness.TimedPerm
import Sylvanite.Witness.Quantum.Sanity
import Sylvanite.Solution.Keccak
import Sylvanite.Solution.Live
/-! The budgets of the claims over a random permutation are met by adversaries that call the permutation, hash, and use
the answers in calls of each kind. The budgets of the quantum choosers of tags and inputs are met by one that queries in
superposition, measures and hashes. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Witness.PremPerm
open Final Cost Model Scheme Sylvanite.Comp Claim Fips202
variable {L α G : Type} {RG : G → Type}

theorem cost_of {Q R} {w : Q → ℕ} {c : Comp Q R α} {n} (h : c.Bound w n fun _ => True) : c.Cost w n := h.cost

/-! ### Choosers of tags and inputs -/

/-- Calls the permutation and its inverse, hashes a part of `pk`, and hands a word of the answer to `f`. -/
def chooser (f : Word → α) (pk : Final.Bytes) : Sponge.Prog (List Byte) Block Shake.Cap α :=
  .query (.inl (.fwd Shake.sponge.iv)) fun y => .query (.inl (.inv (y.1, 0))) fun _ =>
    .query (.inr (pk.take 100)) fun h => .pure (f (h 0))

theorem pad_take (pk : Final.Bytes) : (Shake.pad (pk.take 100)).length = 1 := by
  rw [Shake.length_pad, List.length_take]; omega

theorem chooser_bounded {l} (hl : 1 ≤ l) (f : Word → α) (pk) : Shake.sponge.Bounded l (chooser f pk) 3 := by
  refine ⟨cost_of ?_, cost_of ?_⟩ <;> simp [chooser, Comp.Bound, Sponge.calls, Sponge.long, Shake.sponge, pad_take]
  omega

theorem chooser_counts (l) (f : Word → α) (pk) : ¬ Shake.sponge.Bounded l (chooser f pk) 2 := fun h => by
  simpa [chooser, Comp.Bound, Sponge.calls, Shake.sponge, pad_take] using Bound.of_cost h.1

/-- The empty tag and inputs of eight bytes. -/
noncomputable def picks (s : SuiteId) (w : Word) : Final.Bytes × List Final.Bytes := ([], List.replicate s.row.P.nMain (bytesOfLane w))

theorem picks_allowed (s : SuiteId) (w) : s.row.Allowed (picks s w).1 (picks s w).2 :=
  ⟨by simp [picks], fun _ => rfl, by simp [picks], by simp +contextual [picks, length_bytesOfLane]⟩

/-- The two clauses of `perm` on honest runs and on Blind, at these choosers. In the second, `pk` is fixed before the
permutation is drawn and almost never loads, so that instance shows only that the counts are met. -/
theorem perm_live (s : SuiteId) (twice) (pk) :
    Shake.sponge.honestFails (fun π => s.row.api twice (.perm π)) s.row.Allowed (fun _ pk => chooser (picks s) pk) ≤
      s.runFails 3 (2 ^ 43) + slack (3 + 2 ^ 57) ∧
    Shake.sponge.blindFails (fun π => s.row.api twice (.perm π)) s.row.Allowed
      (chooser (fun w => (.full pk none, picks s w)) pk) ≤ s.blindFails 3 (2 ^ 43) + slack (3 + 2 ^ 57) :=
  have h := ((perm s (2 ^ 15)).2.1 twice le_rfl).2.2.2.2 3 (2 ^ 43) (by norm_num)
  ⟨h.1 _ fun _ _ => chooser_bounded (by norm_num) .., h.2 _ (chooser_bounded (by norm_num) ..)⟩

open Quantum in
/-- A superposition query on the strings of up to 64 bytes, a measurement and a hash call on its outcome. -/
noncomputable def qchooser (ψ) (I : Instr (stdReg 64 Unit ψ).W) (f : Word → α) : (Qrom (stdReg 64 Unit ψ)).Prog α :=
  .query (.inl (.query (xorQuery 64 Unit ψ))) fun _ => .query (.inl (.act I)) fun i =>
    .query (.inr [BitVec.ofNat 8 i.val]) fun h => .pure (f (h 0))

theorem qchooser_asks (ψ I) (f : Word → α) : Model.Asks (qchooser ψ I f) 2 ∧ ¬ Model.Asks (qchooser ψ I f) 1 :=
  ⟨.query _ _ 1 fun _ => .query' (n := 1) (fun _ => .query _ _ 0 fun _ => .pure ..) le_rfl, fun h =>
    absurd ((((Bound.of_cost h).2 ()).2 ⟨0, Nat.pos_of_ne_zero fun e => by
      have := I.sum
      have i : IsEmpty (Fin I.n) := by rw [e]; infer_instance
      have ⟨w, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ψ.2.trans_ne one_ne_zero)
      exact zero_ne_one ((congrFun₂ ((Finset.sum_of_isEmpty _).symm.trans this) w w).trans (if_pos rfl))⟩).1) (Nat.not_succ_le_zero 0)⟩

/-- The premises of the two quantum clauses of `live` on correctness and liveness. -/
theorem qlive_premises (s : SuiteId) (ψ I pk) : (∀ _ _ : Final.Bytes, Model.Asks (qchooser ψ I (picks s)) 2) ∧
    Model.Asks (qchooser ψ I fun w => (Load.full pk none, picks s w)) 2 ∧ 2 + 2 ^ 42 ≤ 2 ^ 43 ∧ 2 + 2 ^ 41 ≤ 2 ^ 43 :=
  ⟨fun _ _ => (qchooser_asks ..).1, (qchooser_asks ..).1, by norm_num, by norm_num⟩

/-- The two clauses at this chooser. As in `perm_live`, the fixed key of the second almost never loads. -/
noncomputable def qlive (s : SuiteId) (ψ I pk twice h) :=
  let c := ((live s).2.2.2.2.2 (Quantum.stdReg 64 Unit ψ)).1 twice h
  let p := qlive_premises s ψ I pk
  And.intro (c.1 _ _ _ p.1 p.2.2.1) (c.2.1 _ _ _ p.2.1 p.2.2.2)

/-! ### Games against clients -/

/-- Calls the permutation both ways, hashes, then makes the calls `qs` at a word of the hash value. -/
def line (qs : Word → List G) (a : α) : Rpm.Adv G RG α :=
  .query (.inl (.inl (.fwd Shake.sponge.iv))) fun y => .query (.inl (.inl (.inv (y.1, 0)))) fun _ =>
    .query (.inl (.inr [1])) fun h => (qs (h 0)).foldr (fun q k => .query (.inr q) fun _ => k) (.pure a)

theorem cost_line {qs : Word → List G} {a : α} {w : (Rpm.E ⊕ Final.Bytes) ⊕ G → ℕ} {n} (e b m : ℕ)
    (he : ∀ x, w (.inl (.inl x)) = e) (hb : w (.inl (.inr [1])) = b) (h : ∀ x, ((qs x).map fun q => w (.inr q)).sum ≤ m)
    (hn : 2 * e + b + m ≤ n) : (line (RG := RG) qs a).Cost w n := by
  refine .query' (n := e + b + m) (fun _ => .query' (n := b + m) (fun _ => .query' (n := m) (fun r => ?_) (by omega))
    ((congrArg (· + _) (he _)).le.trans (by omega))) ((congrArg (· + _) (he _)).le.trans (by omega))
  have := h (r 0)
  generalize qs (r 0) = l at this
  clear hn h
  induction l generalizing m with
  | nil => exact .pure ..
  | cons q l ih => exact .query' (fun _ => ih _ le_rfl) (by simpa using this)

/-- Three calls of the permutation or the hash function, two loads, four sessions and their ends. -/
def nCli : Count := ⟨3, 0, 0, 0, 0, 0, 0, 0, 2, 4, 4⟩

theorem within_line {l} (hl : 1 ≤ l) {qs : Word → List G} (a : α) {c : G → List (Cli Unit)}
    (h : ∀ x, let cs := (qs x).flatMap c
      (cs.map Cli.wLoad).sum ≤ 2 ∧ (cs.map Cli.wStart).sum ≤ 4 ∧ (cs.map Cli.wFinish).sum ≤ 4 ∧ cs.length ≤ 10) :
    WithinP l (line (RG := RG) qs a) (fun _ => []) c nCli (2 ^ 61) := by
  have p : (Shake.pad [1]).length = 1 := by rw [Shake.length_pad]; rfl
  have z : (line (RG := RG) qs a).Cost (Sum.elim (fun _ => 0) fun _ => 0) 0 :=
    cost_line 0 0 0 (fun _ => rfl) rfl (by simp) le_rfl
  have k (w : Cli Unit → ℕ) (n) (e : ∀ x, (((qs x).flatMap c).map w).sum ≤ n) :
      Calls (line (RG := RG) qs a) (fun q => ((c q).map w).sum) n :=
    cost_line 0 0 n (fun _ => rfl) rfl (fun x => by
      refine le_of_eq_of_le ?_ (e x); induction qs x <;> simp_all) (by omega)
  refine ⟨⟨cost_line 1 1 0 (fun _ => rfl) rfl (by simp) le_rfl, z, z, z, z, z, z, z, k _ _ fun x => (h x).1,
    k _ _ fun x => (h x).2.1, k _ _ fun x => (h x).2.2.1⟩, cost_line 1 1 (2 ^ 57 * 10) (fun _ => rfl) p (fun x => ?_) (by norm_num),
    cost_line 0 0 0 (fun _ => rfl) (if_neg (by rw [show Shake.sponge.pad = Shake.pad from rfl, p]; omega))
      (fun x => (List.sum_eq_zero fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl).le) le_rfl⟩
  have := (h x).2.2.2
  show ((qs x).map fun q => 0 + 2 ^ 57 * (c q).length).sum ≤ _
  simp only [List.length_flatMap, zero_add] at this ⊢
  rw [List.sum_map_mul_left]; omega

/-- Each kind of call in the games against clients, with strings taken from the hash value. -/
theorem clients {l} (hl : 1 ≤ l) (a : α) {I} (x : Word → I) {R₀ R₁ R₂ R₃} :
    AtClientsP l (line (RG := R₀) (fun w => [.load (.full (bytesOfLane w) none), .load (.short (bytesOfLane w) [1]),
      .start 0 [] (x w), .start 1 [] (x w), .finish 0 (bytesOfLane w), .finish 1 []]) a) nCli (2 ^ 61) ∧
    WithinP l (line (RG := R₁) (fun w => [.load (.full (bytesOfLane w) none), .req 0 0 [] [[1]] [bytesOfLane w],
      .fin 0 false [], .fin 0 true (bytesOfLane w)]) a) (fun _ => []) Pop2.calls nCli (2 ^ 61) ∧
    WithinP l (line (RG := R₂) (fun w => [.load (.full (bytesOfLane w) none), .start [] [] fun i => (0, [[BitVec.ofNat 8 i]]),
      .finish 0 (bytesOfLane w), .reveal fun _ => (0, 0)]) a) (fun _ => []) Batch.calls nCli (2 ^ 61) ∧
    WithinP l (line (RG := R₃) (fun w => [.load (.full (bytesOfLane w) none), .start 0 [] [], .start 0 [] [], .start 0 [] [],
      .finish 0 (bytesOfLane w), .finish 1 [], .finish 2 [], .show 2, .challenge 0 [1]]) a) (fun _ => []) Unlink.calls nCli (2 ^ 61) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine within_line hl a fun _ => ?_ <;>
    simp [Cli.shape, Pop2.calls, Batch.calls, Unlink.calls, Cli.wLoad, Cli.wStart, Cli.wFinish]

set_option exponentiation.threshold 600 in
/-- The counts fit T = 2^46 with R = 2^20 errors, also with traces, and the price of the model is small. -/
theorem clients_prices : nCli.work + 2 ^ 14 * nCli.finish + 2 ^ 20 ≤ 2 ^ 46 ∧
    (nCli.told (2 ^ 20)).work + 2 ^ 14 * nCli.finish + 2 ^ 20 ≤ 2 ^ 46 ∧ slack (2 ^ 62) ≤ 1 / 2 ^ 388 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [slack, ← toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
  norm_num

/-! ### The timed claims -/

/-- Asks for a key, ticks, calls the permutation, hashes, sends a request and tests an output, all on earlier answers. -/
def forger : timedP.Adv Srv (Srv.Ans L) Forgery :=
  .query (.inr (.key none)) fun _ => .query (.inl (.inl (.inl (5 : ℕ)))) fun _ =>
    .query (.inl (.inl (.inr (.fwd Shake.sponge.iv)))) fun y => .query (.inl (.inr (bytesOfLane (y.1 0)))) fun h =>
    .query (.inr (.eval 0 [] (bytesOfLane (h 0)))) fun _ => .query (.inr (.check 0 [] [1] (bytesOfLane (h 1)))) fun _ =>
    .pure (0, [], [([1], bytesOfLane (h 2))])

theorem pad_lane (w : Word) : (Shake.pad (bytesOfLane w)).length = 1 := by rw [Shake.length_pad, length_bytesOfLane]

theorem short {l} (hl : 1 ≤ l) (w : Word) : Shake.sponge.long l (.inr (bytesOfLane w)) ≤ 0 :=
  (if_neg (by rw [show Shake.sponge.pad = Shake.pad from rfl, pad_lane]; omega)).le

theorem ble {a b : ℕ} (h : a.ble b = true := by rfl) : a ≤ b := Nat.le_of_ble_eq_true h

theorem one (w : Word) : Shake.sponge.calls (.inr (bytesOfLane w)) ≤ 1 := by
  rw [Sponge.calls, Sum.elim_inr, show Shake.sponge.pad = Shake.pad from rfl, pad_lane]

theorem at_call {A B : Type} {f : A → ℕ} {g : B → ℕ} {q c} (h : g q ≤ c) : Sum.elim f g (.inr q) ≤ c := h

/-- Ticks are free once they are dropped. -/
theorem cost_silent {A : timedP.Adv G RG α} {u : Rpm.E ⊕ Final.Bytes → ℕ} {w : G → ℕ} {n}
    (h : A.Cost (Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun e => u (.inl e)) fun b => u (.inr b)) w) n) :
    (silent A).Cost (Sum.elim u w) n := by
  refine Cost.map (Cost.sim ?_ h _) _
  rintro (((_ | _) | _) | _) _
  exacts [.pure .., .query' (fun _ => .pure _ 0) le_rfl, .query' (fun _ => .pure _ 0) le_rfl, .query' (fun _ => .pure _ 0) le_rfl]

theorem bound_forger {w n P} (b e c : ℕ) (hb : ∀ v, w (.inl (.inr (bytesOfLane v))) ≤ b)
    (he : ∀ v, w (.inr (.eval 0 [] (bytesOfLane v))) ≤ e) (hc : ∀ v, w (.inr (.check 0 [] [1] (bytesOfLane v))) ≤ c)
    (hn : w (.inr (.key none)) + w (.inl (.inl (.inl (5 : ℕ)))) + w (.inl (.inl (.inr (.fwd Shake.sponge.iv)))) + b + e + c ≤ n)
    (p : ∀ v, P (0, [], [([1], bytesOfLane v)])) : (forger (L := L)).Bound w n P :=
  Timed.pay _ le_rfl fun _ => Timed.pay _ le_rfl fun _ => Timed.pay _ le_rfl fun _ => Timed.pay b (hb _) fun _ =>
    Timed.pay e (he _) fun _ => Timed.pay c (hc _) fun _ => p _

/-- The premises of the field `omu` of `SharpP`. -/
theorem omu_premises (d : Aeneas.Std.Usize) (hd : 2 ^ 15 ≤ d.val) (hd' : 136 * d.val < 2 ^ 30) :
    let n : Count := ⟨2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩; let x : Extra := ⟨1, 20, 0⟩
    AtServersP d.val (silent (forger (L := L))) { n with check := x.tests } (2 ^ 59) ∧ Checks (coded d (forger (L := L))) x 20 ∧
      WideP (forger (L := L)) srvNums srvStrs forged (1 - ·.wCheck) n 5 50 ∧ Cost.Words isTickP (forger (L := L)) ∧
      strings n + (32 + 70) * x.tests ≤ 2 ^ 44 := by
  have k {w n} (b e c : ℕ) hb he hc hn : (forger (L := L)).Cost w n := cost_of (bound_forger b e c hb he hc hn fun _ => trivial)
  have g {v : Srv → ℕ} {n} (e c : ℕ) (he : ∀ x, v (.eval 0 [] x) = e) (hc : ∀ x, v (.check 0 [] [1] x) = c) (hn : v (.key none) + e + c ≤ n) :
      Calls (forger (L := L)) v n ∧ Calls (silent (forger (L := L))) v n :=
    ⟨k 0 e c (fun _ => le_rfl) (fun _ => (he _).le) (fun _ => (hc _).le) hn,
      cost_silent (k 0 e c (fun _ => le_rfl) (fun _ => (he _).le) (fun _ => (hc _).le) hn)⟩
  have z {v : Srv → ℕ} {n} (he : ∀ x, v (.eval 0 [] x) = 0) (hc : ∀ x, v (.check 0 [] [1] x) = 0) hn :
      Calls (silent (forger (L := L))) v n := (g 0 0 he hc hn).2
  refine ⟨⟨⟨cost_silent (k 1 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ble),
      z (fun _ => rfl) (fun _ => rfl) ble, z (fun _ => rfl) (fun _ => rfl) ble, (g 1 0 (fun _ => rfl) (fun _ => rfl) ble).2,
      z (fun _ => rfl) (fun _ => rfl) ble, (g 0 1 (fun _ => rfl) (fun _ => rfl) ble).2, z (fun _ => rfl) (fun _ => rfl) ble,
      z (fun _ => rfl) (fun _ => rfl) ble, z (fun _ => rfl) (fun _ => rfl) ble, z (fun _ => rfl) (fun _ => rfl) ble,
      z (fun _ => rfl) (fun _ => rfl) ble⟩,
    cost_silent (k 1 (2 ^ 57) (2 ^ 57) one (fun _ => at_call (by simp [Srv.keccaks])) (fun _ => at_call (by simp [Srv.keccaks]))
      (show 2 ^ 57 + 0 + 2 ^ 57 * 0 + 0 + 1 + 1 + 2 ^ 57 + 2 ^ 57 ≤ 2 ^ 59 by norm_num)),
    cost_silent (k 0 0 0 (short (by omega)) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl)⟩,
    ⟨Emul.calls _ (g 0 1 (fun _ => rfl) (fun _ => rfl) ble).1, Emul.calls _ (k 0 0 12 (fun _ => le_rfl) ?_ ?_ ble),
      Emul.calls _ (g 0 0 (fun _ => rfl) (fun _ => rfl) ble).1, ?_⟩,
    ⟨⟨k 0 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ble, ?_⟩,
      Cost.mono (g (n := 2) 1 0 (fun _ => rfl) (fun _ => rfl) ble).1 (by norm_num), by decide⟩, ?_, by decide⟩
  case refine_3 =>
    have z : Sim.wT 0 (fun _ => 0) = fun _ => 0 := by funext q; cases q <;> simp [Sim.wT]
    refine z ▸ Sim.bound_adv (a := 0) (u := fun _ => 0) (U := 0) d (by scalar_tac) (fun _ _ => le_rfl)
      (bound_forger 0 11 0 (fun _ => le_rfl) (fun v => show 1 * (size [[], bytesOfLane v] + 1) ≤ 11 from ?_)
        (fun _ => (Nat.zero_mul _).le) (show 1 + 0 + (0 * _ + 0) + 0 + 11 + 0 ≤ 20 by omega) ?_)
    all_goals simp [size, forged, length_bytesOfLane]
  case refine_4 =>
    intro w
    refine bound_forger 10 11 13 ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only [Sum.elim]
    all_goals simp [w, srvNums, srvStrs, size, forged, length_bytesOfLane]
  case refine_5 =>
    iterate 6 refine .query _ _ fun _ => ?_
    exact .pure _
  all_goals simp [Srv.wCheck, srvStrs, size, length_bytesOfLane]

/-- Passwords of eight uniform bytes. -/
noncomputable def law : PMF Final.Bytes := (PMF.uniformOfFintype Word).map bytesOfLane

theorem law_guessable (g : ℕ) : Guessable law g (g / 2 ^ 64) := by
  refine ⟨⟨8, fun x h => ?_⟩, fun s h => ?_⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact length_bytesOfLane w
  rw [law, show ∀ (p : PMF Word) f E, Pr (p.map f) E = Pr p fun a => E (f a) from fun _ _ _ => PMF.toOuterMeasure_map_apply ..]
  refine (PMF.toOuterMeasure_mono _ fun w m => ?_).trans ((pr_uniform_mem (s.toList.map laneOfBytes)).trans ?_)
  · exact List.mem_map.2 ⟨_, Finset.mem_toList.2 m.1, Hash.laneOfBytes_bytesOfLane w⟩
  · simp only [List.length_map, Finset.length_toList, div_eq_mul_inv]
    gcongr; rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]; norm_num

/-- What both programs do once the password is set: a key, a stolen output, the permutation, a hash call, a test of a guess,
and a session of the victim's client. -/
def after (e : ∀ q : Pw, G) : timedP.Adv G RG Final.Bytes :=
  .query (.inr (e (.srv (.key none)))) fun _ => .query (.inr (e (.steal 0 []))) fun _ =>
    .query (.inl (.inl (.inr (.fwd Shake.sponge.iv)))) fun y => .query (.inl (.inr (bytesOfLane (y.1 0)))) fun h =>
    .query (.inr (e (.srv (.value 0 [] (bytesOfLane (h 0)))))) fun _ => .query (.inr (e (.cli (.load (.full [1] none))))) fun _ =>
    .query (.inr (e (.cli (.start 0 [] ())))) fun _ => .pure (bytesOfLane (h 1))
noncomputable def thief : timedP.Adv Pw (Pw.Ans L) Final.Bytes := .query (.inr (.enrol law)) fun _ => after id
noncomputable def drawer : timedP.Adv Told (Told.Out L) Final.Bytes :=
  .query (.inl (.inl (.inl (1 : ℕ)))) fun _ => .sample (PMF.uniformOfFintype Word) fun w =>
    .query (.inr (.set (bytesOfLane w))) fun _ => after .pw

theorem bound_after {f : Pw → G} {w n} {P : Final.Bytes → Prop} (b e : ℕ) (hb : ∀ v, w (.inl (.inr (bytesOfLane v))) ≤ b)
    (he : ∀ v, w (.inr (f (.srv (.value 0 [] (bytesOfLane v))))) ≤ e)
    (hn : w (.inr (f (.srv (.key none)))) + w (.inr (f (.steal 0 []))) + w (.inl (.inl (.inr (.fwd Shake.sponge.iv)))) + b + e +
      w (.inr (f (.cli (.load (.full [1] none))))) + w (.inr (f (.cli (.start 0 [] ())))) ≤ n)
    (p : ∀ v, P (bytesOfLane v)) : (after (RG := RG) f).Bound w n P :=
  Timed.pay _ le_rfl fun _ => Timed.pay _ le_rfl fun _ => Timed.pay _ le_rfl fun _ => Timed.pay b (hb _) fun _ =>
    Timed.pay e (he _) fun _ => Timed.pay _ le_rfl fun _ => Timed.pay _ le_rfl fun _ => p _

/-- The premises of the field `password` of `SharpP`, for a law on which the game can be won and `p` is small. -/
theorem password_premises (d : ℕ) (hd : 1 ≤ d) : let n : Count := ⟨2, 1, 0, 0, 2, 0, 0, 0, 1, 1, 0⟩
    WithinP d (silent (thief (L := L))) Pw.srvCalls Pw.cliCalls n (2 ^ 60) ∧ AlikeP (drawer (L := L)) (drawnP thief) ∧
      Within (silent (drawer (L := L))) Told.srvCalls Told.cliCalls n ∧ Says (drawer (L := L)) toldStrs Told.spare 1 40 ∧
      WideP (drawer (L := L)) toldNums toldStrs (fun _ => []) (fun _ => 1) n 1 50 ∧ Cost.Words isTickP (drawer (L := L)) ∧
      strings n + 70 * n.hash ≤ 2 ^ 47 ∧ Guessable law (1 + 1) ((1 + 1 : ℕ) / 2 ^ 64) := by
  have a {w n} (z : w (.inr (.enrol law)) = 0) (b e : ℕ) hb he hn : (thief (L := L)).Cost w n :=
    .query' (fun _ => cost_of (bound_after (n := n) b e hb he hn fun _ => trivial)) (by omega)
  have k {w n m} (t c : ℕ) (ht : w (.inl (.inl (.inl (1 : ℕ)))) = t) (hc : ∀ v, w (.inr (.set (bytesOfLane v))) ≤ c) (b e : ℕ) hb he hn
      (l : t + c + m ≤ n) : (drawer (L := L)).Cost w n :=
    .query' (n := c + m) (fun _ => .sample _ _ _ fun v => .query'
      (fun _ => cost_of (bound_after (n := m) b e hb he hn fun _ => trivial)) (by have := hc v; omega)) (by omega)
  refine ⟨⟨⟨cost_silent (a rfl 1 0 (fun _ => le_rfl) (fun _ => le_rfl) ble), ?_, ?_, ?_,
      cost_silent (a rfl 0 1 (fun _ => le_rfl) (fun _ => le_rfl) ble), ?_, ?_, ?_, ?_, ?_, ?_⟩,
      cost_silent (a (show 0 + 2 ^ 57 * 0 = 0 by norm_num) 1 (2 ^ 57) one
        (fun _ => at_call (by simp [Srv.keccaks, Pw.srvCalls, Pw.cliCalls])) (show 2 ^ 57 + 0 + 2 ^ 57 * 0 +
        (2 ^ 57 + 0 + 2 ^ 57 * 0) + 1 + 1 + 2 ^ 57 + (0 + 2 ^ 57 * 1) + (0 + 2 ^ 57 * 1) ≤ 2 ^ 60 by norm_num)),
      cost_silent (a rfl 0 0 (short hd) (fun _ => le_rfl) le_rfl)⟩, fun _ g t => ?_,
    ⟨cost_silent (k 0 0 rfl (fun _ => le_rfl) 1 0 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble), ?_, ?_, ?_,
      cost_silent (k 0 0 rfl (fun _ => le_rfl) 0 1 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨k 0 1 rfl (fun _ => le_rfl) 0 0 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble,
      k 0 10 rfl ?_ 0 11 (fun _ => le_rfl) ?_ le_rfl ble⟩,
    ⟨⟨k 1 0 rfl (fun _ => le_rfl) 0 0 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble, ?_⟩,
      Cost.mono (k (n := 6) 0 1 rfl (fun _ => le_rfl) 0 1 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble) (by norm_num), by decide⟩, ?_, by decide, law_guessable _⟩
  iterate 9 exact cost_silent (a rfl 0 0 (fun _ => le_rfl) (fun _ => le_rfl) ble)
  · show PMF.bind _ _ = PMF.bind (PMF.map bytesOfLane _) _
    rw [PMF.bind_map]; rfl
  iterate 9 exact cost_silent (k 0 0 rfl (fun _ => le_rfl) 0 0 (fun _ => le_rfl) (fun _ => le_rfl) le_rfl ble)
  iterate 2 simp [toldStrs, srvStrs, size, length_bytesOfLane]
  · intro w
    refine Timed.pay 0 le_rfl fun _ _ => Timed.pay 10 ?_ fun _ => bound_after 10 11 ?_ ?_ ?_ ?_
    all_goals try dsimp only [Sum.elim]
    all_goals simp [w, toldNums, toldStrs, srvNums, srvStrs, size, length_bytesOfLane]
  · refine .word _ _ le_rfl fun _ _ => ?_
    iterate 8 refine .query _ _ fun _ => ?_
    exact .pure _

/-- The two fields at these adversaries. -/
noncomputable def sharp {Z r d Γ S Y M k} (H : SharpP (Z := Z) (Leak := L) r d Γ S Y M k) (hr : r.weight ≤ 70)
    (hd : 2 ^ 15 ≤ d.val) (hd' : 136 * d.val < 2 ^ 30) :=
  let o := omu_premises (L := L) d hd hd'
  let p := password_premises (L := L) d.val (by omega)
  And.intro (H.omu _ _ _ _ (2 ^ 44) _ _ _ o.1 o.2.1 o.2.2.1 (by decide) (by decide) rfl rfl rfl
      (le_trans (by gcongr) o.2.2.2.2))
    (H.password 1 ((1 + 1 : ℕ) / 2 ^ 64) _ _ _ _ (2 ^ 47) _ _ _ _ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 (by decide) (by decide)
      (le_trans (by gcongr) p.2.2.2.2.2.2.1))

/-- A program that hands over the empty password is not alike. -/
theorem not_alike : ¬ AlikeP (.query (.inr (.set [])) fun _ => after .pw) (drawnP (thief (L := L))) := fun h => by
  have i : ∀ q, Nonempty (SumR (SumR Rpm.RE fun _ : Final.Bytes => Block) (Told.Out L) q) := by
    rintro ((_ | _) | ((q | _ | _ | _ | _ | q) | _))
    · exact ⟨Shake.sponge.iv⟩
    all_goals first | infer_instance | (cases q <;> infer_instance)
  let g q (t : ℕ) : PMF (_ × ℕ) := .pure ((i q).some, match q with | .inr (.set x) => x.length | _ => t)
  have e t : ((silent (after (RG := Told.Out L) .pw)).run g t).map Prod.snd = .pure t := by
    have : ∃ v, (silent (after (RG := Told.Out L) .pw)).run g t = .pure (v, t) :=
      ⟨_, by iterate 7 refine (PMF.pure_bind ..).trans ?_
             rfl⟩
    obtain ⟨v, e⟩ := this
    rw [e, PMF.pure_map]
  have s x : ((Comp.query (.inr (.set x)) fun _ => silent (after .pw)).run g 1).map Prod.snd = .pure x.length :=
    (congrArg _ (PMF.pure_bind ..)).trans (e _)
  have a : silent (drawnP (thief (L := L))) = .sample law fun x => .query (.inr (.set x)) fun _ => silent (after .pw) := rfl
  have b : silent (RG := Told.Out L) (.query (.inr (.set [])) fun _ => after .pw) =
      .query (.inr (.set [])) fun _ => silent (after .pw) := rfl
  have := congrArg (PMF.map Prod.snd) (h ℕ g 1)
  rw [a, b, s, Comp.run, PMF.map_bind] at this
  simp only [s, law, PMF.bind_map, Function.comp_def, length_bytesOfLane, PMF.bind_const] at this
  simpa using congrArg (0 ∈ ·.support) this

end Sylvanite.Witness.PremPerm
