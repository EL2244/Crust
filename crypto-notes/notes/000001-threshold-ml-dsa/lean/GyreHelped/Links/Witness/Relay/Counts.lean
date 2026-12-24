import GyreHelped.Links.Witness.Relay.Program
import GyreHelped.Links.Witness.Signs.Counts
import GyreHelped.Links.Witness.Signs.Rounds
import GyreHelped.Engine.Witness.Relay.Counts
/-! # How many moves the relay makes

Key generation has at most 100 nodes and a signing batch at most 57, and the relay makes at most `2M + 1` moves at each node. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open GyreHelped.Engine.Witness (keySkeleton batch_coins each_sum first_sum)
open Luck (c0_bind c0_each)

/-! ## Nodes -/

section Nodes
variable {k m n : ℕ} {S α β γ : Type}
/-- Along any inputs the plan has at most `n` nodes. -/
def Nodes : Plan k S α → ℕ → Prop
  | .deal _ _ c, n | .take c, n | .echo c, n => 1 ≤ n ∧ Nodes c (n - 1)
  | .show _ c, n => 1 ≤ n ∧ ∀ o, Nodes (c o) (n - 1)
  | .list _ c, n | .sealed _ c, n => 1 ≤ n ∧ ∀ o, Nodes (c o) (n - 1)
  | .coin _ c, n => 1 ≤ n ∧ ∀ o, Nodes (c o) (n - 1)
  | .pass _, _ | .stop, _ => True
/-- Along any answers the circuit has at most `n` rounds. -/
def Depth : Circ k S α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ c, n => 1 ≤ n ∧ ∀ o, Depth (c o) (n - 1)
theorem Nodes.mono : ∀ {c : Plan k S α} {m n : ℕ}, Nodes c m → m ≤ n → Nodes c n
  | .deal .., _, _, h, e | .take _, _, _, h, e | .echo _, _, _, h, e => ⟨h.1.trans e, h.2.mono (by omega)⟩
  | .show .., _, _, h, e | .list .., _, _, h, e | .sealed .., _, _, h, e | .coin .., _, _, h, e => ⟨h.1.trans e, fun o => (h.2 o).mono (by omega)⟩
  | .pass _, _, _, _, _ | .stop, _, _, _, _ => trivial
theorem Nodes.bind {f : α → Plan k S β} (hf : ∀ a, Nodes (f a) n) : ∀ {c : Plan k S α} {m : ℕ}, Nodes c m → Nodes (c.bind f) (m + n)
  | .deal .., _, h | .take _, _, h | .echo _, _, h => ⟨by have := h.1; omega, (Nodes.bind hf h.2).mono (by have := h.1; omega)⟩
  | .show .., _, h | .list .., _, h | .sealed .., _, h | .coin .., _, h =>
    ⟨by have := h.1; omega, fun o => (Nodes.bind hf (h.2 o)).mono (by have := h.1; omega)⟩
  | .pass a, _, _ => (hf a).mono (Nat.le_add_left ..)
  | .stop, _, _ => trivial
theorem Nodes.ite {P : Prop} [Decidable P] {c d : Plan k S α} (hc : Nodes c n) (hd : Nodes d n) : Nodes (if P then c else d) n := by
  split_ifs <;> assumption
theorem Depth.mono : ∀ {c : Circ k S α} {m n : ℕ}, Depth c m → m ≤ n → Depth c n
  | .ret _, _, _, _, _ => trivial
  | .ask .., _, _, h, e => ⟨h.1.trans e, fun o => (h.2 o).mono (by omega)⟩
theorem Depth.map (g : α → β) : ∀ {c : Circ k S α} {n : ℕ}, Depth c n → Depth (c.map id g) n
  | .ret _, _, _ => trivial
  | .ask .., _, h => ⟨h.1, fun o => (h.2 o).map g⟩
theorem Depth.pair : ∀ {c : Circ k S α} {d : Circ k S β} {n : ℕ}, Depth c n → Depth d n → Depth (c.pair d) n
  | .ret _, _, _, _, hd => hd.map _
  | .ask .., .ret _, _, hc, _ => hc.map _
  | .ask .., .ask .., _, hc, hd => ⟨hc.1, fun _ => Depth.pair (hc.2 _) (hd.2 _)⟩
theorem Depth.all : ∀ {B : ℕ} {c : Fin B → Circ k S α}, (∀ b, Depth (c b) n) → Depth (Circ.all B c) n
  | 0, _, _ => trivial
  | _ + 1, _, h => ((h 0).pair (Depth.all fun b => h b.succ)).map _
theorem nodes_circ {K : γ → List (Show S × (Fin k → Fq)) → Plan k S α} (hK : ∀ a log, Nodes (K a log) m) :
    ∀ {c : Circ k S γ} {n} (log), Depth c n → Nodes (c.plan K log) (n + m)
  | .ret a, _, log, _ => (hK a log).mono (Nat.le_add_left ..)
  | .ask .., _, _, h => ⟨by have := h.1; omega, fun o => (nodes_circ hK _ (h.2 o)).mono (by have := h.1; omega)⟩
variable [AddCommGroup S] [Module Fq S]
theorem depth_opens {P : Type} [DecidableEq P] (l : List P) {sh : P → Show S} {f : (P → Fin k → Fq) → Circ k S β}
    (hf : ∀ a, Depth (f a) n) : Depth (Circuit.opens l sh >>= f) (n + 1) := by
  unfold Circuit.opens
  split_ifs
  exacts [(hf _).mono (Nat.le_succ _), ⟨by omega, fun _ => hf _⟩]
attribute [local irreducible] Circuit.opens in
theorem depth_groups (pub : (Fin k → Fq) →ₗ[Fq] S) (B A τ) : Depth (Circuit.groups pub B A τ) 13 := by
  refine Depth.all fun b => ?_
  rw [Circuit.prepare, Circuit.prepareBy_eq]
  iterate 13 refine depth_opens _ fun _ => ?_
  trivial
variable {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S}
theorem nodes_fold {τ' : ℕ → S} {f K lo : ℕ} {a b : Ext S} {i len : ℕ} {u v : ℕ → Ext S} {y : Ext S}
    {c : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} (h : ∀ i r u v y, Nodes (c i r u v y) m) :
    Nodes (fold g pub τ' f K lo a b i len u v y c) (m + 4) :=
  ⟨by omega, fun _ => ⟨by omega, by omega, fun _ => ⟨by omega, fun _ => Nodes.ite trivial (h ..)⟩⟩⟩
theorem nodes_folds {τ' : ℕ → S} {last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} (hl : ∀ i F G H, Nodes (last i F G H) m) :
    ∀ fuel f i len u v y, Nodes (foldsTo g pub τ' last fuel f i len u v y) (m + fuel * 4)
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _ => Nodes.ite ((nodes_fold fun _ _ _ _ _ => nodes_folds hl fuel ..).mono (by omega))
      ((nodes_fold fun _ _ _ _ _ => hl ..).mono (by omega))
theorem nodes_batch (a b : ℕ) (τ τ' : ℕ → S) {c : Circ g.κ S α} (h : Depth c n) : Nodes (batch g pub a b τ τ' c) (n + 44) := by
  unfold batch
  refine Nodes.ite trivial ⟨by omega, by omega, nodes_circ (m := 42) (fun a log => ?_) _ h⟩
  simp only [check_to]
  unfold checkTo
  refine Nodes.ite trivial ⟨by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by omega, fun _ =>
    nodes_folds (m := 4) (fun i F G H => ?_) 8 _ _ _ _ _ _⟩⟩
  exact ⟨by omega, by omega, fun _ => ⟨by omega, fun _ => Nodes.ite ⟨le_rfl, trivial⟩ trivial⟩⟩
end Nodes

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {r : Run p} {t : TaskNo p}
theorem nodes_key : Nodes (keySkeleton p E sl) 100 := by
  refine ⟨by omega, by omega, Nodes.bind (n := 52) (m := 46) (fun o => ?_)
    (nodes_batch (g := Key.geo p.M p.h) (n := 2) _ _ _ _ ⟨by omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)⟩
  cases o with
  | none => trivial
  | some o =>
    refine ⟨by omega, fun _ => ⟨by omega, fun δ => ⟨by omega, by omega, fun _ => Nodes.ite ⟨by omega, fun pr => Nodes.ite
      ⟨by omega, fun pt => ?_⟩ trivial⟩ trivial⟩⟩⟩
    refine Nodes.bind (n := 1) (m := 45) (fun _ => ?_) (nodes_batch (g := Key.geo p.M p.h) (n := 1) _ _ _ _ ⟨le_rfl, fun _ => trivial⟩)
    exact ⟨le_rfl, trivial⟩
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
theorem nodes_sign (A : Mat) : Nodes (signOn (0 : _ →ₗ[Fq] Unit) t A 0 0) 57 := by
  unfold signOn; exact nodes_batch (g := p.toGeometry) _ _ _ _ (depth_groups ..)

/-! ## All moves -/

theorem steps_tame (pid st) : Tame (steps pid st : Prg p L κ _) p.M :=
  (Tame.each (f := fun j => play (.step (pid j) (st j))) fun _ => .play rfl).mono (by omega)
theorem drive_tame {k : ℕ} {γ : Type} (node pid hold) (c : Plan k Unit γ) :
    ∀ D n, Nodes c n → Tame (drive node pid hold c D : Prg p L κ _) (n * (2 * p.M + 1)) := by
  have e {n : ℕ} (h : 1 ≤ n) : p.M + (p.M + (1 + (n - 1) * (2 * p.M + 1))) ≤ n * (2 * p.M + 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h; simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  induction c with
  | deal _ _ c ih | take c ih =>
    exact fun D n h => ((steps_tame ..).bind fun _ => (Tame.hashOf _).bind fun _ => ih _ _ h.2).mono
      (by have := e h.1; omega)
  | echo c ih =>
    exact fun D n h => ((steps_tame ..).bind fun _ => (steps_tame ..).bind fun _ => (Tame.hashOf _).bind fun _ => ih _ _ h.2).mono
      (e h.1)
  | «show» v c ih | list v c ih | sealed v c ih =>
    exact fun D n h => ((steps_tame ..).bind fun _ => (steps_tame ..).bind fun _ =>
      (Tame.hashOf _).bind fun _ => ih _ _ _ (h.2 _)).mono (e h.1)
  | coin t c ih =>
    exact fun D n h => ((Tame.play (mv := .oracle (.coin ..)) rfl).bind fun _ => (steps_tame ..).bind fun _ =>
      ih _ _ _ (h.2 _)).mono (by have := e h.1; omega)
  | pass a => exact fun _ _ _ => .pure ..
  | stop => exact fun _ _ _ => .pure ..
variable (p) in
/-- The count of the signer's moves. -/
def moves : ℕ := 320 * p.M + 11 * p.N + 164
variable {T : Finset (Fin p.N)} {level : ℕ} {senders : Finset (Fin p.M)} {l : Fin p.κ} {msg : Bytes}
attribute [local irreducible] keySkeleton signOn drive in
theorem relaySigner_tame (keys) : Tame (relaySigner H E sl r t T level senders l msg keys : Prg p L κ _) (moves p) := by
  refine .mono (m := ((p.M + p.N) * 1 + (p.M + p.N) * 1 + (p.M * 1 + (p.N * (1 + 1) + (1 + (100 * (2 * p.M + 1) + (1 + (p.N * 1 + 0)))))) +
    (p.M * 1 + (p.M * 1 + (1 + 0)) + (57 * (2 * p.M + 1) + 0))) + (p.M + 6 * p.N + 4 + 0)) ?_ (by unfold moves; omega)
  refine .bind (.bind (.bind (.bind (.forEach _ _ fun _ => .play rfl) fun _ => .forEach _ _ fun _ => .play rfl) fun _ =>
    .bind (.each fun _ => .play rfl) fun _ => .bind (.each fun _ => ?_) fun _ => .bind (.hashOf _) fun _ =>
    .bind (drive_tame _ _ _ _ _ _ nodes_key) fun _ => .bind (.hashOf _) fun _ => .bind (.each fun _ => ?_) fun _ => .pure ..) fun _ =>
    .bind (.bind (.each fun _ => .play rfl) fun _ => .bind (.each fun _ => .play rfl) fun _ => .bind (.hashOf _) fun _ => .pure ..) fun _ =>
    .bind (drive_tame _ _ _ _ _ _ (nodes_sign _)) fun _ => .pure ..) fun _ => (coord_tame ..).bind fun _ => .pure ..
  · split; exacts [.pure .., (Tame.play rfl).bind fun _ => (Tame.play rfl).map _]
  · split; exacts [.pure .., .play rfl]

/-! ## Moves of one kind -/

/-- The moves that `o` marks are at most: coins (weight `a`), tosses (`b`), step 3 of helper `j` (`f j`), its start (`g j`), and moves of the hand-off
and the rounds. -/
structure Tally (o : Move p L κ → Bool) (a b : ℕ) (f g : Fin p.M → ℕ) : Prop where
  step : ∀ n st, st ≠ .toss → o (.step n st) = false
  coin : ∀ d t, (o (.oracle (.coin d t))).toNat ≤ a
  toss : ∀ n, (o (.step n .toss)).toNat ≤ b
  third : ∀ j r c τ, (o (.third (.inl j) r c τ)).toNat ≤ f j
  start : ∀ j r t, (o (.start j r t)).toNat ≤ g j
  rest : ∀ mv, (match mv with
    | .oracle (.hash _) | .first .. | .second .. | .third (.inr _) .. | .receive .. | .join .. => True
    | _ => False) → o mv = false
section Tally
variable {o : Move p L κ → Bool} {a b : ℕ} {f g : Fin p.M → ℕ} (h : Tally o a b f g)
theorem zero_bind {α β : Type} {c : Prg p L κ α} {f : α → Prg p L κ β} {n} (hc : c.Calls o 0) (hf : ∀ x, (f x).Calls o n) :
    (c >>= f).Calls o n := hc.bind_le hf (by omega)
theorem play_zero {mv : Move p L κ} (e : o mv = false) : (play mv).Calls o 0 := .call_zero e 0
include h
theorem Tally.hash (x : Node p) : (hashOf x : Prg p L κ _).Calls o 0 := play_zero (mv := .oracle (.hash x)) (h.rest _ trivial)
theorem Tally.steps (pid) {st : Fin p.M → Step p} (e : ∀ j, st j ≠ .toss) : (steps pid st : Prg p L κ _).Calls o 0 :=
  c0_each fun j => play_zero (h.step _ _ (e j))
theorem Tally.drive {k : ℕ} {γ : Type} (node pid hold) (c : Plan k Unit γ) :
    ∀ D m, Engine.Witness.Coins c m → (drive node pid hold c D : Prg p L κ _).Calls o (m * (a + p.M * b)) := by
  induction c with
  | deal _ _ c ih | take c ih =>
    exact fun D m e => zero_bind (h.steps _ (by simp)) fun _ => zero_bind (h.hash _) fun _ => ih _ _ e
  | echo c ih =>
    exact fun D m e => zero_bind (h.steps _ (by simp)) fun _ => zero_bind (h.steps _ (by simp)) fun _ =>
      zero_bind (h.hash _) fun _ => ih _ _ e
  | «show» v c ih | list v c ih | sealed v c ih =>
    exact fun D m e => zero_bind (h.steps _ (by simp)) fun _ =>
      zero_bind (h.steps _ (by simp)) fun _ => zero_bind (h.hash _) fun _ => ih _ _ _ (e _)
  | coin t c ih =>
    intro D m e
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := e.1; omega⟩
    exact ((Prog.Calls.call _).mono (h.coin ..)).bind_le (b := p.M * b + m * (a + p.M * b)) (fun x => Prog.Calls.bind
      (Prog.Calls.each fun j => (Prog.Calls.call _).mono (h.toss _)) fun _ => ih x _ m (e.2 x)) (by ring_nf; rfl)
  | pass a => exact fun _ _ _ => .pure ..
  | stop => exact fun _ _ _ => .pure ..
attribute [local irreducible] keySkeleton signOn Witness.drive in
theorem Tally.relay (keys) : (relay E sl r t keys : Prg p L κ _).Calls o (∑ j, f j + ∑ j, g j + 31 * (a + p.M * b)) := by
  have z {mv : Move p L κ} {P : Prop} [Decidable P] {y} (e : o mv = false) : (if P then play mv else pure y).Calls o 0 :=
    (play_zero e).ite trivial
  have z' {mv : Move p L κ} {P : Prop} [Decidable P] {y} (e : o mv = false) : (if P then pure y else play mv).Calls o 0 :=
    Prog.Calls.ite trivial (play_zero e)
  have key : (relayKey E sl r keys : Prg p L κ _).Calls o (∑ j, f j + 21 * (a + p.M * b)) := by
    unfold relayKey linkUp₂
    refine zero_bind (zero_bind (c0_each fun _ => z (h.rest _ trivial)) fun _ => c0_each fun _ => z (h.rest _ trivial)) fun _ => ?_
    refine Prog.Calls.bind (each_sum fun j => (Prog.Calls.call _).mono (h.third ..)) fun _ => zero_bind (c0_each fun _ => ?_) fun _ => ?_
    · exact Prog.Calls.ite (.pure ..) (c0_bind (play_zero (h.rest (.third ..) trivial)) fun _ => (play_zero (h.step _ .deal (by simp))).map)
    refine zero_bind (h.hash _) fun _ => (h.drive _ _ _ _ _ _ Engine.Witness.coins_key).bind_le (b := 0) (fun _ => ?_) le_rfl
    exact c0_bind (h.hash _) fun _ => c0_bind (c0_each fun _ => z' (h.rest _ trivial)) fun _ => .pure ..
  have start (kid) : (startBatch r t kid : Prg p L κ _).Calls o (∑ j, g j) := by
    unfold startBatch
    refine Prog.Calls.bind_le (a := ∑ j, g j) (b := 0) (each_sum fun j => (Prog.Calls.call _).mono (h.start ..)) (fun _ => ?_) le_rfl
    exact c0_bind (c0_each fun _ => play_zero (h.rest (.join ..) trivial)) fun _ => c0_bind (h.hash _) fun _ => .pure ..
  exact key.bind_le (fun _ => (start _).bind fun _ => (h.drive _ _ _ _ _ _ (batch_coins ..)).bind_le (b := 0) (fun _ => .pure ..) le_rfl)
    (by ring_nf; rfl)
end Tally
theorem late_tally : Tally (late : Move p L κ → Bool) 0 0 0 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => le_rfl,
    fun mv e => by split at e <;> first | rfl | exact e.elim⟩
theorem coord_calls {o : Move p L κ → Bool} {c : ℕ} (h : ∀ mv, (match mv with
      | .oracle (.hash _) | .nonce .. | .handoff .. | .accept .. | .round1 .. | .round2 .. => True | _ => False) → o mv = false)
    (h3 : ∀ a x y, (o (.round3 a x y)).toNat ≤ c) (hG : ∀ d j g, (o (.oracle (.lock d j g))).toNat ≤ c) (pk kid rid P) :
    (coord H E r pk kid rid P T level senders l msg : Prg p L κ _).Calls o (2 * #T * c) := by
  have z {mv : Move p L κ} {P : Prop} [Decidable P] {y} (e : o mv = false) : (if P then play mv else pure y).Calls o 0 :=
    (play_zero e).ite trivial
  have hash (x : Node p) : (hashOf x : Prg p L κ _).Calls o 0 := play_zero (mv := .oracle (.hash x)) (h _ trivial)
  have one {α : Type} {f : Fin p.N → Prg p L κ α} {y} (e : ∀ j, (f j).Calls o c) : (forEach T f y).Calls o (#T * c) :=
    (each_sum (a := fun j => if j ∈ T then c else 0) fun j => by split; exacts [e j, trivial]).mono (by rw [Fintype.sum_ite_mem]; simp)
  unfold coord
  refine zero_bind (c0_each fun _ => play_zero (h _ trivial)) fun _ => zero_bind (c0_each fun _ => z (h _ trivial)) fun _ => ?_
  refine zero_bind (c0_each fun _ => z (h _ trivial)) fun _ => zero_bind (hash _) fun _ => ?_
  iterate 2 refine zero_bind (c0_each fun _ => z (h _ trivial)) fun _ => ?_
  refine Prog.Calls.bind_le (a := #T * c) (b := #T * c) (one fun _ => (Prog.Calls.call _).mono (h3 ..)) (fun _ => ?_) (by ring_nf; rfl)
  iterate 3 refine zero_bind (hash _) fun _ => ?_
  exact Prog.Calls.bind_le (a := #T * c) (b := 0) (one fun _ => (Prog.Calls.call _).mono (hG ..)) (fun _ => .pure ..) le_rfl
/-- **The signer's counts.** -/
theorem relaySigner_counted (cap : Cap p) : Counted (κ := κ) cap H E sl (relaySigner H E sl r t T level senders l msg)
    (moves p * unitCost p) (moves p * unitCost p) (31 * (p.M + 1)) (2 * #T) 1 1 := by
  have all {o : Move p L κ → Bool} {a b c : ℕ} {f g} (h : Tally o a b f g) (h' h3 hG keys n)
      (e : ∑ j, f j + ∑ j, g j + 31 * (a + p.M * b) + 2 * #T * c ≤ n) : (relaySigner H E sl r t T level senders l msg keys).Calls o n :=
    (h.relay keys).bind_le (fun _ => (coord_calls (c := c) h' h3 hG ..).bind_le (b := 0) (fun _ => trivial) le_rfl) e
  refine fun keys => ⟨tame_served H E sl _ _ (relaySigner_tame keys) _, fun _ => tame_served H E sl _ _ (relaySigner_tame keys) _,
    all (a := 1) (b := 1) (c := 0) (f := 0) (g := 0) ⟨fun _ st e => ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ _ _ (by simp; omega),
    all (a := 0) (b := 0) (c := 1) (f := 0) (g := 0) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ _ _ (by simp),
    all (a := 0) (b := 0) (c := 0) (f := 0) (g := fun j => (decide (j ∈ p.first)).toNat) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ _ _
      (by simpa using first_sum),
    all (a := 0) (b := 0) (c := 0) (f := fun j => (decide (j ∈ p.first)).toNat) (g := 0) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ _ _
      (by simpa using first_sum)⟩
  · cases st <;> first | rfl | exact (e rfl).elim
  all_goals first
    | (intro mv e; split at e <;> first | rfl | exact e.elim)
    | (intros; first | rfl | exact le_rfl)
end GyreHelped.Links.Witness
