import GyreHelped.Engine.Proof.Luck.Steps
import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Luck.Path
/-! # Luck at armed coins: the potential

The chance that a coin is drawn after it is armed and falls among its bad values is at most `Q_b ε_s + R_k ε_k`, where `ε_s`
and `ε_k` are the masses of a signing batch and of a key generation over `q^16`. The potential holds the event so far and, for
each batch of the least honest helper, what is left of its mass: the mass less the bad values of its armed coins already drawn. A
call that starts such a batch adds its mass; a draw at an armed coin moves the chance of a bad value from the mass to the event;
nothing else raises it. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

section Runs
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

theorem mem_host {mv : Move p L} {st : State p L × Tab p L} {r : mv.Reply × (State p L × Tab p L)}
    (hr : r ∈ (host H expandA sl ω mv st).support) :
    ∃ y ∈ (lawWith tabHost (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv st.1) st.2).support,
      r = (y.1.1, y.1.2, y.2) := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨y, hy, e.symm⟩

theorem step_next {st st' : State p L × Tab p L} (h : Step H expandA sl ω st st') : Next H expandA sl ω st.1 st'.1 := by
  obtain ⟨mv, r, hr⟩ := h
  obtain ⟨y, hy, e⟩ := mem_host H expandA sl ω hr
  refine ⟨mv, r, fun hl => lawWith_leaves hl st.2 y hy ?_⟩
  simp only [Prod.mk.injEq] at e
  exact Prod.ext e.1.symm (by rw [e.2])

theorem runs_reached {st : State p L × Tab p L} (h : Runs H expandA sl ω st) : Reached H expandA sl ω st.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_next H expandA sl ω hs)

theorem tabHost_other {z : Oracle p L} {T : Tab p L} {w} (hw : w ∈ (tabHost (.inr z) T).support) :
    ∀ z', z' ≠ z → w.2 z' = T z' := by
  intro z' hz
  simp only [tabHost] at hw
  split at hw
  · rw [PMF.mem_support_pure_iff] at hw; rw [hw]
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    simp [Function.update, hz]

/-- The table after a step keeps every value, and draws a new coin only at the input of a coin call or at the coin that an
honest helper reads at a toss. -/
theorem step_table {mv : Move p L} {st : State p L × Tab p L} {r : mv.Reply × (State p L × Tab p L)}
    (hr : r ∈ (host H expandA sl ω mv st).support) :
    (∀ z v, st.2 z = some v → r.2.2 z = some v) ∧
    ∀ x, st.2 (.coin x) = none → r.2.2 (.coin x) ≠ none → mv = .coin x ∨ tossed expandA sl ω st.1 mv = some x := by
  refine ⟨?_, fun x h0 h1 => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_host H expandA sl ω hr
    exact tab_grows _ st.2 y hy
  by_cases hc : ∃ x', mv = .coin x'
  · obtain ⟨x', rfl⟩ := hc
    refine .inl ?_
    by_contra e
    rw [host_coin] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact h1 ((tabHost_other hw _ fun h => e (by cases h; rfl)).trans h0)
  by_cases ht : ∃ n, mv = .toss n
  · obtain ⟨n, rfl⟩ := ht
    cases htx : tossed expandA sl ω st.1 (.toss n) with
    | some x' =>
      refine .inr ?_
      by_contra e
      obtain ⟨f, hf⟩ := host_toss H expandA sl ω n st.1 st.2 x' htx
      rw [show st = (st.1, st.2) from rfl, hf] at hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h1 ((tabHost_other hw _ fun h => e (by cases h; rfl)).trans h0)
    | none =>
      obtain ⟨y, hy, rfl⟩ := mem_host H expandA sl ω hr
      exact (h1 ((tab_keep _ (toss_noCoin H expandA sl ω n st.1 htx) st.2 y hy x).trans h0)).elim
  · push_neg at hc ht
    obtain ⟨y, hy, rfl⟩ := mem_host H expandA sl ω hr
    exact (h1 ((tab_keep _ (answer_noCoin H expandA sl ω mv st.1 (fun x e => hc x e) ht) st.2 y hy x).trans h0)).elim
end Runs

/-! ## The potential -/

/-- A state of the run with the table and both records. -/
abbrev GSt (p : Setup) (L : Layer.LockField) := State p L × Tab p L × Set (CoinIn p) × Set (CoinIn p)

section Potential
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- The coin input is charged: armed, drawn, and in neither record, so drawn after it was armed. -/
def Charged (st : GSt p L) (x : CoinIn p) : Prop :=
  ArmedIn expandA sl ω st.1 x ∧ st.2.1 (.coin x) ≠ none ∧ x ∉ st.2.2.1 ∧ x ∉ st.2.2.2
/-- Late luck: a charged coin's value lies among its bad values. -/
def LateHit (st : GSt p L) : Prop :=
  ∃ x v, Charged expandA sl ω st x ∧ st.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x
/-- The mass of a coin input: its bad values over `q^16`. -/
def massOf (s : State p L) (x : CoinIn p) : ℝ≥0∞ := ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16
/-- The account of a coin input: its signing batch, or its run of key generation. -/
def acct : CoinIn p → Rid p ⊕ Run p
  | (.inl (rid, _), _) => .inl rid
  | (.inr (r, _), _) => .inr r
/-- What an account has spent: the masses of its charged coins. -/
def spentBy (st : GSt p L) (a : Rid p ⊕ Run p) : ℝ≥0∞ :=
  ∑' x : CoinIn p, if acct x = a ∧ Charged expandA sl ω st x then massOf expandA sl ω st.1 x else 0
/-- The signing batch that process `n` joined. -/
def ridAt (s : State p L) (n : ℕ) : Option (Rid p) :=
  (s.batches[n]?).bind fun x => x.nonces.map fun ns => ⟨x.run, x.task, ns⟩
/-- The least honest helper's signing processes. -/
def firstProcs (s : State p L) : Finset ℕ :=
  (Finset.range s.batches.length).filter fun n => ∃ x, s.batches[n]? = some x ∧ ∃ j ∈ p.first, x.party = .inl j
/-- The least honest helper has a process of key generation in the run. -/
def FirstRun (s : State p L) (r : Run p) : Prop := ∃ j ∈ p.first, (s.keyProc (.inl j) r).isSome
/-- The runs of key generation of the least honest helper. -/
def firstRuns (s : State p L) : Finset (Run p) := Finset.univ.filter (FirstRun s)
/-- What the batch of process `n` has spent, if it joined one. -/
def spentAt (st : GSt p L) (n : ℕ) : ℝ≥0∞ := ((ridAt st.1 n).map fun rid => spentBy expandA sl ω st (.inl rid)).getD 0

/-- The mass of a signing batch. -/
def epsS : ℝ≥0∞ := (2 ^ 24 + 256) / (q : ℝ≥0∞) ^ 16
omit sl in
/-- The mass of a key generation. -/
def epsK (p : Setup) (sl : Key.Slots L) : ℝ≥0∞ := (2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d) / (q : ℝ≥0∞) ^ 16

/-- **The potential**: late luck so far, and what is left of the mass of each signing process and run of key generation of the
least honest helper. -/
def pot (st : GSt p L) : ℝ≥0∞ :=
  ind (LateHit expandA sl ω st) + (∑ n ∈ firstProcs st.1, (epsS - spentAt expandA sl ω st n)) +
    ∑ r ∈ firstRuns st.1, (epsK p sl - spentBy expandA sl ω st (.inr r))

/-- The invariant of the potential: the state is reached, a drawn coin that is not armed lies in a record, and a recorded coin
is drawn. -/
def Inv (st : GSt p L) : Prop :=
  Runs H expandA sl ω (st.1, st.2.1) ∧
    (∀ x, st.2.1 (.coin x) ≠ none → ¬ ArmedIn expandA sl ω st.1 x → x ∈ st.2.2.1 ∨ x ∈ st.2.2.2) ∧
    ∀ x, x ∈ st.2.2.1 ∨ x ∈ st.2.2.2 → st.2.1 (.coin x) ≠ none
end Potential

/-! ## Accounts -/

theorem first_honest (hp : p.Ok) : ∃ j ∈ p.first, j ∉ p.Ch := by
  have hM : p.Ch.card < p.M := by
    obtain ⟨⟨h1, -, h3, -⟩, -, -, -, hC, -⟩ := hp
    have : p.h ≤ p.D₀ := by unfold Geometry.D₀; omega
    calc p.Ch.card ≤ p.h := hC
      _ < p.M := by omega
  obtain ⟨j, hj⟩ : ∃ j, j ∉ p.Ch := by
    by_contra h; push_neg at h
    have : Finset.univ ⊆ p.Ch := fun j _ => h j
    have := Finset.card_le_card this
    simp at this; omega
  classical
  let S := Finset.univ.filter fun i : Fin p.M => i ∉ p.Ch
  have hS : S.Nonempty := ⟨j, by simp [S, hj]⟩
  refine ⟨S.min' hS, ?_, (Finset.mem_filter.1 (S.min'_mem hS)).2⟩
  simp only [Setup.first, firstOut, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(Finset.mem_filter.1 (S.min'_mem hS)).2, ?_⟩
  rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨hi, hlt⟩
  exact absurd (S.min'_le i (by simp [S, hi])) (not_le.2 hlt)

theorem first_unique {j j' : Fin p.M} (hj : j ∈ p.first) (hj' : j' ∈ p.first) : j = j' := by
  unfold Setup.first firstOut at hj hj'
  rw [Finset.mem_filter] at hj hj'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : j ∈ Finset.univ.filter (fun i : Fin p.M => i ∉ p.Ch ∧ i < j') :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2.1, h⟩
    have := Finset.card_pos.2 ⟨j, hm⟩
    have := hj'.2.2; omega
  · have hm : j' ∈ Finset.univ.filter (fun i : Fin p.M => i ∉ p.Ch ∧ i < j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'.2.1, h⟩
    have := Finset.card_pos.2 ⟨j', hm⟩
    have := hj.2.2; omega

theorem member_eq_some {s : State p L} {rid : Rid p} {a : Fin p.M} {y : Proc p p.κ} :
    s.member rid a = some y ↔ s.batches[(rid.nonces a).val]? = some y ∧ y.party = .inl a ∧ y.nonces = some rid.nonces ∧
      y.run = rid.run ∧ y.task = rid.task := by
  simp only [State.member, Option.filter_eq_some_iff, decide_eq_true_eq]

section Accounts
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- An armed coin input belongs to a batch or run of the least honest helper. -/
theorem armed_acct (hp : p.Ok) {s : State p L} (hB : Basic expandA sl ω s) {x : CoinIn p}
    (hx : ArmedIn expandA sl ω s x) :
    (∀ rid, acct x = .inl rid → ∃ n ∈ firstProcs s, ridAt s n = some rid) ∧
      ∀ r, acct x = .inr r → r ∈ firstRuns s := by
  obtain ⟨j, hj, hjc⟩ := first_honest hp
  rcases x with ⟨⟨rid, H⟩ | ⟨r, H⟩, t⟩
  · refine ⟨fun rid' e => ?_, fun r e => by simp [acct] at e⟩
    simp only [acct, Sum.inl.injEq] at e; subst e
    obtain ⟨V, ⟨W, U, -, hW, -⟩, -⟩ := hx
    obtain ⟨-, y, hy, -⟩ := hB.said _ _ (hW j hjc)
    obtain ⟨hy, hpy, hny, hry, hty⟩ := member_eq_some.1 hy
    refine ⟨(rid.nonces j).val, ?_, ?_⟩
    · simp only [firstProcs, Finset.mem_filter, Finset.mem_range]
      exact ⟨(List.getElem?_eq_some_iff.1 hy).1, y, hy, j, hj, hpy⟩
    · simp [ridAt, hy, hny, hry, hty]
  · refine ⟨fun rid e => by simp [acct] at e, fun r' e => ?_⟩
    simp only [acct, Sum.inr.injEq] at e; subst e
    obtain ⟨V, ⟨W, U, -, hW, -⟩, -⟩ := hx
    obtain ⟨-, y, hy, -⟩ := hB.said _ _ (hW j hjc)
    simp only [firstRuns, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hj, by rw [hy]; rfl⟩
end Accounts

/-! ## What a move does to the processes -/

/-- What a move does to the lists of processes: only a start adds a signing process, only a key generation's start adds a key
process (and says nothing), and only a join gives a process its nonces (and says nothing). -/
structure MoveShape (mv : Move p L) (s s' : State p L) : Prop where
  batches : s'.batches.length = s.batches.length ∨
    ∃ j r t pk, mv = .start j r t ∧ s'.batches = s.batches ++ [Proc.start (.inl j) r t pk]
  keys : s'.keys.length = s.keys.length ∨
    ∃ x r, mv = .keygen x r ∧ s'.keys = s.keys ++ [Proc.start x r 0 (fun _ => 0, 0)] ∧ s'.said = s.said
  join : ∀ (n : ℕ) (x x' : Proc p p.κ), s.batches[n]? = some x → s'.batches[n]? = some x' → x.nonces = none → x'.nonces ≠ none →
    s'.said = s.said

section Shapes
variable {Q : Type} {R : Q → Type}

theorem shape_same (mv : Move p L) (s : State p L) : MoveShape mv s s :=
  ⟨.inl rfl, .inl rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem shape_batchSet (mv : Move p L) (s : State p L) {n : ℕ} {x y : Proc p p.κ} (hx : s.batches[n]? = some x)
    (hn : y.nonces = x.nonces) (said : Log p) : MoveShape mv s { s with batches := s.batches.set n y, said := said } := by
  refine ⟨.inl (by simp), .inl rfl, fun m x₁ x₂ h₁ h₂ hn₁ hn₂ => ?_⟩
  by_cases e : m = n
  · subst e; rw [hx] at h₁; cases h₁
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at h₂; cases h₂
    exact (hn₂ (hn.trans hn₁)).elim
  · rw [List.getElem?_set_ne (Ne.symm e), h₁] at h₂; cases h₂; exact (hn₂ hn₁).elim

theorem shape_keySet (mv : Move p L) (s : State p L) {n : ℕ} {y : Proc p 1} (said : Log p)
    (s₀ : State p L) (h₀ : s₀.batches = s.batches ∧ s₀.keys = s.keys) :
    MoveShape mv s { s₀ with keys := s₀.keys.set n y, said := said } := by
  refine ⟨.inl (by simp [h₀.1]), .inl (by simp [h₀.2]), fun m x₁ x₂ h₁ h₂ hn₁ hn₂ => ?_⟩
  simp only [h₀.1] at h₂; rw [h₁] at h₂; cases h₂; exact (hn₂ hn₁).elim

theorem stepped_nonces {κ : ℕ} {β : Type} {mk : Marks p κ} {j : Fin p.M} {c : Plan κ Fq β} {x : Proc p κ} {said : Log p}
    {x' : Proc p κ} {said' : Log p} (h : Stepped mk j c x said x' said') : x'.nonces = x.nonces := by
  cases h <;> rfl

theorem procStep_shape (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) (mv : Move p L)
    (n : PId) (s : State p L) :
    Leaves (fun y => MoveShape mv s y.2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i x hx
      split
      · exact leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy =>
          shape_batchSet mv s hx (stepped_nonces hy) _)
      · exact shape_same mv s
    · exact shape_same mv s
  · split
    · rename_i x hx
      split
      · refine leaves_map _ (leaves_all _ fun y => ?_)
        dsimp only
        refine shape_keySet mv s _ _ ⟨?_, ?_⟩
        · split <;> (try split_ifs) <;> rfl
        · split <;> (try split_ifs) <;> rfl
      · split
        · split_ifs
          · exact shape_keySet _ s s.said s ⟨rfl, rfl⟩
          · exact shape_same _ s
        · exact shape_same _ s
    · exact shape_same _ s

theorem shape_of_eq (mv : Move p L) (s s' : State p L) (hb : s'.batches = s.batches) (hk : s'.keys = s.keys) :
    MoveShape mv s s' :=
  ⟨.inl (by rw [hb]), .inl (by rw [hk]), fun _ x x' h h' hn hn' => by rw [hb, h] at h'; cases h'; exact absurd hn hn'⟩

theorem answer_shape (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L)
    (mv : Move p L) (s : State p L) :
    Leaves (fun y => MoveShape mv s y.2) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => shape_same _ s)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => shape_same _ s)
  | start j r t =>
    simp only [answerWith]; split
    · split_ifs
      · exact ⟨.inr ⟨j, r, t, _, rfl, rfl⟩, .inl rfl, fun _ _ _ _ _ _ _ => rfl⟩
      · exact shape_same _ s
    · exact shape_same _ s
  | keygen x r =>
    simp only [answerWith]; split_ifs
    · exact ⟨.inl rfl, .inr ⟨x, r, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
    · exact shape_same _ s
  | join n ns =>
    simp only [answerWith]; split
    · split_ifs
      · exact ⟨.inl (by simp), .inl rfl, fun _ _ _ _ _ _ _ => rfl⟩
      · exact shape_same _ s
    · exact shape_same _ s
  | deal n nm => exact procStep_shape _ _ _ _ _ _ _
  | take n nm got => exact procStep_shape _ _ _ _ _ _ _
  | send n => exact procStep_shape _ _ _ _ _ _ _
  | shown n o => exact procStep_shape _ _ _ _ _ _ _
  | echo n => exact procStep_shape _ _ _ _ _ _ _
  | pass n => exact procStep_shape _ _ _ _ _ _ _
  | lists n Ls => exact procStep_shape _ _ _ _ _ _ _
  | sealed n Ls => exact procStep_shape _ _ _ _ _ _ _
  | toss n => exact procStep_shape _ _ _ _ _ _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split_ifs
          · exact leaves_bind_all _ fun _ => shape_of_eq _ _ _ rfl rfl
          · exact shape_same _ s
        · exact shape_same _ s
      · exact shape_same _ s
    · exact shape_same _ s
  | nonce i => simp only [answerWith]; split_ifs <;> exact shape_of_eq _ _ _ rfl rfl
  | accept i lab named =>
    simp only [answerWith]
    split
    · split_ifs <;> exact shape_of_eq _ _ _ rfl rfl
    · exact shape_same _ s
  | receive i r rc => simp only [answerWith]; split_ifs <;> exact shape_of_eq _ _ _ rfl rfl
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => shape_of_eq _ _ _ rfl rfl
      · exact shape_same _ s
    · exact shape_same _ s
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => shape_of_eq _ _ _ rfl rfl
      · exact shape_same _ s
    · exact shape_same _ s
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => shape_of_eq _ _ _ rfl rfl
        · exact shape_of_eq _ _ _ rfl rfl
      · exact shape_same _ s
    · exact shape_same _ s
end Shapes

/-! ## Accounts after a step -/

section AccountSteps
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

theorem first_not_bad {j : Fin p.M} (hj : j ∈ p.first) : j ∉ p.Ch := by
  unfold Setup.first firstOut at hj; exact (Finset.mem_filter.1 hj).2.1

theorem procs_sub {s s' : State p L} (hE : Extends s s') : firstProcs s ⊆ firstProcs s' := by
  intro n hn
  simp only [firstProcs, Finset.mem_filter, Finset.mem_range] at hn ⊢
  obtain ⟨-, x, hx, j, hj, hpx⟩ := hn
  obtain ⟨x', hx', hg⟩ := hE.batches n x hx
  exact ⟨(List.getElem?_eq_some_iff.1 hx').1, x', hx', j, hj, hg.same.1.trans hpx⟩

theorem procs_new {mv : Move p L} {s s' : State p L} (hE : Extends s s') (hS : MoveShape mv s s') {n : ℕ}
    (hn : n ∈ firstProcs s') (hn' : n ∉ firstProcs s) :
    (∃ j rr t, mv = .start j rr t ∧ j ∈ p.first) ∧ ridAt s' n = none := by
  simp only [firstProcs, Finset.mem_filter, Finset.mem_range] at hn hn'
  obtain ⟨hlt, x', hx', j, hj, hpx⟩ := hn
  by_cases hs : n < s.batches.length
  · obtain ⟨x, hx⟩ : ∃ x, s.batches[n]? = some x := ⟨_, List.getElem?_eq_getElem hs⟩
    obtain ⟨x'', hx'', hg⟩ := hE.batches n x hx
    rw [hx'] at hx''; cases hx''
    exact absurd ⟨hs, x, hx, j, hj, hg.same.1.symm.trans hpx⟩ hn'
  · rcases hS.batches with e | ⟨j', rr, t, pk, rfl, e⟩
    · omega
    · rw [e] at hx' hlt
      simp only [List.length_append, List.length_singleton] at hlt
      have hn : n = s.batches.length := by omega
      subst hn
      rw [List.getElem?_concat_length] at hx'; cases hx'
      simp only [Proc.start, Sum.inl.injEq] at hpx; subst hpx
      refine ⟨⟨j', rr, t, rfl, hj⟩, ?_⟩
      simp [ridAt, e, List.getElem?_concat_length, Proc.start]

theorem ridAt_step {s s' : State p L} (hE : Extends s s') {n : ℕ} {rid : Rid p} (h : ridAt s n = some rid) :
    ridAt s' n = some rid := by
  simp only [ridAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  obtain ⟨x, hx, ns, hns, rfl⟩ := h
  obtain ⟨x', hx', hg⟩ := hE.batches n x hx
  exact ⟨x', hx', ns, hg.nonces ns hns, by rw [hg.same.2.1, hg.same.2.2.1]⟩

theorem ridAt_fresh {mv : Move p L} {s s' : State p L} (hS : MoveShape mv s s') (hB : Basic expandA sl ω s)
    (hB' : Basic expandA sl ω s') {n : ℕ} {rid : Rid p} (h0 : ridAt s n = none) (hlt : n < s.batches.length)
    (h1 : ridAt s' n = some rid) (x₀ : CoinIn p) (hx₀ : acct x₀ = .inl rid) : ¬ ArmedIn expandA sl ω s' x₀ := by
  obtain ⟨x, hx⟩ : ∃ x, s.batches[n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hxn : x.nonces = none := by
    simp only [ridAt, hx, Option.bind_some, Option.map_eq_none_iff] at h0; exact h0
  simp only [ridAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
  obtain ⟨x', hx', ns, hns, rfl⟩ := h1
  have hsaid := hS.join n x x' hx hx' hxn (by simp [hns])
  obtain ⟨j, hpj, hjc, -, hnj, -⟩ := hB'.batches n x' hx'
  have hnj := hnj ns hns
  rcases x₀ with ⟨⟨rid', H⟩ | ⟨r, H⟩, t⟩
  · simp only [acct, Sum.inl.injEq] at hx₀; subst hx₀
    rintro ⟨V, ⟨W, U, -, hW, -⟩, -⟩
    have hm : (j, Said.echo _ W) ∈ s'.said := hW j hjc
    rw [hsaid] at hm
    obtain ⟨-, y, hy, -⟩ := hB.said _ _ hm
    obtain ⟨hy, -, hny, -⟩ := member_eq_some.1 hy
    simp only at hy hny
    rw [hnj, hx] at hy; cases hy
    simp [hxn] at hny
  · simp [acct] at hx₀

theorem runs_sub {s s' : State p L} (hE : Extends s s') : firstRuns s ⊆ firstRuns s' := by
  intro r hr
  simp only [firstRuns, Finset.mem_filter, Finset.mem_univ, true_and, FirstRun, State.keyProc,
    List.find?_isSome] at hr ⊢
  obtain ⟨j, hj, y, hy, hpy⟩ := hr
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
  obtain ⟨y', hy', hg⟩ := hE.keys n y hn
  refine ⟨j, hj, y', List.mem_of_getElem? hy', ?_⟩
  simpa [hg.same.1, hg.same.2.1] using hpy

theorem runs_new {mv : Move p L} {s s' : State p L} (hE : Extends s s') (hS : MoveShape mv s s')
    (hB : Basic expandA sl ω s) {r : Run p} (h' : r ∈ firstRuns s') (h : r ∉ firstRuns s) :
    (∃ j, mv = .keygen (.inl j) r ∧ j ∈ p.first) ∧ ∀ x, acct x = .inr r → ¬ ArmedIn expandA sl ω s' x := by
  simp only [firstRuns, Finset.mem_filter, Finset.mem_univ, true_and, FirstRun, State.keyProc,
    List.find?_isSome] at h' h
  obtain ⟨j, hj, y, hy, hpy⟩ := h'
  simp only [decide_eq_true_eq] at hpy
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
  by_cases hs : n < s.keys.length
  · exfalso
    obtain ⟨z, hz⟩ : ∃ z, s.keys[n]? = some z := ⟨_, List.getElem?_eq_getElem hs⟩
    obtain ⟨z', hz', hg⟩ := hE.keys n z hz
    rw [hn] at hz'; cases hz'
    exact h ⟨j, hj, z, List.mem_of_getElem? hz, by simp [← hg.same.1, ← hg.same.2.1, hpy]⟩
  · rcases hS.keys with e | ⟨x, rr, rfl, e, hsaid⟩
    · exact absurd (List.getElem?_eq_some_iff.1 hn).1 (by omega)
    · have hlt := (List.getElem?_eq_some_iff.1 hn).1
      rw [e] at hn hlt
      simp only [List.length_append, List.length_singleton] at hlt
      have hn' : n = s.keys.length := by omega
      subst hn'
      rw [List.getElem?_concat_length] at hn; cases hn
      simp only [Proc.start] at hpy
      obtain ⟨rfl, rfl⟩ := hpy
      refine ⟨⟨j, rfl, hj⟩, fun x₀ hx₀ => ?_⟩
      rcases x₀ with ⟨⟨rid', H⟩ | ⟨r', H⟩, t⟩
      · simp [acct] at hx₀
      · simp only [acct, Sum.inr.injEq] at hx₀; subst hx₀
        rintro ⟨V, ⟨W, U, -, hW, -⟩, -⟩
        have hm : (j, Said.keyEcho _ W) ∈ s'.said := hW j (first_not_bad hj)
        rw [hsaid] at hm
        obtain ⟨-, z, hz, -⟩ := hB.said _ _ hm
        exact h ⟨j, hj, by
          simp only [State.keyProc, Option.mem_def] at hz
          exact List.find?_isSome.1 (by rw [hz]; rfl)⟩
end AccountSteps

/-! ## One step of the potential -/

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- The coin that the move draws after it was armed, if any: the input of a coin call or of a toss, not yet drawn, and armed. -/
def freshArmed (st : GSt p L) (mv : Move p L) : Option (CoinIn p) :=
  (match mv with | .coin x => some x | _ => tossed expandA sl ω st.1 mv).filter
    fun x => st.2.1 (.coin x) = none ∧ ArmedIn expandA sl ω st.1 x

/-- The record of the adversary's calls after a move. -/
def ghostCoin (s : State p L) (mv : Move p L) (G : Set (CoinIn p)) : Set (CoinIn p) :=
  match mv with
  | .coin x => if ArmedIn expandA sl ω s x then G else insert x G
  | _ => G
/-- The record of honest reads after a move. -/
def ghostToss (s : State p L) (mv : Move p L) (G : Set (CoinIn p)) : Set (CoinIn p) :=
  match tossed expandA sl ω s mv with
  | some x => if ArmedIn expandA sl ω s x then G else insert x G
  | none => G

theorem hostGG_support {st : GSt p L} {mv : Move p L} {r : mv.Reply × GSt p L}
    (hr : r ∈ (hostGG H expandA sl ω mv st).support) :
    (r.1, (r.2.1, r.2.2.1)) ∈ (host H expandA sl ω mv (st.1, st.2.1)).support ∧
    r.2.2.2.1 = ghostCoin expandA sl ω st.1 mv st.2.2.1 ∧ r.2.2.2.2 = ghostToss expandA sl ω st.1 mv st.2.2.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases mv <;> exact ⟨hy, rfl, rfl⟩

theorem tabHost_at {x : CoinIn p} {T : Tab p L} {w} (hw : w ∈ (tabHost (.inr (.coin x)) T).support) :
    w.2 (.coin x) ≠ none := by
  simp only [tabHost] at hw
  split at hw
  · rename_i v hv; rw [PMF.mem_support_pure_iff] at hw; rw [hw]; simp [hv]
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    simp

/-- A coin call, or a toss that reads a coin, leaves that coin drawn. -/
theorem draws_at {mv : Move p L} {st : State p L × Tab p L} {r : mv.Reply × (State p L × Tab p L)}
    (hr : r ∈ (host H expandA sl ω mv st).support) {x : CoinIn p}
    (hx : mv = .coin x ∨ tossed expandA sl ω st.1 mv = some x) : r.2.2 (.coin x) ≠ none := by
  rcases hx with rfl | hx
  · rw [show st = (st.1, st.2) from rfl, host_coin] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact tabHost_at hw
  · obtain ⟨n, rfl⟩ : ∃ n, mv = .toss n := by
      cases mv <;> simp [tossed] at hx ⊢
    obtain ⟨f, hf⟩ := host_toss H expandA sl ω n st.1 st.2 x hx
    rw [show st = (st.1, st.2) from rfl, hf] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact tabHost_at hw

theorem ghostCoin_sub (s : State p L) (mv : Move p L) (G : Set (CoinIn p)) : G ⊆ ghostCoin expandA sl ω s mv G := by
  unfold ghostCoin; split
  · split_ifs
    · exact subset_rfl
    · exact Set.subset_insert _ _
  · exact subset_rfl
theorem ghostToss_sub (s : State p L) (mv : Move p L) (G : Set (CoinIn p)) : G ⊆ ghostToss expandA sl ω s mv G := by
  unfold ghostToss; split
  · split_ifs
    · exact subset_rfl
    · exact Set.subset_insert _ _
  · exact subset_rfl
/-- A record grows only by an input that was not armed: the input of a coin call, or the coin of a toss. -/
theorem ghostCoin_new {s : State p L} {mv : Move p L} {G : Set (CoinIn p)} {x : CoinIn p}
    (h : x ∈ ghostCoin expandA sl ω s mv G) : x ∈ G ∨ (mv = .coin x ∧ ¬ ArmedIn expandA sl ω s x) := by
  unfold ghostCoin at h; split at h
  · split_ifs at h with ha
    · exact .inl h
    · rcases h with rfl | h
      · exact .inr ⟨rfl, ha⟩
      · exact .inl h
  · exact .inl h
theorem ghostToss_new {s : State p L} {mv : Move p L} {G : Set (CoinIn p)} {x : CoinIn p}
    (h : x ∈ ghostToss expandA sl ω s mv G) : x ∈ G ∨ (tossed expandA sl ω s mv = some x ∧ ¬ ArmedIn expandA sl ω s x) := by
  unfold ghostToss at h; split at h
  · rename_i y hy
    split_ifs at h with ha
    · exact .inl h
    · rcases h with rfl | h
      · exact .inr ⟨hy, ha⟩
      · exact .inl h
  · exact .inl h
theorem ghostCoin_mem {s : State p L} {x : CoinIn p} {G : Set (CoinIn p)} (ha : ¬ ArmedIn expandA sl ω s x) :
    x ∈ ghostCoin expandA sl ω s (.coin x) G := by
  simp [ghostCoin, ha]
theorem ghostToss_mem {s : State p L} {mv : Move p L} {x : CoinIn p} {G : Set (CoinIn p)}
    (ht : tossed expandA sl ω s mv = some x) (ha : ¬ ArmedIn expandA sl ω s x) : x ∈ ghostToss expandA sl ω s mv G := by
  simp [ghostToss, ht, ha]

/-- Charged coins after a step: those before, and the coin drawn after it was armed. -/
theorem charged_step (hAS : ArmedStays) (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st) {mv : Move p L}
    {r : mv.Reply × GSt p L} (hr : r ∈ (hostGG H expandA sl ω mv st).support) (x : CoinIn p) :
    (Charged expandA sl ω r.2 x ↔ Charged expandA sl ω st x ∨ freshArmed expandA sl ω st mv = some x) ∧
      (Charged expandA sl ω st x → r.2.2.1 (.coin x) = st.2.1 (.coin x)) := by
  obtain ⟨hh, hGa, hGh⟩ := hostGG_support H expandA sl ω hr
  have hst : Step H expandA sl ω (st.1, st.2.1) (r.2.1, r.2.2.1) := ⟨mv, r.1, hh⟩
  have hA := hAS p L sl H expandA ω _ _ hp hI.1 hst
  obtain ⟨hgrow, hnew⟩ := step_table H expandA sl ω hh
  have hfresh : ∀ y, freshArmed expandA sl ω st mv = some y ↔
      (mv = .coin y ∨ tossed expandA sl ω st.1 mv = some y) ∧ st.2.1 (.coin y) = none ∧ ArmedIn expandA sl ω st.1 y := by
    intro y
    unfold freshArmed
    cases mv <;> simp [Option.filter_eq_some_iff, tossed] <;> tauto
  refine ⟨⟨fun ⟨ha', hd', hga', hgh'⟩ => ?_, fun h => ?_⟩, fun ⟨ha, hd, _, _⟩ => ?_⟩
  · by_cases hT : st.2.1 (.coin x) = none
    · have hw := hnew x hT hd'
      by_cases ha : ArmedIn expandA sl ω st.1 x
      · exact .inr ((hfresh x).2 ⟨hw, hT, ha⟩)
      · exfalso
        rcases hw with rfl | hw
        · exact hga' (hGa ▸ ghostCoin_mem expandA sl ω ha)
        · exact hgh' (hGh ▸ ghostToss_mem expandA sl ω hw ha)
    · by_cases ha : ArmedIn expandA sl ω st.1 x
      · exact .inl ⟨ha, hT, fun h => hga' (hGa ▸ ghostCoin_sub expandA sl ω _ _ _ h),
          fun h => hgh' (hGh ▸ ghostToss_sub expandA sl ω _ _ _ h)⟩
      · exfalso
        rcases hI.2.1 x hT ha with h | h
        · exact hga' (hGa ▸ ghostCoin_sub expandA sl ω _ _ _ h)
        · exact hgh' (hGh ▸ ghostToss_sub expandA sl ω _ _ _ h)
  · have hnot : ∀ y, ArmedIn expandA sl ω st.1 y → y ∉ st.2.2.1 → y ∉ st.2.2.2 →
        y ∉ r.2.2.2.1 ∧ y ∉ r.2.2.2.2 := by
      intro y ha h1 h2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [hGa] at h
        rcases ghostCoin_new expandA sl ω h with h | ⟨-, h⟩
        exacts [h1 h, h ha]
      · rw [hGh] at h
        rcases ghostToss_new expandA sl ω h with h | ⟨-, h⟩
        exacts [h2 h, h ha]
    rcases h with ⟨ha, hd, h1, h2⟩ | h
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
      exact ⟨(hA x ha).1, by have h := hgrow _ _ hv; simp only at h; rw [h]; simp, hnot x ha h1 h2⟩
    · obtain ⟨hw, hT, ha⟩ := (hfresh x).1 h
      have h1 : x ∉ st.2.2.1 := fun h1 => hI.2.2 x (.inl h1) hT
      have h2 : x ∉ st.2.2.2 := fun h2 => hI.2.2 x (.inr h2) hT
      exact ⟨(hA x ha).1, draws_at H expandA sl ω hh hw, hnot x ha h1 h2⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
    have h := hgrow _ _ hv; simp only at h; rw [hv, h]

/-- The invariant holds after each step. -/
theorem inv_step (hAS : ArmedStays) (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st) {mv : Move p L}
    {r : mv.Reply × GSt p L} (hr : r ∈ (hostGG H expandA sl ω mv st).support) : Inv H expandA sl ω r.2 := by
  obtain ⟨hh, hGa, hGh⟩ := hostGG_support H expandA sl ω hr
  have hst : Step H expandA sl ω (st.1, st.2.1) (r.2.1, r.2.2.1) := ⟨mv, r.1, hh⟩
  have hA := hAS p L sl H expandA ω _ _ hp hI.1 hst
  obtain ⟨hgrow, hnew⟩ := step_table H expandA sl ω hh
  refine ⟨hI.1.tail hst, fun x hd ha => ?_, fun x hx => ?_⟩
  · have ha0 : ¬ ArmedIn expandA sl ω st.1 x := fun h => ha (hA x h).1
    by_cases hT : st.2.1 (.coin x) = none
    · rcases hnew x hT hd with rfl | hw
      · exact .inl (hGa ▸ ghostCoin_mem expandA sl ω ha0)
      · exact .inr (hGh ▸ ghostToss_mem expandA sl ω hw ha0)
    · rcases hI.2.1 x hT ha0 with h | h
      · exact .inl (hGa ▸ ghostCoin_sub expandA sl ω _ _ _ h)
      · exact .inr (hGh ▸ ghostToss_sub expandA sl ω _ _ _ h)
  · have old : x ∈ st.2.2.1 ∨ x ∈ st.2.2.2 → r.2.2.1 (.coin x) ≠ none := fun h => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hI.2.2 x h)
      have h' := hgrow _ _ hv; simp only at h'; rw [h']; simp
    rcases hx with hx | hx
    · rw [hGa] at hx
      rcases ghostCoin_new expandA sl ω hx with h | ⟨e, -⟩
      · exact old (.inl h)
      · exact draws_at H expandA sl ω hh (.inl e)
    · rw [hGh] at hx
      rcases ghostToss_new expandA sl ω hx with h | ⟨e, -⟩
      · exact old (.inr h)
      · exact draws_at H expandA sl ω hh (.inr e)

/-- What an account has spent after a step: what it had, and the mass of the coin drawn after it was armed, if it is its own. -/
theorem spent_step (hAS : ArmedStays) (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st) {mv : Move p L}
    {r : mv.Reply × GSt p L} (hr : r ∈ (hostGG H expandA sl ω mv st).support) (a : Rid p ⊕ Run p) :
    spentBy expandA sl ω r.2 a = spentBy expandA sl ω st a +
      (freshArmed expandA sl ω st mv).elim 0 fun x => if acct x = a then massOf expandA sl ω st.1 x else 0 := by
  obtain ⟨hh, -, -⟩ := hostGG_support H expandA sl ω hr
  have hst : Step H expandA sl ω (st.1, st.2.1) (r.2.1, r.2.2.1) := ⟨mv, r.1, hh⟩
  have hA := hAS p L sl H expandA ω _ _ hp hI.1 hst
  have hc := charged_step H expandA sl ω hAS hp hI hr
  have hfr : ∀ y, freshArmed expandA sl ω st mv = some y → st.2.1 (.coin y) = none ∧ ArmedIn expandA sl ω st.1 y := by
    intro y h
    unfold freshArmed at h
    exact (Option.filter_eq_some_iff.1 h).2 |> fun h => by simpa using h
  have hm : ∀ y, Charged expandA sl ω r.2 y → massOf expandA sl ω r.2.1 y = massOf expandA sl ω st.1 y := by
    intro y hy
    have ha : ArmedIn expandA sl ω st.1 y := by
      rcases (hc y).1.1 hy with h | h
      · exact h.1
      · exact (hfr y h).2
    simp only [massOf, (hA y ha).2]
  cases hf : freshArmed expandA sl ω st mv with
  | none =>
    simp only [Option.elim, add_zero, spentBy]
    refine tsum_congr fun y => ?_
    have e : Charged expandA sl ω r.2 y ↔ Charged expandA sl ω st y := by rw [(hc y).1, hf]; simp
    by_cases h : acct y = a ∧ Charged expandA sl ω r.2 y
    · rw [if_pos h, if_pos ⟨h.1, e.1 h.2⟩, hm y h.2]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, e.2 h'.2⟩]
  | some x₀ =>
    simp only [Option.elim, spentBy]
    have hx₀ := hfr x₀ hf
    rw [show (if acct x₀ = a then massOf expandA sl ω st.1 x₀ else 0) =
        ∑' y : CoinIn p, if y = x₀ then (if acct y = a then massOf expandA sl ω st.1 y else 0) else 0 by
      rw [tsum_ite_eq], ← ENNReal.tsum_add]
    refine tsum_congr fun y => ?_
    have e : Charged expandA sl ω r.2 y ↔ Charged expandA sl ω st y ∨ y = x₀ := by
      rw [(hc y).1, hf]; simp [eq_comm]
    have hne : Charged expandA sl ω st y → y ≠ x₀ := fun h e' => by subst e'; exact h.2.1 hx₀.1
    by_cases h1 : acct y = a ∧ Charged expandA sl ω st y
    · rw [if_pos ⟨h1.1, e.2 (.inl h1.2)⟩, if_pos h1, if_neg (hne h1.2), add_zero, hm y (e.2 (.inl h1.2))]
    · rw [if_neg h1]
      by_cases h2 : y = x₀
      · subst h2
        by_cases h3 : acct y = a
        · rw [if_pos ⟨h3, e.2 (.inr rfl)⟩, if_pos rfl, if_pos h3, zero_add, hm y (e.2 (.inr rfl))]
        · rw [if_neg fun h => h3 h.1, if_pos rfl, if_neg h3, add_zero]
      · rw [if_neg h2, add_zero, if_neg fun h => ?_]
        rcases e.1 h.2 with h' | h'
        · exact h1 ⟨h.1, h'⟩
        · exact h2 h'

/-- The armed mass of an account: its armed coins' masses. -/
def armedMass (s : State p L) (a : Rid p ⊕ Run p) : ℝ≥0∞ :=
  ∑' x : CoinIn p, if acct x = a ∧ ArmedIn expandA sl ω s x then massOf expandA sl ω s x else 0

/-- What an account has spent, with an armed coin that it has not spent, is at most its armed mass. -/
theorem spent_add_le (st : GSt p L) (a : Rid p ⊕ Run p) {x₀ : CoinIn p} (ha : acct x₀ = a)
    (hx : ArmedIn expandA sl ω st.1 x₀) (hnc : ¬ Charged expandA sl ω st x₀) :
    spentBy expandA sl ω st a + massOf expandA sl ω st.1 x₀ ≤ armedMass expandA sl ω st.1 a := by
  rw [show massOf expandA sl ω st.1 x₀ = ∑' y : CoinIn p, if y = x₀ then massOf expandA sl ω st.1 y else 0 by
    rw [tsum_ite_eq], spentBy, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h1 : acct y = a ∧ Charged expandA sl ω st y
  · have hne : y ≠ x₀ := fun e => hnc (e ▸ h1.2)
    rw [if_pos h1, if_neg hne, add_zero, if_pos ⟨h1.1, h1.2.1⟩]
  · rw [if_neg h1, zero_add]
    by_cases h2 : y = x₀
    · subst h2; rw [if_pos rfl, if_pos ⟨ha, hx⟩]
    · rw [if_neg h2]; exact zero_le

theorem armedMass_sign (hSM : SignMass) (hS : Check.Sound) (hC : Check.Combination) (hp : p.Ok) {s : State p L}
    (hs : Reached H expandA sl ω s) (rid : Rid p) : armedMass expandA sl ω s (.inl rid) ≤ epsS := by
  have key := hSM hS hC p L sl H expandA ω s rid hp hs
  let g : List (Input p.κ) × Tag → CoinIn p := fun y => (.inl (rid, y.1), y.2)
  have hg : Injective g := fun y y' e => by
    simp only [g, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1.2 e.2
  unfold armedMass epsS
  simp only [massOf, div_eq_mul_inv]
  rw [show (∑' x : CoinIn p, if acct x = .inl rid ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 16)⁻¹ else 0) =
      (∑' x : CoinIn p, if acct x = .inl rid ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) else 0) * ((q : ℝ≥0∞) ^ 16)⁻¹ by
    rw [← ENNReal.tsum_mul_right]; congr 1; funext x; split_ifs <;> simp]
  gcongr
  rw [← hg.tsum_eq (f := fun x => if acct x = .inl rid ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) else 0)]
  · calc (∑' c, if acct (g c) = .inl rid ∧ ArmedIn expandA sl ω s (g c) then
          ((BadAt expandA sl ω s (g c)).ncard : ℝ≥0∞) else 0)
        = ∑' y, Set.indicator {y : List (Input p.κ) × Tag | ArmedIn expandA sl ω s (g y)}
            (fun y => ((BadAt expandA sl ω s (g y)).ncard : ℝ≥0∞)) y :=
          tsum_congr fun y => by simp only [g, acct, true_and, Set.indicator, Set.mem_setOf_eq]
      _ = ∑' y : {y : List (Input p.κ) × Tag // ArmedIn expandA sl ω s (g y)},
            ((BadAt expandA sl ω s (g y.1)).ncard : ℝ≥0∞) := (tsum_subtype _ _).symm
      _ ≤ 2 ^ 24 + 256 := key
  · intro x hx
    rcases x with ⟨⟨rid', H⟩ | ⟨r, H⟩, t⟩
    · have : rid' = rid := by
        by_contra e; apply hx; simp [acct, e]
      subst this; exact ⟨(H, t), rfl⟩
    · exfalso; apply hx; simp [acct]
theorem armedMass_key (hKM : KeyMass) (hS : Check.Sound) (hC : Check.Combination) (hF : Key.FormSound) (hp : p.Ok)
    {s : State p L} (hs : Reached H expandA sl ω s) (r : Run p) : armedMass expandA sl ω s (.inr r) ≤ epsK p sl := by
  have key := hKM hS hC hF p L sl H expandA ω s r hp hs
  let g : List (Input 1) × Tag → CoinIn p := fun y => (.inr (r, y.1), y.2)
  have hg : Injective g := fun y y' e => by
    simp only [g, Prod.mk.injEq, Sum.inr.injEq] at e; exact Prod.ext e.1.2 e.2
  unfold armedMass epsK
  simp only [massOf, div_eq_mul_inv]
  rw [show (∑' x : CoinIn p, if acct x = .inr r ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 16)⁻¹ else 0) =
      (∑' x : CoinIn p, if acct x = .inr r ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) else 0) * ((q : ℝ≥0∞) ^ 16)⁻¹ by
    rw [← ENNReal.tsum_mul_right]; congr 1; funext x; split_ifs <;> simp]
  gcongr
  rw [← hg.tsum_eq (f := fun x => if acct x = .inr r ∧ ArmedIn expandA sl ω s x then
      ((BadAt expandA sl ω s x).ncard : ℝ≥0∞) else 0)]
  · calc (∑' c, if acct (g c) = .inr r ∧ ArmedIn expandA sl ω s (g c) then
          ((BadAt expandA sl ω s (g c)).ncard : ℝ≥0∞) else 0)
        = ∑' y, Set.indicator {y : List (Input 1) × Tag | ArmedIn expandA sl ω s (g y)}
            (fun y => ((BadAt expandA sl ω s (g y)).ncard : ℝ≥0∞)) y :=
          tsum_congr fun y => by simp only [g, acct, true_and, Set.indicator, Set.mem_setOf_eq]
      _ = ∑' y : {y : List (Input 1) × Tag // ArmedIn expandA sl ω s (g y)},
            ((BadAt expandA sl ω s (g y.1)).ncard : ℝ≥0∞) := (tsum_subtype _ _).symm
      _ ≤ 2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d := key
  · intro x hx
    rcases x with ⟨⟨rid', H⟩ | ⟨r', H⟩, t⟩
    · exfalso; apply hx; simp [acct]
    · have : r' = r := by
        by_contra e; apply hx; simp [acct, e]
      subst this; exact ⟨(H, t), rfl⟩

theorem sum_step {ι : Type} (S : Finset ι) (f f' : ι → ℝ≥0∞) (m : ℝ≥0∞) (h : ∀ n ∈ S, f' n ≤ f n)
    (hm : m = 0 ∨ ∃ n₀ ∈ S, f' n₀ + m ≤ f n₀) : ∑ n ∈ S, f' n + m ≤ ∑ n ∈ S, f n := by
  rcases hm with rfl | ⟨n₀, hn₀, h₀⟩
  · rw [add_zero]; exact Finset.sum_le_sum h
  · rw [← Finset.add_sum_erase S f' hn₀, ← Finset.add_sum_erase S f hn₀, add_right_comm]
    exact add_le_add h₀ (Finset.sum_le_sum fun n hn => h n (Finset.mem_of_mem_erase hn))

theorem tsub_step {a b m : ℝ≥0∞} (ha : a ≠ ⊤) (h : b + m ≤ a) : a - (b + m) + m = a - b := by
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ha (le_trans le_self_add h)
  rw [← tsub_tsub, tsub_add_cancel_of_le (ENNReal.le_sub_of_add_le_left hb h)]

/-- The marks of a move: a start of a signing batch, or of a key generation, by the least honest helper. -/
def markS : Move p L → Bool | .start j .. => decide (j ∈ p.first) | _ => false
/-- The same, for key generation. -/
def markK : Move p L → Bool | .keygen (.inl j) _ => decide (j ∈ p.first) | _ => false

/-- New signing processes of the least honest helper come one at a start of its own. -/
theorem procs_card_new {mv : Move p L} {s s' : State p L} (hE : Extends s s') (hS : MoveShape mv s s') :
    (firstProcs s' \ firstProcs s).card ≤ (markS mv).toNat := by
  by_cases hm : markS mv = true
  · rw [hm, Bool.toNat_true, Finset.card_le_one]
    intro a ha b hb
    have hlen : ∀ n ∈ firstProcs s' \ firstProcs s, n = s.batches.length := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      have hlt : n < s'.batches.length := by
        have := hn.1; simp only [firstProcs, Finset.mem_filter, Finset.mem_range] at this; exact this.1
      have hge : ¬ n < s.batches.length := by
        intro hs
        obtain ⟨x, hx⟩ : ∃ x, s.batches[n]? = some x := ⟨_, List.getElem?_eq_getElem hs⟩
        obtain ⟨x', hx', hg⟩ := hE.batches n x hx
        have h1 := hn.1
        simp only [firstProcs, Finset.mem_filter, Finset.mem_range] at h1
        obtain ⟨-, y, hy, j, hj, hpy⟩ := h1
        rw [hx'] at hy; cases hy
        exact hn.2 (by simp only [firstProcs, Finset.mem_filter, Finset.mem_range]
                       exact ⟨hs, x, hx, j, hj, hg.same.1.symm.trans hpy⟩)
      rcases hS.batches with e | ⟨j, rr, t, pk, -, e⟩
      · omega
      · rw [e] at hlt; simp at hlt; omega
    rw [hlen a ha, hlen b hb]
  · have : firstProcs s' \ firstProcs s = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro n hn
      by_contra hn'
      obtain ⟨⟨j, rr, t, rfl, hj⟩, -⟩ := procs_new hE hS hn hn'
      exact hm (by simp [markS, hj])
    rw [this]; simp

/-- New runs of the least honest helper come one at a start of its own key generation. -/
theorem runs_card_new (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) {mv : Move p L} {s s' : State p L}
    (hE : Extends s s') (hS : MoveShape mv s s') (hB : Basic expandA sl ω s) :
    (firstRuns s' \ firstRuns s).card ≤ (markK mv).toNat := by
  have hnew : ∀ r ∈ firstRuns s' \ firstRuns s, ∃ j, mv = .keygen (.inl j) r ∧ j ∈ p.first := fun r hr =>
    (runs_new expandA sl ω hE hS hB (Finset.mem_sdiff.1 hr).1 (Finset.mem_sdiff.1 hr).2).1
  by_cases hm : markK mv = true
  · rw [hm, Bool.toNat_true, Finset.card_le_one]
    intro a ha b hb
    obtain ⟨j, e, -⟩ := hnew a ha
    obtain ⟨j', e', -⟩ := hnew b hb
    rw [e] at e'; cases e'; rfl
  · have : firstRuns s' \ firstRuns s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
      obtain ⟨j, rfl, hj⟩ := hnew r hr
      exact hm (by simp [markK, hj])
    rw [this]; simp

theorem epsS_ne_top : (epsS : ℝ≥0∞) ≠ ⊤ := by
  unfold epsS; exact ENNReal.div_ne_top (by simp) (by simp [q])
theorem epsK_ne_top (p : Setup) (sl : Key.Slots L) : epsK p sl ≠ ⊤ := by
  unfold epsK
  have h2 : (2 * (2 ^ 24 + 256) : ℝ≥0∞) ≠ ⊤ := by exact_mod_cast ENNReal.natCast_ne_top (2 * (2 ^ 24 + 256))
  exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨h2, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)⟩) (by simp [q])
theorem ind_of {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_of_not {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h

/-- **One step, pointwise.** After a step, the potential with the mass of the coin drawn after it was armed is at most the
potential before, the marks, and the event that the coin's value is bad. -/
theorem pot_pointwise (hR : Reaches) (hAS : ArmedStays) (hSM : SignMass) (hKM : KeyMass) (hS : Check.Sound)
    (hC : Check.Combination) (hF : Key.FormSound) (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st)
    {mv : Move p L} {r : mv.Reply × GSt p L} (hr : r ∈ (hostGG H expandA sl ω mv st).support) :
    pot expandA sl ω r.2 + (freshArmed expandA sl ω st mv).elim 0 (massOf expandA sl ω st.1) ≤
      pot expandA sl ω st + (markS mv).toNat * epsS + (markK mv).toNat * epsK p sl +
        (freshArmed expandA sl ω st mv).elim 0
          fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x) := by
  obtain ⟨hh, -, -⟩ := hostGG_support H expandA sl ω hr
  have hst : Step H expandA sl ω (st.1, st.2.1) (r.2.1, r.2.2.1) := ⟨mv, r.1, hh⟩
  have hA := hAS p L sl H expandA ω _ _ hp hI.1 hst
  have hrs : Reached H expandA sl ω st.1 := runs_reached H expandA sl ω hI.1
  have hrs' : Reached H expandA sl ω r.2.1 := runs_reached H expandA sl ω (hI.1.tail hst)
  have hB := (hR p L sl H expandA ω hp).2 _ hrs
  have hB' := (hR p L sl H expandA ω hp).2 _ hrs'
  have hE : Extends st.1 r.2.1 := Next.extends H expandA sl ω (step_next H expandA sl ω hst)
  have hSh : MoveShape mv st.1 r.2.1 := by
    obtain ⟨y, hy, e⟩ := mem_host H expandA sl ω hh
    have := lawWith_leaves (answer_shape (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω mv st.1) _ y hy
    simp only [Prod.mk.injEq] at e
    rw [e.2.1]; exact this
  have hc := charged_step H expandA sl ω hAS hp hI hr
  have hsp := spent_step H expandA sl ω hAS hp hI hr
  have hfr : ∀ y, freshArmed expandA sl ω st mv = some y → st.2.1 (.coin y) = none ∧ ArmedIn expandA sl ω st.1 y := by
    intro y h
    unfold freshArmed at h
    exact (Option.filter_eq_some_iff.1 h).2 |> fun h => by simpa using h
  -- late luck
  have hL : ind (LateHit expandA sl ω r.2) ≤ ind (LateHit expandA sl ω st) + (freshArmed expandA sl ω st mv).elim 0
      fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x) := by
    by_cases h : LateHit expandA sl ω r.2
    · obtain ⟨x, v, hcx, hv, hb⟩ := h
      rw [ind_of (show LateHit expandA sl ω r.2 from ⟨x, v, hcx, hv, hb⟩)]
      rcases (hc x).1.1 hcx with hx | hx
      · have e := (hc x).2 hx
        rw [hv] at e
        have hb' : v ∈ BadAt expandA sl ω st.1 x := by rw [← (hA x hx.1).2]; exact hb
        rw [ind_of (show LateHit expandA sl ω st from ⟨x, v, hx, e.symm, hb'⟩)]
        exact le_self_add
      · have hb' : v ∈ BadAt expandA sl ω st.1 x := by rw [← (hA x (hfr x hx).2).2]; exact hb
        rw [hx, Option.elim, ind_of (show ∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x from ⟨v, hv, hb'⟩)]
        exact le_add_self
    · rw [ind_of_not h]; exact zero_le
  set F := freshArmed expandA sl ω st mv with hFdef
  -- what each process of the least honest helper has spent after the step
  have hlt : ∀ n ∈ firstProcs st.1, n < st.1.batches.length := fun n hn => by
    simp only [firstProcs, Finset.mem_filter, Finset.mem_range] at hn; exact hn.1
  have hspA : ∀ n ∈ firstProcs st.1, spentAt expandA sl ω r.2 n = spentAt expandA sl ω st n +
      (match ridAt st.1 n with
        | some rid => F.elim 0 fun x => if acct x = .inl rid then massOf expandA sl ω st.1 x else 0
        | none => 0) := by
    intro n hn
    cases h : ridAt st.1 n with
    | some rid =>
      have h' := ridAt_step hE h
      simp only [spentAt, h, h', Option.map_some, Option.getD_some]
      exact hsp (.inl rid)
    | none =>
      simp only [spentAt, h, Option.map_none, Option.getD_none, add_zero]
      cases h' : ridAt r.2.1 n with
      | none => simp
      | some rid =>
        have hno := ridAt_fresh expandA sl ω hSh hB hB' h (hlt n hn) h'
        simp only [Option.map_some, Option.getD_some]
        rw [hsp (.inl rid)]
        have h1 : spentBy expandA sl ω st (.inl rid) = 0 := by
          refine ENNReal.tsum_eq_zero.2 fun x => if_neg fun hx => hno x hx.1 (hA x hx.2.1).1
        have h2 : (F.elim 0 fun x => if acct x = .inl rid then massOf expandA sl ω st.1 x else 0) = 0 := by
          cases hF : F with
          | none => rfl
          | some x => exact if_neg fun ha => hno x ha (hA x (hfr x hF).2).1
        rw [h1, h2, add_zero]
  have hspK : ∀ rr, spentBy expandA sl ω r.2 (.inr rr) = spentBy expandA sl ω st (.inr rr) +
      F.elim 0 fun x => if acct x = .inr rr then massOf expandA sl ω st.1 x else 0 := fun rr => hsp (.inr rr)
  -- new accounts
  have hnewA : ∑ n ∈ firstProcs r.2.1 \ firstProcs st.1, (epsS - spentAt expandA sl ω r.2 n) ≤ (markS mv).toNat * epsS :=
    calc _ ≤ ∑ _n ∈ firstProcs r.2.1 \ firstProcs st.1, (epsS : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => tsub_le_self
      _ = (firstProcs r.2.1 \ firstProcs st.1).card * epsS := by simp
      _ ≤ (markS mv).toNat * epsS := by gcongr; exact_mod_cast procs_card_new hE hSh
  have hnewK : ∑ rr ∈ firstRuns r.2.1 \ firstRuns st.1, (epsK p sl - spentBy expandA sl ω r.2 (.inr rr)) ≤
      (markK mv).toNat * epsK p sl :=
    calc _ ≤ ∑ _rr ∈ firstRuns r.2.1 \ firstRuns st.1, epsK p sl := Finset.sum_le_sum fun _ _ => tsub_le_self
      _ = (firstRuns r.2.1 \ firstRuns st.1).card * epsK p sl := by simp
      _ ≤ (markK mv).toNat * epsK p sl := by gcongr; exact_mod_cast runs_card_new expandA sl ω hE hSh hB
  -- the old accounts absorb the mass of the coin drawn after it was armed
  have hold : (∑ n ∈ firstProcs st.1, (epsS - spentAt expandA sl ω r.2 n)) +
      (∑ rr ∈ firstRuns st.1, (epsK p sl - spentBy expandA sl ω r.2 (.inr rr))) + F.elim 0 (massOf expandA sl ω st.1) ≤
      (∑ n ∈ firstProcs st.1, (epsS - spentAt expandA sl ω st n)) +
      ∑ rr ∈ firstRuns st.1, (epsK p sl - spentBy expandA sl ω st (.inr rr)) := by
    cases hFx : F with
    | none =>
      simp only [Option.elim, add_zero]
      refine add_le_add (Finset.sum_le_sum fun n hn => ?_) (Finset.sum_le_sum fun rr _ => ?_)
      · rw [hspA n hn, hFx]; cases ridAt st.1 n <;> simp
      · rw [hspK rr, hFx]; simp
    | some x₀ =>
      simp only [Option.elim]
      obtain ⟨hT, ha⟩ := hfr x₀ hFx
      have hnc : ¬ Charged expandA sl ω st x₀ := fun h => h.2.1 hT
      have hacc := armed_acct expandA sl ω hp hB ha
      rcases hx : acct x₀ with rid₀ | r₀
      · obtain ⟨n₀, hn₀, hr₀⟩ := hacc.1 rid₀ hx
        have hcap := (spent_add_le expandA sl ω st (.inl rid₀) hx ha hnc).trans
          (armedMass_sign H expandA sl ω hSM hS hC hp hrs rid₀)
        rw [add_right_comm]
        refine add_le_add (sum_step _ _ _ _ (fun n hn => ?_) (.inr ⟨n₀, hn₀, ?_⟩)) (Finset.sum_le_sum fun rr _ => ?_)
        · rw [hspA n hn, hFx]; exact tsub_le_tsub_left le_self_add _
        · rw [hspA n₀ hn₀, hFx, hr₀]
          simp only [Option.elim, hx, if_pos, spentAt, hr₀, Option.map_some, Option.getD_some]
          rw [tsub_step epsS_ne_top hcap]
        · rw [hspK rr, hFx]; simp [hx]
      · have hr₀ := hacc.2 r₀ hx
        have hcap := (spent_add_le expandA sl ω st (.inr r₀) hx ha hnc).trans
          (armedMass_key H expandA sl ω hKM hS hC hF hp hrs r₀)
        rw [add_assoc]
        refine add_le_add (Finset.sum_le_sum fun n hn => ?_) (sum_step _ _ _ _ (fun rr _ => ?_) (.inr ⟨r₀, hr₀, ?_⟩))
        · rw [hspA n hn, hFx]; cases ridAt st.1 n <;> simp [hx]
        · rw [hspK rr, hFx]; exact tsub_le_tsub_left le_self_add _
        · rw [hspK r₀, hFx]
          simp only [Option.elim, hx, if_pos]
          rw [tsub_step (epsK_ne_top p sl) hcap]
  -- join
  unfold pot
  rw [← Finset.sum_sdiff (procs_sub hE), ← Finset.sum_sdiff (runs_sub hE)]
  calc _ ≤ ind (LateHit expandA sl ω st) + (F.elim 0 fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧
          v ∈ BadAt expandA sl ω st.1 x)) + ((markS mv).toNat * epsS + (markK mv).toNat * epsK p sl) +
        ((∑ n ∈ firstProcs st.1, (epsS - spentAt expandA sl ω r.2 n)) +
          (∑ rr ∈ firstRuns st.1, (epsK p sl - spentBy expandA sl ω r.2 (.inr rr))) + F.elim 0 (massOf expandA sl ω st.1)) := by
        have := add_le_add (add_le_add hL (add_le_add hnewA hnewK)) (le_refl ((∑ n ∈ firstProcs st.1,
          (epsS - spentAt expandA sl ω r.2 n)) + (∑ rr ∈ firstRuns st.1, (epsK p sl - spentBy expandA sl ω r.2 (.inr rr))) +
          F.elim 0 (massOf expandA sl ω st.1)))
        refine le_trans (le_of_eq ?_) this
        ring
    _ ≤ _ := by
        have := add_le_add (le_refl (ind (LateHit expandA sl ω st) + (F.elim 0 fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧
          v ∈ BadAt expandA sl ω st.1 x)) + ((markS mv).toNat * epsS + (markK mv).toNat * epsK p sl))) hold
        refine le_trans this (le_of_eq ?_)
        ring

/-- A fresh coin, drawn uniformly, is bad with chance its mass. -/
theorem tab_fresh_mean {x₀ : CoinIn p} {T : Tab p L} (hT : T (.coin x₀) = none) (B : Set (Ext Fq)) :
    mean (tabHost (.inr (.coin x₀)) T) (fun w => ind (∃ v, w.2 (.coin x₀) = some v ∧ v ∈ B)) ≤
      (B.ncard : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
  simp only [tabHost, hT, mean_map]
  have hc : (Fintype.card (Ext Fq) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 16 := by simp [ZMod.card]
  rw [← hc]
  refine le_trans (le_of_eq ?_) (mean_unif_set B B.ncard (by rw [(Set.toFinite B).cast_ncard_eq]))
  show mean (unif (Ext Fq)) _ = _
  congr 1; funext v
  simp [Function.update_self]

/-- **One step, in the mean**: the event that the coin drawn after it was armed is bad has chance at most its mass. -/
theorem hit_mean {st : GSt p L} (mv : Move p L) :
    mean (hostGG H expandA sl ω mv st) (fun r => (freshArmed expandA sl ω st mv).elim 0
      fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x)) ≤
      (freshArmed expandA sl ω st mv).elim 0 (massOf expandA sl ω st.1) := by
  cases hF : freshArmed expandA sl ω st mv with
  | none => simp [mean]
  | some x₀ =>
    simp only [Option.elim]
    have hfr : (mv = .coin x₀ ∨ tossed expandA sl ω st.1 mv = some x₀) ∧ st.2.1 (.coin x₀) = none := by
      unfold freshArmed at hF
      have := Option.filter_eq_some_iff.1 hF
      have h2 : st.2.1 (.coin x₀) = none ∧ ArmedIn expandA sl ω st.1 x₀ := by simpa using this.2
      refine ⟨?_, h2.1⟩
      have h1 := this.1
      cases mv <;> simp_all
    unfold hostGG massOf
    rw [mean_map]
    rcases hfr with ⟨hm | hm, hT⟩
    · subst hm
      rw [show st = (st.1, st.2.1, st.2.2) from rfl, host_coin, mean_map]
      exact tab_fresh_mean hT _
    · obtain ⟨n, rfl⟩ : ∃ n, mv = .toss n := by cases mv <;> simp [tossed] at hm ⊢
      obtain ⟨f, hf⟩ := host_toss H expandA sl ω n st.1 st.2.1 x₀ hm
      rw [hf, mean_map]
      exact tab_fresh_mean hT _

/-- **One step of the potential**, in the mean. -/
theorem pot_step (hR : Reaches) (hAS : ArmedStays) (hSM : SignMass) (hKM : KeyMass) (hS : Check.Sound)
    (hC : Check.Combination) (hF : Key.FormSound) (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st)
    (mv : Move p L) :
    mean (hostGG H expandA sl ω mv st) (fun r => pot expandA sl ω r.2) ≤
      pot expandA sl ω st + (markS mv).toNat * epsS + (markK mv).toNat * epsK p sl := by
  set m := (freshArmed expandA sl ω st mv).elim 0 (massOf expandA sl ω st.1)
  have hm : m ≠ ⊤ := by
    cases h : freshArmed expandA sl ω st mv with
    | none => simp [m, h]
    | some x => simp only [m, h, Option.elim, massOf]; exact ENNReal.div_ne_top (by simp) (by simp [q])
  refine (ENNReal.add_le_add_iff_right hm).1 ?_
  calc mean (hostGG H expandA sl ω mv st) (fun r => pot expandA sl ω r.2) + m
      = mean (hostGG H expandA sl ω mv st) (fun r => pot expandA sl ω r.2 + m) := (mean_add_const _ _ _).symm
    _ ≤ mean (hostGG H expandA sl ω mv st) (fun r => (freshArmed expandA sl ω st mv).elim 0
            (fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x)) +
          (pot expandA sl ω st + (markS mv).toNat * epsS + (markK mv).toNat * epsK p sl)) :=
        mean_mono _ fun r hr => by rw [add_comm (Option.elim _ _ _)]
                                   exact pot_pointwise H expandA sl ω hR hAS hSM hKM hS hC hF hp hI hr
    _ = mean (hostGG H expandA sl ω mv st) (fun r => (freshArmed expandA sl ω st mv).elim 0
            fun x => ind (∃ v, r.2.2.1 (.coin x) = some v ∧ v ∈ BadAt expandA sl ω st.1 x)) +
          (pot expandA sl ω st + (markS mv).toNat * epsS + (markK mv).toNat * epsK p sl) := mean_add_const _ _ _
    _ ≤ m + (pot expandA sl ω st + (markS mv).toNat * epsS + (markK mv).toNat * epsK p sl) :=
        add_le_add (hit_mean H expandA sl ω mv) le_rfl
    _ = _ := add_comm _ _

/-- The start of the run. -/
def gst₀ : GSt p L := (State.empty, fun _ => none, ∅, ∅)

theorem inv_start : Inv H expandA sl ω (gst₀ (p := p) (L := L)) :=
  ⟨.refl, fun _ h => (h rfl).elim, fun _ h => by rcases h with h | h <;> exact h.elim⟩

theorem pot_start : pot expandA sl ω (gst₀ (p := p) (L := L)) = 0 := by
  have h1 : ¬ LateHit expandA sl ω (gst₀ (p := p) (L := L)) := fun ⟨_, _, ⟨_, h, _⟩, _⟩ => h rfl
  have h2 : firstProcs (State.empty : State p L) = ∅ := by simp [firstProcs, State.empty]
  have h3 : firstRuns (State.empty : State p L) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
    rw [firstRuns, Finset.mem_filter] at hr
    obtain ⟨-, j, -, h⟩ := hr
    simp [State.keyProc, State.empty] at h
  unfold pot
  rw [ind_of_not h1]
  show (0 : ℝ≥0∞) + ∑ n ∈ firstProcs (State.empty : State p L), _ + ∑ r ∈ firstRuns (State.empty : State p L), _ = 0
  rw [h2, h3]; simp

/-- **Late luck.** Over a run of the adversary, the chance that a coin drawn after it was armed lies among its bad values is at
most `Q_b ε_s + R_k ε_k`. -/
theorem late_bound (hR : Reaches) (hAS : ArmedStays) (hSM : SignMass) (hKM : KeyMass) (hS : Check.Sound)
    (hC : Check.Combination) (hF : Key.FormSound) (hp : p.Ok) {𝒜 : Adversary p L} {Qc QG Qb Rk : ℕ}
    (hb : Bounded 𝒜 Qc QG Qb Rk) :
    mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀) (fun r => ind (LateHit expandA sl ω r.2)) ≤
      Qb * epsS + Rk * epsK p sl := by
  have h₁ : 𝒜.Calls markS Qb := Prog.Calls.of_le (fun mv h => by cases mv <;> simp_all [markS]) hb.2.2.1
  have h₂ : 𝒜.Calls markK Rk := Prog.Calls.of_le (fun mv h => by
    cases mv with
    | keygen x r => cases x <;> simp_all [markK]
    | _ => simp_all [markK]) hb.2.2.2
  calc _ ≤ mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀) (fun r => pot expandA sl ω r.2) :=
        mean_mono _ fun r _ => by unfold pot; exact le_self_add.trans (le_self_add)
    _ ≤ pot expandA sl ω gst₀ + Qb * epsS + Rk * epsK p sl :=
        mean_lawWith_le_two (h := hostGG H expandA sl ω) (Ψ := pot expandA sl ω) (Inv := Inv H expandA sl ω)
          (a := epsS) (b := epsK p sl) (fun mv st hI r hr => inv_step H expandA sl ω hAS hp hI hr)
          (fun mv st hI => pot_step H expandA sl ω hR hAS hSM hKM hS hC hF hp hI mv) h₁ h₂ (inv_start H expandA sl ω)
    _ = _ := by rw [pot_start, zero_add]
end Step
end GyreHelped.Engine.Luck
