import GyreHelped.Engine.Proof.Luck.Facts
import GyreHelped.Engine.Proof.Luck.Potential
import Common.Tools.Calls
/-! # Steps of the host and the table

The table of private oracles only grows, and a program that calls no coin hash leaves its coin entries as they were. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField} {α : Type}

/-- A call of the private coin hash. -/
def isCoin : Empty ⊕ Oracle p L → Bool
  | .inr (.coin _) => true
  | _ => false

theorem tab_grows (q : Act p L Empty (fun _ => Unit) α) (T : Tab p L) :
    ∀ r ∈ (lawWith tabHost q T).support, ∀ z v, T z = some v → r.2 z = some v := by
  induction q generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun _ _ h => h
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b T r hb
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine fun z' v h => ih y.1 y.2 r hb z' v ?_
    rcases z with e | z
    · exact e.elim
    · simp only [tabHost] at hy
      split at hy
      · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact h
      · rename_i hz
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        by_cases e : z' = z
        · subst e; rw [hz] at h; cases h
        · simp [Function.update, e, h]

/-- A program that calls no coin hash leaves the table's coin entries as they were. -/
theorem tab_keep (q : Act p L Empty (fun _ => Unit) α) (hq : q.Calls isCoin 0) (T : Tab p L) :
    ∀ r ∈ (lawWith tabHost q T).support, ∀ x, r.2 (.coin x) = T (.coin x) := by
  induction q generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun _ => rfl
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) T r hb
  | ask z k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have h0 : isCoin z = false := by have := hq.1; cases h : isCoin z <;> simp_all
    intro x
    rw [ih y.1 (by simpa [h0] using hq.2 y.1) y.2 r hb x]
    rcases z with e | z
    · exact e.elim
    · simp only [tabHost] at hy
      split at hy
      · rw [PMF.mem_support_pure_iff] at hy; rw [hy]
      · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        have e : Oracle.coin x ≠ z := by rintro rfl; simp [isCoin] at h0
        simp [Function.update, e]

/-! ## Which moves call the coin hash -/

section Zero
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {β γ : Type}
theorem c0_bind {q : Prog Q R β} {f : β → Prog Q R γ} (hq : q.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
    (q >>= f).Calls o 0 := hq.bind_le hf (by simp)
theorem c0_each {n : ℕ} {f : Fin n → Prog Q R β} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 :=
  (Prog.Calls.each (a := 0) hf).mono (by simp)
theorem calls_mapM (f : β → Prog Q R γ) (hf : ∀ b, (f b).Calls o 0) : ∀ l : List β, (l.mapM f).Calls o 0
  | [] => by simpa using Prog.Calls.pure (o := o) ([] : List γ) 0
  | b :: l => by
    rw [List.mapM_cons]
    exact c0_bind (hf b) fun _ => c0_bind (calls_mapM f hf l) fun _ => Prog.Calls.pure _ 0
end Zero

section Moves
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

theorem ask_noCoin {z : Oracle p L} (hz : ∀ x, z ≠ .coin x) :
    (ask (Q := Empty) (R := fun _ => Unit) z).Calls isCoin 0 :=
  Prog.Calls.call_zero (by cases z <;> simp_all [isCoin]) 0

theorem stepPlan_noCoin {κ : ℕ} {β : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq β) (mv : Move p L) (x : Proc p κ)
    (said : Log p) (h : ∀ n, mv ≠ .toss n) :
    (stepPlan (Q := Empty) (R := fun _ => Unit) mk j cv sent c mv x said).Calls isCoin 0 := by
  unfold stepPlan
  split
  · exact Prog.Calls.pure _ _
  · split <;> first | exact Prog.Calls.pure _ _ | exact (h _ rfl).elim

theorem procStep_noCoin (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) (h : ∀ n, mv ≠ .toss n) :
    (procStep (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) ω mv n s).Calls isCoin 0 := by
  unfold procStep
  split
  · split
    · split
      · exact (stepPlan_noCoin _ _ _ _ _ mv _ _ h).map
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  · split
    · split
      · exact (stepPlan_noCoin _ _ _ _ _ mv _ _ h).map
      · split <;> exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

theorem shareOf_noCoin (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    (shareOf (Q := Empty) (R := fun _ => Unit) a j named).Calls isCoin 0 := by
  unfold shareOf
  refine c0_bind (c0_each fun b => ?_) fun _ => Prog.Calls.pure _ 0
  split_ifs
  · exact Prog.Calls.pure _ _
  · exact ask_noCoin (by simp)
  · exact Prog.Calls.pure _ _

/-- Every move but a coin call and a toss calls no coin hash. -/
theorem answer_noCoin (ω : Table p L) (mv : Move p L) (s : State p L) (hc : ∀ x, mv ≠ .coin x) (ht : ∀ n, mv ≠ .toss n) :
    (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv s).Calls isCoin 0 := by
  have dg : ∀ (k : PK) (m : Bytes), (digest (fun x => (pure (H x) : Act p L Empty (fun _ => Unit) Out)) k m).Calls isCoin 0 :=
    fun k m => (Prog.Calls.digest (k := 0) (fun _ => Prog.Calls.pure _ 0) k m).mono (by simp)
  cases mv with
  | coin x => exact (hc x rfl).elim
  | toss n => exact (ht n rfl).elim
  | oracle x => exact (ask_noCoin (by simp)).map
  | deal n nm => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | take n nm got => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | send n => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | shown n o => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | echo n => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | pass n => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | lists n Ls => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | sealed n Ls => exact procStep_noCoin expandA sl ω _ n s (by simp)
  | start j r t => exact Prog.Calls.pure _ _
  | keygen x r => exact Prog.Calls.pure _ _
  | join n ns => exact Prog.Calls.pure _ _
  | nonce i => exact Prog.Calls.pure _ _
  | accept i lab named => simp only [answer, answerWith]; split <;> exact Prog.Calls.pure _ _
  | receive i r rc => exact Prog.Calls.pure _ _
  | handoff n rq named =>
    simp only [answer, answerWith]
    split
    · split
      · split
        · split_ifs
          · refine c0_bind (calls_mapM _ (fun g => ?_) _) fun _ => Prog.Calls.pure _ 0
            refine c0_bind (c0_each fun b => ?_) fun _ => Prog.Calls.pure _ 0
            split_ifs
            · exact Prog.Calls.pure _ _
            · exact ask_noCoin (by simp)
            · exact Prog.Calls.pure _ _
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round1 a j msg =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · exact c0_bind (shareOf_noCoin _ _ _) fun _ => c0_bind (ask_noCoin (by simp)) fun _ => Prog.Calls.pure _ 0
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round2 a j e =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · exact c0_bind (dg _ _) fun _ => c0_bind (shareOf_noCoin _ _ _) fun _ =>
          c0_bind (ask_noCoin (by simp)) fun _ => Prog.Calls.pure _ 0
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | round3 a j psi psi' =>
    simp only [answer, answerWith]
    split
    · split_ifs
      · refine c0_bind (dg _ _) fun _ => ?_
        split_ifs
        · exact Prog.Calls.sample_bind fun _ => c0_bind (ask_noCoin (by simp)) fun _ =>
            c0_bind (ask_noCoin (by simp)) fun _ => c0_bind (shareOf_noCoin _ _ _) fun _ => Prog.Calls.pure _ 0
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

theorem stepPlan_toss_coin {κ : ℕ} {β : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (t : Tag) (k : Ext Fq → Plan κ Fq β) (n : PId)
    (x : Proc p κ) (said : Log p) (hh : x.halted = false) :
    stepPlan (L := L) (Q := Empty) (R := fun _ => Unit) mk j cv sent (.coin t k) (.toss n) x said =
      (fun r => ([], { x with view := x.view ++ [.coin r] }, said)) <$> ask (.coin (mk.coin (Input.hashed x.view) t)) := by
  simp [stepPlan, hh]

theorem stepPlan_toss_noCoin {κ : ℕ} {β : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq β) (n : PId) (x : Proc p κ)
    (said : Log p) (h : x.halted = true ∨ ∀ t k, c ≠ .coin t k) :
    (stepPlan (L := L) (Q := Empty) (R := fun _ => Unit) mk j cv sent c (.toss n) x said).Calls isCoin 0 := by
  unfold stepPlan
  split
  · exact Prog.Calls.pure _ _
  · rename_i hh
    have h' : ∀ t k, c ≠ .coin t k := h.resolve_left (by simpa using hh)
    split <;> first | exact Prog.Calls.pure _ _ | exact (h' _ _ rfl).elim

/-- A coin call draws the coin at its input, and changes nothing else. -/
theorem host_coin (ω : Table p L) (x : CoinIn p) (s : State p L) (T : Tab p L) :
    host H expandA sl ω (.coin x) (s, T) = (tabHost (.inr (.coin x)) T).map fun r => (r.1, (s, r.2)) := by
  simp only [host, answer, answerWith]
  rw [lawWith_map]
  simp only [ask, lawWith_call, PMF.map_comp]
  rfl

/-- A toss of an honest helper at a coin draws that coin, and the state after it is a function of the coin's value. -/
theorem host_toss (ω : Table p L) (n : PId) (s : State p L) (T : Tab p L) (x : CoinIn p)
    (hx : tossed expandA sl ω s (.toss n) = some x) :
    ∃ f : Ext Fq → State p L, host H expandA sl ω (.toss n) (s, T) = (tabHost (.inr (.coin x)) T).map
      fun r => (([] : List (List Fq)), (f r.1, r.2)) := by
  rcases n with n | n
  · cases hb : s.batches[n]? with
    | none => simp [tossed, hb] at hx
    | some y =>
      rcases hp : y.party with j | i <;> rcases hn : y.nonces with _ | ns <;> simp [tossed, hb, hp, hn] at hx
      by_cases hh : y.halted = true
      · simp [hh] at hx
      cases hc : y.signAt expandA ω y.view with
      | coin t k =>
        simp only [hh, hc, Bool.false_eq_true, ite_false, Option.some.injEq, true_and] at hx
        subst hx
        refine ⟨fun v => { s with batches := s.batches.set n { y with view := y.view ++ [.coin v] } }, ?_⟩
        simp only [host, answer, answerWith, procStep, hb, hp, hn, hc]
        rw [stepPlan_toss_coin _ _ _ _ _ _ _ _ _ (by simpa using hh)]
        rw [lawWith_map, lawWith_map]
        simp only [ask, lawWith_call, PMF.map_comp]
        congr 1; funext r; simp [hp, hn]
      | _ => simp [hh, hc] at hx
  · cases hb : s.keys[n]? with
    | none => simp [tossed, hb] at hx
    | some y =>
      rcases hp : y.party with j | i <;> simp [tossed, hb, hp] at hx
      by_cases hh : y.halted = true
      · simp [hh] at hx
      cases hc : y.keyAt expandA sl ω y.view with
      | coin t k =>
        simp only [hh, hc, Bool.false_eq_true, ite_false, Option.some.injEq, true_and] at hx
        subst hx
        refine ⟨fun v => { s with keys := s.keys.set n { y with view := y.view ++ [.coin v] } }, ?_⟩
        simp only [host, answer, answerWith, procStep, hb, hp, hc]
        rw [stepPlan_toss_coin _ _ _ _ _ _ _ _ _ (by simpa using hh)]
        rw [lawWith_map, lawWith_map]
        simp only [ask, lawWith_call, PMF.map_comp]
        congr 1; funext r; simp [hp]
      | _ => simp [hh, hc] at hx

/-- A toss that reads no coin calls no coin hash. -/
theorem toss_noCoin (ω : Table p L) (n : PId) (s : State p L) (hx : tossed expandA sl ω s (.toss n) = none) :
    (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω (.toss n) s).Calls isCoin 0 := by
  rcases n with n | n
  · cases hb : s.batches[n]? with
    | none => simp only [answer, answerWith, procStep, hb]; exact Prog.Calls.pure _ _
    | some y =>
      rcases hp : y.party with j | i <;> rcases hn : y.nonces with _ | ns <;>
        simp only [answer, answerWith, procStep, hb, hp, hn] <;> try exact Prog.Calls.pure _ _
      refine (stepPlan_toss_noCoin _ _ _ _ _ _ _ _ ?_).map
      by_cases hh : y.halted = true
      · exact .inl hh
      · refine .inr fun t k hc => ?_
        simp [tossed, hb, hp, hn, hh, hc] at hx
  · cases hb : s.keys[n]? with
    | none => simp only [answer, answerWith, procStep, hb]; exact Prog.Calls.pure _ _
    | some y =>
      rcases hp : y.party with j | i <;> simp only [answer, answerWith, procStep, hb, hp]
      · refine (stepPlan_toss_noCoin _ _ _ _ _ _ _ _ ?_).map
        by_cases hh : y.halted = true
        · exact .inl hh
        · refine .inr fun t k hc => ?_
          simp [tossed, hb, hp, hh, hc] at hx
      · exact Prog.Calls.pure _ _
end Moves
end GyreHelped.Engine.Luck
