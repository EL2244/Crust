import Wrapped.Proof.Step
import Nunatak.Proof.Mask.Inside
/-! # With every attempt simulated, the run is the reduction's run inside the stock game

Under the bound on attempts, every attempt of the last hybrid is simulated. The reduction `toStock` runs the same parties with
the same simulation, and asks the stock signer only for an attempt's own message, so the signer's log holds only messages
that the parties' log holds, and a win of the run is a win in the stock game. -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Nunatak (Asker CallsIn callsIn_bind callsIn_pure callsIn_sample callsIn_map callsIn_call callsIn_via
  leaves_bind leaves_pure leaves_all leaves_and leaves_mono leaves_serve_fst mem_law_leaves orc signG logStep orc_eq
  leaves_serve_log serve_records serve_mean_closed upS hashS hashS_eq)
open scoped BigOperators ENNReal

namespace Prep
variable (P : Prep)

/-- The answers of hybrid `τ`: the first `τ` attempts simulated. -/
def hybAns (H : Bytes → Out) (L τ : ℕ) (a : Rho × Mat) (s : Pair) : P.Ans := fun j =>
  if j < τ then P.simAns H L a s j else P.trueAnswer H a.2 s j
/-- The stock game that the reduction plays, for one seed and key. -/
def stockRun (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (B : P.Forger H expandA) (a : Rho × Mat) (s : Pair) :
    ℝ≥0∞ :=
  mean (law ((P.toStock H expandA L B (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    valid H (PK.of a (image a.2 s)) r.1 * ind (r.1.1 ∉ r.2.map Prod.fst)

/-! ## The parties and the simulation under a change of host -/
section Natural
variable {Q₀ Q Q' : Type} {R₀ : Q₀ → Type} {R : Q → Type} {R' : Q' → Type}

theorem parties_attempt (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out) (pk : PK)
    (answer : P.Answer Q R) (n : ℕ) (a : P.Arg) (msg : Bytes) (st : P.State) (r : P.NonceRec)
    (hr : st.nonces[n]? = some r) (hs : r.spent = false) :
    P.parties up hash pk answer (.inr (.attempt n a msg)) st = digest hash pk msg >>= fun mu =>
      answer st.attempts.length r.k r.pub a msg mu >>= fun res =>
      pure (some (P.early res.1.1), { st with
        nonces := st.nonces.set n { r with last := some st.attempts.length },
        attempts := st.attempts ++ [⟨n, msg, res.1.1, res.1.2, res.2.1, res.2.2⟩],
        log := (msg, none) :: st.log }) := by
  simp only [parties, hr, hs, Bool.false_eq_true, if_false]

theorem via_parties (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out) (pk : PK) (answer : P.Answer Q R)
    (g : (x : Q) → Prog Q' R' (R x)) (x : Q₀ ⊕ P.Ask) (st : P.State) :
    (P.parties up hash pk answer x st).via g = P.parties (fun y => (up y).via g) (fun m => (hash m).via g) pk
      (fun j k gg a msg mu => (answer j k gg a msg mu).via g) x st := by
  rcases x with y | k | ⟨n, a, msg⟩ | b
  · simp only [parties, via_map]
  · simp only [parties, via_bind, via_sample, via_pure]
  · cases hr : st.nonces[n]? with
    | none => simp only [parties, hr, via_pure]
    | some r =>
      cases hs : r.spent with
      | true => simp only [parties, hr, hs, if_true, via_pure]
      | false =>
        rw [P.parties_attempt _ _ _ _ n a msg st r hr hs, P.parties_attempt _ _ _ _ n a msg st r hr hs]
        simp only [via_bind, via_digest', via_pure]
  · cases h1 : st.attempts[b]? with
    | none => simp only [parties, h1, via_pure]
    | some t =>
      cases h2 : st.nonces[t.nonce]? with
      | none => simp only [parties, h1, h2, via_pure]
      | some r =>
        by_cases h3 : r.spent = false ∧ r.last = some b
        · simp only [parties, h1, h2, h3, and_self, if_true, via_pure]
        · simp only [parties, h1, h2, h3, if_false, via_pure]

variable (H : Bytes → Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_failing (k : P.Kn) (gg : P.Pub) (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    (P.failing H k gg t mu n : Prog Q R _).via g = P.failing H k gg t mu n := by
  simp only [failing, via_map, via_firstSome, via_bind, via_sample, via_pure]

/-- The simulation as a chain of binds. -/
theorem simulated_eq (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (gg : P.Pub) (a : P.Arg)
    (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    P.simulated H L A t k gg a signer mu = Gyre.Online.asks (fun x => pure (H x)) L t mu >>= fun b =>
      (if b then signer else pure none) >>= fun sg => (sg.elim (pure none) (fun σ => sample (P.fit H A t k gg a σ)) >>= fun sh =>
        sh.elim ((·, none) <$> P.failing H k gg t mu 128) pure >>= fun v => pure (v, sg)) := by
  unfold simulated
  refine congrArg _ (funext fun b => ?_)
  split_ifs <;> rfl

theorem via_simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (gg : P.Pub) (a : P.Arg)
    (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    (P.simulated H L A t k gg a signer mu).via g = P.simulated H L A t k gg a (signer.via g) mu := by
  rw [simulated_eq, simulated_eq, via_bind]
  have e : (Gyre.Online.asks (fun x => (pure (H x) : Prog Q R Out)) L t mu).via g =
      Gyre.Online.asks (fun x => (pure (H x) : Prog Q' R' Out)) L t mu := by
    rw [Gyre.Online.via_asks]; rfl
  rw [e]
  refine congrArg _ (funext fun b => ?_)
  rw [via_bind, via_ite, via_pure]
  refine congrArg _ (funext fun o => ?_)
  rw [via_bind]
  congr 1
  · cases o with
    | none => rfl
    | some sg => simp only [Option.elim_some, via_sample]
  · funext sh
    rw [via_bind]
    congr 1
    · cases sh with
      | none => simp only [Option.elim_none, via_map, via_failing]
      | some x => rfl
end Natural

/-! ## The reduction inside the stock game -/
section Stock
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The reduction's answer, as `toStock` writes it. -/
def ansS : P.Answer (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig) := fun _ k g x msg mu => do
  let r ← P.simulated H L a.2 (image a.2 s) k g x (call (Sum.inr msg)) mu
  pure (r.1, r.2, false)
/-- The reduction's parties. -/
abbrev partiesS (pk : PK) := P.parties upS (hashS H expandA) pk (P.ansS H L a s)

theorem callsIn_simulatedS (S : Set Bytes) (A : Mat) (t : Vec 6 Fq) (k : P.Kn) (g : P.Pub) (x : P.Arg) {msg : Bytes}
    (hm : msg ∈ S) (mu : Bytes) : CallsIn S (P.simulated H L A t k g x (call (Sum.inr msg)) mu) := by
  rw [simulated_eq]
  have e : (Gyre.Online.asks (fun x => (pure (H x) : Asker Out)) L t mu) =
      (Gyre.Online.asks (fun x => (pure (H x) : Gyre.Online.Closed Out)) L t mu).via upS := by
    rw [Gyre.Online.via_asks]; rfl
  rw [e]
  refine callsIn_bind S (callsIn_via S _ _) fun b => callsIn_bind S ?_ fun sg => callsIn_bind S ?_ fun sh =>
    callsIn_bind S ?_ fun v => callsIn_pure S _
  · split_ifs
    · exact callsIn_call S hm
    · exact callsIn_pure S _
  · cases sg with
    | none => exact callsIn_pure S _
    | some sg => exact callsIn_sample S _
  · cases sh with
    | none =>
      rw [Option.elim_none, show (P.failing H k g t mu 128 : Asker _) = (P.failing H k g t mu 128 : Gyre.Online.Closed _).via upS
        from (P.via_failing H upS k g t mu 128).symm]
      exact callsIn_map S _ (callsIn_via S _ _)
    | some x => exact callsIn_pure S _

theorem callsIn_digestS (S : Set Bytes) (pk : PK) (msg : Bytes) : CallsIn S (digest (hashS H expandA) pk msg) := by
  rw [hashS_eq, ← via_digest']; exact callsIn_via S _ _

theorem stock_combine (S : Set Bytes) {β : Type} (p : Asker (β × P.State)) (hp : CallsIn S p) (st : P.State)
    (hq : Leaves (fun res => st.log ⊆ res.2.log ∧ ∀ m ∈ S, m ∈ res.2.log.map Prod.fst) p)
    (log : List (Bytes × Option Sig)) :
    Leaves (fun r => (∀ e ∈ r.2, e ∈ log ∨ e.1 ∈ r.1.2.log.map Prod.fst) ∧ st.log ⊆ r.1.2.log)
      (p.serve (orc H expandA L a s) log) := by
  have h1 := leaves_serve_log H expandA L a s S log p hp log fun e he => Or.inl he
  have h2 := leaves_serve_fst hq (orc H expandA L a s) log
  refine leaves_mono (leaves_and h1 h2) fun r ⟨hr1, hr2⟩ => ⟨fun e he => ?_, hr2.1⟩
  rcases hr1 e he with h | h
  · exact Or.inl h
  · exact Or.inr (hr2.2 _ h)

/-- In one step, the oracle's log grows only by messages that the parties' log holds, and the parties' log grows. -/
theorem stock_step (pk : PK) (x : Empty ⊕ P.Ask) (st : P.State) (log : List (Bytes × Option Sig)) :
    Leaves (fun r => (∀ e ∈ r.2, e ∈ log ∨ e.1 ∈ r.1.2.log.map Prod.fst) ∧ st.log ⊆ r.1.2.log)
      ((P.partiesS H expandA L a s pk x st).serve (orc H expandA L a s) log) := by
  rcases x with y | k | ⟨n, x, msg⟩ | b
  · exact y.elim
  · refine P.stock_combine H expandA L a s ∅ _ ?_ st ?_ log
    · exact callsIn_bind ∅ (callsIn_sample ∅ _) fun _ => callsIn_pure ∅ _
    · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ =>
        leaves_pure ⟨List.Subset.refl _, fun m hm => hm.elim⟩
  · cases hr : st.nonces[n]? with
    | none =>
      simp only [partiesS, parties, hr]
      exact ⟨fun e he => Or.inl he, List.Subset.refl _⟩
    | some r =>
      cases hs : r.spent with
      | true =>
        simp only [partiesS, parties, hr, hs, if_true]
        exact ⟨fun e he => Or.inl he, List.Subset.refl _⟩
      | false =>
        rw [partiesS, P.parties_attempt _ _ _ _ n x msg st r hr hs]
        refine P.stock_combine H expandA L a s {msg} _ ?_ st ?_ log
        · refine callsIn_bind _ (callsIn_digestS H expandA _ pk msg) fun mu => callsIn_bind _ ?_ fun _ =>
            callsIn_pure _ _
          exact callsIn_bind _ (P.callsIn_simulatedS H L _ _ _ _ _ _ (Set.mem_singleton msg) _) fun _ => callsIn_pure _ _
        · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_bind (leaves_all _ fun _ => trivial)
            fun _ _ => leaves_pure ⟨List.subset_cons_of_subset _ (List.Subset.refl _), fun m hm => by
              rw [Set.mem_singleton_iff] at hm; subst hm; simp⟩
  · refine P.stock_combine H expandA L a s ∅ _ ?_ st ?_ log
    · simp only [partiesS, parties]
      split <;> (try split) <;> (try split_ifs) <;> exact callsIn_pure _ _
    · simp only [partiesS, parties]
      split <;> (try split) <;> (try split_ifs) <;>
        first
        | exact leaves_pure ⟨List.Subset.refl _, fun m hm => hm.elim⟩
        | exact leaves_pure ⟨List.subset_append_of_subset_right _ (List.Subset.refl _), fun m hm => hm.elim⟩

/-- The reduction's host, on the parties' state and the oracle's log. -/
def combS (pk : PK) (x : Empty ⊕ P.Ask) (u : P.State × List (Bytes × Option Sig)) :
    Gyre.Online.Closed (Two (fun _ : Empty => Unit) Ask.Reply x × P.State × List (Bytes × Option Sig)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (P.partiesS H expandA L a s pk x u.1).serve (orc H expandA L a s) u.2

theorem hashS_via : (fun m => (hashS H expandA m).via (signG H L a s)) = fixedHash H := funext fun _ => rfl

theorem ansS_via : (fun j k g x msg mu => (P.ansS H L a s j k g x msg mu).via (signG H L a s)) = P.simAns H L a s := by
  funext j k g x msg mu
  simp only [ansS, simAns, via_bind, via_pure, via_simulated, via_call]
  rfl

/-- Without the oracle's log, the reduction's host is the host of the simulated answers. -/
theorem combS_fst (pk : PK) (x : Empty ⊕ P.Ask) (u : P.State × List (Bytes × Option Sig)) :
    (law (P.combS H expandA L a s pk x u)).map (fun r => (r.1, r.2.1)) = P.host H pk (P.simAns H L a s) x u.1 := by
  calc (law (P.combS H expandA L a s pk x u)).map (fun r => (r.1, r.2.1))
      = law (Prod.fst <$> (P.partiesS H expandA L a s pk x u.1).serve (orc H expandA L a s) u.2) := by
        unfold combS; rw [← Gyre.Online.law_map, Functor.map_map]
    _ = law ((P.partiesS H expandA L a s pk x u.1).via (signG H L a s)) :=
        congrArg LowerBounds.Exact.law (serve_records (signG H L a s) logStep (orc_eq H expandA L a s) _ _)
    _ = P.host H pk (P.simAns H L a s) x u.1 := by
        unfold host partiesS
        rw [via_parties, hashS_via, ansS_via]
        congr 2
        funext y
        exact y.elim

/-- The oracle's log holds only messages of the parties' log. -/
theorem stock_inv (pk : PK) (x : Empty ⊕ P.Ask) (u : P.State × List (Bytes × Option Sig))
    (hu : ∀ e ∈ u.2, e.1 ∈ u.1.log.map Prod.fst) :
    ∀ r ∈ (law (P.combS H expandA L a s pk x u)).support, ∀ e ∈ r.2.2, e.1 ∈ r.2.1.log.map Prod.fst := by
  intro r hr
  refine mem_law_leaves (P := fun r => ∀ e ∈ r.2.2, e.1 ∈ r.2.1.log.map Prod.fst) ?_ hr
  unfold combS
  rw [map_eq_bind_pure_comp]
  refine leaves_bind (P.stock_step H expandA L a s pk x u.1 u.2) fun r hr' => leaves_pure fun e he => ?_
  rcases hr'.1 e he with h | h
  · exact List.map_subset _ hr'.2 (hu e h)
  · exact h

/-- The reduction's run inside the stock game wins at least as often as the run of its answers. -/
theorem stock_le (pk : PK) (p : P.Run) :
    P.val H pk (P.simAns H L a s) (P.wins H pk) p State.empty ≤
    mean (law ((Prod.fst <$> p.serve (P.partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) []))
      fun r => valid H pk r.1 * ind (r.1.1 ∉ r.2.map Prod.fst) := by
  have e1 : (Prod.fst <$> p.serve (P.partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) [] =
      (fun r => (r.1, r.2.2)) <$> p.serve (P.combS H expandA L a s pk) (State.empty, []) := by
    rw [serve_map, serve_serve_pair, Functor.map_map]
    rfl
  rw [e1, Gyre.Online.law_map, mean_map, serve_mean_closed]
  have hinv := lawWith_inv (h := fun x u => law (P.combS H expandA L a s pk x u))
    (Inv := fun u => ∀ e ∈ u.2, e.1 ∈ u.1.log.map Prod.fst)
    (fun x u hu r hr => P.stock_inv H expandA L a s pk x u hu r hr) p (s := (State.empty, [])) (by simp)
  have habs := lawWith_abs Prod.fst (h' := P.host H pk (P.simAns H L a s))
    (fun x u => P.combS_fst H expandA L a s pk x u) p (State.empty, [])
  unfold val
  rw [show (State.empty : P.State) = ((State.empty : P.State), ([] : List (Bytes × Option Sig))).1 from rfl, ← habs, mean_map]
  refine mean_mono _ fun r hr => ?_
  have hi := hinv r hr
  simp only [wins]
  refine mul_le_mul' le_rfl (ind_mono fun h c => h.1 ?_)
  obtain ⟨e, he, he'⟩ := List.mem_map.1 c
  rw [← he']
  exact hi e he
end Stock

/-- **Inside.** Under the bound on attempts, the last hybrid is at most the reduction's win in the stock game. -/
theorem inside (H : Bytes → Out) (expandA : Rho → Mat) (L N : ℕ) (B : P.Forger H expandA) (a : Rho × Mat) (s : Pair)
    (hN : P.Starts H expandA B N) :
    P.val H (PK.of a (image a.2 s)) (P.hybAns H L N a s) (P.wins H (PK.of a (image a.2 s))) (B (a, image a.2 s))
      State.empty ≤ P.stockRun H expandA L B a s := by
  rw [P.val_capped H _ (F' := P.simAns H L a s) _ (hN _) fun j hj => by simp only [hybAns, if_pos hj]]
  exact P.stock_le H expandA L a s _ _
end Prep
end Wrapped
