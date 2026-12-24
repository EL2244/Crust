import LowerBounds.Generic.Proof.Hybrids
import Common.Tools.Prog
import Common.Tools.Calls
/-! # The step to the signer

In the ideal world of the PRF, the coins of a message representative are drawn at its first call and kept. The
simulation asks for the signature of each representative once and keeps it, so each call draws fresh coins, and the
signer on fresh coins is the scheme's signer. The EUF game's log holds only messages that the simulation logged, so each
win of the ideal world is a win of the EUF game. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators ENNReal

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)
variable {α σ : Type}

/-- A program with no calls, lifted, and served: the host's state does not move. -/
theorem serve_via_empty {Q' : Type} {R' : Q' → Type} (p : Game α)
    (h : (x : Q') → σ → Game (R' x × σ)) (g : (x : Empty) → Prog Q' R' ((fun _ => Unit) x)) (s : σ) :
    (p.via g).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim

theorem Pr_closed (p : Game Prop) : Env.closed.Pr p = (prob ((fun P : Prop => decide P) <$> p)).toReal := by
  show (Exact.law p True).toReal = (Exact.law ((fun P : Prop => decide P) <$> p) true).toReal
  rw [law_map, PMF.map_apply, tsum_eq_single True ?_]
  · simp
  · intro P hP
    rw [if_neg]
    intro h
    exact hP (eq_true (of_decide_eq_true h.symm))

theorem serve_pure {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : α)
    (s : σ) : (pure x : Prog Q R α).serve h s = pure (x, s) := rfl

section Hosts
variable (k : S.Γ.PK × S.Γ.SK)
/-- The ideal world's answer to the signer's call: coins kept for the representative, or fresh ones. -/
def host1 (msg : Bytes) (T : Bytes → Option S.Coins) : Game (Option S.Γ.Sig × (Bytes → Option S.Coins)) :=
  (keeps (fun _ => unif S.Coins) (Sum.inr (S.rep k.1 msg) : Empty ⊕ Bytes) T :
    Game (S.Coins × (Bytes → Option S.Coins))) >>=
      fun r => pure (S.signMu k.2 r.1 (S.rep k.1 msg), r.2)
/-- The EUF game's answer: the scheme's signer, with its log. -/
def host2 (msg : Bytes) (log : List (Bytes × Option S.Γ.Sig)) : Game (Option S.Γ.Sig × List (Bytes × Option S.Γ.Sig)) :=
  (fun sg => (sg, (msg, sg) :: log)) <$> S.Γ.sign k.2 msg

/-- The two states agree: the same simulated state, no coins for a representative that has no kept signature, and
every message that the signer saw among the answered ones. -/
def Rel (u1 : Kept S × (Bytes → Option S.Coins)) (u2 : Kept S × List (Bytes × Option S.Γ.Sig)) : Prop :=
  u1.1 = u2.1 ∧ (∀ mu, u1.1.2 mu = none → u1.2 mu = none) ∧ ∀ m ∈ u2.2.map Prod.fst, m ∈ u1.1.1

variable (C : Finset (Fin ρ.N)) (pub : E.Pub) (ct : E.Ct) (shC : Fin ρ.N → Fin E.n → ZMod E.P)
/-- The simulated answers below each host, as one host on both states. -/
def comp1 (x : Fin ρ.N × Bytes) (u : Kept S × (Bytes → Option S.Coins)) :
    Game ((Fin ρ.m → ZMod E.P) × Kept S × (Bytes → Option S.Coins)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simAnswer ρ E C k.1 pub ct shC x u.1).serve (host1 k) u.2
def comp2 (x : Fin ρ.N × Bytes) (u : Kept S × List (Bytes × Option S.Γ.Sig)) :
    Game ((Fin ρ.m → ZMod E.P) × Kept S × List (Bytes × Option S.Γ.Sig)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simAnswer ρ E C k.1 pub ct shC x u.1).serve (host2 k) u.2

omit [Fintype K] [Nonempty K] in
theorem step (hk : ∀ msg, law (S.Γ.sign k.2 msg) = (unif S.Coins).map fun c => S.signMu k.2 c (S.rep k.1 msg)) (x : Fin ρ.N × Bytes) (u1 : Kept S × (Bytes → Option S.Coins)) (u2 : Kept S × List (Bytes × Option S.Γ.Sig))
    (hu : Rel u1 u2) (D1 : (Fin ρ.m → ZMod E.P) × Kept S × (Bytes → Option S.Coins) → Game Bool)
    (D2 : (Fin ρ.m → ZMod E.P) × Kept S × List (Bytes × Option S.Γ.Sig) → Game Bool) (c : ℝ≥0∞)
    (hD : ∀ r t1 t2, Rel t1 t2 → prob (D1 (r, t1)) ≤ prob (D2 (r, t2)) + c) :
    prob (comp1 ρ E k C pub ct shC x u1 >>= D1) ≤ prob (comp2 ρ E k C pub ct shC x u2 >>= D2) + c := by
  obtain ⟨st, T⟩ := u1
  obtain ⟨st', log⟩ := u2
  obtain ⟨h1, hT, hlog⟩ := hu
  simp only at h1 hT hlog
  subst h1
  obtain ⟨i, msg⟩ := x
  simp only [comp1, comp2, prog_bind_map]
  by_cases hi : i ∈ C
  · simp only [simAnswer, if_pos hi]
    exact hD _ _ _ ⟨rfl, hT, hlog⟩
  · simp only [simAnswer, if_neg hi]
    have rel : ∀ (sg : Option S.Γ.Sig) (T' : Bytes → Option S.Coins) (log' : List (Bytes × Option S.Γ.Sig)),
        (∀ mu, mu ≠ S.rep k.1 msg → T' mu = T mu) → (∀ m ∈ log'.map Prod.fst, m ∈ msg :: st.1) →
        Rel ((msg :: st.1, Function.update st.2 (S.rep k.1 msg) (some sg)), T')
          ((msg :: st.1, Function.update st.2 (S.rep k.1 msg) (some sg)), log') := by
      intro sg T' log' hT' hlog'
      refine ⟨rfl, fun mu hmu => ?_, hlog'⟩
      by_cases h : mu = S.rep k.1 msg
      · subst h; simp at hmu
      · simp only [Function.update_of_ne h] at hmu ⊢; rw [hT' mu h]; exact hT mu hmu
    cases hc : st.2 (S.rep k.1 msg) with
    | some sg =>
      simp only [Common.serve_seq, prog_pure_bind, serve_via_empty, prog_bind_map, prog_bind_assoc]
      refine prob_bind_le_add fun p => ?_
      exact hD _ _ _ (rel sg T log (fun _ _ => rfl) fun m hm => List.mem_cons_of_mem _ (hlog m hm))
    | none =>
      have hTn : T (S.rep k.1 msg) = none := hT _ hc
      simp only [Common.serve_seq, Common.serve_call, serve_via_empty, prog_bind_map, prog_bind_assoc, serve_pure,
        prog_pure_bind]
      simp only [host1, keeps, hTn, host2, prog_map_eq, prog_bind_assoc, prog_pure_bind]
      let G : Option S.Γ.Sig → Game Bool := fun sg =>
        simPartial ρ E C shC k.1 pub ct (S.rep k.1 msg) (ρ.encode sg) i >>= fun p =>
          D2 (p, (msg :: st.1, Function.update st.2 (S.rep k.1 msg) (some sg)), (msg, sg) :: log)
      calc _ ≤ prob (sample (unif S.Coins) >>= fun cn => G (S.signMu k.2 cn (S.rep k.1 msg))) + c :=
            prob_bind_le_add fun cn => prob_bind_le_add fun p => hD _ _ _ (rel _ _ _
              (fun mu hmu => by unfold Function.update; simp [hmu]) fun m hm => by
                simp only [List.map_cons, List.mem_cons] at hm ⊢
                exact hm.imp id (hlog m))
        _ = prob (S.Γ.sign k.2 msg >>= G) + c := by
            congr 1
            rw [prob, prob, law_bind, law_bind, hk, law_sample, PMF.bind_map]
            rfl
end Hosts

omit [Fintype K] [Nonempty K] in
/-- The step for one key pair. -/
theorem core (B : Forger ρ E) (k : S.Γ.PK × S.Γ.SK)
    (hk : ∀ msg, law (S.Γ.sign k.2 msg) = (unif S.Coins).map fun c => S.signMu k.2 c (S.rep k.1 msg)) (pub : E.Pub) (ct : E.Ct)
    (shC : Fin ρ.N → Fin E.n → ZMod E.P) :
    prob (do
      let r ← (simulationWith ρ E B k.1 pub ct shC).serve (host1 k) fun _ => none
      let v ← S.Γ.verify k.1 r.1.1.1 r.1.1.2
      pure ((fun P : Prop => decide P) (v ∧ r.1.1.1 ∉ r.1.2))) ≤
    prob (do
      let r ← (simulationWith ρ E B k.1 pub ct shC).serve (host2 k) []
      let v ← S.Γ.verify k.1 r.1.1.1 r.1.1.2
      pure ((fun P : Prop => decide P) (v ∧ r.1.1.1 ∉ List.map Prod.fst r.2))) := by
  simp only [simulationWith, Common.serve_seq, Common.serve_serve_pair, prog_bind_assoc, prog_map_eq, prog_pure_bind,
    serve_pure]
  have hs := serve_le (fun _ => false) (comp1 ρ E k B.corrupt pub ct shC) (comp2 ρ E k B.corrupt pub ct shC)
    Rel 0 (fun x u1 u2 hu D1 D2 c hD => (step ρ E k B.corrupt pub ct shC hk x u1 u2 hu D1 D2 c hD).trans
      (le_of_eq (by simp)))
    (B.run (k.1, pub, ct, fun j => if j ∈ B.corrupt then some (shC j) else none)) 0
    (Prog.Calls.none _ 0) (([], fun _ => none), fun _ => none) (([], fun _ => none), [])
    ⟨rfl, fun _ _ => rfl, fun m hm => by simp at hm⟩
    (fun x => S.Γ.verify k.1 x.1.1 x.1.2 >>= fun v => pure ((fun P : Prop => decide P) (v ∧ x.1.1 ∉ x.2.1.1)))
    (fun x => S.Γ.verify k.1 x.1.1 x.1.2 >>= fun v =>
      pure ((fun P : Prop => decide P) (v ∧ x.1.1 ∉ List.map Prod.fst x.2.2))) 0 ?_
  · exact hs.trans_eq (by rw [Nat.cast_zero, zero_mul, add_zero, add_zero]; rfl)
  · intro x t1 t2 ht
    rw [add_zero]
    refine prob_bind_le fun v _ => ?_
    by_cases h1 : v ∧ x.1 ∉ t1.1.1
    · have h2 : v ∧ x.1 ∉ List.map Prod.fst t2.2 := ⟨h1.1, fun hm => h1.2 (ht.2.2 _ hm)⟩
      simp [prob_pure_bool, h1, h2]
    · simp [prob_pure_bool, h1]

omit [Fintype K] [Nonempty K] in
/-- In the ideal world of the PRF the forger wins no more often than the reduction forges. -/
theorem signerStep (hS : S.Hedged) (B : Forger ρ E) :
    Env.closed.Pr (aside (fun _ => unif S.Coins) (toPrf ρ E B)) ≤ S.Γ.euf .closed (toSigner ρ E B) := by
  show Env.closed.Pr _ ≤ Env.closed.Pr _
  rw [Pr_closed, Pr_closed]
  refine ENNReal.toReal_mono (prob_ne_top _) ?_
  simp only [aside, toPrf, toSigner, simulation, prog_map_eq, prog_bind_assoc, Common.serve_seq, Common.serve_via,
    serve_empty, serve_pure, prog_pure_bind, Common.serve_call, Common.serve_sample]
  refine prob_bind_le fun k hk => prob_bind_le fun kp _ => prob_bind_le fun ct _ => prob_bind_le fun shC _ => ?_
  exact core ρ E B k (hS k hk) kp.1 ct shC

omit [Fintype K] [Nonempty K] in
theorem simAnswer_calls (C : Finset (Fin ρ.N)) (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct)
    (shC : Fin ρ.N → Fin E.n → ZMod E.P) (x : Fin ρ.N × Bytes) (st : Kept S) :
    (simAnswer ρ E C pk pub ct shC x st).Calls (fun _ => true) 1 := by
  obtain ⟨i, msg⟩ := x
  have hv : ∀ sg : Option S.Γ.Sig, (Prog.via (fun x : Empty => x.elim)
      (simPartial ρ E C shC pk pub ct (S.rep pk msg) (ρ.encode sg) i) : Signing S (Fin ρ.m → ZMod E.P)).Calls
        (fun _ => true) 0 := fun sg =>
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => y.elim) (Prog.Calls.none _ 0)).mono (by simp)
  simp only [simAnswer]
  split_ifs
  · exact Prog.Calls.pure _ _
  · split
    · exact Prog.Calls.bind_le (a := 0) (b := 0) (Prog.Calls.pure _ _)
        (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (hv _) (fun _ => Prog.Calls.pure _ _) (by simp)) (by simp)
    · exact Prog.Calls.bind_le (a := 1) (b := 0) (Prog.Calls.call_one _)
        (fun _ => Prog.Calls.bind_le (a := 0) (b := 0) (hv _) (fun _ => Prog.Calls.pure _ _) (by simp)) le_rfl

theorem toSignerAsks : ToSignerAsks := by
  intro S K ρ E Q B hB pk
  have hsim : (simulation ρ E B pk).Calls (fun _ => true) Q := by
    simp only [simulation, simulationWith]
    refine Prog.Calls.sample_bind fun kp => Prog.Calls.sample_bind fun ct => Prog.Calls.sample_bind fun shC => ?_
    refine Prog.Calls.bind_le (a := Q) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by simp)
    have := Prog.Calls.serve (o := fun _ => true) (o' := fun _ => true) (k := 1)
      (h := simAnswer ρ E B.corrupt pk kp.1 ct shC)
      (fun x st => (simAnswer_calls ρ E B.corrupt pk kp.1 ct shC x st).mono (by simp))
      (hB (pk, kp.1, ct, fun j => if j ∈ B.corrupt then some (shC j) else none)) (([], fun _ => none))
    simpa using this
  have hcall : ∀ msg : Bytes, (call (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (Sum.inr msg)).Calls
      Sum.isRight (1 * ((fun _ : Bytes => true) msg).toNat) := fun msg => by
    simpa using Prog.Calls.call (o := Sum.isRight) (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (Sum.inr msg)
  exact Prog.Calls.map ((Prog.Calls.via hcall hsim).mono (by simp))

end LowerBounds.Generic
