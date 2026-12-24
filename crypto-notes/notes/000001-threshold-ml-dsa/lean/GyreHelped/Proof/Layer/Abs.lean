import GyreHelped.Proof.Layer.Mid
import GyreHelped.Proof.Layer.Kernel
import GyreHelped.Proof.Layer.Fill
import LowerBounds.Exact.Proof.Law
/-! # The middle host without keys is the simulator above the online game

Read without the draws that it keeps and without its list of closed rounds, the middle host in the mode with no keys is the
reduction's simulator above the parties of the online game. The online parties that keep their draws forget them to the
online parties. The hand-off and rounds 1 and 2 run the simulator itself. Round 3 differs only at a shut lock, where the sum
of the shares of the packed mask `m̄` is `m̄`, less the corrupt shares, plus the fresh values of `G` of the honest signers, which is uniform beside the
sums of the locks since some signer is honest. A call of `G` draws a value each time, and uses it only at a new point. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (fixedHash law law_map law_bind law_pure law_sample law_sample_bind)
open Gyre.Online (View Shown signature)
open scoped BigOperators

/-! ## The online parties -/

/-- An attempt with its draws, read without them, is the attempt. -/
theorem attemptG_fst {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (d : Vec 6 Fq)
    (mu : Bytes) : Prod.fst <$> attemptG hash A s d mu = attempt hash A s d mu := by
  simp only [attemptG, attempt, view, map_bind, bind_assoc, pure_bind, map_pure]

theorem attemptG_bind {Q β : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (d : Vec 6 Fq)
    (mu : Bytes) (f : Shown × Option Sig → Prog Q R β) :
    (attemptG hash A s d mu >>= fun z => f z.1) = attempt hash A s d mu >>= f := by
  rw [← attemptG_fst, LowerBounds.Exact.prog_bind_map]

section Online
variable (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (s : Pair)
/-- The parties of the online game under the key `s`, as `Online.game` runs them. -/
def onlineP : (x : (W H expandA).Q ⊕ Online.Ask) → Online.State →
    (W H expandA).Prog (Two (W H expandA).R Online.Ask.Reply x × Online.State) :=
  Online.parties (fun y => call y) H (PK.of a (image a.2 s)) (fun _ d mu => attempt (fixedHash H) a.2 s d mu)
    (fun _ v c c' => pure (Online.atChallenge s c c' v))

/-- The run of `Online.game` is the forger served by these parties. -/
theorem online_run_eq (B : Online.Forger H expandA) :
    Online.run H expandA B a s (fun _ d mu => attempt (fixedHash H) a.2 s d mu)
      (fun _ v c c' => pure (Online.atChallenge s c c' v)) =
      (B (a, image a.2 s)).serve (onlineP H expandA a s) Online.State.empty := rfl

/-- **The online parties that keep their draws forget them to the online parties.** -/
theorem gParties_forget (x : (W H expandA).Q ⊕ Online.Ask) (st : GState) :
    (fun r => (r.1, r.2.forget)) <$> gParties H expandA a s x st = onlineP H expandA a s x st.forget := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | nonce d =>
    simp only [gParties, onlineP, Online.parties, map_pure, GState.forget, List.map_append, List.map_cons, List.map_nil]
  | attempt n msg =>
    have hn : st.forget.nonces[n]? = (st.nonces[n]?).map fun r => ⟨r.d, r.att⟩ := by
      simp only [GState.forget, List.getElem?_map]
    simp only [gParties, onlineP, Online.parties, hn]
    rcases e : st.nonces[n]? with _ | ⟨d, _ | t, h⟩
    · rfl
    · simp only [Option.map_some, digest_fixed, pure_bind, map_bind, map_pure, GState.forget, List.map_set]
      symm
      exact (attemptG_bind (fixedHash H) a.2 s d _ _).symm
    · rfl
  | reveal n w1 =>
    have hn : st.forget.nonces[n]? = (st.nonces[n]?).map fun r => ⟨r.d, r.att⟩ := by
      simp only [GState.forget, List.getElem?_map]
    simp only [gParties, onlineP, Online.parties, hn]
    rcases e : st.nonces[n]? with _ | ⟨d, _ | t, h⟩
    · rfl
    · rfl
    · simp only [Option.map_some]
      split_ifs <;> simp only [map_pure, pure_bind, GState.forget, List.map_set]
end Online

/-! ## Only honest signers send -/

section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_map_of {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p)
    (h : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
/-- What holds of every result of a program holds of the result of the program served by any host. -/
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (h x s) fun r => ih r.1 (hp r.1) r.2
theorem leaves_law {P : α → Prop} {p : LowerBounds.Exact.Plain α} (hp : Leaves P p) : ∀ a ∈ (law p).support, P a := by
  intro a ha
  rw [LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves hp _ r hr
end Leaves

section Sent
variable {L : LockField} {N : ℕ} (C : Finset (Fin N))
/-- In each nonce of a list, only honest signers have sent round 1. -/
def SentBy (l : List (SimNonce L N)) : Prop := ∀ r ∈ l, ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C
/-- **The invariant.** In each nonce of the middle host's state, only honest signers have sent round 1. So a nonce in which
someone has sent has an honest signer. -/
def HonestSent (u : MidSt L N) : Prop := SentBy C u.1.1.nonces

variable {C}
theorem SentBy.get {l : List (SimNonce L N)} (h : SentBy C l) {n : ℕ} {r : SimNonce L N} (e : l[n]? = some r) :
    ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C := h r (List.mem_of_getElem? e)
theorem SentBy.set {l : List (SimNonce L N)} (h : SentBy C l) (n : ℕ) {r : SimNonce L N}
    (hr : ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C) : SentBy C (l.set n r) := fun r' hr' => by
  rcases List.mem_or_eq_of_mem_set hr' with h' | rfl
  exacts [h r' h', hr]
theorem SentBy.concat {l : List (SimNonce L N)} (h : SentBy C l) {r : SimNonce L N}
    (hr : ∀ j, r.msg1 j ≠ none → j ∈ r.S \ C) : SentBy C (l ++ [r]) := fun r' hr' => by
  rcases List.mem_append.1 hr' with h' | h'
  exacts [h r' h', List.mem_singleton.1 h' ▸ hr]
theorem honestSent_empty : HonestSent C (MidSt.empty L : MidSt L N) := fun _ h => absurd h List.not_mem_nil
end Sent

section Keep
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)
  (mode : Option (Fin N → Fin L.ℓ → L.F))

/-- Each step of the simulator keeps the invariant. -/
theorem simulator_sent (pk : (Rho × Mat) × Vec 6 Fq) (x : (W H expandA).Q ⊕ Ask L N) (st : Sim L N)
    (h : SentBy C st.nonces) : Leaves (fun r => SentBy C r.2.nonces) (simulator H expandA L T pk C K held x st) := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | handoff d S named coord =>
    simp only [simulator]
    split
    · exact leaves_pure h
    · exact leaves_bind _ fun _ => leaves_pure (h.concat fun j hj => absurd rfl hj)
  | round1 n j msg =>
    simp only [simulator]
    split
    · rename_i r e
      split
      · rename_i g
        have hr : ∀ i, update r.msg1 j (some msg) i ≠ none → i ∈ r.S \ C := fun i hi => by
          by_cases hij : i = j
          · subst hij; exact mem_sdiff.2 ⟨g.1, g.2.1⟩
          · exact h.get e i (by simpa [update_of_ne hij] using hi)
        split <;> exact leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
      · exact h
    · exact h
  | round2 n j e =>
    simp only [simulator]
    split
    · rename_i r e
      have hr := h.get e
      split
      · split
        · split
          · exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
          · exact leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
        · exact h
      · exact h
    · exact h
  | round3 n j psi psi' =>
    simp only [simulator]
    split
    · rename_i r e
      have hr := h.get e
      split
      · split
        · refine leaves_bind _ fun mu => ?_
          split
          · split
            · split
              · exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
              · exact leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
            · exact leaves_bind _ fun _ => leaves_bind _ fun _ => h.set n hr
          · exact h.set n hr
        · exact h
      · exact h
    · exact h
  | oracle d j g =>
    simp only [simulator]
    exact leaves_bind _ fun z => leaves_pure h

theorem finish3_sent (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N)
    (h : HonestSent C u) : HonestSent C (finish3 H L a s C K held mode n j psi psi' u z).2 := by
  unfold finish3 finish3With
  split
  · rename_i r e
    have hr := SentBy.get h e
    split
    · split
      · unfold step3
        simp only
        split
        · exact SentBy.set h n hr
        · exact SentBy.set h n hr
      · exact h
    · exact h
  · exact h

theorem finishO_sent (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) (v : Fin 640 → Fq) (h : HonestSent C u) :
    HonestSent C (finishO L mode d j g u v).2 := by
  unfold finishO
  split
  · exact h
  · split <;> exact h

/-- Each step of the middle host, in either mode, keeps the invariant on every path. -/
theorem midParties_sent (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) (h : HonestSent C u) :
    Leaves (fun r => HonestSent C r.2) (midParties H expandA L T a s C K held mode x u) := by
  have via : ∀ x, Leaves (fun r => HonestSent C r.2) (viaSim H expandA L T a s C K held x u) := fun x =>
    leaves_map_of (leaves_serve (simulator_sent H expandA L T C K held _ x u.1.1 h) _ _) fun _ hr => hr
  rcases x with y | x
  · exact via _
  cases x with
  | handoff d S named coord => exact via _
  | round1 n j msg => exact via _
  | round2 n j e => exact via _
  | round3 n j psi psi' => exact fun z => finish3_sent H L a s C K held mode n j psi psi' u z h
  | oracle d j g => exact fun v => finishO_sent L C mode d j g u v h

/-- **Each step of the middle host keeps the invariant**, in either mode. -/
theorem midParties_keeps (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) (h : HonestSent C u) :
    ∀ r ∈ (law (midParties H expandA L T a s C K held mode x u)).support, HonestSent C r.2 :=
  leaves_law (midParties_sent H expandA L T a s C K held mode x u h)
end Keep

/-! ## Laws of programs of the world -/

section Laws
variable {H : Bytes → Out} {expandA : Rho → Mat} {α β : Type}
theorem lawW_map (f : α → β) (p : (W H expandA).Prog α) : law (f <$> p : (W H expandA).Prog β) = (law p).map f :=
  law_map f p
theorem lawW_bind (p : (W H expandA).Prog α) (f : α → (W H expandA).Prog β) :
    law (p >>= f : (W H expandA).Prog β) = (law p).bind fun a => law (f a) := law_bind p f
theorem lawW_pure (a : α) : law (pure a : (W H expandA).Prog α) = PMF.pure a := law_pure a
theorem lawW_sample (p : PMF α) : law (sample p : (W H expandA).Prog α) = p := law_sample p
end Laws

section Draws
variable {A B D X : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
/-- A draw that nothing reads. -/
theorem map_unif_const (x : X) : (unif A).map (fun _ => x) = PMF.pure x := PMF.map_const _ _
/-- Three uniform draws of which the first two are read. -/
theorem map_unif_two (F : A → B → X) :
    (unif (A × B × D)).map (fun z => F z.1 z.2.1) = (unif A).bind fun g => (unif B).bind fun f => PMF.pure (F g f) :=
  ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_bind, mean_pure, mean_const]
/-- Three uniform draws of which the last is read. -/
theorem map_unif_last (F : D → X) :
    (unif (A × B × D)).map (fun z => F z.2.2) = (unif D).bind fun w => PMF.pure (F w) :=
  ext_mean fun g => by simp only [mean_map, mean_unif_prod, mean_bind, mean_pure, mean_const]
end Draws

/-- A fixed vector plus the sum of uniform vectors over a nonempty set is uniform, beside another uniform draw. -/
theorem map_unif_shut {N : ℕ} {A Γ D X : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [Fintype Γ] [AddCommGroup D]
    [Fintype D] {P : Finset (Fin N)} (hP : P.Nonempty) (m : Γ) (F : Γ × A → X) :
    (unif (A × (Fin N → Γ) × D)).map (fun z => F (m + ∑ i ∈ P, z.2.1 i, z.1)) = (unif (Γ × A)).bind fun w => PMF.pure (F w) := by
  let f : A × (Fin N → Γ) × D →+ Γ × A :=
    { toFun := fun z => (∑ i ∈ P, z.2.1 i, z.1)
      map_zero' := by simp
      map_add' := fun z z' => by simp [sum_add_distrib] }
  have hf : Surjective f := fun w => by
    obtain ⟨j, hj⟩ := hP
    exact ⟨(w.2, Pi.single j w.1, 0), Prod.ext (single_sum hj w.1) rfl⟩
  have e : (fun z : A × (Fin N → Γ) × D => F (m + ∑ i ∈ P, z.2.1 i, z.1)) = F ∘ ((m, 0) + ·) ∘ f := by
    funext z; simp [f]
  rw [e, ← PMF.map_comp, ← PMF.map_comp, map_unif_onto f hf, unif_map_add]
  rfl

/-! ## One step -/

section Step
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N)

/-- The middle host's state without the kept draws and the closed rounds: the simulator's state and the online state. -/
def MidSt.abs {L : LockField} {N : ℕ} (u : MidSt L N) : Sim L N × Online.State := (u.1.1, u.1.2.forget)

/-- The simulator above the online parties, as one host on both states. -/
def simOver (x : (W H expandA).Q ⊕ Ask L N) (v : Sim L N × Online.State) :
    (W H expandA).Prog (Two (W H expandA).R Ask.Reply x × Sim L N × Online.State) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (simulator H expandA L T (a, image a.2 s) C K held x v.1).serve (onlineP H expandA a s) v.2

/-- The asks that the middle host passes to the simulator. -/
theorem viaSim_abs (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) :
    (fun r => (r.1, r.2.abs)) <$> viaSim H expandA L T a s C K held x u = simOver H expandA L T a s C K held x u.abs := by
  simp only [viaSim, simOver, MidSt.abs, ← serve_abs GState.forget (gParties_forget H expandA a s), Functor.map_map]

/-- A call of `G`. -/
theorem oracle_abs (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N) :
    (law (midOracle H expandA L none d j g u)).map (fun r => (r.1, r.2.abs)) =
      law (simOver H expandA L T a s C K held (.inr (.oracle d j g)) u.abs) := by
  rw [midOracle, lawW_map, lawW_sample, PMF.map_comp]
  simp only [simOver, MidSt.abs, Function.comp_def, finishO, hitAt, simulator, oracleAt]
  rcases e : u.1.1.table (d, j, g) with _ | w
  · simp only [serve_seq, serve_sample, serve_pure, bind_assoc, pure_bind, map_bind, bind_map_left, map_pure, lawW_bind,
      lawW_sample, lawW_pure]
    rw [← PMF.bind_pure_comp]
    congr 1; funext v
    simp only [Function.comp_def]
    congr!
  · simp only [pure_bind, serve_pure, map_pure, lawW_pure, map_unif_const]

/-- Round 3. -/
theorem round3_abs (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (h : HonestSent C u) :
    (law (midRound3 H expandA L a s C K held none n j psi psi' u)).map (fun r => (r.1, r.2.abs)) =
      law (simOver H expandA L T a s C K held (.inr (.round3 n j psi psi')) u.abs) := by
  rw [midRound3, lawW_map, lawW_sample, PMF.map_comp]
  simp only [simOver, MidSt.abs, Function.comp_def, finish3, finish3With, simulator]
  rcases e : u.1.1.nonces[n]? with _ | r
  · simp only [serve_pure, map_pure, lawW_pure, map_unif_const]
  have hr := SentBy.get h e
  simp only
  rcases hm : r.msg1 j with _ | msg
  · simp only [serve_pure, map_pure, lawW_pure, map_unif_const]
  rcases he : r.e2 j with _ | e2
  · simp only [serve_pure, map_pure, lawW_pure, map_unif_const]
  have hP : (r.S \ C).Nonempty := ⟨j, hr j (by simp [hm])⟩
  simp only
  by_cases hv : r.v3 j = none
  swap
  · simp only [if_neg hv, serve_pure, map_pure, lawW_pure, map_unif_const]
  simp only [if_pos hv, digest_fixed, pure_bind, step3]
  split_ifs with h1 h2 h3
  · simp only [send3, close3, lockCorrupt, if_pos h2, if_pos h3, serve_seq, serve_sample, serve_pure, map_bind,
      bind_map_left, map_pure, lawW_bind, lawW_sample, lawW_pure]
    refine Eq.trans ?_ (map_unif_two (D := Third L N) _)
    rfl
  · simp only [send3, close3, shutG, lockCorrupt, if_pos h2, if_neg h3, serve_seq, serve_sample, serve_pure,
      map_bind, bind_map_left, map_pure, lawW_bind, lawW_sample, lawW_pure]
    refine Eq.trans ?_ (map_unif_shut (D := Third L N) hP (u.1.2.mask n - (r.corrupt C).2.2.2.1) _)
    rfl
  · simp only [send3, if_neg h2, serve_seq, serve_sample, serve_pure, map_bind, bind_map_left,
      map_pure, lawW_bind, lawW_sample, lawW_pure]
    refine Eq.trans ?_ (map_unif_last (A := Fin N → L.F) (B := Fin N → Fin 640 → Fq) _)
    rfl
  · simp only [serve_pure, map_pure, lawW_pure, map_unif_const]

/-- **One step.** On a state where only honest signers have sent, the middle host without keys, read without its kept draws
and closed rounds, answers as the simulator above the online parties. -/
theorem midParties_abs (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) (h : HonestSent C u) :
    (law (midParties H expandA L T a s C K held none x u)).map (fun r => (r.1, r.2.abs)) =
      law (simOver H expandA L T a s C K held x u.abs) := by
  have via : ∀ x, (law (viaSim H expandA L T a s C K held x u)).map (fun r => (r.1, r.2.abs)) =
      law (simOver H expandA L T a s C K held x u.abs) := fun x => by
    rw [← viaSim_abs, lawW_map]
  rcases x with y | x
  · exact via _
  cases x with
  | handoff d S named coord => exact via _
  | round1 n j msg => exact via _
  | round2 n j e => exact via _
  | round3 n j psi psi' => exact round3_abs H expandA L T a s C K held n j psi psi' u h
  | oracle d j g => exact oracle_abs H expandA L T a s C K held d j g u
end Step

/-! ## The whole run -/

section Run
variable {Q α σ τ : Type} {R : Q → Type}
/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    (Inv : σ → Prop) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  have k := lawWith_kernel (h := h') (h' := h) (fun s => PMF.pure (abs s)) Inv keep
    (fun x s hs => by simp only [PMF.pure_bind, PMF.pure_map, ← e x s hs]; rfl) p hs
  simp only [PMF.pure_bind, PMF.pure_map] at k
  exact k.symm

/-- A program served by a host with no calls of its own runs under the laws of the host's answers. -/
theorem law_serve (k : (x : Q) → σ → LowerBounds.Exact.Plain (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve k s) = lawWith (fun x s => law (k x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_pure _
  | draw q f ih =>
    show law (Prog.draw q fun b => (f b).serve k s) = q.bind fun b => lawWith _ (f b) s
    rw [LowerBounds.Exact.law_draw]; exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih =>
    show law (k x s >>= fun r => (f r.1).serve k r.2) = (law (k x s)).bind fun r => lawWith _ (f r.1) r.2
    rw [law_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
end Run

section Whole
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N) {α : Type}
  (p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) α)

/-- **The whole run.** From a state where only honest signers have sent, a run under the middle host without keys, read
without the kept draws and the closed rounds, is a run under the simulator above the online parties. -/
theorem lawWith_mid_abs {u : MidSt L N} (h : HonestSent C u) :
    (lawWith (fun x u => law (midParties H expandA L T a s C K held none x u)) p u).map (fun r => (r.1, r.2.abs)) =
      lawWith (fun x v => law (simOver H expandA L T a s C K held x v)) p u.abs :=
  lawWith_abs_inv MidSt.abs (HonestSent C) (fun x u hu => midParties_keeps H expandA L T a s C K held none x u hu)
    (fun x u hu => midParties_abs H expandA L T a s C K held x u hu) p h

/-- The program served by the simulator and then by the online parties runs under the simulator above them. -/
theorem law_serve_simOver (v : Sim L N × Online.State) :
    law ((p.serve (simulator H expandA L T (a, image a.2 s) C K held) v.1).serve (onlineP H expandA a s) v.2) =
      (lawWith (fun x v => law (simOver H expandA L T a s C K held x v)) p v).map fun r => ((r.1, r.2.1), r.2.2) := by
  refine (congrArg LowerBounds.Exact.law (serve_serve_pair (simulator H expandA L T (a, image a.2 s) C K held) (onlineP H expandA a s) p
    v.1 v.2)).trans ((lawW_map _ _).trans ?_)
  exact congrArg _ (law_serve (simOver H expandA L T a s C K held) p v)

/-- **From the start.** The program served by the simulator and then by the online parties, both from their empty states,
has the law of a run under the middle host without keys from its start, read without the kept draws and closed rounds. -/
theorem law_serve_eq_mid :
    law ((p.serve (simulator H expandA L T (a, image a.2 s) C K held) ⟨[], fun _ => none⟩).serve (onlineP H expandA a s)
      Online.State.empty) =
      (lawWith (fun x u => law (midParties H expandA L T a s C K held none x u)) p (MidSt.empty L)).map
        fun r => ((r.1, r.2.1.1), r.2.1.2.forget) := by
  have e := law_serve_simOver H expandA L T a s C K held p (MidSt.empty L).abs
  rw [← lawWith_mid_abs H expandA L T a s C K held p honestSent_empty, PMF.map_comp] at e
  exact e
end Whole

end GyreHelped.Layer
