import Sylvanite.Proof.Math.Quantum.Hop
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
/-! The clients' seeds may be replaced by coins in the quantum random-oracle model. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Privacy Seeds Quantum Seeding Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Leak α : Type} (Good : P.PkWit → Prop)

/-- Fresh tapes for all attempts of Blind. -/
noncomputable abbrev freshTapes (C : Consts P) (N : Proofs P C.hashes) :
    PMF (Fin P.blindTries → (C.seeding N).BT) := piPMF fun _ => PMF.uniformOfFintype _

/-- `Y'` is `Y` with fresh tapes in place of those that Blind derives from its seed. -/
structure Parties.Retaped (Y Y' : Parties C N Leak) : Prop where
  validate : ∀ b, Y'.validate b = Y.validate b ∧ (Y.validate b).Cost (C.seeding N).wSeed 0
  load : ∀ b, Y'.load b = Y.load b ∧ (Y.load b).Cost (C.seeding N).wSeed 0
  finalize : ∀ st r, Y'.finalize st r = Y.finalize st r ∧
    (Y.finalize st r).Cost (C.seeding N).wSeed 0
  refused : Y'.refused = Y.refused
  blind : ∀ ck t xs,
    (∃ c, c.Cost (C.seeding N).wSeed 0 ∧ ∀ s, Y.blind ck t xs s = c ∧ Y'.blind ck t xs s = c) ∨
    ∃ kid tag inputs f, (∀ ts, (f ts).Cost (C.seeding N).wSeed 0) ∧ ∀ s,
      Y.blind ck t xs s = (C.seeding N).blindTapes s kid tag inputs >>= f ∧
      Y'.blind ck t xs s = coin (freshTapes C N) >>= f

open Classical in
theorem cost_liftR {c : (C.seeding N).M α} {n : ℕ} (h : c.Cost (C.seeding N).wSeed n) :
    (liftR c : Comp (TQ C N) (TR C N) α).Cost
      (wIn (C.seeding N).seeded) n :=
  Cost.subst (fun q => (Cost.ask _).mono (by
    rcases q with q | x
    · simp [wIn, seedQ]
    · cases e : (C.seeding N).seedOf x <;> simp [wIn, seedQ, wS, e])) h

theorem cost_blindTapes (s kid tag inputs) :
    ((C.seeding N).blindTapes s kid tag inputs).Cost (C.seeding N).wSeed (2 * P.blindTries + 1) :=
  (cost_extra _).bind' cost_hedgeTapes (by change _ + 2 * P.blindTries ≤ _; omega)

/-- A relation between two versions of Blind extends to the clients. -/
theorem clients_rel {Q : Type} {R : Q → Type} (S : Scheme Q R Leak) (b')
    {de kg be ev ve up sh fn}
    (r : ∀ {γ : Type}, ℕ → Comp Q R γ → Comp Q R γ → Prop) (refl : ∀ {γ n} (c : Comp Q R γ), r n c c)
    (map : ∀ {γ γ'} {c c' : Comp Q R γ}, r 1 c c' → ∀ f : γ → γ', r 1 (f <$> c) (f <$> c'))
    (h : ∀ ck t xs, r 1 (S.blind ck t xs) (b' ck t xs)) (lim q s) :
    r q.wStart (S.clients lim q s) (Scheme.clients { S with
      blind := b', derive := de, keyGen := kg, blindEval := be, evaluate := ev, verify := ve,
      upkeep := up, shorten := sh, fn := fn } lim q s) := by
  rcases q with (_ | _) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact refl _
  · exact refl _
  · simp only [Scheme.clients]
    rcases s.keys[k]? with _ | _ | ck
    exacts [refl _, refl _, map (h ck t xs) _]
  · simp only [Scheme.clients]
    rcases s.sessions[j]? with _ | _ | ⟨a, st⟩ <;> exact refl _

variable {Y Y' : Parties C N Leak}

theorem Parties.Retaped.cost (h : Y.Retaped Y') (ck t xs s) :
    (Y.blind ck t xs s).Cost (C.seeding N).wSeed (2 * P.blindTries + 1) ∧
    (Y'.blind ck t xs s).Cost (C.seeding N).wSeed (2 * P.blindTries + 1) := by
  rcases h.blind ck t xs with ⟨c, hc, e⟩ | ⟨kid, tag, inputs, f, hf, e⟩ <;> rw [(e s).1, (e s).2]
  · exact ⟨hc.mono (by omega), hc.mono (by omega)⟩
  · exact ⟨(cost_blindTapes ..).bind' hf le_rfl, (Cost.coin _ _).bind' hf le_rfl⟩

open Classical in
theorem cost_clients (Y : Parties C N Leak) (lim)
    (hv : ∀ b, (Y.validate b).Cost (C.seeding N).wSeed 0)
    (hl : ∀ b, (Y.load b).Cost (C.seeding N).wSeed 0)
    (hf : ∀ st r, (Y.finalize st r).Cost (C.seeding N).wSeed 0) {n}
    (hb : ∀ ck t xs s, (Y.blind ck t xs s).Cost (C.seeding N).wSeed n) (q s) :
    ((typed W Y Good).clients lim q s).Cost (wIn (C.seeding N).seeded)
      (n * q.wStart) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
  · exact ((cost_liftR (hv _)).map _).bind' (fun _ => .pure _ 0) (by simp)
  · split_ifs
    exacts [((cost_liftR (hl _)).map _).bind' (fun _ => .pure _ 0) (by simp), .pure _ _]
  · split
    · exact ((Cost.coin _ 0).bind fun _ => (cost_liftR (hb ..)).map _).bind' (fun _ => .pure _ 0)
        (by simp [Cli.wStart])
    · exact .pure _ _
  · split
    · rename_i a st _
      split_ifs
      · exact .pure _ _
      · refine Cost.bind' (n := 0) ?_ (fun _ => .pure _ 0) (by simp)
        cases st
        exacts [.pure _ _, (cost_liftR (hf ..)).map _]
    · exact .pure _ _

variable [DecidableEq (TQ C N)] [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)]
  {M : Reg (TQ C N)}

theorem Parties.Retaped.qcc (h : Y.Retaped Y') (B ck t xs) :
    QCC (M := M) (C.seeding N).seeded (2 * (C.seeding N).qBlindErr B B) B B
      (hon ((typed W Y Good).blind ck t xs)) (hon ((typed W Y' Good).blind ck t xs)) := by
  simp only [typed, map_def, hon_bind]
  rcases h.blind ck t xs with ⟨c, hc, e⟩ | ⟨kid, tag, inputs, f, hf, e⟩
  · simp only [(e _).1, (e _).2]; exact (WE.refl _).qcc
  · simp only [(e _).1, (e _).2, liftR, subst_bind, hon_bind, bind_assoc']
    have := (blindTapes_ACC (A := Block) (M := M) B (0 + B) kid tag inputs).qcc.left (m := 0)
      (f := fun ts => hon (liftR (f ts)) >>= fun a => hon (Comp.pure
        (Prod.map id (Option.map (Prod.map id some)) a)))
      fun ts => (cost_upSeed (hf ts)).bind' (fun _ => .pure _ 0) le_rfl
    rw [zero_add, bind_assoc'] at this
    exact (this.trans (δ := 0) (WE.coin_drop _ _).symm.qcc).mono (by simp)

/-- **Seeds of Blind.** The law includes the clients' final state. -/
theorem clients_tapes (h : Y.Retaped Y') (lim) {A : Scheme.Env (qrom (TR C N) M) Leak α} {qH qS}
    (hH : Model.Hashes A qH) (hS : Model.Calls A Cli.wStart qS) :
    let B := qH + (2 * P.blindTries + 1) * qS
    Close (qS * (2 * (C.seeding N).qBlindErr B B))
      ((qrom _ M).run (Model.serve ((typed W Y Good).clients lim) A {}))
      ((qrom _ M).run (Model.serve ((typed W Y' Good).clients lim) A {})) := by
  intro B
  have := (serve_QCC (M := M) (rel := (C.seeding N).seeded) (B := B) (TL := 0) (TK := 0)
    (cost_clients W Good Y lim (h.validate · |>.2) (h.load · |>.2) (h.finalize · · |>.2)
      fun ck t xs s => (h.cost ck t xs s).1)
    (cost_clients W Good Y' lim (fun b => (h.validate b).1 ▸ (h.validate b).2)
      (fun b => (h.load b).1 ▸ (h.load b).2) (fun a b => (h.finalize a b).1 ▸ (h.finalize a b).2)
      fun ck t xs s => (h.cost ck t xs s).2)
    (δ := 2 * (C.seeding N).qBlindErr B B) (wS := Cli.wStart) ?_ hH (hS.smul (2 * P.blindTries + 1)) hS (by omega)
    {}).close (K := Comp.pure) fun _ => .pure _ _
  · simp only [bind_pure'] at this
    erw [qrom_run_eq_law, qrom_run_eq_law]; exact this
  intro q s
  obtain ⟨_, v, l, b, _, f, _, _, _, r⟩ := Y'
  obtain rfl : v = Y.validate := funext fun b => (h.validate b).1
  obtain rfl : l = Y.load := funext fun b => (h.load b).1
  obtain rfl : f = Y.finalize := funext₂ fun a b => (h.finalize a b).1
  obtain rfl : r = Y.refused := h.refused
  exact clients_rel (typed W Y Good) _ (fun n c c' => QCC (M := M) (C.seeding N).seeded
      (n * (2 * (C.seeding N).qBlindErr B B)) B B (hon c) (hon c'))
    (fun _ => (WE.refl _).qcc) (fun e f => by
      simp only [map_def, hon_bind]
      exact QCC.left (m := 0) (by simpa using e) fun _ => .pure _ _)
    (fun ck t xs => (h.qcc W Good B ck t xs).mono (by simp)) lim q s

/-- Blind on fresh tapes. -/
noncomputable def tapedAttempts : Parties C N ℕ :=
  { attempts W with
    blind := fun ck info inputs _ => match partialInv W.tag info, partialInv W.inputs inputs with
      | some t, some xs => coin (freshTapes C N) >>= fun ts =>
        (fun r => (r.1, r.2.map fun o => (W.req o.1, o.2))) <$>
          (C.seeding N).lift ((C.seeding N).blindOn ck t xs (List.ofFn ts))
      | _, _ => pure (0, none) }

theorem taped_attempts : (attempts W).Retaped (tapedAttempts W) where
  validate b := ⟨rfl, Cost.map (by
    unfold wValidate; split; exacts [cost_lift_seed _, .pure _ _]) _⟩
  load b := ⟨rfl, Cost.map (by
    unfold loadShort; split
    · exact .pure _ _
    refine (cost_lift_seed _).bind' (m := 0) (fun r => ?_) le_rfl
    split
    · exact Cost.bind' (n := 0) (m := 0) ((Cost.ask (w := (C.seeding N).wSeed) (.inr (.kid1 _))).bind' (m := 0)
        (fun _ => Cost.ask (w := (C.seeding N).wSeed) (.inr (.kid0 _ _))) le_rfl) (fun _ => .pure _ 0) le_rfl
    · exact .pure _ _) _⟩
  finalize st r := ⟨rfl, Cost.map (by
    unfold wFinalize; split; exacts [cost_lift_seed _, .pure _ _]) _⟩
  refused := rfl
  blind ck info inputs := by
    simp only [attempts, tapedAttempts, wBlind]
    rcases partialInv W.tag info with _ | t
    · exact .inl ⟨_, .pure _ _, fun _ => ⟨rfl, rfl⟩⟩
    rcases partialInv W.inputs inputs with _ | xs
    · exact .inl ⟨_, .pure _ _, fun _ => ⟨rfl, rfl⟩⟩
    exact .inr ⟨ck.kid, t, xs, _, fun ts => (cost_lift_seed _).map _,
      fun s => ⟨_root_.map_bind _ _ _, rfl⟩⟩

end Sylvanite.Final
