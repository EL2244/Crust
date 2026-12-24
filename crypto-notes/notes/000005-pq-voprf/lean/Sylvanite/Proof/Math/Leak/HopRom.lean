import Sylvanite.Proof.Math.Leak.Hop
import Sylvanite.Proof.Math.Final.Via
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Quantum.ClientSeeds
/-! From seeded to fresh tapes in the random-oracle model. -/
open ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Seeds Bridge Privacy
open Sylvanite.Comp hiding pure bind

section
variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) {G σ α : Type} {RG : G → Type}

/-- Counts strings and the queries for seeds and tapes. -/
abbrev wRaw (Z : Seeding S) : Bytes ⊕ Z.Q → ℕ := Sum.elim (fun _ => 1) Z.wSeed

theorem wSeed_le (q : Z.Q) : Z.wSeed q ≤ 1 := by
  rcases q with q | q
  · exact Nat.zero_le _
  · simp only [wS]; split <;> omega

theorem cost_raise (q) (t : β.Tab) : (β.raise q t).Cost Z.wSeed (wRaw Z q) := by
  rcases q with b | q
  · simp only [Bridge.raise]
    split
    · exact Cost.query' (fun _ => .sample _ _ _ fun _ => .pure _ 0) (by simpa using wSeed_le _)
    · exact .sample _ _ _ fun _ => .pure _ _
  · exact Cost.query' (fun _ => .pure _ 0) (by simp)

theorem cost_sim_raise {c : Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) α} {n}
    (h : c.Cost (wRaw Z) n) (t : β.Tab) : (c.sim β.raise t).Cost Z.wSeed n :=
  Cost.sim (cost_raise β) h t

variable (h h' : ∀ g, σ → Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) (RG g × σ))

/-- The parties and the strings over typed oracles. -/
noncomputable def raised : ∀ q : ((romT β).E ⊕ (Bytes ⊕ Z.Q)) ⊕ G, σ × β.Tab →
    Z.M (SumR (SumR (romT β).RE (SumR (RB Bytes Block) Z.R)) RG q × σ × β.Tab)
  | .inl (.inl e), _ => Empty.elim e
  | .inl (.inr q), s => (fun o => (o.1, s.1, o.2)) <$> β.raise q s.2
  | .inr g, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (h g s.1).sim β.raise s.2

theorem flat_serve (A : (romT β).Adv G RG α) (s : σ) (t : β.Tab) :
    (flat β (Model.serve h A s)).sim β.raise t =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> A.sim (raised β h) (s, t) := by
  induction A generalizing s t with
  | pure a => rfl
  | query q k ih =>
    simp only [Model.serve] at ih ⊢
    simp only [sim_query, flat_bind, sim_bind, ih, _root_.map_bind]
    rcases q with (e | q) | g
    · exact Empty.elim e
    · simp only [raised, flat_map, sim_map, bind_map_left]
      congr 1
      exact (congrArg (Comp.sim β.raise · t) (subst_ask ..)).trans (sim_ask ..)
    · simp only [raised, flat_hon, bind_map_left]
  | sample p k ih => exact congrArg _ (funext fun b => ih b s t)

variable {h h'}

/-- Serving parties `h` and `h'` whose calls are `CC`-close for `qH + n` queries gives runs within `m * δ` of each other. -/
theorem serve_CC {δ : ℝ≥0∞} {w wS : G → ℕ} {A : (romT β).Adv G RG α} {qH n m : ℕ}
    (hh : ∀ g s, (h g s).Cost (wRaw Z) (w g)) (hh' : ∀ g s, (h' g s).Cost (wRaw Z) (w g))
    (e : ∀ g s t, CC S.rom Z.seedOf (wS g * δ) (qH + n) (qH + n) ((h g s).sim β.raise t)
      ((h' g s).sim β.raise t))
    (hA : Model.Hashes A qH) (hn : Model.Calls A w n) (hm : Model.Calls A wS m) (s : σ) :
    Close (m * δ) ((romT β).run (Model.serve h A s)) ((romT β).run (Model.serve h' A s)) := by
  have c : ∀ {h : ∀ g, σ → Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) (RG g × σ)},
      (∀ g s, (h g s).Cost (wRaw Z) (w g)) → ∀ x s, (raised β h x s).Cost Z.wSeed
        (Sum.elim (Sum.elim (romT β).cost fun _ => 1) (fun _ => 0) x +
          Sum.elim (fun _ => 0) w x) := by
    rintro h hh ((e | q) | g) s
    · exact Empty.elim e
    · refine ((cost_raise β q _).map _).mono ?_
      rcases q with b | q
      exacts [le_rfl, wSeed_le q]
    · exact ((cost_sim_raise β (hh g _) _).map _).mono (by simp)
  have := replace (u := Z.wSeed) (T := qH + n) (γ := α × σ) (δ := δ) Z.rom (raised β h)
    (compose (raised β h') Z.rom) (fun m x => wt Z.seedOf x.2.2 + m ≤ qH + n) (c hh) ?_ ?_
    hm (Cost.add hA hn) (fun o => .pure (o.1, o.2.1)) (fun _ => Cost.pure _ 0) le_rfl (s, [], [])
    Z.noLogs (by simp [wt])
  · rw [romT_typed, romT_typed, flat_serve, flat_serve]
    convert this using 1
    · simp [PMF.map, Function.comp_def]
    · simp [run_sim, PMF.map, Function.comp_def]
  · intro q m x hx o ho
    simp only [compose, PMF.support_map, Set.mem_image] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    have := wt_run S.rom Z.seedOf (c hh' q x.1) x.2 o ho
    exact (Nat.add_le_add_right this m).trans ((Nat.add_assoc ..).le.trans hx)
  · intro q m s t K hI hK
    have e' : ((compose (raised β h') Z.rom q (s, t)).bind fun o =>
        ((K (o.1, o.2.1)).run Z.rom o.2.2).map Prod.fst) =
        ((raised β h' q s >>= K).run Z.rom t).map Prod.fst := by
      simp [compose, PMF.bind_map, PMF.map_bind, Function.comp_def]
    rw [e']
    rcases q with (e | q) | g
    · exact Empty.elim e
    · exact Close.of_eq rfl
    · simp only [raised, bind_map_left]
      exact e g s.1 s.2 _ _ (fun _ => hK _) t (by dsimp only at hI; omega)

/-- The tapes that KeyGen expands from a fresh seed are close to fresh tapes. -/
theorem keyTapes_romT (K : (Fin S.P.keyTries → Z.KT) → (romT β).Prog α) {T : ℕ}
    (hK : ∀ ts, (K ts).Cost (Sum.elim (romT β).cost (wRaw Z)) T) :
    Close (((S.P.keyTries + 1) * (S.P.keyTries + T) : ℕ) / Fintype.card Z.Sd)
      ((romT β).run (coin (PMF.uniformOfFintype Z.Sd) >>= fun s =>
        Model.hon (liftR (Z.keyTapes s)) >>= K))
      ((romT β).run (coin (piPMF fun _ => PMF.uniformOfFintype Z.KT) >>= K)) := by
  have := keyTapes_CC (Z := Z) 0 T _ (fun ts => Prod.fst <$> (flat β (K ts)).sim β.raise ([], []))
    (fun ts => (cost_sim_raise β (Cost.subst ?_ (hK ts)) _).map _) Z.noLogs le_rfl
  · rw [zero_add] at this
    rw [romT_typed, romT_typed]
    simp only [flat_bind, flat_hon, sim_bind, liftR_raise, bind_map_left, _root_.map_bind]
    rw [bind_assoc'] at this
    exact this
  · rintro (e | q)
    · exact Empty.elim e
    · exact Cost.ask _
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Λ : Type} {W : (C.suite N).Codec}
  {Y : Parties C N Λ} (T : Y.OnTapes W) (Good : P.PkWit → Prop)

/-- Parties on tapes and the same parties with `freshBlind` differ only in the tapes of Blind, in the sense of
`Retaped`, which the classical and the quantum hop both use. -/
theorem Parties.OnTapes.retaped : Y.Retaped T.freshBlind where
  validate b := ⟨rfl, T.validate0 b⟩
  load b := ⟨rfl, T.load0 b⟩
  finalize st r := ⟨rfl, T.finalize0 st r⟩
  refused := rfl
  blind ck info inputs := by
    simp only [T.blind_eq, freshBlind, parsed₂]
    split
    · rename_i t xs _ _
      exact .inr ⟨_, t, xs, _, T.blind0 ck t xs, fun _ => ⟨rfl, by rw [← piPMF_uniform]⟩⟩
    · exact .inl ⟨_, .pure _ _, fun _ => ⟨rfl, rfl⟩⟩

theorem cost_clients_raw (Y : Parties C N Λ) (lim)
    (hv : ∀ b, Unseeded (Y.validate b)) (hl : ∀ b, Unseeded (Y.load b))
    (hf : ∀ st r, Unseeded (Y.finalize st r)) {n}
    (hb : ∀ ck t xs s, (Y.blind ck t xs s).Cost (C.seeding N).wSeed n) (q s) :
    ((typed W Y Good).clients lim q s).Cost (wRaw (C.seeding N)) (n * q.wStart) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
  · exact ((Cost.liftR (hv _)).map _).bind' (fun _ => .pure _ 0) (by simp)
  · split_ifs
    exacts [((Cost.liftR (hl _)).map _).bind' (fun _ => .pure _ 0) (by simp), .pure _ _]
  · split
    · exact ((Cost.coin _ 0).bind fun _ => (Cost.liftR (hb ..)).map _).bind' (fun _ => .pure _ 0)
        (by simp [Cli.wStart])
    · exact .pure _ _
  · split
    · rename_i a st _
      split_ifs
      · exact .pure _ _
      · refine Cost.bind' (n := 0) ?_ (fun _ => .pure _ 0) (by simp)
        cases st
        exacts [.pure _ _, (Cost.liftR (hf ..)).map _]
    · exact .pure _ _

variable (C N) in
/-- The loss for the seeds of `qS` runs of Blind. -/
noncomputable def tapeErr (qH qS : ℕ) : ℝ≥0∞ :=
  qS * (((P.blindTries + 2) * (2 * (qH + (2 * P.blindTries + 1) * qS) + 2 * P.blindTries) : ℕ) /
    Fintype.card (C.seeding N).Sd)

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

theorem Parties.Retaped.cc {Y' : Parties C N Λ} (h : Y.Retaped Y') (B ck t xs) (u : β.Tab) :
    CC (C.suite N).rom (C.seeding N).seedOf
      (((P.blindTries + 2) * (B + (2 * P.blindTries + B)) : ℕ) / Fintype.card (C.seeding N).Sd) B B
      (((typed W Y Good).blind ck t xs).sim β.raise u)
      (((typed W Y' Good).blind ck t xs).sim β.raise u) := by
  simp only [typed, coin_bind, sim_sample, sim_map, liftR_raise, Functor.map_map]
  simp only [← coin_bind, map_def]
  rcases h.blind ck t xs with ⟨c, hc, e⟩ | ⟨kid, tag, inputs, f, hf, e⟩
  · simp only [(e _).1, (e _).2]; exact CC.of_RC (RC.refl _)
  · simp only [(e _).1, (e _).2, bind_assoc']
    have := (blindTapes_CC (Z := C.seeding N) B (0 + B) kid tag inputs).left (m := 0)
      (f := fun ts => f ts >>= fun a => Comp.pure
        (Prod.map id (Option.map (Prod.map id some)) a, u))
      fun ts => (hf ts).bind' (fun _ => .pure _ 0) le_rfl
    rw [zero_add, bind_assoc'] at this
    exact (this.trans (δ := 0) (CC.of_RC (RC.of_eq fun σ g s =>
      by simp only [coin_bind, run_sample, PMF.bind_const]; rfl))).mono (add_zero _).le

/-- **Seeds of Blind**, with the clients' final state. -/
theorem clients_tapes_romT {Y' : Parties C N Λ} (h : Y.Retaped Y') (lim) {α}
    {A : Scheme.Env (romT β) Λ α} {qH qS} (hH : Model.Hashes A qH)
    (hS : Model.Calls A Cli.wStart qS) :
    Close (tapeErr C N qH qS) ((romT β).run (Model.serve ((typed W Y Good).clients lim) A {}))
      ((romT β).run (Model.serve ((typed W Y' Good).clients lim) A {})) := by
  set B := qH + (2 * P.blindTries + 1) * qS with hB
  rw [tapeErr, ← hB, show 2 * B + 2 * P.blindTries = B + (2 * P.blindTries + B) by ring]
  refine serve_CC β
    (cost_clients_raw Good Y lim (h.validate · |>.2) (h.load · |>.2) (h.finalize · · |>.2)
      fun ck t xs s => (h.cost ck t xs s).1)
    (cost_clients_raw Good Y' lim (fun b => (h.validate b).1 ▸ (h.validate b).2)
      (fun b => (h.load b).1 ▸ (h.load b).2) (fun a b => (h.finalize a b).1 ▸ (h.finalize a b).2)
      fun ck t xs s => (h.cost ck t xs s).2)
    (wS := Cli.wStart) ?_ hH (hS.smul (2 * P.blindTries + 1)) hS {}
  intro q s u
  have k := fun ck t xs u => h.cc (W := W) Good β B ck t xs u
  obtain ⟨_, v, l, b, _, f, _, _, _, r⟩ := Y'
  obtain rfl : v = Y.validate := funext fun b => (h.validate b).1
  obtain rfl : l = Y.load := funext fun b => (h.load b).1
  obtain rfl : f = Y.finalize := funext₂ fun a b => (h.finalize a b).1
  obtain rfl : r = Y.refused := h.refused
  exact clients_rel (typed W Y Good) _ (fun n c c' => ∀ u, CC (C.suite N).rom (C.seeding N).seedOf
      (n * (((P.blindTries + 2) * (B + (2 * P.blindTries + B)) : ℕ) /
        Fintype.card (C.seeding N).Sd)) B B (c.sim β.raise u) (c'.sim β.raise u))
    (fun _ _ => CC.of_RC (RC.refl _))
    (fun e f u => by
      simp only [sim_map]
      exact CC.left (m := 0) (by simpa only [zero_add] using e u) fun _ => .pure _ _)
    (fun ck t xs u => (k ck t xs u).mono (by rw [Nat.cast_one, one_mul])) lim q s u

theorem tapeErr_le (hb : P.blindTries ≤ 32) {qH qS t : ℕ} (ht : qH + 97 * qS ≤ t) :
    tapeErr C N qH qS ≤ 68 * qS * t / 2 ^ num(digestBits) := by
  have hc : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := by
    have hw : Fintype.card Word = 2 ^ 64 := by
      rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
    have e : Fintype.card (C.seeding N).Sd = Fintype.card Digest :=
      Fintype.card_congr (α := (C.seeding N).Sd) (β := Digest) (Equiv.refl _)
    rw [e, Fintype.card_fun, hw, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [tapeErr, hc, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have : qS * ((P.blindTries + 2) * (2 * (qH + (2 * P.blindTries + 1) * qS) + 2 * P.blindTries))
      ≤ 68 * qS * t := by
    rcases Nat.eq_zero_or_pos qS with rfl | h
    · simp
    have h1 : (2 * P.blindTries + 1) * qS ≤ 65 * qS := by gcongr; omega
    calc _ ≤ qS * (34 * (2 * t)) := by gcongr <;> omega
      _ = _ := by ring
  exact_mod_cast this

theorem blindHop_romT : T.BlindHop Good (romT β) (tapeErr C N) := fun A lim _ _ _ _ b => by
  simp only [Scheme.withClients, Model.run_map']
  exact (clients_tapes_romT Good β T.retaped lim b.hash b.start).map Prod.fst

end Sylvanite.Final
