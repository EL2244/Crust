import Sylvanite.Spec.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Quantum.Via
import Sylvanite.Proof.Math.Quantum.ClientSeeds
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Final.Setting
/-! The client cores over one oracle on strings, from the same cores over independent oracles. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Seeds Bridge Scheme Privacy Function

section Generic
variable {Q : Type} {R : Q → Type} {Leak : Type} {w : Q → ℕ} {S : Scheme Q R Leak}

/-- The clients' calls have weight zero. -/
structure Scheme.Free (S : Scheme Q R Leak) (w : Q → ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  stored : ∀ sh r, (S.stored sh r).Cost w 0
  blind : ∀ k t xs, (S.blind k t xs).Cost w 0
  finalize : ∀ st r, (S.finalize st r).Cost w 0

theorem Scheme.Free.clients (h : S.Free w) (lim q s) : (S.clients lim q s).Cost w 0 := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
  · exact (h.validate ..).bind0 fun _ => .pure _ 0
  · split_ifs
    exacts [(h.stored ..).bind0 fun _ => .pure _ 0, .pure _ _]
  · split
    exacts [(h.blind ..).bind0 fun _ => .pure _ 0, .pure _ _]
  · split
    · split_ifs
      exacts [.pure _ _, (h.finalize ..).bind0 fun _ => .pure _ 0]
    · exact .pure _ _

theorem cost_mapM_zero {α β : Type} {f : α → Comp Q R β} (h : ∀ a, (f a).Cost w 0) (l : List α) :
    (l.mapM f).Cost w 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind0 fun _ => ih.bind0 fun _ => .pure _ _

theorem Scheme.Free.simulated (h : S.Free w) {X : S.ClientSim} (hs : ∀ k t l, (X.start k t l).Cost w 0)
    (hf : ∀ st r, (X.finish st r).Cost w 0) (hn : ∀ k d t x, (X.fn k d t x).Cost w 0) (exact) :
    (S.simulated X exact).Free w where
  validate := h.validate
  stored := h.stored
  blind _ _ _ := (hs ..).map _
  finalize := by
    rintro ⟨a, st⟩ r
    refine (hf ..).bind0 ?_
    rintro ⟨⟨l, _ | d⟩, st⟩
    exacts [.pure _ _, (cost_mapM_zero (fun _ => (hn ..).map _) _).bind0 fun _ => .pure _ _]
end Generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {Leak α κ : Type}

theorem free_liftR (c : (C.seeding N).M α) : Cost (R := TR C N) wStr (liftR c) 0 :=
  Cost.liftR (Cost.zero c)

theorem free_typed (Y : Parties C N Leak) : (typed W Y Good).Free wStr where
  validate _ _ := (free_liftR _).map _
  stored _ _ := (free_liftR _).map _
  blind _ _ _ := (Cost.coin _ 0).bind0 fun _ => (free_liftR _).map _
  finalize
    | none, _ => .pure _ _
    | some _, _ => (free_liftR _).map _

theorem free_start (k t l) : ((clientSim W Good).start k t l).Cost wStr 0 := by
  simp only [clientSim]
  split
  · split_ifs
    exacts [.pure _ _, (free_liftR _).map _]
  · exact .pure _ _

theorem free_finish (st r) : ((clientSim W Good).finish st r).Cost wStr 0 := by
  obtain _ | ⟨kid, t, ct, z⟩ := st
  · exact .pure _ _
  simp only [clientSim]
  split
  exacts [.pure _ _, (free_liftR _).map _]

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (M : Reg Bytes)

variable {M}

theorem serve_apart {G σ : Type} {RG : G → Type} {h : ∀ g, σ → Comp (TQ C N) (TR C N) (RG g × σ)}
    (hh : ∀ g s, (h g s).Cost wStr 0) (A : (qromT β M).Adv G RG α) (s : σ) :
    (qromT β M).run (Model.serve h A s) =
      (qromI β M).run (Model.serve h (viaAdv (apart β) β.lower A) s) := by
  have := via_serve (raises_bridge β) hh (j := Comp.pure) (fun _ => .pure _ _) A s
  exact (congrArg _ (bind_pure' _).symm).trans (this.trans (congrArg _ (bind_pure' _)))

theorem bound_apart {A : Env (qromT β M) Leak α} {qH qL qS qF} (h : EnvBound A qH qL qS qF) :
    EnvBound (M := qromI β M) (viaAdv (apart β) β.lower A) qH qL qS qF :=
  ⟨viaAdv_hashes _ _ h.hash, viaAdv_calls _ _ h.load, viaAdv_calls _ _ h.start,
    viaAdv_calls _ _ h.finish⟩

/-- Before a judge that asks no string, a program over `qromT` has a twin of the same cost over `qromI`. -/
theorem claim_apart (B : (qromT β M).Prog κ) {j : κ → Comp (TQ C N) (TR C N) α}
    (hj : ∀ k, (j k).Cost wStr 0) {T} (hB : B.Cost (Sum.elim (qromT β M).cost fun _ => 1) T) :
    ∃ B' : (qromI β M).Prog κ, B'.Cost (Sum.elim (qromI β M).cost fun _ => 1) T ∧
      (qromT β M).run (B >>= fun k => Model.hon (j k)) =
        (qromI β M).run (B' >>= fun k => Model.hon (j k)) := by
  refine ⟨Prod.fst <$> Comp.sim (viaProg (apart β)) B [], (Cost.sim ?_ hB _).map _, ?_⟩
  · rintro (o | q | q) L
    · refine (((apart β).step_cost (.inl o) L).mono_weight ?_).mono ?_
      · rintro ((_ | _) | _) <;> exact le_rfl
      · cases o <;> exact le_rfl
    · refine ((apart β).step_cost (M := M) (.inr q) L).mono_weight ?_
      rintro ((_ | _) | _) <;> exact le_rfl
    · exact (Cost.ask _).map _
  · rw [via_prog (raises_bridge β)]
    congr 1
    erw [sim_bind, _root_.map_bind, bind_map_left]
    congr 1; funext o
    erw [viaProg_hon _ _ (hj _), Functor.map_map]
    exact id_map _

theorem devCore_apart {ε} (h : (typed W (attempts W) Good).DevCore (clientSim W Good) (qromI β M) ε) :
    (typed W (attempts W) Good).DevCore (clientSim W Good) (qromT β M) ε := by
  intro α A lim qH qL qS qF hA
  have f := (free_typed W Good (attempts W)).simulated (X := (clientSim W Good).marked)
    (fun _ _ _ => (free_start ..).map _) (fun _ _ => (free_finish ..).map _)
    (fun _ _ _ _ => free_liftR _) true
  rw [devAdv, serve_apart β (f.clients lim)]
  exact h _ lim qH qL qS qF (bound_apart β hA)

theorem blind_RC (Y : Parties C N Leak) {b b'} {ε : ℝ≥0∞}
    (h : ∀ ck t xs r, RC ε (b ck t xs r) (b' ck t xs r)) (lim q s) :
    RC (q.wStart * ε) ((typed W { Y with blind := b } Good).clients lim q s)
      ((typed W { Y with blind := b' } Good).clients lim q s) :=
  clients_rel (typed W { Y with blind := b } Good) _ (fun n c c' => RC (n * ε) c c')
    (fun _ => RC.refl _) (fun e f => (e.bind (δ := 0) fun _ => RC.refl _).mono (add_zero _).le)
    (fun ck t xs => RC.right _ fun rnd => (((h ck t xs rnd).subst _).bind (δ := 0)
      fun _ => RC.refl _).mono (by simp)) lim q s

theorem taped_RC {Dcl Dpk ε} (hZ : (C.seeding N).Faithful Dcl Dpk ε) (lim q s) :
    RC (q.wStart * (P.blindTries * ε)) ((typed W (tapedAttempts W) Good).clients lim q s)
      ((typed W (ideal W) Good).clients lim q s) := by
  refine blind_RC W Good (attempts W) (fun ck t xs _ => ?_) lim q s
  rcases partialInv W.tag t with _ | t
  · exact RC.refl _
  rcases partialInv W.inputs xs with _ | xs
  · exact RC.refl _
  have := ((blindOn_RC hZ ck t xs).subst (C.seeding N).base).bind (δ := 0) (f := fun r =>
    Comp.pure (r.1, r.2.map fun o => (W.req o.1, o.2))) fun _ => RC.refl _
  rw [add_zero] at this
  exact this

/-- The loss for the seeds of `qS` runs of Blind. -/
noncomputable def blindLoss (C : Consts P) (N : Proofs P C.hashes) (ε : ℝ≥0∞) (qH qS : ℕ) : ℝ≥0∞ :=
  qS * (2 * (C.seeding N).qBlindErr (qH + (2 * P.blindTries + 1) * qS)
    (qH + (2 * P.blindTries + 1) * qS)) + qS * (P.blindTries * ε)

theorem close_apart {Dcl Dpk ε δ} (hZ : (C.seeding N).Faithful Dcl Dpk ε)
    {A : Env (qromT β M) ℕ α} {qH qL qS qF} (hA : EnvBound A qH qL qS qF)
    (h3 : Close δ ((typed W (ideal W) Good).withClients (M := qromI β M) ⊤ (viaAdv (apart β) β.lower A))
      (((typed W (attempts W) Good).simulated (clientSim W Good) false).withClients (M := qromI β M) ⊤
        (viaAdv (apart β) β.lower A))) :
    Close (blindLoss C N ε qH qS + δ) ((typed W (attempts W) Good).withClients ⊤ A)
      (((typed W (attempts W) Good).simulated (clientSim W Good) false).withClients ⊤ A) := by
  have b := bound_apart β hA
  have f := (free_typed W Good (attempts W)).simulated (X := clientSim W Good) (free_start W Good)
    (free_finish W Good) (fun _ _ _ _ => free_liftR _) false
  simp only [withClients, Model.run_map'] at h3 ⊢
  rw [serve_apart β ((free_typed W Good _).clients ⊤), serve_apart β (f.clients ⊤)]
  exact (((clients_tapes W Good (taped_attempts W) ⊤ b.hash b.start).trans
    (RC.model (serve_RC (taped_RC W Good hZ ⊤) b.start _))).map Prod.fst).trans h3

/-- **Simulation over strings.** `h` is the statement for ideal coins and independent oracles. -/
theorem simCore_apart {Dcl Dpk ε} (hZ : (C.seeding N).Faithful Dcl Dpk ε)
    {δ : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞}
    (h : ∀ {α : Type} (A : Env (qromI β M) ℕ α) qH qL qS qF, EnvBound A qH qL qS qF →
      Model.Calls A Cli.wShort 0 → Close (δ qH qL qS qF) ((typed W (ideal W) Good).withClients ⊤ A)
        (((typed W (attempts W) Good).simulated (clientSim W Good) false).withClients ⊤ A)) :
    (typed W (attempts W) Good).SimCore (clientSim W Good) (qromT β M)
      fun qH qL qS qF => blindLoss C N ε qH qS + δ qH qL qS qF := fun _ qH qL qS qF hA hs =>
  close_apart W Good β hZ hA (h _ qH qL qS qF (bound_apart β hA) (viaAdv_calls _ _ hs))

end Sylvanite.Final
