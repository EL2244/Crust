import Sylvanite.Proof.Math.Uc.QMixTwoHops
import Sylvanite.Proof.Math.Uc.QMixUnpatchJobs
import Sylvanite.Proof.Math.Uc.QMixFactor
import Sylvanite.Proof.Math.Protocol.Client.KeySound
/-! Servers and clients under listed keys do not notice the programmed entries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Unp
open Quantum Nizk Suite Seeding Bridge Function Privacy Seeds
open Sylvanite.Comp hiding pure
section Generic
variable {Q Q' Q'' Leak ε₁ ε₂ ε₃ ε₄ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  [DecidableEq Q] (S : Scheme (Q ⊕ Q') (SumR R R') Leak) {ι : ∀ q, Comp Q R (SumR R R' q)}
  {refs : List Bytes} {s : S.Servers × S.Clients}
  (h1 : ∀ k, some k ∈ s.1.keys → S.ref k.1 ∈ refs) (h2 : ∀ ck, some ck ∈ s.2.keys → S.cref ck ∈ refs)
include h1 h2

theorem tame_workT {g : ∀ q, Comp Q'' R'' (SumR R R' q)} {v : ∀ q, R'' q → Option (Ent ε₁ ε₂ ε₃ ε₄)} {ok}
    (up : ∀ k, Tame v ok ((S.upkeep k).subst g))
    (be : ∀ k t r, S.ref k ∈ refs → Tame v ok ((S.blindEval k t r).subst g))
    (ev : ∀ k t r, Tame v ok ((S.evaluate k t r).subst g))
    (ve : ∀ k t x y, Tame v ok ((S.verify k t x y).subst g))
    (va : ∀ pk r, Tame v ok ((S.validate pk r).subst g))
    (st : ∀ pk r, Tame v ok ((S.stored pk r).subst g))
    (bl : ∀ k t x, S.cref k ∈ refs → Tame v ok ((S.blind k t x).subst g))
    (fi : ∀ x r, Tame v ok ((S.finalize x r).subst g))
    (q : Call (None Q)) (hq : jobPre (S := S.lower ι) refs (.out q)) :
    Tame v ok ((workT S S.blind (.out q) s).subst g) := by
  have key : ∀ {β} i (d : β) (f : S.SK → Bytes → Comp _ _ β),
      (∀ sk pk, S.ref sk ∈ refs → Tame v ok ((f sk pk).subst g)) →
      Tame v ok ((S.onKey s.1 i d f).subst g) := fun i d f hf => by
    unfold Scheme.onKey; split
    · rw [subst_map]; exact (hf _ _ (h1 _ (List.mem_of_getElem? ‹_›))).map _
    · exact .pure _
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨j, t, xs⟩ | ⟨j, r⟩
  · exact h.elim
  · exact hq.elim
  all_goals simp only [workT, Scheme.servers, Scheme.clients, subst_map]; refine Tame.map ?_ _
  · exact key _ _ _ fun _ _ _ => .pure _
  iterate 4 refine key _ _ _ fun _ _ h => ?_; rw [subst_map]; refine Tame.map ?_ _; solve_by_elim
  · rw [Comp.subst_bind]; exact (va _ _).bind fun _ => .pure _
  · split_ifs
    · rw [Comp.subst_bind]; exact (st _ _).bind fun _ => .pure _
    · exact .pure _
  · split
    · rw [Comp.subst_bind]; exact (bl _ _ _ (h2 _ (List.mem_of_getElem? ‹_›))).bind fun _ => .pure _
    · exact .pure _
  · split
    · split_ifs
      · exact .pure _
      · rw [Comp.subst_bind]; exact (fi _ _).bind fun _ => .pure _
    · exact .pure _

theorem ends_workT
    (va : ∀ pk r, (S.validate pk (some r)).Ends fun o => ∀ ck, o.2 = some ck → S.cref ck = r)
    (st : ∀ pk r, (S.stored pk r).Ends fun o => ∀ ck, o.2 = some ck → S.cref ck = r)
    (g : Job Q S.CK S.St) (hg : jobPre (S := S.lower ι) refs g) :
    (workT S S.blind g s).Ends fun o => jobPost (S := S.lower ι) g o.1 ∧
      (∀ k, some k ∈ o.2.1.keys → S.ref k.1 ∈ refs) ∧ ∀ ck, some ck ∈ o.2.2.keys → S.cref ck ∈ refs := by
  have key : ∀ {β} i (d : β) f, (S.onKey s.1 i d f).Ends (·.2 = s.1) := fun i d f => by
    unfold Scheme.onKey; split
    exacts [ends_map (Ends.triv _) fun _ _ => rfl, .pure _ rfl]
  have add : ∀ {r} {o : Option S.CK}, r ∈ refs → (∀ ck, o = some ck → S.cref ck = r) →
      ∀ ck, some ck ∈ s.2.keys ++ [o] → S.cref ck ∈ refs := fun hr ho ck h => by
    rcases List.mem_append.1 h with h | h
    exacts [h2 ck h, ho ck (List.mem_singleton.1 h).symm ▸ hr]
  rcases g with _ | _ | _ | _ | _ |
    (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨j, t, xs⟩ | ⟨j, r⟩)
  · exact ends_map (Ends.triv _) fun _ _ => ⟨trivial, h1, h2⟩
  · exact ends_map (Ends.triv _) fun _ _ => ⟨trivial, h1, h2⟩
  · exact ends_map (st _ _) fun _ h => ⟨h, h1, h2⟩
  · exact ends_map (Ends.triv _) fun _ _ => ⟨trivial, h1, h2⟩
  · exact ends_map (Ends.triv _) fun _ _ => ⟨trivial, h1, h2⟩
  · exact h.elim
  · exact hg.elim
  iterate 5
    simp only [workT, Scheme.servers]
    exact ends_map (key _ _ _) fun _ e => ⟨trivial, by simpa only [e] using h1, h2⟩
  · obtain ⟨r, hr, rfl⟩ := hg
    exact ends_map ((va _ _).bind (P' := fun o => ∀ ck, some ck ∈ o.2.keys → S.cref ck ∈ refs)
      fun o ho => .pure _ (add hr ho)) fun _ h => ⟨trivial, h1, h⟩
  all_goals
    refine ends_map (P := fun o => ∀ ck, some ck ∈ o.2.keys → S.cref ck ∈ refs) ?_
      fun _ h => ⟨trivial, h1, h⟩
    simp only [Scheme.clients]
  · split_ifs
    exacts [(st _ _).bind fun o ho => .pure _ (add hg ho), .pure _ (add (o := none) hg (by simp))]
  · split
    exacts [Ends.bind' _ fun _ => .pure _ h2, .pure _ h2]
  · split
    · split_ifs
      exacts [.pure _ h2, Ends.bind' _ fun _ => .pure _ h2]
    · exact .pure _ h2

omit h1 h2 in
theorem ends_key (sv : S.Servers) (ks) (h : ∀ k, some k ∈ sv.keys → S.ref k.1 ∈ Inside.refs ks) :
    (S.servers (.key none) sv).Ends fun o =>
      ∀ k, some k ∈ o.2.keys → S.ref k.1 ∈ Inside.refs (ks ++ [o.1]) := by
  refine .sample _ _ fun seed => Ends.bind' (S.keyGen seed) fun o => .pure _ fun k hk => ?_
  rcases List.mem_append.1 hk with hk | hk
  · simpa [Inside.refs] using Or.inl (by simpa [Inside.refs] using h k hk)
  · simp [Inside.refs, ← List.mem_singleton.1 hk]
end Generic

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k))

noncomputable local instance : DecidableEq (Ze C c k).Q := Classical.decEq _

variable [KeyProg T]
noncomputable abbrev ST := tS T
abbrev Side := ∀ q, T.β.SideR q

/-- Strings and typed queries, from the typed oracle. -/
noncomputable def up (Θ : Side T) : ∀ q : TQ C (proofs C.hashes c k),
    (Ze C c k).M (TR C (proofs C.hashes c k) q)
  | .inl b => (T.β.toLocal.link b).subst (Local.fixR' Θ)
  | .inr q => ask q

theorem up_liftR (Θ) {α} (d : (Ze C c k).M α) : (liftR d).subst (up T Θ) = d := by
  rw [liftR, subst_subst]; exact subst_ask_id d

theorem eval_up (Θ H) {ι} (hι : Reads T ι) {α} (d : Comp (TQ C _) (TR C _) α) :
    (d.subst ι).eval (T.β.toLocal.Φ H Θ) = (d.subst (up T Θ)).eval H := by
  rw [eval_subst_of _ _ _ (hι _), eval_subst_of (T.ext (T.β.toLocal.Φ H Θ))]
  rintro (b | q)
  · rw [up, Local.eval_fixR', Local.link_eval]; rfl
  · exact (T.β.eval_read_toLocal H Θ q).symm.trans (T.eval_lower _ (.inr q))

theorem up_cost (Θ q) : (up T Θ q).QBound 1 := by
  rcases q with b | q
  · refine Cost.subst ?_ (T.β.toLocal.link_cost b)
    rintro (q | q)
    exacts [Cost.ask _, .pure _ _]
  · exact Cost.ask _

noncomputable def low (Θ : Side T) (E : Log (Ze C c k).Q (Ze C c k).R) : Log Bytes (RB Bytes Block) :=
  E.flatMap fun e => Finset.univ.toList.map fun i =>
    ⟨T.β.enc ⟨e.1, i⟩, (T.β.split e.1).symm (e.2, Θ (.inl e.1)) i⟩

theorem eval_low (Θ H E) : (lowerLog T.β E).eval (T.β.toLocal.Φ H Θ) = PMF.pure (low T Θ E) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [lowerLog, Comp.eval_bind, eval_restOf, PMF.pure_bind, eval_map, ih, PMF.pure_map]; rfl

theorem lowers (Θ) : Lowers T.β.toLocal Θ (low T Θ) where
  nil := rfl
  append _ _ := List.flatMap_append
  overlay E H := by
    obtain ⟨E', a, b⟩ := eval_lowerLog T.β H Θ E
    have : low T Θ E ∈ (PMF.pure E').support := by rw [← a, eval_low]; simp
    rw [← b, (PMF.mem_support_pure_iff ..).1 this]

variable (C c k) in
abbrev Blinder := (Su C c k).ClientKey → (Su C c k).H.Tag → (Su C c k).Inputs →
  (Su C c k).M ((ℕ × Option ((Su C c k).Request × (Su C c k).ClientState)) × (Su C c k).cl.L)

noncomputable def startZ (B : Blinder C c k) (ck : (Su C c k).ClientKey) (info : Bytes) (xs : List Bytes) :
    (Ze C c k).M ((ℕ × Option (Bytes × Option (Su C c k).ClientState)) × (Su C c k).cl.L) :=
  match partialInv T.W.tag info, partialInv T.W.inputs xs with
  | some t, some xs => Prod.map (Prod.map id (Option.map (Prod.map T.W.req some))) id <$>
      (Ze C c k).lift (B ck t xs)
  | _, _ => pure ((0, none), [])

abbrev J := Job Bytes (ST T).CK (ST T).St
abbrev Par := (ST T).Servers × (ST T).Clients

noncomputable def hZ (Θ : Side T) (B : Blinder C c k) : ∀ g : J T, Par T →
    (Ze C c k).M ((g.Ans (RB Bytes Block) ℕ × Par T) × Log (Ze C c k).Q (Ze C c k).R)
  | .start ck t xs, s => (fun o => ((o.1, s), clLog o.2)) <$> startZ T B ck t xs
  | g, s => (·, []) <$> (workT (ST T) (ST T).blind g s).subst (up T Θ)

theorem hZ_of_ne (Θ B) {g : J T} (h : g.wStart = 0) (s) :
    hZ T Θ B g s = (·, []) <$> (workT (ST T) (ST T).blind g s).subst (up T Θ) := by
  cases g <;> first | rfl | cases h

variable (ok : c.Ok) {ι} (hι : Reads T ι)
include hι in
theorem eval_onStrings (Θ H) {α} (d : (Su C c k).M (α × (Su C c k).cl.L)) :
    (onStrings T.β ι d).eval (T.β.toLocal.Φ H Θ) =
      (((Ze C c k).lift d).eval H).map (Prod.map id fun E => low T Θ (clLog E)) := by
  simp only [onStrings, Comp.eval_bind, eval_up T Θ H hι, up_liftR, eval_map, eval_low, PMF.pure_map]
  rfl

include hι in
theorem eval_one (Θ H) {X : (Su C c k).cl.Sim} (code : X.Code) (ck t xs) :
    ((one T.W T.Good T.β ι code fun _ _ => false).start ck t xs).eval (T.β.toLocal.Φ H Θ) =
      ((startZ T (oneBlind code) ck t xs).eval H).map (Prod.map id fun E => low T Θ (clLog E)) := by
  simp only [one, startZ]
  rcases partialInv T.W.tag t with _ | t
  · exact (PMF.pure_map (Prod.map id fun E => low T Θ (clLog E)) ((0, none), [])).symm
  rcases partialInv T.W.inputs xs with _ | xs
  · exact (PMF.pure_map (Prod.map id fun E => low T Θ (clLog E)) ((0, none), [])).symm
  refine (eval_map ..).trans ?_
  rw [eval_onStrings T hι, eval_map, PMF.map_comp, PMF.map_comp]
  rfl

include hι in
theorem work_hZ (str : ∀ b, ι (.inl b) = ask b) (Θ) {st : Start ((ST T).lower ι)} {B}
    (hst : ∀ H ck t xs, (st ck t xs).eval (T.β.toLocal.Φ H Θ) =
      ((startZ T B ck t xs).eval H).map (Prod.map id fun E => low T Θ (clLog E))) (g : J T) (s H) :
    (work ((ST T).lower ι) st g s).eval (T.β.toLocal.Φ H Θ) =
      ((hZ T Θ B g s).eval H).map (Prod.map id (low T Θ)) := by
  by_cases h : g.wStart = 0
  · rw [hZ_of_ne T Θ _ h]
    refine (congrArg _ (work_eq (ST T) str (ST T).blind st g s (by rintro _ _ _ rfl; cases h))).trans ?_
    refine (eval_map ..).trans ?_
    rw [eval_up T Θ H hι, eval_map, PMF.map_comp]; rfl
  obtain _ | _ | _ | ⟨ck, t, xs⟩ | _ | _ := g <;> try exact (h rfl).elim
  refine (eval_map ..).trans ?_
  rw [hst, hZ, eval_map, PMF.map_comp]
  exact PMF.map_comp ..

/-! ### With the seeds on a tape -/

def isStart (g : J T) : Bool := g.wStart == 1
abbrev Tp (P : Params) := Fin P.blindTries → Digest

noncomputable def hT (Θ : Side T) (t₀ : Tp P) :=
  taped (isStart T) t₀ (hZ T Θ (oneBlind (S := Su C c k) (twoCode ok C.hashes)))
    fun t => hZ T Θ (blindAt ok t)

theorem hT_of_ne (Θ t₀) {g : J T} (h : g.wStart = 0) (s) : hT T ok Θ t₀ g s =
    (fun o => ((o.1, o.2, s.2), [])) <$> (workT (ST T) (ST T).blind g s.1).subst (up T Θ) := by
  simp [hT, taped, isStart, h, hZ_of_ne T Θ _ h]

theorem hT_start (Θ t₀ ck t xs s) : hT T ok Θ t₀ (.start ck t xs) s =
    (fun o => ((o.1, s.1, s.2.tail), clLog o.2)) <$> startZ T (blindAt ok (s.2.headD t₀)) ck t xs :=
  Functor.map_map ..

theorem hZ_tape (Θ) (g : J T) (s H) (h : isStart T g) :
    (hZ T Θ (oneBlind (S := Su C c k) (twoCode ok C.hashes)) g s).eval H =
      (piPMF fun _ : Fin P.blindTries => U Digest).bind fun t => (hZ T Θ (blindAt ok t) g s).eval H := by
  obtain _ | _ | _ | ⟨ck, t, xs⟩ | _ | _ := g <;> first | cases h; done | skip
  have : (startZ T (oneBlind (S := Su C c k) (twoCode ok C.hashes)) ck t xs).eval H =
      (piPMF fun _ : Fin P.blindTries => U Digest).bind fun τ => (startZ T (blindAt ok τ) ck t xs).eval H := by
    unfold startZ
    split
    · have := congrArg (PMF.map Prod.fst) (close_zero (((blindAt_RC (k := k) ok ck ‹_› ‹_›).subst
        (Ze C c k).base) Unit (fun q s => PMF.pure (H q, s)) ()))
      rw [eval_eq_run, eval_eq_run, PMF.map_comp, PMF.map_comp] at this
      have := (PMF.map_id _).symm.trans (this.trans (PMF.map_id _))
      simp only [eval_map, Seeding.lift, ← PMF.map_bind]
      exact congrArg _ this.symm
    · exact (PMF.bind_const ..).symm
  refine (eval_map ..).trans ?_
  rw [this, PMF.map_bind]
  exact congrArg _ (funext fun _ => (eval_map ..).symm)

variable (refs : List Bytes) (V : List Digest) (t₀ : Tp P)

def good (st : ClSt C.hashes) : Prop := kref C st.kid ∈ refs

def embZ (e : Σ q, Ans (ClSt C.hashes) (CMsg c) (CLeaf c) Digest (Raw c.B) q) : Σ q, (Ze C c k).R q :=
  ⟨.inl (.inr (.inl e.1)), e.2⟩

def Held (s : Par T × List (Tp P)) : Prop :=
  (∀ k, some k ∈ s.1.1.keys → (ST T).ref k.1 ∈ refs) ∧ (∀ ck, some ck ∈ s.1.2.keys → (ST T).cref ck ∈ refs) ∧
    ∀ t ∈ t₀ :: s.2, ∀ i, t i ∈ V

noncomputable abbrev vZ := onZ (Ze C c k) (clView C c k)
noncomputable abbrev vZ₀ := onZ (Ze C c k) (clView₀ C c k)

variable {refs V t₀}
theorem tame_out (Θ) (q : Call (None Bytes)) (s) (hs : Held T refs V t₀ s)
    (hq : jobPre (S := (ST T).lower ι) refs (.out q)) :
    Tame vZ (good refs) ((workT (ST T) (ST T).blind (.out q) s.1).subst (up T Θ)) := by
  have lr : ∀ {α} {d : (Ze C c k).M α}, Tame vZ (good refs) d →
      Tame vZ (good refs) ((liftR d).subst (up T Θ)) := fun h => by rwa [up_liftR]
  have mp : ∀ {α β} {d : Comp (TQ C _) (TR C _) α} (f : α → β), Tame vZ (good refs) (d.subst (up T Θ)) →
      Tame vZ (good refs) ((f <$> d).subst (up T Θ)) := fun f h => by rw [subst_map]; exact h.map f
  have prf : ∀ kid kk t x, Tame vZ (good refs) ((Ze C c k).wPrf T.W kid kk t x) := fun _ _ _ _ => by
    unfold wPrf; split
    exacts [tame_lift (tame_prf _ _ _ _), .pure _]
  refine tame_workT (ST T) hs.1 hs.2.1 (fun _ => mp _ (lr (.pure _))) (fun sk t r h => lr (Tame.map ?_ _))
    (fun _ _ _ => mp _ (lr ((prf _ _ _ _).map _))) (fun _ _ _ _ => lr ((prf _ _ _ _).map _))
    (fun pk r => mp _ (lr (Tame.map ?_ _))) (fun pk r => mp _ (lr (Tame.map ?_ _)))
    (fun ck t xs h => ?_) (fun st r => ?_) q hq
  · unfold wEvaluate; split
    swap; · exact .pure _
    refine Tame.map (tame_lift (tame_evaluate (fun t hh ct π => ?_) _ _)) _
    exact Tame.ite (tame_verify (D := Digest) (ok := good refs) (st := ⟨sk.1.kid, t, hh, ct⟩) _ h _) (.pure _)
  · unfold wValidate; split
    exacts [tame_lift (tame_checkKey _ _), .pure _]
  · unfold loadShort; split
    · exact .pure _
    refine (tame_lift (tame_h _)).bind fun _ => ?_
    split
    exacts [Tame.bind ((tame_extra _).bind fun d => tame_extra (.kid0 d _)) fun _ => .pure _, .pure _]
  · refine (Comp.subst_bind ..).symm ▸ Tame.bind (by rw [subst_coin]; exact .coin _) fun rnd => mp _ (lr ?_)
    change Tame _ _ ((Ze C c k).wBlind T.W ck t xs rnd)
    unfold wBlind; split
    swap; · exact .pure _
    exact Tame.map (tame_blindN (fun t hh ct _ _ _ =>
      tame_prove (ok := good refs) (st := ⟨ck.kid, t, hh, ct⟩) _ h _ _) _ _ _) _
  · cases st with
    | none => exact .pure _
    | some st =>
      refine mp _ (lr (Tame.map ?_ _))
      unfold wFinalize; split
      exacts [tame_lift (tame_finalize _ _), .pure _]

theorem ends_job (g : J T) (s) (hs : Held T refs V t₀ s) (hg : jobPre (S := (ST T).lower ι) refs g) :
    (workT (ST T) (ST T).blind g s.1).Ends fun o =>
      jobPost (S := (ST T).lower ι) g o.1 ∧ Held T refs V t₀ (o.2, s.2) := by
  have pin : ∀ {r} {d : Comp (TQ C (proofs C.hashes c k)) (TR C _) (ℕ × Option (Su C c k).ClientKey)},
      (expect (some r) <$> d).Ends fun o => ∀ ck, o.2 = some ck → (ST T).cref ck = r :=
    ends_map (Ends.triv _) fun o _ ck h => by
      have := (Option.filter_eq_some_iff.1 h).2
      exact (by simpa using this : _ = kref C ck.kid).symm
  exact (ends_workT (ST T) hs.1 hs.2.1 (fun _ _ => pin) (fun _ _ => pin) g hg).mono
    fun _ h => ⟨h.1, h.2.1, h.2.2, hs.2.2⟩

theorem step_inv (Θ) {M : Reg (Ze C c k).Q} (x : Op (Ze C c k).R M ⊕ J T) (t)
    (ht : Inv vZ vZ₀ embZ (good refs) V (Held T refs V t₀) t)
    (hx : x.elim (fun _ => True) (jobPre (S := (ST T).lower ι) refs)) :
    (watched Job.isOut (hT T ok Θ t₀) x t).Ends fun o =>
      postOp (jobPost (S := (ST T).lower ι)) x o.1 ∧
        Inv vZ vZ₀ embZ (good refs) V (Held T refs V t₀) o.2 := by
  refine inv_step (v := vZ) (v₀ := vZ₀) (emb := embZ) ?_ (fun e r => ⟨r, rfl⟩) ?_ ?_ ?_ x t ht hx
  · rintro ((_ | q | _) | _) r e h <;> first | exact h | exact (Option.filter_eq_some_iff.1 h).1
  · rintro (_ | _ | _ | _ | _ | q) s hb hs hg <;> try cases hb
    rw [hT_of_ne T ok Θ t₀ rfl]
    exact (tame_out T Θ q s hs hg).map _
  · intro g s E l _ hs hg hE
    by_cases h0 : g.wStart = 0
    · rw [hT_of_ne T ok Θ t₀ h0, onPatch, subst_map]
      exact (Tr.sub _ _).map fun _ _ _ => by simp [Born]
    obtain _ | _ | _ | ⟨ck, t, xs⟩ | _ | _ := g <;> try exact (h0 rfl).elim
    rw [hT_start]
    classical
    refine tr_onPatch (fun e he r => ?_) (Tr.map (P := fun o l => ∀ e ∈ o.2,
      From (X := Raw c.B) (¬ good refs ·) V l e) ?_ fun o l h e he => ?_)
    · obtain ⟨e', rfl, h⟩ := hE e he
      exact h.none r
    · unfold startZ; split
      · refine Tr.map (tr_lift (tr_blindAt ok (hs.2.2 _ ?_) (fun _ _ _ => hg) _ _)) fun _ _ h => h
        cases s.2 <;> simp
      · exact .pure _ _ _ fun _ h => nomatch h
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact ⟨e', rfl, h e' he'⟩
  · intro g s hs hg
    by_cases h0 : g.wStart = 0
    · rw [hT_of_ne T ok Θ t₀ h0]
      exact ends_map (ends_subst (ends_job T g s hs hg) _) fun _ h => ⟨h.1, h.2, fun _ => rfl⟩
    obtain _ | _ | _ | ⟨ck, t, xs⟩ | _ | _ := g <;> try exact (h0 rfl).elim
    rw [hT_start]
    refine ends_map (Ends.triv _) fun _ _ => ⟨trivial, ⟨hs.1, hs.2.1, fun t ht => hs.2.2 t ?_⟩, by simp [Job.isOut]⟩
    rcases List.mem_cons.1 ht with h | h
    exacts [h ▸ List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_of_mem_tail h)]

variable {M : Reg Bytes} {α : Type}

/-- While the keys are made, nothing is programmed. -/
theorem ends_keys (Θ) (τ : List (Tp P)) (u : ℕ) :
    ((raiseOps T.β.toLocal Θ (shKeys (S := (ST T).lower ι) (M := M) u)).sim
      (watched Job.isOut (hT T ok Θ t₀)) (([], ({}, {}), τ), [], False)).Ends fun o =>
      o.2.1.1 = [] ∧ ¬ o.2.2.2 ∧ o.2.1.2.2 = τ ∧ o.2.1.2.1.2 = {} ∧
        ∀ k, some k ∈ o.2.1.2.1.1.keys → (ST T).ref k.1 ∈ Inside.refs o.1 := by
  induction u with
  | zero => exact .pure _ ⟨rfl, id, rfl, rfl, by simp⟩
  | succ u ih =>
    rw [shKeys, raiseOps, Comp.subst_bind, sim_bind]
    refine ih.bind ?_
    rintro ⟨ks, ⟨E, ⟨sv, cl⟩, τ'⟩, l, F⟩ ⟨rfl, h2, rfl, rfl, h5⟩
    have key := ends_key (ST T) sv ks h5
    rw [subst_map, sim_map]
    refine ends_map (P := fun o => o.2.1.1 = [] ∧ ¬ o.2.2.2 ∧ o.2.1.2.2 = τ' ∧ o.2.1.2.1.2 = {} ∧
        ∀ k, some k ∈ o.2.1.2.1.1.keys → (ST T).ref k.1 ∈ Inside.refs (ks ++ [o.1])) ?_ fun _ h => h
    erw [subst_ask, sim_ask]
    refine ends_map (ends_subst (ends_sim (P := fun o => o.2 = [] ∧ o.1.2.2 = τ' ∧ o.1.2.1.2 = {} ∧
      ∀ k, some k ∈ o.1.2.1.1.keys → (ST T).ref k.1 ∈ Inside.refs (ks ++ [o.1.1])) ?_ _ _) _)
      fun o h => ⟨by simpa using h.1, by simpa using h2, h.2⟩
    erw [if_pos rfl, hT_of_ne T ok Θ t₀ rfl]
    exact ends_map (ends_subst (ends_map (P' := fun o => o.2.2 = {} ∧
      ∀ k, some k ∈ o.2.1.keys → (ST T).ref k.1 ∈ Inside.refs (ks ++ [o.1])) key fun _ h => ⟨rfl, h⟩) _)
      fun _ h => ⟨rfl, rfl, h⟩

theorem ends_shell (Θ) (τ : List (Tp P)) (hV : ∀ t ∈ t₀ :: τ, ∀ i, t i ∈ V) (u lim)
    (Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α) :
    ((raiseOps T.β.toLocal Θ (shell ((ST T).lower ι) u lim Z)).sim
      (watched Job.isOut (hT T ok Θ t₀)) (([], ({}, {}), τ), [], False)).Ends fun o =>
      o.2.2.2 → Bad V (seen vZ o.2.2.1) := by
  rw [shell, raiseOps, Comp.subst_bind, sim_bind]
  refine (ends_keys T ok Θ τ u).bind fun o h => ?_
  have r := (Runs.sim (fun y t ht => runs_step (S := (ST T).lower ι) (M := M) o.1 lim y t ht) Z
    (t := {}) (by simp)).map (f := Prod.map id (·.early)) (P' := fun _ => True) fun _ _ => trivial
  refine (Runs.ends (I := Inv vZ vZ₀ embZ (good (Inside.refs o.1)) V (Held T (Inside.refs o.1) V t₀))
    (fun x t => step_inv T ok (ι := ι) Θ x t) (r.subst ?_) ?_).mono fun _ h => h.2.2.2
  · rintro ((I | q) | g) hx <;> exact .query _ _ _ hx fun _ hr => .pure _ _ hr
  · exact ⟨⟨h.2.2.2.2, by simp [h.2.2.2.1], h.2.2.1 ▸ hV⟩, by simp [h.1, Born], fun f => (h.2.1 f).elim⟩

theorem hT_cost {cKey cLoad cBlind cB cEval cFin cVal Cl}
    (hc : (ST T).Costs Cl cKey cLoad cBlind cEval cFin cVal) (hB : cBlind ≤ cB)
    (hB' : 1 + P.nMain + P.blindTries * c.cp ≤ cB) (Θ) (g : J T) (s) :
    (hT T ok Θ t₀ g s).QBound (g.cost cKey cLoad cB cEval cFin cVal) := by
  by_cases h0 : g.wStart = 0
  · rw [hT_of_ne T ok Θ t₀ h0]
    exact (Cost.subst (up_cost T Θ) (workT_cost (ST T) hc hB (fun _ _ _ => (hc.blind ..).mono hB) g _)).map _
  obtain _ | _ | _ | ⟨ck, t, xs⟩ | _ | _ := g <;> try exact (h0 rfl).elim
  rw [hT_start]
  refine Cost.map ?_ _
  unfold startZ; split
  exacts [((blindAt_cost ..).mono hB').map _, .pure _ _]

include hι in
/-- **Outside parties on the unprogrammed oracle.** -/
theorem unpatch (str : ∀ b, ι (.inl b) = ask b) {cKey cLoad cBlind cB cEval cFin cVal Cl}
    (hc : (ST T).Costs Cl cKey cLoad cBlind cEval cFin cVal) (hB : cBlind ≤ cB)
    (hB' : 1 + P.nMain + P.blindTries * c.cp ≤ cB) {Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α}
    {qH u' qU qE qV qL qS qF} (hZ' : Bound Z qH u' qU qE qV qL qS qF) (u lim) :
    let S := (ST T).lower ι
    let st : Start S := (one T.W T.Good T.β ι (twoCode ok C.hashes) fun _ _ => false).start
    let n := tTwo cKey cLoad cB cEval cFin cVal qH u qU qE qV qL qS qF
    Close (8 * (n : ℝ≥0∞) ^ 2 * ((n + (qS + 1) * P.blindTries : ℕ) * (2 ^ num(digestBits))⁻¹))
      (patchedLaw (fun _ => false) (work S st) (shell S u lim Z) ({}, {}))
      (patchedLaw Job.isOut (work S st) (shell S u lim Z) ({}, {})) := by
  intro S st n
  obtain ⟨c1, c2⟩ := shell_cost S hZ' u lim cKey cLoad cB cEval cFin cVal
  have hw := fun Θ => work_hZ T hι str Θ (st := st) fun H => eval_one T hι Θ H (twoCode ok C.hashes)
  refine patched_close (by convert T.β.toLocal_law) (lowers T) hw hw fun Θ => ?_
  have c2' : (raiseOps T.β.toLocal Θ (shell S u lim Z)).Cost
      (weight 0 fun g => if isStart T g then 1 else 0) qS :=
    (raiseOps_cost _ Θ c2).mono_weight (by rintro ((_ | _) | (_ | _ | _ | _ | _ | _)) <;> exact le_rfl)
  let t₀ : Tp P := fun _ => default
  rw [patchedLaw_tape _ t₀ (hZ_tape T ok Θ) _ c2', patchedLaw_tape _ t₀ (hZ_tape T ok Θ) _ c2']
  refine Close.bind_left fun τ hτ => (close_watched _ _ _).mono ?_
  let V := (t₀ :: τ).flatMap List.ofFn
  have lV : V.length = (qS + 1) * P.blindTries := by
    simp [V, List.length_flatMap, iid_length _ _ τ hτ, add_mul, add_comm]
  have e := ends_shell T ok (ι := ι) (V := V) Θ τ
    (fun t ht i => List.mem_flatMap.2 ⟨t, ht, by simp [List.mem_ofFn]⟩) u lim Z
  refine (flag_le (B := fun l => Bad V (seen vZ l)) e).trans (lV ▸ bad_le ?_ ?_ ?_)
  · rintro ((_ | (q | _) | _) | _) r r' x x' d d' h h' <;> cases h
    cases h'; rfl
  · rintro ((_ | (q | _) | _) | _) d
    case inl.inr.inl.inl =>
      refine (Pr_mono _ (F := (· = d)) fun r _ ⟨x, h⟩ => by cases h; rfl).trans ?_
      exact (Sylvanite.pr_uniform_eq (α := Digest) d).trans (by rw [KeyCfg.card_digest])
    all_goals exact (pr_eq_zero fun r _ ⟨x, h⟩ => by cases h).le.trans zero_le
  · refine Cost.sim ?_ (raiseOps_cost _ Θ c1) _
    rintro ((_ | _) | g) s
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).map _
    · refine Cost.map (Cost.liftR ?_) _
      split_ifs
      · exact hT_cost T ok hc hB hB' Θ g _
      · refine Cost.subst (fun q => ?_) (hT_cost T ok hc hB hB' Θ g _)
        cases s.1.get q
        exacts [Cost.ask _, .pure _ _]

end Sylvanite.Final.Uc.Unp
