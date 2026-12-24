import Sylvanite.Proof.Math.Uc.QMixUnpatchCore
import Sylvanite.Proof.Math.Uc.QMixTwoCl
import Sylvanite.Proof.Math.Final.LawsCost
/-!
The simulated proof and Blind with the seed of each attempt given, views of the client proof's calls, and lemmas that
the suite's programs are tame under these views.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Unp
open Quantum Nizk Suite Seeding Bridge Function Privacy Seeds
open Sylvanite.Comp hiding pure

/-! ### The simulator with a given seed -/
section Iop
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Nizk.Q St Msg Leaf D)] (P : Iop St Wit Coins Msg Part Leaf X)

noncomputable def twoRead (h : D) (st : St) (x : X) (w : Wit) :
    Comp (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X)
      (Option (Proof Msg Part D) × Log (Nizk.Q St Msg Leaf D) (Ans St Msg Leaf D X)) :=
  romOracle.hash (.init st) >>= fun h₀ => coin (U Coins) >>= fun c =>
    (P.body st w c h₀).sim (pin true h x) []

noncomputable def twoAt (h : D) (st : St) (x : X) (w : Wit) :
    Comp (AP (Ans St Msg Leaf D X)) APR (Option (Proof Msg Part D)) :=
  reads (twoRead P h st x w) >>= fun o => (fun _ => o.1) <$> progAll o.2

theorem twoAt_RC (st x w) : RC 0 (coin (U D) >>= fun h => twoAt P h st x w) (P.two st x w) :=
  RC.of_eq fun σ k s => by
    simp only [twoAt, twoRead, Iop.two, reads, Comp.subst_bind, coin_bind, run_sample, Comp.run_bind,
      bind_assoc', uniform_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def, subst_sample, sample_bind]
    rw [PMF.bind_comm]
    congr 1; funext o
    exact PMF.bind_comm ..

theorem twoRead_cost (h : D) (st x w) :
    (twoRead P h st x w).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) := by
  refine .query' (n := 2 * 2 ^ P.logN + 2 * P.n + P.maxNonce) (fun h₀ => .sample _ _ _ fun c =>
    Cost.sim (cost_pin _ _ _) ?_ _) (by simp [add_comm])
  exact (Cost.of_query (graded_prove (G := gradedCost (Ans St Msg Leaf D X) fun _ => 1) (O := romOracle)
    (fun q => Cost.ask (w := fun _ => 1) (R := Ans St Msg Leaf D X) (.inl q))
    (fun q => Cost.ask (w := fun _ => 1) (R := Ans St Msg Leaf D X) (.inr q))
    P st w c)).2 h₀

theorem twoAt_cost (h : D) (st x w) {a n m b : ℕ} (ha : P.logN = a) (hn : P.n = n) (hm : P.maxNonce = m)
    (hb : b = 2 * 2 ^ a + 2 * n + m + 1) {u : AP (Ans St Msg Leaf D X) → ℕ} (h1 : ∀ q, u (.ask q) = 1)
    (h0 : ∀ q r, u (.prog q r) = 0) : (twoAt P h st x w).Cost u b := by
  subst ha hn hm hb
  refine Cost.bind (m := 0) (Cost.subst (fun q => (Cost.ask _).mono (h1 q).le) (twoRead_cost ..))
    fun o => Cost.map ?_ _
  generalize o.2 = N
  induction N with
  | nil => exact .pure _ _
  | cons e N ih => exact ih.bind (m := 0) fun _ => (Cost.ask _).mono (h0 ..).le

theorem sim_patch_reads {Q α : Type} {R : Q → Type} [DecidableEq Q] (c : Comp Q R α) (E : Log Q R) :
    (reads c).sim patch E = (·, E) <$> onPatch E c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query q k ih =>
    simp only [reads, onPatch, subst_query, sim_bind, Quantum.askP, sim_ask, patch, _root_.map_bind] at ih ⊢
    cases E.get q <;> simp [ih]

theorem sim_patch_progAll {Q : Type} {R : Q → Type} [DecidableEq Q] (N E : Log Q R) :
    (progAll N).sim patch E = .pure ((), N ++ E) := by
  induction N with
  | nil => rfl
  | cons e N ih => simp [progAll, ih, progP, patch]

variable {ok : St → Prop} {V : List D}

theorem tr_onPatch {Q : Type} {R : Q → Type} [DecidableEq Q]
    {v₀ : ∀ q, R q → Option (Ent St Msg Leaf D)} {E : Log Q R}
    (hE : ∀ e ∈ E, ∀ r, v₀ e.1 r = none) {α} {c : Comp Q R α} {l Post} (h : Tr v₀ c l Post) :
    Tr v₀ (onPatch E c) l Post := h.subst fun q l => by
  cases e : E.get q with
  | none => exact Tr.ask q l
  | some r => exact .pure _ _ _ (by simp [hE _ (Log.mem_of_get e) r])

theorem From.none {ok : St → Prop} {l} {e : Σ q, Ans St Msg Leaf D X q} (h : From ok V l e)
    (r : Ans St Msg Leaf D X e.1) : vw₀ e.1 r = none := by
  obtain ⟨(_ | _ | ⟨_ | _, a, m⟩ | _ | _) | (⟨_ | _ | _, h⟩ | _), r'⟩ := e <;>
    first | exact h.elim | rfl

/-- If all entries in force come from statements in `ok` or seeds in `V`, the same holds after `c`. -/
def Keeps (ok : St → Prop) (V : List D) {α} (c : Comp (AP (Ans St Msg Leaf D X)) APR α) : Prop :=
  ∀ E l, (∀ e ∈ E, From ok V l e) →
    Tr vw₀ (c.sim patch E) l fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l'

theorem Keeps.pure {α} (a : α) : Keeps (X := X) (Msg := Msg) (Leaf := Leaf) ok V (.pure a) :=
  fun _ _ h => .pure _ _ _ ⟨h, List.Subset.refl _⟩
theorem Keeps.bind {α β} {c : Comp (AP (Ans St Msg Leaf D X)) APR α} {f : α → Comp _ _ β}
    (h : Keeps ok V c) (hf : ∀ a, Keeps ok V (f a)) : Keeps ok V (c >>= f) := fun E l hE => by
  rw [sim_bind]
  exact (h E l hE).bind fun o l' h' => (hf _ _ _ h'.1).mono fun _ _ e => ⟨e.1, List.Subset.trans h'.2 e.2⟩
theorem Keeps.coin {α} (p : PMF α) : Keeps (X := X) (Msg := Msg) (Leaf := Leaf) ok V (coin p) :=
  fun _ _ h => .sample _ _ _ _ fun _ => .pure _ _ _ ⟨h, List.Subset.refl _⟩

theorem keeps_twoAt {h : D} (hV : h ∈ V) {st} (hs : ok st) (x w) : Keeps ok V (twoAt P h st x w) := by
  intro E l hE
  rw [twoAt, sim_bind, sim_patch_reads]
  have : Tr vw₀ (twoRead P h st x w) l fun o l' => (∀ e ∈ o.2, From ok V l' e) ∧ l ⊆ l' :=
    .query _ _ _ _ fun h₀ => .sample _ _ _ _ fun c => (from_body P hV x hs w c h₀
      (List.mem_cons_self ..)).mono fun _ _ e => ⟨e.1, fun _ hx => e.2 (List.mem_cons_of_mem _ hx)⟩
  refine ((tr_onPatch (fun e he => (hE e he).none) this).map (P' := fun o l' =>
    o.2 = E ∧ (∀ e ∈ o.1.2, From ok V l' e) ∧ l ⊆ l') fun _ _ e => ⟨rfl, e⟩).bind ?_
  rintro ⟨o, _⟩ l' ⟨rfl, h1, h2⟩
  rw [sim_map, sim_patch_progAll]
  refine .pure _ _ _ ⟨fun e he => ?_, h2⟩
  rcases List.mem_append.1 he with he | he
  exacts [h1 e he, (hE e he).mono h2]
end Iop

theorem rc_sim {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {c c' : Comp Q R α} {ε}
    (h : RC ε c c') (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) : RC ε (c.sim k s) (c'.sim k s) :=
  fun τ g t => by rw [run_sim, run_sim]; exact (h _ _ _).map _

theorem oneAttempt_RC {S : Suite} {X : S.cl.Sim} {T : Type} {p : PMF T} {code : T → X.Code} {code' : X.Code}
    (h : ∀ st ctx ρ z, RC 0 (coin p >>= fun d => code d st ctx ρ z) (code' st ctx ρ z)) (ck tag hh inputs x) :
    RC 0 (coin p >>= fun d => oneAttempt (code d) ck tag hh inputs x)
      (oneAttempt code' ck tag hh inputs x) := by
  unfold oneAttempt simAttempt
  refine ((RC.coin_comm _ _ _).trans (RC.right _ fun sel => ?_)).mono (zero_add _).le
  simp only [map_def, bind_assoc']
  refine ((RC.coin_comm _ _ _).trans (RC.right _ fun o => ?_)).mono (zero_add _).le
  cases o with
  | none => exact RC.coin_drop _ _
  | some v =>
    dsimp only
    rw [← bind_assoc', ← bind_assoc']
    exact (((h _ _ _ _).bind (δ := 0) fun _ => RC.refl _).bind (δ := 0) fun _ => RC.refl _).mono (by simp)

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (ok : c.Ok)

open Classical in
noncomputable def codeAt (H : Hashes P) (h : Digest) : (ok.sim (H := H)).Code :=
  fun st key x z => twoAt ((c.tail H).iop.comap (·, key)) h st x (c.fake (st, key) x z)

theorem codeAt_cost (H : Hashes P) (h st key x z) {u} (h1 : ∀ q, u (.ask q) = 1) (h0 : ∀ q r, u (.prog q r) = 0) :
    (codeAt ok H h st key x z).Cost u c.cp := by
  classical
  exact twoAt_cost ((c.tail H).iop.comap (·, key)) h st x _ (a := c.logN) (n := c.μ + 3) (m := 2 ^ 32)
    rfl rfl rfl (ClientCfg.cp.eq_1 c) h1 h0

variable (C c k) in
noncomputable abbrev Su := C.suite (proofs C.hashes c k)
variable (C c k) in
noncomputable abbrev Ze := C.seeding (proofs C.hashes c k)

/-- Blind with the seed of each attempt given. -/
noncomputable def blindAt (t : Fin P.blindTries → Digest) (ck : (Su C c k).ClientKey)
    (tag : (Su C c k).H.Tag) (inputs : (Su C c k).Inputs) :
    (Su C c k).M ((ℕ × Option ((Su C c k).Request × (Su C c k).ClientState)) × (Su C c k).cl.L) := do
  let some h := (Su C c k).H.toH (← Suite.hash (.ht ck.kid tag)) | pure ((0, none), [])
  let x ← forFin fun i => (Su C c k).H.toX <$> Suite.hash (.h1 ck.kid tag (inputs i))
  if ∃ i, x i = 0 then pure ((0, none), []) else
  letI := (Su C c k).cl.decQ
  liftCl ((firstSomeN (fun d => oneAttempt (S := Su C c k) (codeAt ok C.hashes d) ck tag h inputs x)
    (List.ofFn t)).sim patch [])

theorem blindAt_RC (ck tag inputs) :
    RC 0 (coin (piPMF fun _ : Fin P.blindTries => U Digest) >>= fun t => blindAt (k := k) ok t ck tag inputs)
      (oneBlind (S := Su C c k) (twoCode ok C.hashes) ck tag inputs) := by
  unfold blindAt oneBlind
  refine ((RC.coin_comm _ _ _).trans (RC.right _ fun r => ?_)).mono (zero_add _).le
  cases (Su C c k).H.toH r with
  | none => exact RC.coin_drop _ _
  | some hh =>
    refine ((RC.coin_comm _ _ _).trans (RC.right _ fun x => ?_)).mono (zero_add _).le
    split_ifs
    · exact RC.coin_drop _ _
    have a := oneAttempt_RC (S := Su C c k) (p := U Digest) (code := codeAt ok C.hashes)
      (code' := twoCode ok C.hashes) (fun _ _ _ _ => by classical exact twoAt_RC _ _ _ _) ck tag hh inputs x
    let _ := (Su C c k).cl.decQ
    have := (rc_sim (RC.firstSomeN a P.blindTries) patch []).subst
      fun q => ask (Q := (Su C c k).Q) (R := (Su C c k).R) (.inr (.inl q))
    rw [mul_zero] at this
    exact this

theorem blindAt_cost (t ck tag inputs) :
    ((Ze C c k).lift (blindAt ok t ck tag inputs)).QBound (1 + P.nMain + P.blindTries * c.cp) := by
  refine (Weigh.lift_cost (a := 1) (b := 1) ?_).mono_weight fun q => by unfold Weigh.wz; split <;> rfl
  refine .bind' (m := P.nMain * 1 + 1 * (P.blindTries * c.cp)) (Weigh.hc _) (fun r => ?_)
    (by simp [Weigh.ws]; omega)
  split
  swap; · exact .pure _ _
  refine .bind (cost_forFin fun i => (Weigh.hc _).map _) fun r => ?_
  split_ifs
  · exact .pure _ _
  let _ := (Su C c k).cl.decQ
  refine Weigh.cl_cost (Cost.sim (w := fun | .ask _ => 1 | .prog .. => 0) ?_
    ((Weigh.firstSome_cost (m := c.cp) (fun d => ?_) _).2.mono (by simp)) _)
  · rintro (q | _) E
    · simp only [patch]; split
      exacts [.pure _ _, (Cost.ask _).map _]
    · exact .pure _ _
  refine (Cost.coin _ 0).bind' (m := c.cp) (fun _ => Cost.map ((Cost.coin _ 0).bind' (m := c.cp)
    (fun | none => .pure _ _ | some v => Cost.map ?_ _) (by omega)) _) (by omega)
  exact codeAt_cost ok _ _ _ _ _ _ (fun _ => rfl) fun _ _ => rfl

/-! ### Views of the client proof's calls -/
section Views
variable {S : Suite} {Z : Seeding S} {ε α : Type} (w : ∀ q, S.cl.R q → Option ε)

def onS : ∀ q : S.Q, S.R q → Option ε
  | .inr (.inl q), r => w q r
  | _, _ => none
variable (Z) in
def onZ : ∀ q : Z.Q, Z.R q → Option ε
  | .inl q, r => onS w q r
  | _, _ => none

variable {w}
theorem tr_liftCl {c : Comp S.cl.Q S.cl.R α} {l Post} (h : Tr w c l Post) : Tr (onS w) (liftCl c) l Post :=
  h.subst fun _ l => Tr.ask _ l

theorem tr_lift {c : S.M α} {l Post} (h : Tr (onS w) c l Post) : Tr (onZ Z w) (Z.lift c) l Post :=
  h.subst fun q l => by
    rcases q with (_ | _ | _ | _ | _ | _) | _
    case inl.kid =>
      exact .query _ _ _ _ fun _ => .query _ _ _ _ fun _ => .query _ _ _ _ fun _ => .pure _ _ _ rfl
    all_goals exact Tr.ask _ l
end Views

section Tame
variable {S : Suite} {Z : Seeding S} {Msg Leaf D α : Type} {ok : ClSt S.H → Prop}
  {w : ∀ q, S.cl.R q → Option (Ent (ClSt S.H) Msg Leaf D)}

theorem tame_lift {c : S.M α} (h : Tame (onS w) ok c) : Tame (onZ Z w) ok (Z.lift c) :=
  fun l hl => tr_lift (h l hl)
theorem tame_cl {c : Comp S.cl.Q S.cl.R α} (h : Tame w ok c) : Tame (onS w) ok (liftCl c) :=
  fun l hl => tr_liftCl (h l hl)
theorem tame_h (q : S.HQ) : Tame (onS w) ok (Suite.hash q) := .ask fun _ _ e => by cases e
theorem tame_pk (c : Comp S.pk.Q S.pk.R α) : Tame (onS w) ok (liftPk c) :=
  Tame.subst' (v := onS w) (fun q => Tame.ask (Q := S.Q) (q := .inr (.inr q)) fun _ _ e => by cases e) c
theorem tame_extra (q : Z.XQ) : Tame (onZ Z w) ok (extra q) := .ask fun _ _ e => by cases e

theorem tame_checkKey (pk π) : Tame (onS w) ok (S.checkKey pk π) := by
  refine (tame_h _).bind fun r => ?_
  split
  · refine (tame_pk _).bind fun o => ?_
    split_ifs
    exacts [(tame_h _).bind fun _ => .pure _, .pure _]
  · exact .pure _

theorem tame_prf (kid k t x) : Tame (onS w) ok (S.prf kid k t x) := by
  refine (tame_h _).bind fun r => ?_
  split
  · refine (tame_h _).bind fun o => ?_
    dsimp only
    split_ifs
    exacts [.pure _, (tame_h _).map _]
  · exact .pure _

theorem tame_finalize (st r) : Tame (onS w) ok (S.finalize st r) := by
  refine Tame.bind ?_ fun b => ?_
  · unfold Suite.accept; split_ifs
    exacts [.pure _, .pure _, (tame_h _).bind fun _ => .pure _]
  · split_ifs
    exacts [Tame.map (Tame.forFin fun i => tame_h (.h2 _ _ (st.inputs i) _)) _, .pure _]

theorem tame_evaluate {sk : S.ServerKey}
    (h : ∀ t h ct π, Tame w ok (S.cl.verify ⟨sk.kid, t, h, ct⟩ sk.full π)) (t r) :
    Tame (onS w) ok (S.evaluate sk t r) := by
  refine (tame_h _).bind fun r => ?_
  split
  · refine (tame_cl (h _ _ _ _)).bind fun o => ?_
    split_ifs
    · refine Tame.map ?_ _
      unfold Suite.respond; dsimp only; split_ifs
      exacts [.pure _, (tame_h _).bind fun _ => .pure _]
    · exact .pure _
  · exact .pure _

theorem tame_blindN {ck : S.ClientKey}
    (h : ∀ t h ct wt m r, Tame w ok (Z.proveCl ⟨ck.kid, t, h, ct⟩ ck.K wt m r)) (t xs rnd) :
    Tame (onZ Z w) ok (Z.blindN ck t xs rnd) := by
  refine Tame.bind ((tame_extra _).bind fun _ => (Tame.forFin fun a => tame_extra (.bseed a _)).bind fun σ =>
    Tame.forFin fun a => tame_extra (.btape (σ a))) fun ts => tame_lift ((tame_h _).bind fun r => ?_)
  split
  swap; · exact .pure _
  refine (Tame.forFin fun i => (tame_h _).map _).bind fun r => ?_
  split_ifs
  · exact .pure _
  refine tame_cl (Tame.firstSome (fun t => ?_) _).2
  unfold Seeding.blindAttempt
  dsimp only
  split
  swap; · exact .pure _
  split
  swap; · exact .pure _
  refine (h _ _ _ _ _ _).bind fun π => ?_
  split
  · split_ifs <;> exact .pure _
  · exact .pure _
end Tame

variable (c C) in
abbrev CMsg := TailA.Msg (ZMod P.q) K (c.k + c.l) c.η (c.J₀ + c.J₁)
variable (c) in
abbrev CLeaf := Leaf (ZMod P.q) (TailA.Row c.nr c.e) c.η
variable (c C) in
abbrev CEnt := Ent (ClSt C.hashes) (CMsg c) (CLeaf c) Digest

variable (C c k) in
def clView : ∀ q, (Su C c k).cl.R q → Option (CEnt C c) := vw (X := Raw c.B)
variable (C c k) in
def clView₀ : ∀ q, (Su C c k).cl.R q → Option (CEnt C c) := vw₀ (X := Raw c.B)

theorem tr_blindAt {good : ClSt C.hashes → Prop} {V : List Digest} {t} (ht : ∀ i, t i ∈ V)
    {ck : (Su C c k).ClientKey} (hk : ∀ tg h ct, good ⟨ck.kid, tg, h, ct⟩) (tag inputs) :
    Tr (onS (clView₀ C c k)) (blindAt ok t ck tag inputs) []
      fun o l => ∀ e ∈ o.2, From (X := Raw c.B) good V l e := by
  have nil : ∀ (a : ℕ × Option ((Su C c k).Request × (Su C c k).ClientState)) l,
      Tr (onS (clView₀ C c k)) (pure (a, []) : (Su C c k).M _) l
      fun o l => ∀ e ∈ o.2, From (X := Raw c.B) good V l e := fun _ _ => .pure _ _ _ (by simp)
  refine (Tr.sub _ _).bind fun r l _ => ?_
  split
  swap; · exact nil ..
  rename_i hh _
  refine (Tr.sub _ _).bind fun x l _ => ?_
  split_ifs
  · exact nil ..
  let _ : DecidableEq (Nizk.Q (ClSt C.hashes) (CMsg c) (CLeaf c) Digest) := (Su C c k).cl.decQ
  classical
  have key : ∀ ds : List Digest, (∀ d ∈ ds, d ∈ V) → Keeps (X := Raw c.B) good V (firstSomeN
      (fun d => oneAttempt (S := Su C c k) (codeAt ok C.hashes d) ck tag hh inputs x) ds) := by
    intro ds hd
    induction ds with
    | nil => exact .pure _
    | cons d ds ih =>
      refine Keeps.bind ((Keeps.coin _).bind fun sel => Keeps.bind ((Keeps.coin _).bind fun o => ?_)
        fun _ => .pure _) fun o => ?_
      · cases o
        · exact .pure _
        · exact (keeps_twoAt _ (hd d (by simp)) (hk ..) _ _).bind fun _ => .pure _
      · cases o
        · exact (ih fun d h => hd d (by simp [h])).bind fun _ => .pure _
        · exact .pure _
  exact tr_liftCl ((key (List.ofFn t) (by simpa [List.mem_ofFn] using ht) [] l (by simp)).mono fun _ _ e => e.1)

end Sylvanite.Final.Uc.Unp
