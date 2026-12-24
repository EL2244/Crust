import Sylvanite.Proof.Math.Quantum.SimCall
/-! Game R4 on strings against the ideal world of the thin simulator. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey}
  {mk : Comp (Q₂ C N) (R₂ C N) (Made C N)}

variable {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) {n : ℕ}

theorem thinSim_steady : (thinSimOf T E ρ Pt hT d κ n mk).Steady := by
  have r : ∀ {β} (s : Thinned u E) (a : β) c, (s.run T E ρ Pt hT d κ n a c).Ends fun o => o.2.cs = s.cs :=
    fun s a c => by
      unfold Thinned.run
      cases s.live
      · exact .pure _ rfl
      · refine Ends.bind' _ ?_
        rintro (_ | ⟨_ | _, _⟩) <;> exact .pure _ rfl
  rintro (q | q) s hq
  · exact r s _ _
  cases q with
  | key => exact Ends.bind' _ fun k => .pure _ rfl
  | corrupt i => exact (hq i rfl).elim
  | upkeep => exact r s _ _
  | accept => exact (r s _ _).bind fun _ h => .pure _ h
  | respond =>
    show Ends _ (Option.elim _ _ _)
    cases s.acc; exacts [.pure _ rfl, (r s _ _).bind fun _ h => .pure _ h]
  | permit i t len =>
    show Ends _ (Option.elim _ _ _)
    cases pos u s.ks i; · exact .pure _ rfl
    cases partialInv T.W.tag t; · exact .pure _ rfl
    dsimp only [Option.elim]; split_ifs; exacts [.pure _ rfl, Ends.bind' _ fun _ => .pure _ rfl]
  | _ => exact .pure _ rfl

variable {κ} {O : Bytes → Block} {Z : Outs (C.suite N) u} {F : ∀ q, (C.seeding N).R q}
  (hF : ∀ q, (ρ q).val O = some (F q)) (hPt : ∀ p, Pt.grp p = (p.1, p.2.1))

include hF hPt in
theorem run_inS {ks} (hk : ∀ j : Fin u, (key? ks j).isSome) {A : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    (hA : Calls A Srv.wFat 0) {l ψ} {s : SW T E κ n} (h : InS Z ks l ψ s) :
    Lift (fun o o' => ∀ r, o.1 = some r → r.1 = o'.1) 0
      (runF ρ Pt hT d O Z ks (Comp.subst (frontF T (pos u ks) (pubs d ks) (secs u ks)) A) l ψ)
      (Comp.run (stepW ρ Pt hT d mk O) (T.str A) s) := by
  replace hA : A.Cost (Sum.elim (fun _ => Nat.zero) Srv.wFat) 0 := hA
  induction A generalizing l ψ s with
  | pure a => exact .pure (by rintro _ ⟨⟩; rfl)
  | sample p k ih => exact .bind_same _ fun x _ => ih x h (hA.of_sample x)
  | query x k ih =>
    obtain ⟨hx, hA⟩ := hA.of_query
    obtain ⟨⟨b, ⟨σ, ψ'⟩, f⟩, L⟩ := s
    obtain ⟨rfl, hl, rfl, rfl, hb, ht⟩ := h
    have : GoalS ρ Pt hT d mk O Z b f l ψ' σ x := by
      rcases x with x | g
      · exact goalS_hash hl hb ht hk x
      cases g with
      | corrupt => exact goalS_corrupt hF hl hb ht hPt _
      | upkeep => exact goalS_upkeep hl hb ht _
      | eval => exact goalS_eval hF hl hb ht hk hPt _ _ _
      | value => exact goalS_value hF hl hb ht _ _ _
      | _ => cases hx
    erw [subst_query, runF_bind, Setting.str, subst_query, run_bind]
    refine (this.bind (δ := 0) ?_).mono (fun _ _ h => h) (by simp)
    rintro ⟨_ | r, φ, _⟩ - o' - h
    · exact Lift.of_forall fun a ha _ _ => by
        obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact nofun
    · obtain ⟨e, h⟩ := h r rfl
      rw [← e]
      exact ih r.1 h (by simpa using hA r.1)

theorem keysQ_succ (m : ℕ) : iter mk (m + 1) = iter mk m >>= fun ks => (fun k => ks ++ [k]) <$> mk :=
  rfl

variable (E) in
/-- The simulator after the keys `ks`. -/
def keyed (ks : List (Made C N)) : Thinned u E :=
  { ks := ks, live := if ks.all (·.2.isSome) then some ({}, []) else none }

theorem stepW_newKeys (ψ : KetL T E κ n) (m : ℕ) :
    Comp.run (stepW ρ Pt hT d mk O) (T.str (newKeys m)) (({}, ({}, ψ), {}), tape T Z) =
    (((iter mk m).subst (via₂ ρ)).eval O).map fun ks =>
      (shown ks, ({ keys := m }, (keyed E ks, ψ), {}), tape T Z) := by
  induction m with
  | zero => refine Eq.trans ?_ (PMF.pure_map _ []).symm; rfl
  | succ m ih =>
    erw [newKeys, Setting.str, subst_bind, run_bind, ih, keysQ_succ, PMF.bind_map]
    simp only [subst_bind, eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun ks => ?_)
    simp only [Function.comp, subst_map, eval_map]
    erw [subst_map, run_map, srv, Model.call, subst_ask, run_srv, Scheme.idealCallO, simStep_L]
    simp only [callL]
    rw [runW_map, runW_strs]
    simp only [PMF.map_comp]
    refine (congrArg _ (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans
      (congrArg (PMF.map · ((mk.subst (via₂ ρ)).eval O)) (funext ?_)))
    rintro ⟨v, _ | k⟩
    · simp [shown, keyed, Scheme.note, Function.comp]; rfl
    · cases h : ks.all (·.2.isSome) <;>
        simp only [shown, keyed, Scheme.note, Function.comp, List.map_append, List.all_append, h] <;> rfl

theorem keysQ_length {m ks} (h : ks ∈ (((iter mk m).subst (via₂ ρ)).eval O).support) :
    ks.length = m := by
  induction m generalizing ks with
  | zero => exact congrArg _ ((PMF.mem_support_pure_iff ..).1 h)
  | succ m ih =>
    simp only [keysQ_succ, subst_bind, eval_bind, PMF.mem_support_bind_iff, subst_map, eval_map,
      PMF.mem_support_map_iff] at h
    obtain ⟨a, h₁, b, -, rfl⟩ := h
    simp [ih h₁]

theorem cost_front {ks sec} {A : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} {q}
    (hq : Cost (fun | .inl (.inl (.query _)) => 1 | _ => 0) A q) (s) :
    (runM T E ρ Pt hT d ks (Comp.subst (frontF T (pos u ks) (pubs d ks) sec) A) s).Cost wMulti
      (3 * q) := by
  have fr : ∀ {γ} {c : SimM T u E M γ}, c.Cost wFn 0 → c.Cost wMulti 0 := fun h =>
    h.mono_weight (by rintro ((_ | _ | _ | _ | _) | _) <;> simp [wMulti, wFn])
  have st := fun {γ} (c : Comp Bytes (RB Bytes Block) γ) => fr (free_strs (T := T) (E := E) c)
  refine Cost.simE (w := fun | .inl (.inl (.query _)) => 3 | _ => 0) ?_
    (Cost.subst ?_ (hq.smul 3)) s
  · have hm : ∀ K G s q y, (hashM (M := M) T E K G s ρ q y).Cost wMulti 0 := fun K G s q y => by
      unfold hashM
      split
      · exact .pure ..
      · exact (Cost.ask _).map _
      · refine Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => ?_
        split
        · exact (st _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure ..
        · exact .pure ..
    have tr : ∀ q, (E.tryRead (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT (u := u) (M := M) T E)
        q).Cost wMulti 0 := fun q => by
      simp only [ProofSys.Thin.tryRead]
      cases E.src q; exacts [(st _).map _, (Cost.ask _).map _]
    rintro (((I | q) | x | ((q | q | q) | q)) | v | y) s
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).bind (m := 2) fun _ => (Cost.ask _).bind (m := 1) fun _ =>
        (Cost.ask _).bind (m := 0) fun _ => .pure ..
    · refine Cost.map ((st _).bind (m := 0) fun a => ?_) _
      split
      · exact (hm ..).map _
      · cases (carve T.β E).src x; exacts [.pure .., (Cost.ask _).map _]
    · exact (((st _).bind (m := 0) fun _ => hm ..).map _).map _
    · exact (tr _).map _
    · exact ((st _).map _).map _
    · exact ((st _).map _).map _
    · refine Cost.map ((cost_simE₀ (fun q _ => (tr q).map _) _ _).bind (m := 0) ?_) _
      rintro (_ | ⟨_ | _, _⟩)
      · exact .pure ..
      · exact .pure ..
      · exact (Cost.subst (w := fun _ => 0) (fun _ => st _) (Cost.zero _)).bind (m := 0)
          fun _ => ((Cost.ask _).map _).map _
    · refine Cost.map (Cost.sim (w := fun _ => 0) (fun x s => ?_) (Cost.zero _) _) _
      cases x
      case reveal =>
        refine (Cost.ask _).bind (m := 0) fun _ => ?_
        split
        · exact (Cost.ask _).bind (m := 0) fun _ => .pure ..
        · exact .pure ..
      case ht => exact (st _).map _
      case hc => exact (st _).map _
      case out => exact (Cost.ask _).map _
      case hide => exact .sample _ _ _ fun _ => .pure ..
      all_goals exact .pure ..
  · rintro (((_ | _) | _) | g)
    · exact Cost.ask _
    · exact Cost.ask _
    · exact Cost.ask _
    · refine Cost.subst (w := fun _ => 0) ?_ (Cost.zero _)
      rintro ((_ | (_ | _ | _)) | _) <;> exact Cost.ask _

include hF hPt in
open Classical in
theorem valM_le {ks} (hl : ks.length = u) (hf : failed u ks = []) {A : RestS T M α}
    (hA : ∀ m, Calls (A m) Srv.wFat 0) {q}
    (hq : ∀ m, Cost (fun | .inl (.inl (.query _)) => 1 | _ => 0) (A m) q) (hn : 6 * q < n)
    (W : α → Prop) : valM T E ρ Pt hT d ks (advF T d A ks (secs u ks)) W Z O ≤
      Pr (Comp.run (stepW ρ Pt hT d mk O) (T.str (A (shown ks)))
        (({ keys := u }, (keyed E ks, (regL T E κ n).init), {}), tape T Z)) fun o => W o.1 := by
  have hk : ∀ j : Fin u, (key? ks j).isSome := fun j => by
    have := List.filter_eq_nil_iff.1 hf j (List.mem_finRange _)
    simpa [Option.isSome_iff_ne_none] using this
  have al : ks.all (·.2.isSome) := List.all_eq_true.2 fun k h => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    simpa [key?, hi] using hk ⟨i, hl ▸ hi⟩
  have h : InS (T := T) (κ := κ) (n := n) Z ks ({}, []) (regL T E κ n).init
      (({ keys := u }, (keyed E ks, (regL T E κ n).init), {}), tape T Z) :=
    ⟨rfl, if_pos al, rfl, rfl, ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), le_rfl,
      fun _ => Nat.zero_le _, fun _ _ _ h => nomatch h⟩, fun _ h => (h rfl).elim⟩
  have e : advF T d A ks (secs u ks) =
      Comp.subst (frontF T (pos u ks) (pubs d ks) (secs u ks)) (A (shown ks)) := by
    rw [advF, hf]; rfl
  rw [valM, e, pr_eq_ex, ← ex_onList κ (hash := ask) (Answers.of fun q t => by simp)
    (cost_front (hq _) {}) (show 2 * (3 * q) < n by omega) ()
    fun o => o.1.elim 0 fun r => if W r.1 then 1 else 0, run_den (H := fun _ => outAt O Z) fun q t => by simp, ex_map]
  refine le_trans (le_of_eq ?_) ((run_inS hF hPt hk (hA _) h
    (fun o => o.1.elim 0 fun r => if W r.1 then 1 else 0) _ (fun o => ?_) fun a b h => ?_).trans_eq
    (add_zero _))
  · rw [runF, flatL, runP_map, ex_map]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | ⟨_ | _, _⟩, _⟩ <;> rfl
  · rcases o with ⟨_ | _, _⟩ <;> simp only [Option.elim] <;> [simp; split_ifs <;> simp]
  · rcases a with ⟨_ | r, _⟩
    · exact zero_le
    · rw [← h r rfl]; exact le_rfl

variable (κ)
/-- `q` bounds the superposition queries. -/
theorem gameM_le (hρ : ∀ x, (ρ x).Det) (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {A : RestS T M α}
    (hA : ∀ m, Calls (A m) Srv.wFat 0) {q}
    (hq : ∀ m, Cost (fun | .inl (.inl (.query _)) => 1 | _ => 0) (A m) q) (hn : 6 * q < n)
    (W : α → Prop) {v} (h : Mean (gameOf T E ρ Pt hT d mk A W) v) :
    v ≤ Pr (T.sch.ideal (thinSimOf T E ρ Pt hT d κ n mk).simulator (T.str (newKeys u >>= A))) W := by
  classical
  have one : ∀ a, (if W a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun a => by split_ifs <;> simp
  have m := mean_lazyFn T.sch (enc_inj T (u := u)) (d := encD) rfl (T.sch.idealO
    (thinSimOf T E ρ Pt hT d κ n mk).simulator (T.str (newKeys u >>= A)))
    (g := fun o => if W o.1 then 1 else 0) fun _ => one _
  refine ((h.le_add m (ε := 0) fun O => ?_).trans_eq (add_zero _)).trans_eq ?_
  swap
  · rw [Scheme.ideal_eq, pr_eq_ex]
    erw [PMF.pure_bind, ex_map]
  have hv : ∀ {γ} {c : Comp Bytes (RB Bytes Block) γ}, c.Det → ∃ a, c.val O = some a := fun h => by
    induction h with
    | pure a => exact ⟨a, rfl⟩
    | query q k _ ih => exact ih _
  choose F hF using fun x => hv (hρ x)
  have e : ∀ Z : Outs (C.suite N) u, Ex ((T.sch.idealO (thinSimOf T E ρ Pt hT d κ n mk).simulator
      (T.str (newKeys u >>= A))).run (fixFn T.sch O) (tape T Z)) (fun o => if W o.1.1 then 1 else 0) =
      Ex (((iter mk u).subst (via₂ ρ)).eval O) fun ks => Pr (Comp.run (stepW ρ Pt hT d mk O)
        (T.str (A (shown ks))) (({ keys := u }, (keyed E ks, (regL T E κ n).init), {}), tape T Z))
        fun o => W o.1 := fun Z => by
    unfold Scheme.idealO
    rw [run_sim, ex_map]
    erw [Setting.str, subst_bind, run_bind, stepW_newKeys, ex_bind, ex_map]
    simp only [pr_eq_ex]
    rfl
  rw [add_zero]
  refine le_of_le_of_eq ?_ ((Hidden.ex_comm _ _ _).trans (congrArg _ (funext fun Z => (e Z).symm)))
  refine ex_mono _ fun ks hk => ?_
  split_ifs with c
  · exact ex_mono _ fun Z _ => valM_le hF hPt (keysQ_length hk) c.2 hA hq hn W
  · exact zero_le

end Sylvanite.Final.QPrf.TS
