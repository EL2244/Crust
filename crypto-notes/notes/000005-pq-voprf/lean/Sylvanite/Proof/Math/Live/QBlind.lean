import Sylvanite.Proof.Math.Live.QAttempt
import Sylvanite.Proof.Math.Quantum.ClientSim
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Proof.Math.Live.EndBad
/-! Blind returns under a key, a tag and inputs that a quantum program chose. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Quantum Final

theorem Final.Model.Pointwise.judge_le {Q κ α β γ : Type} {R : Q → Type} {M : Model Q R} {ok}
    (pw : M.Pointwise ok) (B : M.Prog κ) {j : κ → Comp Q R α} {j₁ : κ → Comp Q R β}
    {j₂ : κ → Comp Q R γ} {E E₁ E₂}
    (h : ∀ H, ok H → ∀ τ e (t : τ), ∀ c ∈ ((M.at H e t).run B).support,
      Pr ((j c).eval H) E ≤ Pr ((j₁ c).eval H) E₁ + Pr ((j₂ c).eval H) E₂) :
    Pr (M.run (B >>= fun c => Model.hon (j c))) E ≤ Pr (M.run (B >>= fun c => Model.hon (j₁ c))) E₁ +
      Pr (M.run (B >>= fun c => Model.hon (j₂ c))) E₂ := by
  refine (pw.pr_le_add (ε := 0) fun H hH τ e t => ?_).trans_eq (add_zero _)
  simp only [Model.at_run_bind_hon, add_zero, pr_bind_ex, ← ex_add]
  exact ex_mono _ (h H hH τ e t)

namespace Quantum
variable {Q Q₁ Q₂ κ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q}
  {B : (qrom R M).Prog κ} {j j' : κ → Comp Q R α} {δ : ℝ≥0∞} {T : ℕ}
  (hB : B.Cost (Sum.elim (qrom R M).cost fun _ => 1) T)
include hB

theorem then_QCC {rel} (e : ∀ c, QCC (M := M) rel δ T T (hon (j c)) (hon (j' c))) :
    Close δ ((qrom R M).run (B >>= fun c => Model.hon (j c)))
      ((qrom R M).run (B >>= fun c => Model.hon (j' c))) := by
  have c : (toGame B).Cost (wq rel) T := Cost.subst (by
    rintro (o | q)
    · exact (Cost.ask _).mono (by cases o <;> exact le_rfl)
    · exact (Cost.ask _).mono (by simp only [wq, weight]; split; exacts [le_rfl, Nat.zero_le _])) hB
  have := (QCC.right (TL := 0) (TK := 0) c fun a => (e a).budget (by omega) (by omega)).close
    (K := Comp.pure) fun _ => .pure _ _
  simp only [bind_pure'] at this
  erw [qrom_run_eq_law, qrom_run_eq_law, toGame_bind, toGame_bind]
  simpa only [toGame_hon] using this

theorem then_local (S : Local R R₁ R₂) (law : S.Law) {n} (h : ∀ c, (j c).QBound n)
    (h' : ∀ c, (j' c).QBound n) (e : ∀ c L, QCC (M := S.reg M) (fun _ => True) δ (T + n) (T + n)
      (hon ((j c).sim S.cl L)) (hon ((j' c).sim S.cl L))) :
    Close δ ((qrom R M).run (B >>= fun c => Model.hon (j c)))
      ((qrom R M).run (B >>= fun c => Model.hon (j' c))) := by
  have := (S.serve_close law (G := κ) (RG := fun _ => α) (h := fun c (_ : Unit) => (·, ()) <$> j c)
    (h' := fun c _ => (·, ()) <$> j' c) (w := fun _ => n) (wS := fun _ => 1) (δ := δ) (m := 1)
    (fun c _ => (h c).map _) (fun c _ => (h' c).map _)
    (fun c _ L => by simpa using qcc_then (·, ()) (e c L))
    (A := Model.alone B >>= fun c => Model.call c) (qH := T) (n := n)
    (Cost.bind' (m := 0) (Model.Hashes.alone hB) (fun _ => Cost.ask _) le_rfl)
    (Cost.bind' (n := 0) (Model.Calls.alone ..) (fun _ => Cost.ask _) (by simp))
    (Cost.bind' (n := 0) (Model.Calls.alone ..) (fun _ => Cost.ask _) (by simp)) le_rfl ()).map Prod.fst
  simp only [← Model.run_map', Model.serve_bind, Model.serve_alone, Model.serve_call, bind_map_left,
    _root_.map_bind, Nat.cast_one, one_mul, Model.hon, subst_map, Functor.map_map, id_map'] at this
  exact this

omit hB in
open Classical in
/-- `hit_output` when only the calls in `rel` count. -/
theorem hit_output_rel {bad : ∀ q, R q → Prop} {rel : Q → Prop} {m} (hr : ∀ q r, bad q r → rel q)
    (h : ∀ q, Pr (unif R q) (bad q) ≤ m) {c : Prog R M Q R Q}
    (hT : c.Cost (weight 1 fun q => if rel q then 1 else 0) T) :
    Pr ((qrom R M).run (c >>= fun q => liftR ((⟨q, ·⟩ : R q → Σ q, R q) <$> ask q)))
      (fun e => bad e.1 e.2) ≤ 8 * ((T + 1 : ℕ) : ℝ≥0∞) ^ 2 * m := by
  refine (congrArg (Pr · _) (qrom_run _)).trans_le ?_
  refine search_prog (dep_hit hr) (t := 0) (fun q _ => cap_hit (h q)) hT (fun q => ?_) (by simp)
    (by simp [Hit]) fun q L _ o ho e p hp => not_not.2 ?_
  · exact ((Cost.ask q).mono (by split <;> simp)).map _
  · simp only [run_map, run_ask, PMF.mem_support_map_iff] at ho
    obtain ⟨o', h', rfl⟩ := ho
    exact ⟨_, _, hp _ _ (ro_get _ h'), e⟩

end Quantum

namespace Suite
variable {S : Suite}

open Classical in
/-- `F` of the result of Blind's attempts; `false` if Blind stops before them. -/
noncomputable def liveBy (F : ℕ × Option (S.Request × S.ClientState) → Bool) (ck : S.ClientKey)
    (tag : S.H.Tag) (xs : S.Inputs) : S.M Bool :=
  hash (.ht ck.kid tag) >>= fun r => (S.H.toH r).elim (.pure false) fun h =>
    (forFin fun i => S.H.toX <$> hash (.h1 ck.kid tag (xs i))) >>= fun x =>
      liftCl (if ∃ i, x i = 0 then .pure false else
        F <$> retryN (S.blindAttempt ck tag xs h x) S.P.blindTries)

theorem blindN_live (ck tag xs) :
    (·.2.isSome) <$> S.blindN ck tag xs = liveBy (·.2.isSome) ck tag xs := by
  simp only [blindN, liveBy, _root_.map_bind]
  congr 1; funext r
  cases S.H.toH r with
  | none => rfl
  | some h =>
    simp only [Option.elim, _root_.map_bind]; congr 1; funext x
    split_ifs
    · rfl
    · exact (subst_map ..).symm

theorem qb_liveBy {cp cv} (hC : S.cl.Costs cp cv) (F ck tag xs) :
    (liveBy (S := S) F ck tag xs).QBound (1 + S.P.nMain + S.P.blindTries * cp) := by
  refine .bind' (m := S.P.nMain + S.P.blindTries * cp) (Cost.ask _) (fun r => ?_) (by omega)
  cases S.H.toH r
  · exact .pure _ _
  refine (qb_points ..).bind fun _ => Cost.subst (fun _ => Cost.ask _) ?_
  split_ifs
  exacts [.pure _ _, (retryN_qbound (blindAttempt_qbound hC ..) _).map _]

/-- An attempt fails with probability at most `φ T`, under every key, for every admissible tag value and nonzero
points, and from every quantum state with at most `T` known inputs. -/
def QFails (S : Suite) (φ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (M : Reg S.cl.Q) T ck tag xs h x, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) → (∀ i, x i ≠ 0) →
    ∀ L ψ, Supp all T L ψ →
      cval (M := M) (hon (S.blindAttempt ck tag xs h x)) isFail L ψ ≤ φ T * nsq ψ

end Suite

namespace Final
open Function (partialInv)
open Suite Seeding Seeds
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {φ : ℕ → ℝ≥0∞} {cp cv : ℕ}

theorem liveBy_qcc (hf : (C.suite N).QFails φ) (hC : (C.suite N).cl.Costs cp cv)
    (M : Reg (C.suite N).cl.Q) (B ck t xs L) :
    QCC (M := M) (fun _ => True)
      (min (φ (B + 3 + 3 * P.nMain + P.blindTries * cp)) 1 ^ P.blindTries) B B
      (hon ((up (liveBy (·.2.isSome) ck t xs)).sim (clEmb C N).keep.cl L))
      (hon ((up (liveBy (fun _ => true) ck t xs)).sim (clEmb C N).keep.cl L)) := by
  have cost : ∀ {β n} {p : (C.suite N).M β}, p.QBound n → ∀ L,
      (hon (M := M) ((up p).sim (clEmb C N).keep.cl L)).Cost (wq fun _ => True) (3 * n) :=
    fun h L => cost_hon_le _ (Cost.sim (Local.cl_cost _) (qb_upLift h) L)
  have ub : ∀ {β γ} (p : (C.suite N).M β) (k : β → (C.suite N).M γ),
      up (p >>= k) = up p >>= fun a => up (k a) :=
    fun p k => by simp only [up, lift, liftR, subst_bind]
  simp only [liveBy, ub, sim_bind, hon_bind]
  refine QCC.right (cost (Cost.ask _) L) fun o => ?_
  cases e : (C.suite N).H.toH o.1 with
  | none => exact (WE.refl _).qcc
  | some h =>
    simp only [Option.elim, ub, sim_bind, hon_bind]
    refine QCC.right (cost (qb_points ..) _) fun o => ?_
    simp only [keep_liftCl, hon_map]
    refine QCC.map ?_ _
    split_ifs with z
    · exact (WE.refl _).qcc
    exact retry_live (blindAttempt_qbound hC ..)
      (hf M _ ck t xs h o.1 ((C.suite N).H.toH_short _ _ e) (by simpa using z)) _ le_rfl

abbrev Choice (C : Consts P) (N : Proofs P C.hashes) := (C.suite N).ClientKey × Bytes × List Bytes

/-- `p` on a tag and inputs that are encodings; `true` on others. -/
noncomputable def onCodes (p : (C.suite N).ClientKey → (C.suite N).H.Tag → (C.suite N).Inputs →
      Comp (TQ C N) (TR C N) Bool)
    (c : Choice C N) : Comp (TQ C N) (TR C N) Bool :=
  match partialInv W.tag c.2.1, partialInv W.inputs c.2.2 with
  | some t, some xs => p c.1 t xs
  | _, _ => .pure true

/-- Blind of `Y` returns. -/
noncomputable def returns (Y : Parties C N ℕ) : Choice C N → Comp (TQ C N) (TR C N) Bool := fun c =>
  onCodes W (fun _ _ _ => (·.2.isSome) <$> (typed W Y Good).blind c.1 c.2.1 c.2.2) c

theorem onCodes_rel {p p'} (r : Comp (TQ C N) (TR C N) Bool → Comp (TQ C N) (TR C N) Bool → Prop)
    (h0 : r (.pure true) (.pure true)) (c : Choice C N) (h : ∀ t xs, partialInv W.tag c.2.1 = some t →
      partialInv W.inputs c.2.2 = some xs → r (p c.1 t xs) (p' c.1 t xs)) :
    r (onCodes W p c) (onCodes W p' c) := by
  unfold onCodes; split
  exacts [h _ _ ‹_› ‹_›, h0]

/-- A tag without a short lift, or the point zero. -/
def badPoint : ∀ q, TR C N q → Prop
  | .inr (.inl (.inl (.ht ..))), r => (C.suite N).H.toH r = none
  | .inr (.inl (.inl (.h1 ..))), r => (C.suite N).H.toX r = 0
  | _, _ => False

variable (C N) in
/-- Counts strings and the queries for tags and points. -/
noncomputable def wFind : TQ C N → ℕ := Sum.elim (fun _ => 1) (Sum.elim wPt fun _ => 0)

theorem wFind_le (q : TQ C N) : wFind C N q ≤ 1 := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> simp [wFind, wPt]

open Classical in
/-- Names the query that stops Blind. -/
noncomputable def culprit (c : Choice C N) : Comp (TQ C N) (TR C N) (TQ C N) :=
  match partialInv W.tag c.2.1, partialInv W.inputs c.2.2 with
  | some t, some xs => (fun x => if h : ∃ i, x i = 0 then .inr (.inl (.inl (.h1 c.1.kid t (xs h.choose))))
      else .inr (.inl (.inl (.ht c.1.kid t)))) <$>
      up (forFin fun i => (C.suite N).H.toX <$> hash (.h1 c.1.kid t (xs i)))
  | _, _ => .pure (.inl [])

theorem stop_le {e εx εT} (ht : (C.suite N).TagFails e) (hs : (C.suite N).H.Spread εx εT)
    {M : Reg (TQ C N)} {B : (qrom (TR C N) M).Prog (Choice C N)} {T : ℕ}
    (hB : B.Cost (Sum.elim (qrom (TR C N) M).cost (wFind C N)) T) :
    Pr ((qrom _ M).run (B >>= fun c => Model.hon
      (onCodes W (fun ck t xs => up (liveBy (fun _ => true) ck t xs)) c))) (· = false) ≤
      8 * (T + 3 * P.nMain + 1 : ℕ) ^ 2 * (e + εx) := by
  classical
  refine le_trans ?_ (hit_output_rel (bad := badPoint) (rel := fun q => wFind C N q = 1) ?_ ?_
    (c := B >>= fun c => liftR (culprit W c))
    (((Claim.cost_weight' hB).mono_weight ?_).bind fun c => Cost.liftR ?_))
  · refine ((Model.Pointwise.qrom _ M).judge_le B (j₁ := fun c => culprit W c >>= fun q =>
      (⟨q, ·⟩ : TR C N q → Σ q, TR C N q) <$> ask q) (E₁ := fun e => badPoint e.1 e.2)
      (j₂ := fun _ => .pure ()) (E₂ := fun _ => False) fun H _ _ _ _ c _ => le_add_right ?_).trans
      (by rw [Pr_false, add_zero]; erw [bind_assoc']; simp only [Model.hon_bind]; rfl)
    unfold onCodes culprit
    split
    swap; · simp
    rename_i t xs _ _
    rw [eval_upDown, liveBy, eval_hash_bind, eval_bind, eval_map, eval_upDown, eval_points,
      PMF.pure_map, PMF.pure_bind, eval_map]
    by_cases z : ∃ i, pts (down H) c.1.kid t xs i = 0
    · rw [dif_pos z]
      exact (Pr_le_one ..).trans (by
        erw [PMF.pure_map]; simp only [Pr_pure]; exact (if_pos z.choose_spec).ge)
    rw [dif_neg z]
    cases e : (C.suite N).H.toH (down H (.inl (.ht c.1.kid t))) with
    | none => exact (Pr_le_one ..).trans (by erw [PMF.pure_map]; simp only [Pr_pure]; exact (if_pos e).ge)
    | some h =>
      simp only [Option.elim, eval_bind, eval_points, PMF.pure_bind, if_neg z, eval_liftCl, eval_map,
        Pr_map]
      simp [Pr_false]
  · rintro (_ | ((_ | _ | _ | _ | _ | _) | _) | _) _ h <;> first | rfl | exact h.elim
  · rintro (_ | ((_ | _ | _ | _ | _ | _) | _) | _)
    case inr.inl.inl.h1 => exact le_add_left (hs.x 0)
    case inr.inl.inl.ht => exact le_add_right ht
    all_goals exact (pr_eq_zero fun _ _ h => by simp [badPoint] at h).le.trans zero_le
  · rintro ((_ | _) | q)
    exacts [le_rfl, le_rfl, by simp only [weight]; split <;> omega]
  · unfold culprit; split
    exacts [((qb_upLift (qb_points ..)).mono_weight fun _ => by
      simp only [weight]; split <;> simp).map _, .pure _ _]

/-- The error of `returns_le`. -/
noncomputable def qblindErr (C : Consts P) (N : Proofs P C.hashes) (φ : ℕ → ℝ≥0∞) (cp : ℕ)
    (ε e εx : ℝ≥0∞) (h T : ℕ) : ℝ≥0∞ :=
  8 * (h + 3 * P.nMain + 1 : ℕ) ^ 2 * (e + εx) +
    (2 * (C.seeding N).qBlindErr T T + P.blindTries * ε + min (φ (T + 3 * (1 + P.nMain +
      P.blindTries * cp) + 3 + 3 * P.nMain + P.blindTries * cp)) 1 ^ P.blindTries)

theorem returns_le {Dcl Dpk ε e εx εT} (hZ : (C.seeding N).Faithful Dcl Dpk ε)
    (hf : (C.suite N).QFails φ) (hC : (C.suite N).cl.Costs cp cv) (ht : (C.suite N).TagFails e)
    (hs : (C.suite N).H.Spread εx εT) {M : Reg (TQ C N)}
    {B : (qrom (TR C N) M).Prog (Choice C N)} {h T : ℕ}
    (hB' : B.Cost (Sum.elim (qrom (TR C N) M).cost (wFind C N)) h)
    (hB : B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun c => Model.hon (returns W Good (attempts W) c))) (· = false) ≤
      qblindErr C N φ cp ε e εx h T := by
  have h1 := then_QCC hB (j := returns W Good (attempts W)) (j' := returns W Good (tapedAttempts W))
    (rel := (C.seeding N).seeded) fun c => onCodes_rel W
      (fun a b => QCC (M := M) _ _ T T (hon a) (hon b)) (WE.refl _).qcc c fun _ _ _ _ => by
        rw [hon_map, hon_map]; exact ((taped_attempts W).qcc W Good T ..).map _
  have h2 : RC (P.blindTries * ε) (B >>= fun c => Model.hon (returns W Good (tapedAttempts W) c))
      (B >>= fun c => Model.hon (onCodes W (fun ck t xs => up (liveBy (·.2.isSome) ck t xs)) c)) := by
    refine RC.right _ fun c => RC.subst ?_ _
    refine onCodes_rel W (RC _) (RC.refl _) c fun t xs et ex => ?_
    simp only [typed, tapedAttempts, et, ex, _root_.map_bind, ← blindN_live]
    refine ((RC.coin_drop _ _).trans ?_).mono (zero_add _).le
    have := (((blindOn_RC hZ c.1 t xs).bind (δ := 0) (f := fun r => Comp.pure r.2.isSome)
      fun _ => RC.refl _).subst (C.seeding N).base).subst fun q =>
        ask (Q := TQ C N) (R := TR C N) (.inr q)
    rw [add_zero] at this
    simp only [up, liftR, Seeding.lift, subst_bind, subst_coin, map_def,
      bind_assoc', subst_pure, pure_bind', Prod.map, Option.isSome_map] at this ⊢
    exact this
  have h3 := then_local hB (clEmb C N).keep (Emb.keep_law _)
    (j := onCodes W fun ck t xs => up (liveBy (·.2.isSome) ck t xs))
    (j' := onCodes W fun ck t xs => up (liveBy (fun _ => true) ck t xs))
    (n := 3 * (1 + P.nMain + P.blindTries * cp))
    (fun c => by unfold onCodes; split; exacts [qb_upLift (qb_liveBy hC ..), .pure _ _])
    (fun c => by unfold onCodes; split; exacts [qb_upLift (qb_liveBy hC ..), .pure _ _])
    fun c L => onCodes_rel W (fun a b => QCC _ _ _ _ (hon (a.sim _ L)) (hon (b.sim _ L)))
      (WE.refl _).qcc c fun _ _ _ _ => liveBy_qcc hf hC ..
  exact (((h1.trans (RC.model h2)).trans h3) _).1.trans (add_le_add (stop_le W ht hs hB') le_rfl)

end Final
end Sylvanite
