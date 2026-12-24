import Sylvanite.Proof.Math.Quantum.CalmProve
import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
/-! Extraction for slim adversaries when honest provers' searches for a nonce are counted apart. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding Function
open Sylvanite.Comp hiding pure

section
variable {Q G G' σ α β : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {M : Model Q R}
  {ν : ∀ q, R q → ℕ} {n m : ℕ}

def Model.wOwing (ν : ∀ q, R q → ℕ) : ∀ x : (M.E ⊕ Q) ⊕ G, SumR (SumR M.RE R) RG x → ℕ
  | .inl (.inl e), _ => M.cost e
  | .inl (.inr q), r => ν q r
  | .inr _, _ => 0

def Model.wProg (ν : ∀ q, R q → ℕ) : ∀ x : M.E ⊕ Q, SumR M.RE R x → ℕ
  | .inl e, _ => M.cost e
  | .inr q, r => ν q r

/-- Hash queries, the classical ones weighted by `ν` of their answers. -/
def Model.Owing (ν : ∀ q, R q → ℕ) (A : M.Adv G RG α) (n : ℕ) : Prop := Owes (wOwing ν) A n

theorem Model.Hashes.owing {A : M.Adv G RG α} (hν : ∀ q r, ν q r ≤ 1) (h : Hashes A n) :
    Owing ν A n := Cost.owes h (by rintro ((_ | _) | _) _ <;> simp [wOwing, hν])

theorem Model.Owing.hon {c : Comp Q R α} (h : Owes ν c n) :
    Owing ν (alone (hon c) : M.Adv G RG α) n :=
  Owes.subst (w := wProg ν) (by rintro (_ | _) _ <;> exact fun _ => le_rfl)
    (Owes.subst (w' := wProg ν) (by intro _ _ _; exact le_rfl) h)

theorem Model.Owing.wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {w}
    (hk : ∀ q s, Owing ν (k q s) (w q)) {A : M.Adv G RG α} (h : Owing ν A n) (h' : Calls A w m)
    (s : σ) : Owing ν (wrap k A s) (n + m) := by
  rw [wrap_eq]
  refine Owes.sim ?_ (Owes.add_cost h h') s
  rintro ((q | q) | q) s t
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl
  · exact (hk q s t).mono le_rfl fun _ => by simp [wOwing]

variable {Leak : Type} {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {p v : ℕ}

/-- Only the simulated request and the repeated verification weigh anything. -/
structure Scheme.Stills (L : S.Last) (E : S.Echo X) (ν : ∀ q, R q → ℕ) (p v : ℕ) : Prop where
  validate : ∀ pk r, Owes ν (S.validate pk r) 0
  start : ∀ k t l, Owes ν (X.start k t l) p
  finish : ∀ st r, Owes ν (X.finish st r) 0
  reply : ∀ st, Owes ν (E.reply st) 0
  again : ∀ pk t r y, Owes ν (E.again pk t r y) v
  verdict : ∀ r t a b c, Owes ν (L.verdict r t a b c) 0

theorem Scheme.slimRest_owing (h : Stills L E ν p v) {A : M.Adv Srv (Srv.Ans Leak) α} {qE qS}
    (hE : Calls A Srv.wEval qE) (hS : Calls A Srv.wSession qS) (l : Owing ν A n) (made) :
    Owing ν (S.slimRest L X E A made) (n + (v * qE + (p + v) * qS)) := by
  have rq : ∀ i t lens k s, Owes ν (S.slimRequest X E i t lens k s) p := fun i t lens k s => by
    refine ((h.validate _ _).bind (m := p + 0) ?_).mono (by omega)
    rintro ⟨l, _ | ck⟩
    · exact .pure _
    refine (h.start _ _ _).bind ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩
    exacts [.pure _, (h.reply _).bind (m := 0) fun _ => .pure _]
  have c : ∀ q k, Owing ν (srv q : M.Adv Srv (Srv.Ans Leak) _) k := fun _ _ _ _ => Nat.le_add_right ..
  have vs : ∀ i t xs, Owing ν (values i t xs : M.Adv Srv (Srv.Ans Leak) _) 0 := fun i t xs => by
    induction xs with
    | nil => exact Owes.pure _
    | cons x xs ih => exact Owes.bind (m := 0) (c _ 0) fun _ => ih.map _
  refine Owes.map (Owing.wrap (w := fun q => v * q.wEval + (p + v) * q.wSession) (fun q s => ?_) l
    ((hE.smul _).add (hS.smul _)) _) _
  cases q <;> simp only [slimCall, Srv.wEval, Srv.wSession, mul_zero, mul_one, add_zero, zero_add]
  case key => exact Owes.pure _
  case corrupt => split; exacts [(c _ _).map _, Owes.pure _]
  case start =>
    refine .hon (Owes.map ?_ _)
    rcases s.key _ with _ | k
    exacts [.pure _, (rq _ _ _ _ _).mono (by omega)]
  case finish =>
    refine .hon ?_
    unfold slimFinish; split
    exacts [(h.finish _ _).map _, .pure _]
  all_goals rcases s.key _ with _ | k
  any_goals exact Owes.pure _
  · exact (c _ _).map _
  · dsimp only [Option.elim]; split
    exacts [Owes.map (Owing.hon (h.again _ _ _ _)) _, (c _ _).map _]
  · exact (c _ _).map _
  · exact Owes.bind (n := 0) (m := 0) (c _ _) fun _ => Owes.map (Owing.hon (h.verdict _ _ _ _ _)) _
  refine Owes.bind (m := 0) (Owing.hon ?_) ?_
  · refine ((rq _ _ _ _ _).bind (m := v + 0) ?_)
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
    · exact .pure _
    refine (h.again _ _ _ _).bind ?_
    rintro ⟨l, _ | resp⟩
    exacts [.pure _, (h.finish _ _).bind (m := 0) fun _ => .pure _]
  rintro ⟨⟨l, req, resp, ok⟩, s⟩
  dsimp only; split
  exacts [.pure _, (vs _ _ _).map _]
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {α : Type}
  (c : ∀ q, (C.suite N).cl.R q → ℕ)

def clS : ∀ q : (C.suite N).Q, (C.suite N).R q → ℕ | .inr (.inl q), r => c q r | _, _ => 0
def clZ' : ∀ q : (C.seeding N).Q, (C.seeding N).R q → ℕ | .inl q, r => clS c q r | _, _ => 0
/-- `c` on the client's proof and `σ` on strings. -/
def clT (σ : Bytes → ℕ := fun _ => 1) : ∀ q : TQ C N, TR C N q → ℕ
  | .inr q, r => clZ' c q r
  | .inl b, _ => σ b

variable {c} {p v n : ℕ} {σ : Bytes → ℕ}

theorem clT_le (h : ∀ q r, c q r ≤ 1) (hσ : ∀ b, σ b ≤ 1 := by exact fun _ => le_rfl) :
    ∀ q r, clT c σ q r ≤ 1 := by
  rintro (_ | (_ | _ | _) | _) _ <;> first | exact h _ _ | exact hσ _ | simp [clT, clZ', clS]

variable (T c σ) in
/-- A string weighs at least as much as the query that it stands for. -/
def Outweighs : Prop := ∀ x r, clZ' c x.1 r ≤ σ (T.β.enc x)

theorem covers_one (h : ∀ q r, c q r ≤ 1) : Outweighs T c fun _ => 1 := fun x r => clT_le h (fun _ => le_rfl) (.inr x.1) r

theorem pays_lift {x : (C.suite N).M α} (h : Owes (clS c) x n) :
    Owes (clZ' c) ((C.seeding N).lift x) n := by
  refine Owes.subst ?_ h
  rintro ((_ | _ | _ | _ | _ | _) | _ | _) t <;> first | exact fun _ => le_rfl | exact fun _ _ _ => le_rfl

theorem pays_up {x : (C.seeding N).M α} (h : Owes (clZ' c) x n) :
    Owes (clT c σ) (liftR x : Comp (TQ C N) (TR C N) α) n := Owes.subst (fun _ _ _ => le_rfl) h

theorem pays_cl {x : Comp _ (C.suite N).cl.R α} (h : Owes c x n) : Owes (clS c) (liftCl x) n :=
  Owes.subst (fun _ _ _ => le_rfl) h

theorem pays_hash (q : (C.suite N).HQ) : Owes (clS c) (hash q) 0 := fun _ _ => le_rfl

theorem pays_validate (W : (C.suite N).Codec) (b) : Owes (clZ' c) ((C.seeding N).wValidate W b) 0 := by
  unfold wValidate; split
  swap; · exact .pure _
  refine pays_lift ((pays_hash _).bind (m := 0) fun r => ?_)
  split
  swap; · exact .pure _
  refine Owes.bind (n := 0) (m := 0) (Owes.subst (w := fun _ _ => 0) (fun _ _ _ => le_rfl)
    ((Cost.zero _).owes fun _ _ => le_rfl)) fun b => ?_
  split_ifs
  exacts [(pays_hash _).bind (m := 0) fun _ => .pure _, .pure _]

theorem pays_retryN {Q R α} {w} {x : Comp Q R (Option α)} (h : Owes w x p) (k) :
    Owes w (retryN x k) (k * p) := by
  induction k with
  | zero => exact .pure _
  | succ k ih =>
    refine (h.bind (m := k * p) ?_).mono (by rw [Nat.succ_mul]; omega)
    rintro (_ | _); exacts [ih.map _, .pure _]

variable (h : (C.suite N).cl.Spare c p v)
include h

theorem Setting.stills : Stills (S := T.sch) T.lst (echo T.W T.Good) (clT c σ) (P.blindTries * p) v where
  validate _ _ := (pays_up ((pays_validate _ _).map _)).map _
  start k t l := by
    dsimp only [Setting.sim, clientSim]; split
    swap; · exact .pure _
    split_ifs
    · exact .pure _
    refine (pays_up (pays_lift (((pays_hash _).bind fun r => ?_).mono (zero_add _).le))).map _
    split
    swap; · exact .pure _
    refine pays_cl (pays_retryN ?_ _)
    intro t o
    rcases o with _ | o
    · exact Nat.le_add_right ..
    refine (h.prove _ _ _ _).bind (m := 0) (fun π => ?_) t
    split
    swap; · exact .pure _
    split_ifs <;> exact .pure _
  finish st r := by
    rcases st with _ | ⟨kid, t, ct, z⟩
    · exact .pure _
    dsimp only [Setting.sim, clientSim]; split
    · exact .pure _
    refine (pays_up (pays_lift ?_)).map _
    unfold simAccept; split_ifs
    exacts [.pure _, .pure _, fun _ _ _ => le_rfl]
  reply st := by
    refine pays_up ?_
    rcases st with _ | ⟨kid, t, ct, z⟩
    · exact .pure _
    refine (pays_lift ?_).map _
    unfold respond; dsimp only; split_ifs
    exacts [.pure _, fun _ _ => le_rfl]
  again pk t r y := by
    refine (pays_up ?_).map _
    unfold again; split
    swap; · exact .pure _
    refine ((pays_validate _ _).bind fun o => ?_).mono (zero_add _).le
    split
    swap; · exact .pure _
    refine pays_lift (((pays_hash _).bind fun r => ?_).mono (zero_add _).le)
    split
    exacts [(pays_cl (h.verify _ _ _)).map _, .pure _]
  verdict _ _ _ _ _ := .pure _

open Classical in
theorem owing_hat {M : Reg Bytes} {G RG} {B : (T.qmodel M).Adv G RG α} (hσ : Outweighs T c σ)
    (hB : Owing (clT c σ) B n) : Owing (clT c) (T.hat B) n := by
  refine (Owes.sim ?_ hB _).map _
  let w : TQ C N → ℕ := fun q => if ∀ r, clT c (fun _ => 1) q r = 0 then 0 else 1
  have hw : ∀ q r, clT c (fun _ => 1) q r ≤ w q := fun q r => by
    simp only [w]; split_ifs with z
    exacts [(z r).le, clT_le h.le (fun _ => le_rfl) q r]
  rintro (((I | q) | b | q) | g) L t
  · exact fun _ => le_rfl
  · exact fun _ _ => le_rfl
  · refine (Cost.owed (v := Sum.elim (weight 1 w) fun _ => 0) (n := σ b) (Cost.liftL (Cost.liftR
      (cost_keepL (w := Sum.elim w fun _ => 0) _ ?_ L))) (by
        rintro (((_ | _) | q) | _) r; exacts [le_rfl, le_rfl, hw q r, le_rfl]) t)
    refine Cost.subst (w := Sum.elim (fun q => w (.inr q)) fun _ => 0)
      (by rintro (x | y) <;> exact Cost.ask _) ?_
    dsimp only [Bridge.toLocal]
    cases e : T.β.dec b with
    | none => exact (Cost.ask _).mono (Nat.zero_le _)
    | some x =>
      obtain rfl := (Function.partialInv_of_injective T.β.enc_inj x b).1 e
      refine Cost.bind' (m := 0) (Cost.ask _) (fun _ => (Cost.ask _).map _) ?_
      simp only [w, Sum.elim_inl, add_zero]; split_ifs with z
      · exact Nat.zero_le _
      · obtain ⟨r, hr⟩ := not_forall.1 z
        exact (Nat.one_le_iff_ne_zero.2 hr).trans (hσ x r)
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

/-- The count after slimming. -/
theorem Setting.rest_owing {M : Reg Bytes} {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} {qE qS}
    (hE : Calls B Srv.wEval qE) (hS : Calls B Srv.wSession qS) (hB : Owing (clT c) B n) (m) :
    Owing (clT c) (Setting.rest B m) (n + (v * qE + (P.blindTries * p + v) * qS)) :=
  slimRest_owing (Setting.stills h) (viaAdv_calls _ _ hE) (viaAdv_calls _ _ hS) (owing_hat h (covers_one h.le) hB) m

namespace QPrf
omit h

theorem local_owing {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    {RG : G → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₂]
    [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁] [∀ q, Fintype (R₁ q)]
    [∀ q, Nonempty (R₁ q)] (S : Local R R₁ R₂) {M : Reg Q} {w w₁}
    (hw : ∀ q L t, Owed w₁ (S.cl q L) t fun o => t + w q o.1) {A : (qrom R M).Adv G RG α}
    (h : Owing w A n) (L) : Owing (M := qrom R₁ (S.reg M)) w₁ (S.adv A L) n := by
  refine (Owes.sim ?_ h L).map _
  rintro (((I | q) | q) | g) L t
  · exact fun _ => le_rfl
  · exact fun _ _ => le_rfl
  · refine Owed.subst (w := wProg (M := qrom R₁ (S.reg M)) w₁) ?_
      (Owed.subst (w' := wProg (M := qrom R₁ (S.reg M)) w₁) (by intro _ _ _; exact le_rfl) (hw q L t))
    rintro (_ | _) _ <;> exact fun _ => le_rfl
  · exact fun _ => le_rfl

variable {M : Reg (TQ C N)} {u : ℕ}

def clV (c : ∀ q, (C.suite N).cl.R q → ℕ) : ∀ q : QV C N, RV C N q → ℕ
  | .inl q, r => c q r
  | _, _ => 0

theorem advV_owing {A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α} (h : Owing (clT c) A n) :
    Owing (clV c) (advV T A) n :=
  local_owing (toV C N).keep (w := clZ' c)
    (by rintro ((q | q | q) | q) L t <;> exact fun _ => le_rfl)
    (local_owing (lay C N) (by
      rintro (q | q) L t; exacts [fun _ => Nat.le_add_right .., fun _ => le_rfl]) h _) _

variable {d : (C.suite N).ServerKey}

theorem trans_owing (hc : ∀ q r, c q r ≤ 1) (at' pub sec acc) {M : Reg (QV C N)}
    {A : (qrom (RV C N) M).Adv Srv (Srv.Ans ℕ) α} {qE} (h : Owing (clV c) A n)
    (hE : Calls A Srv.wEval qE) {w : ∀ x : Op (RV C N) M ⊕ VQ C N u, SumR OpR (VR C N u Bool) x → ℕ}
    {a b : ℕ} (h₀ : ∀ I r, w (.inl (.act I)) r = 0) (h₁ : ∀ q r, w (.inl (.query q)) r ≤ a)
    (h₂ : ∀ q r, w (.inr (.inl q)) r ≤ a * clV c q r) (h₃ : ∀ y r, w (.inr (.inr (.inl y))) r ≤ b)
    (h₄ : ∀ y r, w (.inr (.inr (.inr y))) r = 0) :
    Owes w (Comp.subst (trans T at' pub sec acc) A) (a * n + b * qE) := by
  refine Owes.subst ?_ (Owes.add_cost (Owes.smul a h) (hE.smul b))
  rintro (((I | q) | q) | q) t
  · exact fun r => Nat.add_le_add_left ((h₀ I r).le.trans (Nat.zero_le _)) t
  · exact fun r => Nat.add_le_add_left ((h₁ q r).trans (by simp [wOwing, qrom, Model.extend])) t
  · exact fun r => Nat.add_le_add_left ((h₂ q r).trans (Nat.le_add_right ..)) t
  · refine ((cost_transC T at' pub sec acc (fun | .inr (.inl _) => b | .inl (.inl _) => a | _ => 0)
      (fun q => b * q.wEval) ?_ ?_ ?_ q).liftR.owed (w := w) (v := weight a _) ?_ t).mono le_rfl
        fun _ => Nat.add_le_add_left (Nat.le_add_left ..) t
    any_goals (intros; simp [Srv.wEval]; done)
    rintro ((I | q) | (q | q) | y | y) r
    exacts [(h₀ I r).le, h₁ q r, (h₂ _ r).trans ((Nat.mul_le_mul_left a (hc q r)).trans (mul_one a).le),
      h₂ _ r, h₃ y r, (h₄ y r).le]

open Classical in
/-- From the real game to extracted requests, with `w` reads of challenges and `j` query streams that pass the test. -/
theorem real_le_extracted_calm {X : QExtractor C N u} {dl₀ cm₀ dl cm} {wm : (C.suite N).cl.Q → ℕ}
    {ps : ∀ q, (C.suite N).cl.R q → ℕ} {cc : ℕ} (hX : X.Sound (C.suite N).RelCl dl₀ cm₀)
    (hC : X.Calm wm ps cc dl cm) (h₁ : ∀ q, wm q ≤ 1) (h₂ : ∀ q r, ps q r ≤ 1) {A₁ : Rest M α}
    {qH qE qV w j : ℕ} (hA : Slimmed A₁ qH qE qV) (hw : ∀ m, Owing (clT fun q _ => wm q) (A₁ m) w)
    (hj : ∀ m, Owing (clT ps) (A₁ m) j) (E : α → Prop) :
    rt (Pr ((typ T).fresh.real (newKeys u >>= A₁)) E) ≤
      rt (Ex (phase T u) fun o => if Distinct u o.1 then
        Pr (realLaw (sks u d o.1) (advB T X d A₁ o.1 (secs u o.1)) o.2)
          (fun r => X.ok r.2 ∧ E r.1) else 0) + (dl (4 * w + cc * qE) (j + qE) qH qE + cm qH qE) +
      rt (Pr (phase T u) fun o => ¬ Distinct u o.1) := by
  have hE : ∀ m, Calls (advV T (A₁ m)) Srv.wEval qE := fun m =>
    (toV C N).keep.calls ((lay C N).calls (hA.eval m) _) _
  let W : _ → ℝ≥0∞ := fun o : List (Made C N) × Log (Q₂ C N) (R₂ C N) => if Distinct u o.1 then
    Pr ((whole T (u := u) d A₁ o.1).run (prodH (C.suite N).cl.ro (ro (unif (R₂ C N)))) ([], o.2))
      (fun r => E r.1.1) else 0
  have h1 : Pr ((typ T).fresh.real (newKeys u >>= A₁)) E ≤
      Ex (phase T u) W + Pr (phase T u) fun o => ¬ Distinct u o.1 := by
    refine (real_le_whole T d A₁ hA.slim E).trans ?_
    rw [pr_eq_ex (phase T u), ← ex_add]
    refine ex_mono _ fun o _ => ?_
    by_cases hd : Distinct u o.1
    · simp [W, hd]
    · simpa [W, hd] using Privacy.Pr_le_one _ _
  refine ((rt_mono h1).trans (rt_add_le _ _)).trans (add_le_add ?_ le_rfl)
  generalize e : dl _ _ qH qE = x
  rw [← rt_of_sq (x + cm qH qE), ← ex_const (phase T u) (_ ^ 2)]
  refine rt_Ex_le _ fun o _ => ?_
  rw [rt_of_sq]
  simp only [W]
  split_ifs with hd
  swap; · exact le_self_add
  refine (hC _ _ _ (4 * w + cc * qE) (j + qE) qH qE ?_ ?_ ?_ ?_ (decSrv (sks u d o.1)) () o.2
    (fun r : α × Unit => E r.1)).trans ?_
  · refine Owes.cost ?_ (trans_owing (fun q _ => h₁ q) _ _ _ _ (advV_owing (hw _))
      (hE _) (fun _ _ => rfl) (fun _ _ => le_rfl) ?_ (fun _ _ => le_rfl)
      fun _ _ => rfl)
    · rintro ((I | _) | q | _ | (_ | _ | _))
      exacts [⟨(I.born (regV T M).init).support_nonempty.some.1⟩, ⟨()⟩, by cases q <;> infer_instance,
        ⟨true⟩, ⟨none⟩, ⟨none⟩, ⟨()⟩]
    · rintro (q | q) r
      exacts [Nat.le_mul_of_pos_left _ (by norm_num), le_rfl]
  · refine (trans_owing h₂ _ _ _ _ (advV_owing (hj _)) (hE _) (a := 1) (b := 1)
      (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) ?_ (fun _ _ => le_rfl) fun _ _ => rfl).mono (by omega)
    rintro (q | q) r
    exacts [(one_mul _).ge, le_rfl]
  · refine cost_trans T _ _ _ _ (b := 1) (cost_transC T _ _ _ _ _ (fun _ => 0) ?_ ?_ ?_) ?_
      (advV_hashes T (hA.hash _))
    any_goals (intros; exact le_rfl)
    rintro (q | q) <;> simp [ProofSys.wH]
  · refine cost_trans T _ _ _ _ (b := 0) (cost_transC T _ _ _ _ _ Srv.wEval ?_ ?_ ?_) ?_
      (advV_calls T (hA.eval _))
    all_goals (intros; exact le_rfl)
  rw [← add_assoc, e]
  refine add_le_add ((rt_add_le _ _).trans (add_le_add (rt_mono ?_) (rt_of_sq _).le)) le_rfl
  have h := out_congr_eval (L := o.2) (L' := o.2) fun H => (eval_map ..).trans
    (eval_extracted T (pos u o.1) (secs u o.1) (sks u d o.1) (o.2.overlay H) hX (sks_inj hd d)
      (advV T (A₁ (shown o.1))) (failed u o.1))
  refine le_of_eq_of_le ?_ (congrArg (Pr · fun r => X.ok r.2 ∧ E r.1) h).le
  simp only [Sylvanite.out, run_map, Privacy.Pr_map]

end QPrf

omit h in
/-- The amplitude of a failed extraction, when `H ≤ 4 s` and `j (q + e) ≤ s²`. -/
theorem dlCalm_le {cc cv H j q e s n : ℕ} (hcc : cc ≤ 32) (hcv : cv ≤ 512) (hH : H ≤ 4 * s)
    (hj : j * (q + e) ≤ s ^ 2) (hH' : H ≤ 4 * n) (hj' : j ≤ n) (hn : q + 2 ^ 9 * (e + 1) ≤ n) :
    Nizk.dlCalm Digest Digest (2 ^ num(level))⁻¹ cc cv H j q e ≤ 8 * s / 2 ^ num(level / 2) + n * rt n / 2 ^ num(digestBits / 2 - 5) := by
  have c (a b : ℕ) (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have z : 3 * q + (cc + cv) * e ≤ 3 * n := by nlinarith
  have z' : 2 * q + cv * e ≤ 2 * n := by nlinarith
  have a : rt (2 * Nizk.mC Digest (2 ^ num(level))⁻¹ (3 * q + (cc + cv) * e)) ≤
      3 / 2 * (2 ^ num(level / 2))⁻¹ + rt n * (3 * (2 ^ num(digestBits / 2))⁻¹) := by
    rw [Nizk.mC, Nizk.ClientCfg.card_digest, mul_add]
    refine (rt_add_le _ _).trans (add_le_add (rt_le_of_le_sq ?_) (rt_le_of_le_sq ?_))
    · rw [mul_pow, ← ENNReal.inv_pow (n := 2), ← pow_mul]; gcongr
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
    · grw [c _ _ z, mul_pow, mul_pow, rt_sq, ← ENNReal.inv_pow (n := 2), ← pow_mul, div_eq_mul_inv]
      push_cast
      calc _ = n * (6 * (2 ^ num(digestBits) : ℝ≥0∞)⁻¹) := by ring
        _ ≤ _ := by gcongr; norm_num
  have b : rt (2 * Nizk.mH Digest (3 * q + (cc + cv) * e)) ≤ rt n * (5 * (2 ^ num(digestBits / 2))⁻¹) := by
    rw [Nizk.mH, Nizk.ClientCfg.card_digest]
    refine rt_le_of_le_sq ?_
    grw [c _ (10 * n) (by omega), mul_pow, mul_pow, rt_sq, ← ENNReal.inv_pow (n := 2), ← pow_mul,
      div_eq_mul_inv]
    push_cast
    calc _ = n * (20 * (2 ^ num(digestBits) : ℝ≥0∞)⁻¹) := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [Nizk.dlCalm, Nizk.dlAt, ← mul_assoc (j : ℝ≥0∞), ← Nat.cast_mul, rt_mul (_ : ℕ)]
  have d : rt ((j * (q + e) : ℕ) : ℝ≥0∞) ≤ s := rt_le_of_le_sq (by exact_mod_cast hj)
  have d' : rt ((j * (q + e) : ℕ) : ℝ≥0∞) ≤ n := rt_le_of_le_sq (by
    exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul hj' (by omega) : j * (q + e) ≤ n ^ 2))
  have e1 : (5 : ℝ≥0∞) * (3 / 2) ≤ 8 := by
    rw [← mul_div_assoc]; exact ENNReal.div_le_of_le_mul (by norm_num)
  grw [a, b, mul_add, mul_add, c _ _ z', div_eq_mul_inv _ (2 ^ num(level / 2)), div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 5)), ← e1,
    ← two_pow_inv_le (a := num(digestBits / 2)) (b := num(digestBits / 2 - 5)) 25 5 (by norm_num) rfl]
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul' (c _ _ hH) le_rfl)
    (mul_le_mul' (c _ _ hH') le_rfl)) le_rfl)
    (add_le_add (mul_le_mul' d le_rfl) (mul_le_mul' d' le_rfl))).trans (le_of_eq ?_)
  push_cast; ring

end Sylvanite.Final
