import Sylvanite.Proof.Math.Quantum.PrfClaims
/-!
A second count of hash queries, `Model.Lite`, in which `wLite` leaves out classical calls of the client's proof, with
its cost lemmas for the reduction.
-/
open ENNReal
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding Points
open Sylvanite.Comp hiding pure

section
variable {Q G G' σ α : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {M : Model Q R} {ν : Q → ℕ}
  {n m : ℕ}

/-- Hash queries, the classical ones weighted by `ν`. -/
def Model.Lite (ν : Q → ℕ) (A : M.Adv G RG α) (n : ℕ) : Prop :=
  A.Cost (Sum.elim (Sum.elim M.cost ν) fun _ => 0) n

theorem Model.Hashes.lite {A : M.Adv G RG α} (hν : ∀ q, ν q ≤ 1) (h : Hashes A n) : Lite ν A n :=
  Cost.mono_weight (by rintro ((_ | _) | _) <;> simp [hν]) h

theorem Model.Lite.hon {c : Comp Q R α} (h : c.Cost ν n) : Lite ν (alone (hon c) : M.Adv G RG α) n :=
  Cost.subst (fun _ => Cost.ask _) (Cost.subst (w' := Sum.elim M.cost ν) (fun _ => Cost.ask _) h)

theorem Model.Lite.wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {w} (hk : ∀ q s, Lite ν (k q s) (w q))
    {A : M.Adv G RG α} (h : Lite ν A n) (h' : Calls A w m) (s : σ) : Lite ν (wrap k A s) (n + m) := by
  rw [wrap_eq]
  refine Cost.sim ?_ (Cost.add h h') s
  rintro (q | q) s
  · exact Cost.map ((Cost.ask ..).mono (by cases q <;> simp)) _
  · exact Cost.mono (hk q s) (by simp)

variable {Leak : Type} {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X}
  {cKey cLoad cBlind cEval cFin cVal cReply cAgain cVerdict c : ℕ}

theorem Scheme.slimRest_lite (hν : ∀ q, ν q ≤ 1) (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hP : PublicCosts L E cReply cAgain cVerdict) (hs : ∀ k t l, (X.start k t l).Cost ν c)
    {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN h} (b : SrvBound A qH qK qU qE qF qV qS qN)
    (l : Lite ν A h) (made) : Lite ν (S.slimRest L X E A made) (h + (cAgain * qE + cVerdict * qV +
      (cLoad + c + cReply + cAgain + cFin) * qS + cFin * qN)) := by
  have up : ∀ {β n} {p : Comp Q R β}, p.QBound n → p.Cost ν n := fun h => h.mono_weight hν
  have rq : ∀ i t lens k s, (S.slimRequest X E i t lens k s).Cost ν (cLoad + c + cReply) := fun i t lens k s => by
    refine ((up (hC.validate _ _)).bind (m := c + cReply) ?_).mono (by omega)
    rintro ⟨l, _ | ck⟩
    · exact .pure ..
    refine (hs ..).bind ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩
    exacts [.pure .., (up (hP.reply _)).bind (m := 0) fun _ => .pure ..]
  refine (Lite.wrap (w := wSlim (cLoad + c + cReply) cAgain cFin cVerdict) (fun q s => ?_) l
    ((((b.eval.smul _).add (b.check.smul _)).add (b.session.smul _)).add (b.finish.smul _)) _).map _
  by_cases e : q.wSession = 0
  · simpa only [wSlim, e, mul_zero] using (hashes_slimCall hC hP made q s).lite hν
  cases q <;> simp only [Srv.wSession, not_true] at e <;> simp only [slimCall, wSlim, Srv.wEval, Srv.wCheck,
    Srv.wSession, Srv.wFinish, mul_zero, mul_one, add_zero, zero_add]
  case start =>
    refine .hon (Cost.map ?_ _)
    rcases s.key _ with _ | k
    exacts [.pure .., (rq ..).mono (by omega)]
  rcases s.key _ with _ | k
  · exact .pure ..
  refine (Lite.hon ?_).bind (m := 0) ?_
  · refine ((rq ..).bind (m := cAgain + cFin) ?_).mono (Nat.add_assoc ..).ge
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
    · exact .pure ..
    refine (up (hP.again ..)).bind ?_
    rintro ⟨l, _ | resp⟩
    exacts [.pure .., (up (hC.finish ..)).bind (m := 0) fun _ => .pure ..]
  rintro ⟨⟨l, req, resp, ok⟩, s⟩
  dsimp only; split
  exacts [.pure .., ((hashes_values ..).lite hν).map _]

end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

/-- Zero on the queries of the client's proof. -/
def wLite : TQ C N → ℕ | .inr (.inl (.inr (.inl _))) => 0 | _ => 1

theorem wLite_le (q : TQ C N) : wLite q ≤ 1 := by unfold wLite; split <;> simp

def wSuite : (C.suite N).Q → ℕ | .inr (.inl _) => 0 | .inl (.kid ..) => 3 | _ => 1

theorem lite_lift {α n} {c : (C.suite N).M α} (h : c.Cost wSuite n) :
    ((C.seeding N).lift c).Cost (fun q => wLite (.inr q : TQ C N)) n := by
  refine Cost.subst ?_ h
  rintro ((_ | _ | _ | _ | _ | _) | _ | _) <;> first
    | exact Cost.ask _
    | exact .query' (n := 2) (fun _ => .query' (n := 1) (fun _ => Cost.ask _) le_rfl) le_rfl

theorem lite_cl {α} (c : Comp (C.suite N).cl.Q (C.suite N).cl.R α) : (liftCl c).Cost wSuite 0 :=
  Cost.subst (fun q => Cost.ask (w := wSuite) (R := (C.suite N).R) (.inr (.inl q))) (Cost.zero c)

theorem Setting.lite_start (T : Setting C N) (k t l) : (T.sim.start k t l).Cost wLite 1 := by
  dsimp only [Setting.sim, clientSim]; split
  swap; · exact .pure _ _
  split_ifs
  · exact .pure _ _
  refine Cost.map (Cost.liftR (lite_lift (Cost.bind (n := 1) (m := 0) (Cost.ask _) fun r => ?_))) _
  split
  exacts [lite_cl _, .pure _ _]

theorem lite_hat {M : Reg Bytes} {G RG α} {B : (T.qmodel M).Adv G RG α} {n} (h : Lite wLite B n) :
    Lite wLite (T.hat B) n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart T.β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wLite_le _]
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart T.β).step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wLite_le _]
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

namespace QPrf

theorem local_adv {Q Q₁ Q₂ G α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
    [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁] (S : Local R R₁ R₂)
    {M : Reg Q} {w w₁} (hw : ∀ q, (S.link q).Cost (Sum.elim w₁ fun _ => 0) (w q))
    {A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} {n}
    (h : A.Cost (Sum.elim (weight 1 w) fun _ => 0) n) (L) :
    (S.adv A L).Cost (Sum.elim (weight 1 w₁) fun _ => 0) n := by
  refine (Cost.sim ?_ h L).map _
  rintro (((I | q) | q) | g) L
  · exact Cost.liftL ((Cost.ask _).map _)
  · exact Cost.liftL (.sample _ _ _ fun _ => (Cost.ask _).map _)
  · exact Cost.liftL (cost_keepL _ (hw q) L).liftR
  · exact (Cost.ask _).map _

variable {u : ℕ} {d : (C.suite N).ServerKey} {M : Reg (TQ C N)} {α : Type}
  {A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α}
  {dl cm} {qH qL qE qV : ℕ}

theorem advB_lite {X : QExtractor C N u} (hX : X.Sound (C.suite N).RelCl dl cm) {ks sec}
    (hL : Lite wLite (A₁ (shown ks)) qL) (hE : Calls (A₁ (shown ks)) Srv.wEval qE) :
    (advB T X d A₁ ks sec).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (qL + qE) := by
  have v : Comp.Cost (Sum.elim (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) fun _ => 0)
      (advV T (A₁ (shown ks))) qL :=
    local_adv (toV C N).keep (w := fun q => wLite (.inr q : TQ C N))
      (by rintro ((q | q | q) | q) <;> exact (Cost.ask _).map _)
      (local_adv (lay C N) (w := wLite) (by
        rintro (q | q); exacts [(Cost.ask _).mono (Nat.zero_le _), (Cost.ask _).map _])
        (Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl) hL) _) _
  refine (cost_corruptAll (fun _ => rfl) _).bind' (fun _ => Cost.sim (cost_step hX _ 1 le_rfl _)
    (Cost.subst ?_ (v.add (advV_calls T hE))) _) (Nat.zero_add _).le
  rintro (((I | q) | (q | q)) | q)
  iterate 4 exact Cost.ask (R := SumR OpR (VR C N u _)) _
  refine ((cost_transC T _ _ _ _ _ Srv.wEval ?_ ?_ ?_ q).mono (by simp)).liftR <;>
    (intros; simp [weight, wOut, Srv.wEval])

variable {X : QExtractor C N (u + 1)} {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z}
  {rs : P.MatA → PMF (C.suite N).H.RA} {K cc cv : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (hL : ∀ m, Lite wLite (A₁ m) qL) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE) (hV : ∀ m, Calls (A₁ m) Srv.wValue qV)
include h hX hL hE hV

omit h [Nonempty (Fin (C.suite N).P.m)] in
theorem family_lite {ε₁ εT} (hS : (C.suite N).H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ P.f → Nat.Coprime e P.l) (two m) [NeZero m] (hm : qE ≤ m) (ks i) :
    (family T d X A₁ two m ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (qL + qE) ∧
    ∀ H, Pr ((PMF.uniformOfFintype ((C.suite N).SymQ → P.Mu)).bind fun G =>
      evalAt ((family T d X A₁ two m ks i).with fun q => (G q : P.F)) H) (· = true) ≤
      guessErr (C.suite N) εT two m (qL + qE) qE qV := by
  have hB := advB_lite (T := T) (d := d) (sec := secs (u + 1) ks) (ks := ks) hX (hL _) (hE _)
  refine ⟨(expOf_cost (wired_hash (keysOf (sks (u + 1) d ks)) (i := i) hB) two m).mono (by simp), fun H => ?_⟩
  have b : Suite.QPrf.Bounded (advB T X d A₁ ks (secs (u + 1) ks)) (qL + qE) qE qV := ⟨hB,
    advB_calls T hX (fun _ => rfl) (by intros; exact Nat.zero_le _) (by intros; exact le_rfl) (hE _),
    advB_calls T hX (fun _ => rfl) (by intros; exact le_rfl) (by intros; exact Nat.zero_le _) (hV _)⟩
  rw [pr_bind_ex]
  refine le_of_eq_of_le (ex_congr _ fun G _ => EProg.evalAt_alg _ _ H _) ?_
  unfold expOf guessErr
  cases two
  · exact exp1_le _ H _ hl hS b m fun _ => test1_eval
  · exact exp2_le' _ H _ _ hl hS b m hm test2_eval

end QPrf

end Sylvanite.Final
