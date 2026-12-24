import Sylvanite.Spec.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Quantum.PrfOuterSim
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Final.Slim
import Sylvanite.Proof.Math.Final.LawsLast
import Sylvanite.Proof.Math.Final.LawsCost
/-!
Lemmas for the outer steps of POPRF in the QROM: translations `liftT` of adversaries and public programs of weight
zero (`FreePublic`). Also the slim form `slimHat` and the statement `SlimCore` for slim adversaries.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge
open Quantum hiding hon
open Sylvanite.Comp hiding pure

section Pre
variable {Q : Type} {R : Q → Type} {Leak τ σ α : Type} {M M₁ : Model Q R} {G G' : Type}
  {RG : G → Type} {RG' : G' → Type} {f : ∀ x : M.E ⊕ Q, τ → M₁.Prog (SumR M.RE R x × τ)}

theorem liftT_alone (c : M.Prog α) (t) :
    (alone c : M.Adv G RG α).sim (liftT f) t = alone (c.sim f t) := by
  simp only [alone, sim_subst, subst_sim, sim_ask]; rfl

theorem liftT_call (g : G) (t) :
    (call g : M.Adv G RG _).sim (liftT f) t = (·, t) <$> (call g : M₁.Adv G RG _) := sim_ask ..

theorem liftT_wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {k' : ∀ q, σ → M₁.Adv G' RG' (RG q × σ)}
    (h : ∀ q s t, (k q s).sim (liftT f) t = (·, t) <$> k' q s) (A : M.Adv G RG α) (s t) :
    (wrap k A s).sim (liftT f) t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> wrap k' (A.sim (liftT f) t) s := by
  induction A generalizing s t with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b s t)
  | query x c ih =>
    rw [← ask_bind, wrap_bind, sim_bind, sim_bind, wrap_bind, _root_.map_bind]
    simp only [ih]
    rcases x with x | g
    · erw [wrap_alone k (ask x), sim_map, liftT_alone, sim_ask, sim_ask, wrap_alone k' (f x t)]
      simp only [bind_map_left]
    · erw [wrap_call, h, sim_ask, wrap_map, wrap_call]
      simp only [bind_map_left]

variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {w : Q → ℕ}

/-- The public programs have weight zero. -/
structure Scheme.FreePublic (L : S.Last) (E : S.Echo X) (w : Q → ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  start : ∀ k t l, (X.start k t l).Cost w 0
  finish : ∀ st r, (X.finish st r).Cost w 0
  reply : ∀ st, (E.reply st).Cost w 0
  again : ∀ pk t r r', (E.again pk t r r').Cost w 0
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost w 0

theorem Scheme.FreePublic.request (h : FreePublic L E w) (i t lens k s) :
    (S.slimRequest X E i t lens k s).Cost w 0 := by
  refine (h.validate ..).bind0 ?_
  rintro ⟨_, _ | ck⟩
  · exact .pure ..
  refine (h.start ..).bind0 ?_
  rintro ⟨_, _ | ⟨req, st⟩⟩
  exacts [.pure .., (h.reply _).bind0 fun _ => .pure ..]

theorem Scheme.FreePublic.session (h : FreePublic L E w) (i t lens k s) :
    (S.slimSession X E i t lens k s).Cost w 0 := by
  refine (h.request ..).bind0 ?_
  rintro ⟨⟨_, _ | ⟨req, st, resp⟩⟩, s⟩
  · exact .pure ..
  refine (h.again ..).bind0 ?_
  rintro ⟨_, _ | r⟩
  exacts [.pure .., (h.finish ..).bind0 fun _ => .pure ..]

theorem liftT_slim (h : FreePublic L E w)
    (hf : ∀ {β} (c : Comp Q R β), c.Cost w 0 → ∀ t, (hon c : M.Prog β).sim f t = (·, t) <$> hon c)
    (u) (A : M.Adv Srv (Srv.Ans Leak) α) (t) :
    Prod.fst <$> (S.slim L X E u A).sim (liftT f) t =
      S.slim L X E u (Prod.fst <$> A.sim (liftT f) t) := by
  have hon' : ∀ {β} {c : Comp Q R β}, c.Cost w 0 → ∀ t,
      (alone (hon c) : M.Adv Srv (Srv.Ans Leak) β).sim (liftT f) t = (·, t) <$> alone (hon c) :=
    fun hc t => by rw [liftT_alone, hf _ hc, alone_map]
  have sv : ∀ q t, (srv q : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t = (·, t) <$> srv q :=
    liftT_call
  have vals : ∀ i tg xs t, (values i tg xs : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t =
      (·, t) <$> values i tg xs := fun i tg xs t => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [values, sim_bind, sv, bind_map_left, sim_map, ih, _root_.map_bind,
        Functor.map_map]
  have keys : ∀ u t, (newKeys u : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t =
      (·, t) <$> newKeys u := fun u t => by
    induction u with
    | zero => rfl
    | succ u ih => simp only [newKeys, sim_bind, sv, bind_map_left, sim_map, ih, _root_.map_bind,
        Functor.map_map]
  have step : ∀ made q s t, (S.slimCall (M := M) L X E made q s).sim (liftT f) t =
      (·, t) <$> S.slimCall (M := M₁) L X E made q s := fun made q s t => by
    cases q <;> simp only [slimCall]
    case key => rfl
    case corrupt => split; exacts [by simp only [sim_map, sv, Functor.map_map], rfl]
    case start i tg xs =>
      refine hon' (Cost.map ?_ _) _
      cases s.key i; exacts [.pure .., h.request ..]
    case finish j r =>
      refine hon' ?_ _
      unfold slimFinish; split; exacts [(h.finish ..).map _, .pure ..]
    all_goals rcases s.key _ with _ | k <;> try rfl
    case eval.some i tg req =>
      dsimp only [Option.elim]
      rcases s.replies.lookup _ with _ | r <;>
        simp only [sim_map, sv, hon' (h.again ..), Functor.map_map]
    case check.some =>
      simp only [Option.elim, sim_bind, sim_map, sv, hon' (h.verdict ..), Functor.map_map,
        bind_map_left, _root_.map_bind]
    case session.some =>
      simp only [Option.elim, sim_bind, hon' (h.session ..), bind_map_left, _root_.map_bind]
      congr 1; funext ⟨⟨l, req, resp, ok⟩, s⟩
      dsimp only; split
      exacts [rfl, by simp only [sim_map, vals, Functor.map_map]]
  simp only [slim, sim_bind, keys, bind_map_left, _root_.map_bind]
  congr 1; funext made
  simp only [slimRest, sim_map, liftT_wrap (step made), Functor.map_map, wrap_map]

theorem Ends.alone_hon {β P} {c : Comp Q R β} (h : c.Ends P) :
    (alone (hon c) : M.Adv G RG β).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

/-- If a session on a wrong number of inputs asks for no value, the slim rest of an adversary with `qF` value, `qV`
check and `qS` session calls makes at most `qF + qV + S.nOut * qS` value calls. -/
theorem slimRest_value' (h : ∀ ck t lens, lens.length ≠ S.nOut → (X.start ck t lens).Ends (·.2 = none))
    {A : M.Adv Srv (Srv.Ans Leak) α} {qF qV qS} (hF : Calls A Srv.wValue qF)
    (hV : Calls A Srv.wCheck qV) (hS : Calls A Srv.wSession qS) (made) :
    Calls (S.slimRest L X E A made) Srv.wValue (qF + qV + S.nOut * qS) := by
  refine (Calls.wrap (fun q s => ?_) ((hF.add hV).add (hS.smul S.nOut)) _).map _
  cases q with
  | session i t xs shown =>
    simp only [slimCall]
    rcases s.key i with _ | k
    · exact .pure ..
    have e : (S.slimSession X E i t (xs.map List.length) k s).Ends
        fun o => o.1.2.2.2 = true → xs.length = S.nOut := by
      by_cases hx : xs.length = S.nOut
      · exact (Ends.triv _).mono fun _ _ _ => hx
      refine Ends.bind (P := fun o => o.1.2 = none) (Ends.bind' _ ?_) ?_
      · rintro ⟨_, _ | ck⟩
        · exact .pure _ rfl
        refine (h ck t _ (by simpa using hx)).bind ?_
        rintro ⟨_, _⟩ rfl; exact .pure _ rfl
      · rintro ⟨⟨_, _⟩, _⟩ rfl; exact .pure _ (by simp)
    refine (Cost.bind_ends (m := S.nOut) (Calls.alone _ Srv.wValue) (Ends.alone_hon e) ?_).mono
      (by simp [Srv.wSession])
    rintro ⟨⟨l, req, resp, ok⟩, s⟩ ho
    dsimp only; split
    · exact .pure ..
    · exact ((calls_values _ (a := 1) (fun _ _ _ => le_rfl) ..).map _).mono
        (by simp_all)
  | _ =>
    exact (calls_slimCall Srv.wValue (fun q => q.wValue + q.wCheck + q.wInputs) (a := 1)
      (fun _ _ _ => le_rfl) (fun _ _ => by omega) (fun _ => by omega) made _ s).mono
      (by simp [Srv.wInputs])

end Pre

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}
  {α : Type}
namespace Setting

theorem freePublic : FreePublic T.lst (echo T.W T.Good) wStr where
  validate := (free_typed T.W T.Good _).validate
  start := free_start T.W T.Good
  finish := free_finish T.W T.Good
  reply _ := free_liftR _
  again _ _ _ _ := (free_liftR _).map _
  verdict _ _ _ _ _ := .pure ..

theorem free_servers (q s) : (T.sch.fresh.servers q s).Cost wStr 0 := by
  have f := free_typed T.W T.Good (attempts T.W)
  have on : ∀ {β} i (d : β) c, (∀ a b, Cost wStr (c a b) 0) → (T.sch.fresh.onKey s i d c).Cost wStr 0 :=
    fun i d c h => by unfold onKey; split; exacts [(h ..).map _, .pure ..]
  have rq : ∀ sk pk t xs, (T.sch.fresh.request sk pk t xs).Cost wStr 0 := fun _ _ _ _ =>
    (f.validate ..).bind0 fun ⟨_, o⟩ => by cases o; exacts [.pure .., (f.blind ..).map _]
  have ev : ∀ k t r, (T.sch.fresh.blindEval k t r).Cost wStr 0 := fun _ _ _ => free_liftR _
  cases q <;> simp only [servers]
  case key src =>
    refine Cost.bind0 ?_ ?_
    · rcases src with _ | ⟨j, l⟩
      · exact (Cost.coin ..).map _
      · simp only [newSeed]; split
        exacts [.pure .., (Cost.coin ..).bind0 fun _ => (Cost.coin ..).bind0 fun _ => .pure ..]
    · rintro ⟨_ | sd, s⟩
      · exact .pure ..
      refine Cost.bind0 ?_ fun _ => .pure ..
      show Cost _ (T.sch.keyGen sd) 0
      simp only [sch, typed]; split
      exacts [.pure .., free_liftR _]
  case corrupt => exact on _ _ _ fun _ _ => .pure ..
  case upkeep => exact on _ _ _ fun _ _ => by first | exact (free_liftR _).map _ | exact Cost.map ((free_liftR _).map _) _
  case eval => exact on _ _ _ fun _ _ => (ev ..).map _
  case value => exact on _ _ _ fun _ _ => ((free_liftR _).map _).map _
  case check => exact on _ _ _ fun _ _ => (free_liftR _).map _
  case session =>
    refine on _ _ _ fun _ _ => Cost.map ((rq ..).bind0 ?_) _
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (ev ..).bind0 ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (f.finalize ..).bind0 fun _ => .pure ..]
  case start => exact (on _ _ _ fun _ _ => rq ..).bind0 fun _ => .pure ..
  case finish => split; exacts [(f.finalize ..).map _, .pure ..]

/-- The slim form of the adversary `T.hat B` for `u` keys. -/
noncomputable abbrev slimHat (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :=
  T.sch.slim T.lst T.sim (echo T.W T.Good) u (T.hat B)

theorem real_slim_hat (u) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) :
    T.sch.fresh.real (T.sch.slim T.lst T.sim (echo T.W T.Good) u B) =
      T.sch.fresh.real (T.slimHat u B) := by
  have e : liftT (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (G := Srv)
      (RG := Srv.Ans ℕ) (viaProg (Final.apart T.β)) = viaStep (Final.apart T.β) := by
    funext x L
    rcases x with (o | q | q) | g <;> rfl
  have a := liftT_slim (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (f := viaProg (Final.apart T.β))
    T.freePublic (fun c hc t => viaProg_hon _ T.β.lower hc t) u B []
  rw [e] at a
  refine (run_map' ..).trans ((congrArg _ (serve_apart T.β T.free_servers _ _)).trans
    ((run_map' ..).symm.trans ?_))
  exact congrArg (fun A => T.sch.fresh.real (M := qrom (TR C N) (T.regI M)) A) a

variable {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

/-- The statement for slim adversaries. -/
abbrev SlimCore (X₀ : QSim (TR C N) R' (T.regI M) ℕ) (d ε : ℝ≥0∞) (u : ℕ)
    (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) : Prop :=
  Amp d ε (T.sch.fresh.real (T.slimHat u B)) (T.sch.ideal X₀.simulator (T.slimHat u B))

variable {T} {X₀ : QSim (TR C N) R' (T.regI M) ℕ} {d ε ε' : ℝ≥0∞} {u : ℕ}

theorem amp_via (hX : X₀.Steady) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hu : Calls B Srv.wKey u)
    (near : Close ε' (T.sch.real B) (T.sch.fresh.real (T.sch.slim T.lst T.sim (echo T.W T.Good) u B)))
    (core : T.SlimCore X₀ d ε u B) :
    Amp d (ε + ε') (T.sch.real B) (T.sch.ideal (qviaSim (Final.apart T.β) T.β.lower
      (T.sch.extend T.lst T.sim (echo T.W T.Good) u X₀).simulator) B) := fun F => by
  rw [ideal_qviaSim, ideal_extend _ _ _ _ hX (viaAdv_calls _ _ hu), ← add_assoc]
  rw [real_slim_hat] at near
  exact (near F).1.trans (add_le_add (core F) le_rfl)

theorem slimLaws (hL : T.Lens) (H) (hH : T.Ok H) : SlimLaws T.lst (echo T.W T.Good) false H where
  last := lastLaws hH
  session := sessionLaw hL _
  echo := echoLaw hL
  start := startLaw
  loads _ _ := fun ⟨s, hs, l, h⟩ => (honestLaws hL).loads s hs l _ _ h
  consistent := (honestLaws hL).consistent

theorem start_cap (ck t lens) (h : lens.length ≠ T.sch.nOut) :
    (T.sim.start ck t lens).Ends (·.2 = none) := by
  simp only [sim, clientSim]; split
  · rw [if_pos (.inl h)]; exact .pure _ rfl
  · exact .pure _ rfl

end Setting
end Sylvanite.Final
