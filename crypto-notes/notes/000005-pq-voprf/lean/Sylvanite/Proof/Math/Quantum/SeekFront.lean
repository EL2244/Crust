import Sylvanite.Proof.Math.Quantum.HatFrom
import Sylvanite.Spec.QuantumSeek
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Quantum.ThinMid
import Sylvanite.Proof.Math.Quantum.PrfPwMain
/-! The layers between an adversary on strings and the extractor, when their tables are fixed. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Seeding Bridge Function Sylvanite.Cost Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  {M : Reg Bytes} {α : Type}

open Scheme in
theorem liftT_slimRest {Q : Type} {R : Q → Type} {Leak τ : Type} {M M₁ : Model Q R}
    {f : ∀ x : M.E ⊕ Q, τ → M₁.Prog (SumR M.RE R x × τ)} {S : Scheme Q R Leak} {L : S.Last}
    {X : S.ClientSim} {E : S.Echo X} {w : Q → ℕ} (h : FreePublic L E w)
    (hf : ∀ {β} (c : Comp Q R β), c.Cost w 0 → ∀ t,
      (Model.hon c : M.Prog β).sim f t = (·, t) <$> Model.hon c)
    (A : M.Adv Srv (Srv.Ans Leak) α) (made t) :
    Prod.fst <$> (S.slimRest L X E A made).sim (liftT f) t =
      S.slimRest L X E (Prod.fst <$> A.sim (liftT f) t) made := by
  have hon' : ∀ {β} {c : Comp Q R β}, c.Cost w 0 → ∀ t,
      (alone (Model.hon c) : M.Adv Srv (Srv.Ans Leak) β).sim (liftT f) t =
        (·, t) <$> alone (Model.hon c) :=
    fun hc t => by rw [liftT_alone, hf _ hc, alone_map]
  have sv : ∀ q t, (srv q : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t = (·, t) <$> srv q :=
    liftT_call
  have vals : ∀ i tg xs t, (values i tg xs : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t =
      (·, t) <$> values i tg xs := fun i tg xs t => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [values, sim_bind, sv, bind_map_left, sim_map, ih, _root_.map_bind,
        Functor.map_map]
  have step : ∀ q s t, (S.slimCall (M := M) L X E made q s).sim (liftT f) t =
      (·, t) <$> S.slimCall (M := M₁) L X E made q s := fun q s t => by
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
  simp only [slimRest, sim_map, liftT_wrap step, Functor.map_map, wrap_map]

theorem Setting.slimRest_hatFrom (L) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (m) :
    T.sch.slimRest T.lst T.sim (echo T.W T.Good) (T.hatFrom L B) m =
      T.hatFrom L (T.sch.slimRest T.lst T.sim (echo T.W T.Good) B m) := by
  have e : liftT (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M)) (G := Srv)
      (RG := Srv.Ans ℕ) (viaProg (Final.apart T.β)) = viaStep (Final.apart T.β) := by
    funext x L
    rcases x with (o | q | q) | g <;> rfl
  have a := liftT_slimRest (M := T.qmodel M) (M₁ := qrom (TR C N) (T.regI M))
    (f := viaProg (Final.apart T.β)) T.freePublic (fun c hc t => viaProg_hon _ T.β.lower hc t) B m L
  rw [e] at a
  exact a.symm

namespace QPrf

/-- The typed function made of the client proof's and the others. -/
def zOf (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q) : ∀ q, (C.seeding N).R q
  | .inl (.inl q) => H (.inl q)
  | .inl (.inr (.inl q)) => Hc q
  | .inl (.inr (.inr q)) => H (.inr (.inl q))
  | .inr q => H (.inr (.inr q))

/-- The function on strings. -/
noncomputable abbrev strOf (Hc : ∀ q, (C.suite N).cl.R q) (H : ∀ q, R₂ C N q) (Hr : ∀ q, T.β.SideR q) :
    Bytes → Block := T.β.toLocal.Φ (zOf Hc H) Hr

/-- The register of the extractor's client. -/
noncomputable abbrev regF (M : Reg Bytes) : Reg (QV C N) := regV T (T.regI M)

/-- A query on strings as a typed query, when the side table is `Hr`. -/
noncomputable def queryF (Hr : ∀ q, T.β.SideR q) (q : Query (RB Bytes Block) M) :
    Query (RV C N) (regF T M) :=
  (toV C N).keep.query ((lay C N).query ((Final.apart T.β).query q Hr) fun _ => Classical.arbitrary _)
    fun _ => Classical.arbitrary _

theorem apart_congr {F : ∀ q, TR C N q} {F' : ∀ q, (C.seeding N).R q} (h : ∀ q, F (.inr q) = F' q)
    (Hr) : (Final.apart T.β).Φ F Hr = T.β.toLocal.Φ F' Hr := funext h ▸ rfl

theorem queryF_σ (Hr) (q : Query (RB Bytes Block) M) (Hc H) :
    (queryF T Hr q).σ (joinH Hc H) = q.σ (strOf T Hc H Hr) := by
  refine congrArg q.σ (apart_congr T ?_ _)
  rintro ((q | q | q) | q) <;> rfl

abbrev VP (u : ℕ) (M : Reg Bytes) :=
  Prog (RV C N) (regF T M) (VQ C N u) (VR C N u (Option (C.suite N).P.ClWit))

def vcall (x : Op (RV C N) (regF T M) ⊕ VQ C N u) :
    VP T u M (SumR OpR (VR C N u (Option (C.suite N).P.ClWit)) x) :=
  ask (R := SumR OpR (VR C N u (Option (C.suite N).P.ClWit))) x

/-- A typed query. -/
def typedV : ∀ q : (C.seeding N).Q, VP T u M ((C.seeding N).R q)
  | .inl (.inl q) => vcall T (.inr (.inl (.inr (.inl q))))
  | .inl (.inr (.inl q)) => vcall T (.inr (.inl (.inl q)))
  | .inl (.inr (.inr q)) => vcall T (.inr (.inl (.inr (.inr (.inl q)))))
  | .inr q => vcall T (.inr (.inl (.inr (.inr (.inr q)))))

/-- The calls of the front over typed queries, when the side table is `Hr`. -/
noncomputable def lowerAt (Hr : ∀ q, T.β.SideR q) : ∀ x : FQ C N u M, VP T u M (FR x)
  | .inl (.inl (.act I)) => vcall T (.inl (.act I))
  | .inl (.inl (.query q)) => vcall T (.inl (.query (queryF T Hr q)))
  | .inl (.inr (.inl b)) => (T.β.dec b).elim (pure (Hr (.inr b))) fun x =>
      (fun r => (T.β.split x.1).symm (r, Hr (.inl x.1)) x.2) <$> typedV T x.1
  | .inl (.inr (.inr q)) => typedV T q
  | .inr x => vcall T (.inr (.inr x))

/-- The corruptions that `advB` makes first, before the extractor. -/
def corruptV (l : List (Fin u)) : VP T u M Unit :=
  l.forM fun j => vcall T (.inr (.inr (.inr (.corrupt j))))

variable (d : (C.suite N).ServerKey)

/-- What the extractor runs in `advB`. -/
noncomputable def preB (A : Rest (T.regI M) α) (ks : List (Made C N)) (sec : Fin u → Bytes) :
    VP T u M α := corruptV T (failed u ks) >>= fun _ =>
  Comp.subst (trans T (pos u ks) (fun j => (sks u d ks j).pub) sec id) (advV T (A (shown ks)))

theorem advB_eq {X : QExtractor C N u} {dl cm} (hX : X.Sound (C.suite N).RelCl dl cm)
    (A : Rest (T.regI M) α) (ks sec) : advB T X d A ks sec =
      (preB T d A ks sec).sim (X.step (ctxOf fun j => (sks u d ks j).pub)) X.init := by
  have h : ∀ (l : List (Fin u)) ctx t, (corruptV T (M := M) l).sim (X.step ctx) t =
      (·, t) <$> corruptAll l := fun l ctx t => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change Comp.sim _ (vcall T _ >>= fun _ => corruptV T l) _ =
        _ <$> (ask _ >>= fun _ => corruptAll l)
      rw [sim_bind, vcall]
      erw [sim_ask, hX.pass]
      simp only [bind_map_left, ih, _root_.map_bind]
  rw [preB, sim_bind, h, bind_map_left]
  rfl

theorem mean_under {B β Q : Type} {R : Q → Type} [Fintype B] [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {m : KProg B β} (hm : Sub m) {f : (∀ q, R q) → β → Vec B → ℝ≥0∞}
    {g : β → Vec B → ℝ≥0∞} (hf : ∀ H a φ, f H a φ ≤ nsq φ)
    (h : ∀ a φ, Mean (fun H => f H a φ) (g a φ)) (ψ) : Mean (fun H => wp m (f H) ψ) (wp m g ψ) := by
  simp only [Mean, ← wp_Ex]
  exact tendsto_wp hm (fun _ _ _ => ex_le_of_le _ fun _ _ => hf ..) h ψ

theorem front_step (at' pub sec) (Hr H₁ H₂) (x) :
    (((viaAt (Final.apart T.β) Hr x).subst ((lay C N).advAt H₁)).subst
      ((toV C N).keep.advAt H₂)).subst (trans T at' pub sec id) =
    (frontF T (u := u) (M := M) at' pub sec x).subst (lowerAt T Hr) := by
  rcases x with ((I | q) | b | q) | g
  · rfl
  · change Comp.query _ _ = Comp.query _ _
    congr 3
    simp only [queryF, Local.query]
    congr 1
    funext H
    refine congrArg q.σ ((apart_congr T (fun x => ?_) _).trans (apart_congr T (fun _ => rfl) _).symm)
    rcases x with (q | q | q) | q <;> rfl
  · simp only [viaAt, Local.stepFix, Local.inr, toLocal, frontF, fcall, subst_ask, lowerAt]
    cases T.β.dec b with
    | none => rfl
    | some x =>
      obtain ⟨(q | q | q) | q, i⟩ := x <;> rfl
  · rcases q with (q | q | q) | q <;> rfl
  · change (liftR (transC T at' pub sec id g) >>= Comp.pure) = _
    rw [show (liftR (transC T at' pub sec id g) >>= Comp.pure) = liftR (transC T at' pub sec id g)
      from bind_pure _, frontF, subst_subst, liftR]
    congr 1; funext y
    rcases y with (q | q | q | q) | y <;> rfl

/-- **The front.** Under any handler into Kraus programs, the typed layers are the front with a
random side table. -/
theorem mean_front {B σ : Type} [Fintype B] {κ : ∀ x : Op (RV C N) (regF T M) ⊕ VQ C N u, σ →
      KProg B (SumR OpR (VR C N u (Option (C.suite N).P.ClWit)) x × σ)} {f : α × σ → Vec B → ℝ≥0∞}
    (hκ : ∀ x s, Sub (κ x s)) (hf : ∀ a φ, f a φ ≤ nsq φ) (A : RestS T M α) (L ks sec s ψ) :
    Mean (fun Hr => wp (((advF T d A ks sec).subst (lowerAt T (Log.overlay L Hr))).sim κ s) f ψ)
      (wp ((preB T d (fun m => T.hatFrom L (A m)) ks sec).sim κ s) f ψ) := by
  have hc : ∀ Hr (l : List (Fin u)), (l.forM fun j => fcall (C := C) (N := N) (M := M)
      (.inr (.inr (.corrupt j)))).subst (lowerAt T Hr) = corruptV T l := fun Hr l => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change Comp.subst _ (fcall _ >>= fun _ => l.forM _) = vcall T _ >>= fun _ => corruptV T l
      rw [subst_bind]; simp only [ih]; rfl
  simp only [advF, preB, subst_bind, hc, wp_sim_bind]
  have le : ∀ {X RX} (c : Comp X RX α) (h : ∀ x, Comp _ _ (RX x)) s φ,
      wp ((c.subst h).sim κ s) f φ ≤ nsq φ := fun c h s φ =>
    (wp_mono _ (fun _ _ => hf ..) _).trans (wp_nsq_le (Sub.sim hκ _ _) _)
  refine mean_under (Sub.sim hκ _ _) (fun _ _ _ => le ..) (fun o φ => ?_) ψ
  generalize o.2 = s
  set tr := trans T (M := regF T M) (pos u ks) (fun j => (sks u d ks j).pub) sec id
  let H₀ : ∀ q, (C.seeding N).R q := fun _ => Classical.arbitrary _
  let κ₁ := fun x s => (tr x).sim κ s
  let κ₂ := fun x s => ((toV C N).keep.advAt H₀ x).sim κ₁ s
  let κ₃ := fun H x s => ((lay C N).advAt (M := T.regI M) H x).sim κ₂ s
  have s₁ : ∀ x s, Sub (κ₁ x s) := fun _ _ => Sub.sim hκ _ _
  have s₂ : ∀ x s, Sub (κ₂ x s) := fun _ _ => Sub.sim s₁ _ _
  have s₃ : ∀ H x s, Sub (κ₃ H x s) := fun _ _ _ => Sub.sim s₂ _ _
  have m₃ : ∀ H, Mean (fun Hr => wp ((Comp.subst (lowerAt T (Log.overlay L Hr)) (Comp.subst
      (frontF T (pos u ks) (fun j => (sks u d ks j).pub) sec) (A (shown ks)))).sim κ s) f φ)
      (wp (Comp.sim (κ₃ H) (T.hatFrom L (A (shown ks))) s) f φ) := fun H =>
    (mean_via_from (Final.apart T.β) T.β.lower (s₃ H) hf (A (shown ks)) L s φ).congr fun Hr => by
      erw [subst_subst, sim_subst, sim_subst]
      congr 2; funext x s
      erw [← front_step T _ _ _ _ H H₀, sim_subst, sim_subst, sim_subst]
  have e₁ : ∀ c, wp (Comp.sim κ₁ ((toV C N).keep.adv c) s) f φ = wp (Comp.sim κ₂ c s) f φ :=
    fun c => (Local.mean_adv _ s₁ hf c [] s φ).unique <| (Mean.const _).congr fun H => by
      rw [sim_subst]
      congr 2; funext x s
      refine congrArg (Comp.sim κ₁ · s) ?_
      rcases x with ((I | q) | q) | g
      · rfl
      · change Comp.query _ _ = Comp.query _ _
        congr 4
        simp only [Local.query]
        congr 1
        funext H
        congr 1; funext x
        rcases x with (q | q | q) | q <;> rfl
      · rcases q with (q | q | q) | q <;> rfl
      · rfl
  have e₂ : wp (Comp.sim κ₂ ((lay C N).adv (T.hatFrom L (A (shown ks)))) s) f φ =
      wp (Comp.sim (κ₃ fun _ => Classical.arbitrary _) (T.hatFrom L (A (shown ks))) s) f φ :=
    (Local.mean_adv _ s₂ hf _ [] s φ).unique <| (Mean.const _).congr fun H => by
      erw [sim_subst]; exact (m₃ _).unique (m₃ _)
  have e₀ : wp (Comp.sim κ (Comp.subst tr (advV T (T.hatFrom L (A (shown ks))))) s) f φ = _ :=
    (congrArg (wp · f φ) (sim_subst ..)).trans ((e₁ _).trans e₂)
  exact e₀ ▸ m₃ _

variable {E : (C.suite N).cl.Thin} {DT : Finset E.T}

theorem dom_F (hD : (carve T.β E).Dom M DT) : (E.carve (R₂ := R₂ C N)).Dom (regF T M) DT := fun t => by
  rw [hD]
  constructor
  · rintro ⟨b, hb, e⟩
    simp only [carve] at e
    split at e
    · rename_i q i h
      refine ⟨.inl q, Finset.mem_biUnion.2 ⟨.inl (.inr (.inl q)), Finset.mem_biUnion.2
        ⟨.inr (.inl (.inr (.inl q))), Finset.mem_biUnion.2 ⟨b, hb, ?_⟩, ?_⟩, ?_⟩, e⟩
      · simp [Local.inr, toLocal, h]
      · exact Option.mem_toFinset.2 rfl
      · exact Option.mem_toFinset.2 rfl
    · cases e
  · rintro ⟨q | q, h, e⟩
    swap; · cases e
    obtain ⟨q₁, h, e₁⟩ := Finset.mem_biUnion.1 h
    obtain rfl : q₁ = .inl (.inr (.inl q)) := by
      have e₁ := Option.mem_toFinset.1 e₁
      rcases q₁ with (_ | _ | _) | _ <;> cases e₁; rfl
    obtain ⟨q₂, h, e₂⟩ := Finset.mem_biUnion.1 h
    obtain rfl : q₂ = .inr (.inl (.inr (.inl q))) := by
      have e₂ := Option.mem_toFinset.1 e₂
      rcases q₂ with _ | _ <;> cases e₂; rfl
    obtain ⟨b, hb, e₃⟩ := Finset.mem_biUnion.1 h
    refine ⟨b, hb, ?_⟩
    have e₃ := Option.mem_toFinset.1 e₃
    simp only [Local.inr, toLocal] at e₃
    cases hd : T.β.dec b with
    | none => simp [hd] at e₃
    | some x =>
      obtain ⟨q', i⟩ := x
      obtain rfl : q' = .inl (.inr (.inl q)) := by simpa [hd] using e₃
      simp only [carve, hd]; exact e

theorem join_strOf (hs : Single T.β E) (G : E.T → E.D) (Hc H Hr) :
    (carve T.β E).join G (strOf T Hc H Hr) = fun b => T.β.toLocal.Φ
      (zOf (fun q => E.carve.join G (joinH Hc H) (.inl q)) H) Hr b := by
  funext b
  simp only [toLocal, Carve.join, carve, strOf]
  cases hd : T.β.dec b with
  | none => rfl
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x
    · rfl
    · change ((E.src q).elim ((T.β.split _).symm (Hc q, _) i) fun t => (T.β.split _).symm
          (E.val q (G t), (T.β.split _ fun _ => (T.β.split _).symm (Hc q, _) i).2) i) =
        (T.β.split _).symm ((E.src q).elim (Hc q) fun t => E.val q (G t), _) i
      cases e : E.src q with
      | none => rfl
      | some t =>
        have := hs q t e
        have h : (fun _ => (T.β.split (.inl (.inr (.inl q)))).symm
            (Hc q, Hr (.inl (.inl (.inr (.inl q))))) i) =
            (T.β.split _).symm (Hc q, Hr (.inl (.inl (.inr (.inl q))))) :=
          funext fun j => by rw [Subsingleton.elim i j]
        simp only [Option.elim_some, h, Equiv.apply_symm_apply]
    · rfl
    · rfl

variable (C N) in
def intoZ : Into (R₂ C N) (C.seeding N).R where
  img
    | .inl q => ⟨.inl (.inl q), .refl _⟩
    | .inr (.inl q) => ⟨.inl (.inr (.inr q)), .refl _⟩
    | .inr (.inr q) => ⟨.inr q, .refl _⟩
  inj := by rintro (q | q | q) (q' | q' | q') e <;> cases e <;> rfl

variable (C N) in
def clZ : Emb (C.suite N).cl.R (C.seeding N).R where
  dec | .inl (.inr (.inl q)) => some ⟨q, .refl _⟩ | _ => none
  inj := by
    rintro ((q | q | q) | q) ((q' | q' | q') | q') a a' h h' e <;> cases h <;> cases h'
    cases e; rfl

theorem drop_clZ (H Hc) : (clZ C N).drop.Φ H (Log.overlay [] Hc) = zOf Hc ((intoZ C N).pull H) := by
  funext q; rcases q with (q | q | q) | q <;> rfl

theorem get_setTab (k : (C.suite N).Pub) (L : (C.suite N).Logs) (s q) :
    ((C.seeding N).setTab k L s).get q = (joinTab (Bq := Bytes) (A := Block)
      (G9.join (L.1, [], L.2.2)) (kidTab k.pk k.π k.kid s)).get (.inr q) := by
  rw [← (C.seeding N).right_joinTab (Bq := Bytes) (A := Block), Log.get_right]
  congr!

/-- The experiment on the key `k`: the leakage, the place of the key, the other keys, then `F`. -/
noncomputable def Maker.among {M' : Reg (Q₂ C N)} (J : Maker C N) (F : Family C N (u + 1) M')
    (k : (C.suite N).Pub) : Exp (R₂ C N) M' (C.suite N).SymQ fun _ => P.F :=
  liftR (liftL (J.first k)) >>= fun l => Quantum.among J.mk F (l, (blank T d k).2)

/-- The typed reduction; for `Maker.plain` it is `(F.after T d).restrict`. -/
noncomputable def Maker.after {M' : Reg (Q₂ C N)} (J : Maker C N) (F : Family C N (u + 1) M') :=
  TAfter.restrict (Z := C.seeding N) (A := Block) fun k => (into C N).exp (J.among T d F k)

theorem Maker.evalAt_among {M' : Reg (Q₂ C N)} (J : Maker C N) (F : Family C N (u + 1) M') (k G H) :
    evalAt ((J.among T d F k).with G) H = ((J.first k).eval H).bind fun l =>
      (PMF.uniformOfFintype (Fin (u + 1))).bind fun n => ((iter J.mk u).eval H).bind fun ks =>
        evalAt ((F (ks.insertIdx n (l, (blank T d k).2)) n).with G) H := by
  simp only [← Quantum.evalAt_among, Maker.among]
  induction J.first k with
  | pure a => exact (PMF.pure_bind a fun l =>
      evalAt ((Quantum.among J.mk F (l, (blank T d k).2)).with G) H).symm
  | sample p c ih =>
    rw [eval_sample, PMF.bind_bind, ← funext ih]
    simp only [← eval_den]; exact eval_sample ..
  | query q c ih =>
    rw [eval_query, ← ih, ← eval_den, ← eval_den]; rfl

/-- **From fixed functions to `Matches`**, for any family and any program on strings. -/
theorem family_matches (J : Maker C N) {M' : Reg (Q₂ C N)} (F : Family C N (u + 1) M') (G)
    (D : (C.suite N).Pub → SymStr (C.suite N) Bool) (L : Log _ T.β.SideR)
    (v : (C.suite N).Pub → (∀ q, R₂ C N q) → (∀ q, (C.suite N).cl.R q) → ℝ≥0∞)
    (h₁ : ∀ k H, Mean (v k H)
      (Ex (evalAt ((J.among T d F k).with G) H) fun b => if b then 1 else 0))
    (h₂ : ∀ k H Hc, Mean (fun Hr => Ex (((D k).subst (fixCalls G)).eval
      (strOf T Hc H (Log.overlay L Hr))) fun b => if b then 1 else 0) (v k H Hc)) :
    Matches (Z := C.seeding N) G (J.after T d F) (ownTab T.β G D L) := fun k L₀ _ => by
  have hg : ∀ b : Bool, (if b then 1 else 0 : ℝ≥0∞) ≤ 1 := fun b => by split_ifs <;> simp
  have p : ∀ x : PMF Bool, Pr x (· = true) = Ex x fun b => if b then 1 else 0 := fun x => by
    rw [pr_eq_ex]; exact ex_congr _ fun b _ => by split_ifs <;> rfl
  refine (After.eval_sym _ G k L₀).symm.trans ((TAfter.restrict_eval _ G k L₀ _
    (joined_joinTab L₀.one k.pk k.π k.kid)).trans ?_)
  congr 1; funext s
  refine ext_of_ex ?_
  obtain ⟨L₂, hJ, -⟩ := (into C N).exists_tab (joinTab L₀.one (kidTab k.pk k.π k.kid s))
  have a := fun L : (C.suite N).Logs => G9.join_split L
  have j₁ := joined_joinTab (Z := C.seeding N) (Bq := Bytes) (A := Block) L₀.one k.pk k.π k.kid s
  have j₂ := joined_joinTab (Z := C.seeding N) (Bq := Bytes) (A := Block)
    (G9.join (L₀.1, [], L₀.2.2)) k.pk k.π k.kid s
  have hJ' : (intoZ C N).emb.Joined ((C.seeding N).setTab k L₀ s) [] L₂ := fun q => by
    rw [hJ q]
    rcases q with q | q | q
    · change Option.map _ _ = Option.map _ _
      congr 1
      erw [get_setTab, j₁, j₂]
      have : L₀.one.get (.inl q) = (G9.join (L₀.1, [], L₀.2.2)).get (.inl q) := by
        rw [← Log.get_left, ← Log.get_left, Logs.one, Log.left_join]
        exact (congrArg (fun x : (C.suite N).Logs => x.1.get q) (a (L₀.1, [], L₀.2.2))).symm
      cases q <;> first | rfl | exact congrArg (Option.map _) this
    · change Option.map _ _ = Option.map _ _
      congr 1
      erw [get_setTab, j₁, j₂]
      refine congrArg (Option.map _) ?_
      rw [← Log.get_right, ← Log.get_right, ← Log.get_right, ← Log.get_right, Logs.one,
        Log.right_join, Log.right_join]
      exact (congrArg (fun x : (C.suite N).Logs => x.2.2.get q) (a (L₀.1, [], L₀.2.2))).symm
    · change Option.map _ _ = Option.map _ _
      congr 1
      erw [get_setTab, j₁, j₂]; rfl
  have hc : (clZ C N).Joined [] ((C.seeding N).setTab k L₀ s) ((C.seeding N).setTab k L₀ s) := by
    rintro ((q | q | q) | q) <;> try rfl
    erw [get_setTab, j₂]
    change Option.map _ ((G9.join (L₀.1, [], L₀.2.2)).get (.inr (.inl q))) = none
    rw [← Log.get_right, ← Log.get_left]
    exact congrArg (Option.map _)
      (congrArg (fun x : (C.suite N).Logs => x.2.1.get q) (a (L₀.1, [], L₀.2.2)))
  rw [← p]
  have aw : TAfter.withSym (Z := C.seeding N) (A := Block)
      (fun k => (into C N).exp (J.among T d F k)) G k = ((into C N).exp (J.among T d F k)).with G := by
    simp only [TAfter.withSym, Exp.with]
    congr 2; funext x; cases x <;> rfl
  erw [aw]
  refine ((into C N).pr_exp _ _ hJ).trans (((intoZ C N).pr_exp _ _ hJ').symm.trans ?_)
  rw [Exp.pr, p, ← (clZ C N).drop_law' (ownTab T.β G D L k) hc, ← Local.out_inner]
  refine (mean_out _ hg _).unique ((mean_out _ hg _).congr fun H => ?_)
  rw [eval_den, Into.evalAt_exp]
  refine ((clZ C N).drop.mean_inner _ hg [] _).unique ((h₁ k _).congr fun Hc => ?_)
  rw [drop_clZ]
  refine ((mean_overlay (fun Hr => Ex (((D k).subst (fixCalls G)).eval (strOf T Hc _ Hr)) _)
    (h₂ k _ Hc)).unique (T.β.toLocal.mean_inner ((D k).subst (fixCalls G)) hg L (zOf Hc _))).trans ?_
  unfold ownTab
  congr!

end QPrf
end Sylvanite.Final
