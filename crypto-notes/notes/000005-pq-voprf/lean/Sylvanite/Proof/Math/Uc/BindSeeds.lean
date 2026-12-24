import Sylvanite.Proof.Math.Uc.BindDefs
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.Kdf
import Sylvanite.Proof.Math.Final.IdealFn
import Sylvanite.Proof.Math.Protocol.Bytes.Kid
/-! The queries of the world of keys, and the freshness of its seeds. -/
open ENNReal
namespace Sylvanite
open Privacy
open Sylvanite.Comp hiding pure

/-- Handlers that differ only on queries that are never asked. -/
theorem Comp.sim_congr_zero {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ α : Type} {z : Q → ℕ}
    {h h' : ∀ q, σ → Comp Q' R' (R q × σ)} (e : ∀ q s, z q = 0 → h q s = h' q s) {c : Comp Q R α}
    (hc : c.Cost z 0) (s : σ) : c.sim h s = c.sim h' s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h0, hk⟩ := hc.of_query
    simp only [sim_query, e q s (Nat.le_zero.1 h0)]
    exact congrArg _ (funext fun o => ih _ ((hk _).mono (Nat.sub_le ..)) _)
  | sample p k ih => exact congrArg _ (funext fun b => ih b (hc.of_sample b) s)

namespace Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (d d' : Bytes → Bytes → Comp Q R Bytes)

theorem onKey_derive {β} (s i) (a : β) (c) : Scheme.onKey { S with derive := d } s i a c =
    Scheme.onKey { S with derive := d' } s i a c := by
  unfold onKey
  rcases s.keys[i]? with _ | _ | _ <;> rfl

theorem request_any_derive (sk pk t xs) : Scheme.request { S with derive := d } sk pk t xs =
    Scheme.request { S with derive := d' } sk pk t xs :=
  congrArg _ (funext fun o => by rcases o with ⟨_, _ | _⟩ <;> rfl)

theorem session_any_derive (sk pk t xs) : Scheme.session { S with derive := d } sk pk t xs =
    Scheme.session { S with derive := d' } sk pk t xs := by
  unfold session
  rw [request_any_derive S d d']
  congr 1; funext o
  rcases o with ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · dsimp only

theorem servers_derive (q : Srv) (hq : q.wKey = 0) (s) :
    Scheme.servers { S with derive := d } q s = Scheme.servers { S with derive := d' } q s := by
  cases q <;> cases hq <;> simp only [servers, session_any_derive S d d', request_any_derive S d d']
  case finish j _ => rcases s.sessions[j]? with _ | _ | _ <;> rfl
  case start => exact congrArg (· >>= _) (onKey_derive S d d' ..)
  all_goals exact onKey_derive S d d' ..

theorem load_derive (lim l s) : Scheme.clients { S with derive := d } lim (.load l) s =
    Scheme.clients { S with derive := d' } lim (.load l) s := by
  cases l <;> rfl

end Final.Scheme

namespace Final.Uc.Bind
open Nizk Consts Bridge
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) {α Leak : Type}
  {Y : Parties C (proofs C.hashes c k) Leak}
  {t₀ : Tag P} {Z : Adv C c k Leak α} {qH u qU qE qL qP : ℕ}

/-- The typed queries of the whole game. -/
noncomputable def tBind (T : Final.Setting C (proofs C.hashes c k)) (qH u qU qE qL qP : ℕ) : ℕ :=
  qH + u * (P.keyTries * (T.cpk + 6) + 3) + qU * (P.keyTries * (T.cpk + 6) + 2) + qE * (T.cv + 2) + qL * (T.cvk + 4) + qP * (T.cvk + 8)

/-- The queries of one call. -/
noncomputable def wCall (q : KQ) : ℕ := (1 + (T.cKey + 1)) * q.wKey + (T.cKey + 1) * q.wUpkeep + T.cEval * q.wEval +
  T.cLoad * q.wLoad + (T.cLoad + 4) * q.wProbe

abbrev EQ := ((Rom Bytes Block).E ⊕ Bytes) ⊕ KQ
noncomputable def wStep : EQ → ℕ := Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) (wCall T)
def wOth : EQ → ℕ := Sum.elim (fun _ => 0) KQ.wOther
def wKeys : EQ → ℕ := Sum.elim (fun _ => 0) KQ.wKey

theorem Bounds.step (h : Bounds Z qH u qU qE qL qP) : Z.Cost (wStep T) (tBind T qH u qU qE qL qP) :=
  ((Cost.add h.hash (((((h.key.smul _).add (h.upkeep.smul _)).add (h.eval.smul _)).add
    (h.load.smul _)).add (h.probe.smul _))).mono_weight (by
      rintro ((e | b) | q)
      exacts [e.elim, le_rfl, (zero_add _).ge])).mono (le_of_eq (by
        simp only [tBind, Final.Setting.cKey, Final.Setting.cEval, Final.Setting.cLoad]; ring))

variable [pl : Plainly T Y]
set_option linter.unusedSectionVars false

theorem sch_costs' (b) : ∃ X cB cF cV, (sch T Y b).Costs X (T.cKey + 1) T.cLoad cB T.cEval cF cV := by
  obtain ⟨X, cB, cF, cV, h⟩ := pl.costs
  exact ⟨{ X with }, cB, cF, cV, { h with
    derive := fun m l => by
      cases b
      exacts [h.derive m l, Cost.coin ..] }⟩

theorem sch_costs (b) : (sch T Y b).Costs (sch_costs' T (Y := Y) b).choose (T.cKey + 1) T.cLoad
    (sch_costs' T (Y := Y) b).choose_spec.choose T.cEval (sch_costs' T (Y := Y) b).choose_spec.choose_spec.choose
    (sch_costs' T (Y := Y) b).choose_spec.choose_spec.choose_spec.choose :=
  (sch_costs' T (Y := Y) b).choose_spec.choose_spec.choose_spec.choose_spec

theorem up {β} {p : Comp (TQ' C c k) (TR' C c k) β} {n} (h : p.QBound n) :
    (liftL p : LProg C c k β).Cost wL n := Cost.liftL h

theorem cost_readLog : (readLog : LProg C c k _).Cost wL 0 := Cost.ask ..

theorem qb_newSeed (b src s) : ((sch T Y b).newSeed src s).QBound 1 := by
  rcases src with _ | ⟨j, l⟩ <;> simp only [Scheme.newSeed]
  · exact (Cost.coin _ _).map _
  · split
    · exact .pure ..
    · exact (Cost.coin _ 0).bind' (m := 1)
        (fun _ => ((sch_costs T (Y := Y) b).derive ..).bind' (m := 0) (fun _ => .pure ..) le_rfl) le_rfl

theorem qb_load (b l s) : ((sch T Y b).clients ⊤ (.load l) s).QBound T.cLoad := by
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩ <;> simp only [Scheme.clients]
  · exact ((sch_costs T (Y := Y) b).validate ..).bind' (m := 0) (fun _ => .pure ..) le_rfl
  · split
    · exact .pure ..
    · exact ((sch_costs T (Y := Y) b).stored ..).bind' (m := 0) (fun _ => .pure ..) le_rfl

theorem qb_extract (E : Entries C c k) (b) : (E.extract T.W b).QBound 3 := by
  unfold Entries.extract; split
  · exact .pure ..
  refine Cost.mono_weight (fun q => ?_) (Weigh.lift_cost (a := 1) (b := 1) (Weigh.pk_cost (n := 3) ?_))
  · rcases q with ((_ | _ | _ | _ | _ | _) | _) | _ <;> exact le_rfl
  · exact .query' (fun _ => .query' (fun _ => .query' (fun _ => .pure _ 0) le_rfl) le_rfl) le_rfl

theorem cost_foreign (ref) : (foreign T Y ref).Cost wL (T.cLoad + 3) := by
  refine cost_readLog.bind' (fun L => ?_) (zero_add _).le
  split
  swap; · exact .pure ..
  refine (up ((sch_costs T (Y := Y) true).validate ..)).bind fun o => ?_
  split
  swap; · exact .pure ..
  exact cost_readLog.bind' (fun _ => up (Cost.liftR (qb_extract T ..))) le_rfl

theorem cost_mark (ref) : (mark t₀ ref : LProg C c k _).Cost wL 1 := by
  unfold mark; cases Function.partialInv (kref C) ref
  exacts [.pure .., (up (Cost.ask ..)).map _]

variable (Y) in
/-- The key of a reference. -/
noncomputable def look (keys : List (Option (SK (C := C) (c := c) (k := k) × Bytes))) (ref : Bytes) :
    LProg C c k (Option ℕ × Option (P.Blk → P.F)) :=
  (find keys ref).elim ((none, ·) <$> foreign T Y ref) fun o => pure (some o.2, some o.1.1.coins.k)

theorem step_probe (b ref s) : step T Y b t₀ (.inr (.probe ref)) s = look T Y s.servers.keys ref >>= fun r =>
    mark t₀ ref >>= fun _ => pure (r, { s with seen := (ref, r.2) :: s.seen }) := by
  simp only [step, call, look]
  cases find s.servers.keys ref <;> rfl

theorem step_srv (b) (q : Srv) (hq : q.wKey = 0) (s) : step T Y b t₀ (.inr (.srv q)) s =
    (fun o => (o.1, { s with servers := o.2 })) <$> liftL ((sch T Y true).servers q s.servers) := by
  have : (sch T Y b).servers q s.servers = (sch T Y true).servers q s.servers :=
    Scheme.servers_derive _ _ _ q hq _
  rw [← this]
  cases q <;> cases hq <;> simp only [step, call] <;> rfl

theorem cost_step (b) (q : EQ) (s) (h : wOth q = 0) : (step T Y b t₀ q s).Cost wL (wStep T q) := by
  rcases q with (e | x) | q
  · exact e.elim
  · exact (up (Cost.ask ..)).map _
  rcases q with q | l | ref | _
  · have sv := fun h h' => (up (Scheme.cost_servers (sch_costs T (Y := Y) b) q s.servers h h'))
    cases q with
    | key src =>
      refine (up (qb_newSeed T b src _)).bind' (m := T.cKey + 1) (fun o => ?_)
        (by simp [wStep, wCall, KQ.wKey, Srv.wKey, add_assoc])
      rcases o with ⟨_ | seed, sv⟩
      · exact .pure ..
      · exact cost_readLog.bind' (fun _ => (up ((sch_costs T (Y := Y) b).keyGen _)).bind' (m := 0)
          (fun _ => .pure ..) le_rfl) (zero_add _).le
    | corrupt | eval | upkeep =>
      refine ((sv rfl rfl).map _).mono (le_of_eq ?_)
      simp [Scheme.wServe, wStep, wCall, KQ.wKey, KQ.wUpkeep, KQ.wEval, KQ.wLoad, KQ.wProbe,
        Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wSession, Srv.wValue, Srv.wCheck]
    | _ => cases h
  · exact (up (qb_load T b l _)).bind' (m := 0) (fun _ => .pure ..)
      (by simp [wStep, wCall, KQ.wLoad]; omega)
  · rw [step_probe]
    refine Cost.bind' (n := T.cLoad + 3) (m := 1) ?_
      (fun _ => (cost_mark ref).bind' (m := 0) (fun _ => .pure ..) le_rfl)
      (by simp [wStep, wCall, KQ.wProbe])
    unfold look; cases find s.servers.keys ref
    exacts [(cost_foreign T ref).map _, .pure ..]
  · exact .pure ..

instance (q : EQ) : Nonempty (SumR (SumR (Rom Bytes Block).RE fun _ => Block) (Ans C c k Leak) q) := by
  rcases q with (e | b) | (q | l | r | _)
  · exact e.elim
  · exact ⟨0⟩
  · cases q <;> infer_instance
  all_goals infer_instance

variable (Y) in
/-- The calls that the bounds exclude are not answered. -/
noncomputable def guarded (b : Bool) (t₀ : Tag P) (q : EQ) (s : State C c k) :
    LProg C c k (SumR (SumR (Rom Bytes Block).RE fun _ => Block) (Ans C c k Leak) q × State C c k) :=
  if wOth q = 0 then step T Y b t₀ q s else pure (Classical.arbitrary _, s)

theorem sim_guarded (b) (h : Model.Calls Z KQ.wOther 0) :
    Z.sim (step T Y b t₀) {} = Z.sim (guarded T Y b t₀) {} :=
  sim_congr_zero (z := wOth) (fun _ _ h => (if_pos h).symm) h _

theorem cost_guarded (b q s) : (guarded T Y b t₀ q s).Cost wL (wStep T q) := by
  unfold guarded; split
  exacts [cost_step T b q s ‹_›, .pure ..]

theorem step_cost (b) (hZ : Bounds Z qH u qU qE qL qP) :
    (Z.sim (step T Y b t₀) {}).Cost wL (tBind T qH u qU qE qL qP) := by
  rw [sim_guarded T b hZ.other]
  exact Cost.sim (cost_guarded T b) (hZ.step T) _

variable (C c k) in
abbrev Sv := Servers (SK (C := C) (c := c) (k := k)) (St (C := C) (c := c) (k := k))

/-- The end of a call of `key`. -/
noncomputable def made (s : State C c k) (sv : Sv C c k) (seed : Bytes) (L : TLog C c k)
    (o : Leak × Option (SK (C := C) (c := c) (k := k) × Bytes)) :
    LProg C c k (Ans C c k Leak (.srv (.key none)) × State C c k) :=
  pure (([o.1], o.2.map fun o => (o.2, kref C o.1.1.kid)), { s with
    servers := { sv with keys := sv.keys ++ [o.2] }
    cks := o.2.toList.map (fun o => canon o.1) ++ s.cks
    stale := s.stale ∨ ∃ a ∈ o.2, kref C a.1.1.kid ∈ s.seen.map Prod.fst ∨
      find s.servers.keys (kref C a.1.1.kid) ≠ none
    hit := s.hit ∨ ∃ a d, encD d = seed ∧ L.get (.inr (.kseed a d)) ≠ none })

variable (Y) in
/-- A call of `key` after the seed. -/
noncomputable def rest (s : State C c k) : Option Bytes × Sv C c k →
    LProg C c k (Ans C c k Leak (.srv (.key none)) × State C c k)
  | (none, sv) => pure (([], none), { s with servers := { sv with keys := sv.keys ++ [none] } })
  | (some seed, sv) => readLog >>= fun L => liftL ((sch T Y true).keyGen seed) >>= made s sv seed L

theorem call_key (b src s) : step T Y b t₀ (.inr (.srv (.key src))) s =
    liftL ((sch T Y b).newSeed src s.servers) >>= rest T Y s := by
  simp only [step, call]; congr 1; funext o; rcases o with ⟨_ | _, _⟩ <;> rfl

/-! ### A fresh seed was not hashed before -/

section
variable {τ : Type} (h : ∀ q, τ → PMF (TR' C c k q × τ))

theorem length_note (q r) (L : TLog C c k) : (note q r L).length ≤ L.length + 1 := by
  unfold note; split <;> simp

theorem length_full {β} {p : LProg C c k β} {n} (hp : p.Cost wL n) (s) :
    ∀ o ∈ (p.run (compose (full T) h) s).support, o.2.1.length ≤ s.1.length + n := by
  refine Cost.run_measure (fun s : TLog C c k × τ => s.1.length) ?_ hp s
  rintro ((b | q) | _) s o ho <;> simp only [compose, full] at ho
  · split at ho <;> simp only [Comp.run_bind, run_map, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff] at ho
    · obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := ho; exact length_note ..
    · obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := ho; exact Nat.le_succ _
  · simp only [run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := ho; exact length_note ..
  · simp at ho; subst ho; exact le_rfl

/-- The seeds on the log. -/
def seedsOf (L : TLog C c k) : List Digest :=
  L.filterMap fun e => match e.1 with | .inr (.kseed _ d) => some d | _ => none

theorem pr_seed (L : TLog C c k) :
    Pr uniformDigest (fun s => ∃ a d, encD d = s ∧ L.get (.inr (.kseed a d)) ≠ none) ≤
      L.length / 2 ^ num(digestBits) := by
  rw [uniformDigest, Pr_map, ← KeyCfg.card_digest]
  refine (Pr_mono _ fun s _ hs => ?_).trans ((Seeding.pr_mem_le (seedsOf L)).trans ?_)
  · obtain ⟨a, d, e, hd⟩ := hs
    obtain rfl := encD_injective e
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hd
    exact List.mem_filterMap.2 ⟨_, Log.mem_of_get hr, rfl⟩
  · gcongr; exact List.length_filterMap_le ..

theorem hit_step (q : EQ) (s : State C c k) (x : TLog C c k × τ) (hs : ¬ s.hit) :
    Pr ((guarded T Y true t₀ q s).run (compose (full T) h) x) (fun o => o.1.2.hit) ≤
      wKeys q * (x.1.length / 2 ^ num(digestBits)) := by
  have same : ∀ {β γ} (p : LProg C c k β) (f : β → LProg C c k (γ × State C c k)) x δ,
      (∀ b, ∃ o, f b = pure o ∧ ¬ o.2.hit) →
      Pr ((p >>= f).run (compose (full T) h) x) (fun o => o.1.2.hit) ≤ δ := fun p f x δ hf => by
    refine (pr_eq_zero fun o ho => ?_).le.trans zero_le
    simp only [Comp.run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, -, ho⟩ := ho
    obtain ⟨o', e, ho'⟩ := hf b.1
    rw [e] at ho; simp at ho; subst ho; exact ho'
  unfold guarded; split
  swap; · exact same (pure ()) (fun _ => pure _) _ _ fun _ => ⟨_, rfl, hs⟩
  rcases q with (e | b) | (q | l | ref | _)
  · exact e.elim
  · exact same _ _ _ _ fun _ => ⟨_, rfl, hs⟩
  · cases q with
    | key src =>
      have fresh : ∀ sv, Pr (uniformDigest.bind fun seed => (rest T Y s (some seed, sv)).run
          (compose (full T) h) x) (fun o => o.1.2.hit) ≤ x.1.length / 2 ^ num(digestBits) := fun sv => by
        refine (Pr_bind_le_add _ _ _ _ (ε := 0) (pr_seed x.1) fun seed hd => ?_).trans_eq (add_zero _)
        refine le_trans (le_of_eq ?_) (same (liftL ((sch T Y true).keyGen seed)) (made s sv seed x.1) x 0
          fun _ => ⟨_, rfl, fun e => e.elim hs hd⟩)
        simp only [rest, readLog, Comp.run_bind, run_ask, compose, full, pure_def, run_pure, PMF.pure_map,
          PMF.pure_bind]
      rw [call_key, show wKeys (.inr (.srv (.key src))) = 1 from rfl, Nat.cast_one, one_mul]
      rcases src with _ | ⟨j, l⟩
      · exact le_trans (le_of_eq rfl) (fresh s.servers)
      · simp only [Scheme.newSeed]
        split_ifs
        · exact same (pure ()) (fun _ => pure _) _ _ fun _ => ⟨_, rfl, hs⟩
        · exact Pr_bind_le _ _ _ fun m _ => fresh _
    | _ => exact same _ _ _ _ fun _ => ⟨_, rfl, hs⟩
  · exact same _ _ _ _ fun _ => ⟨_, rfl, hs⟩
  · rw [step_probe, Comp.run_bind]
    exact Pr_bind_le _ _ _ fun _ _ => same _ _ _ _ fun _ => ⟨_, rfl, hs⟩
  · exact same (pure ()) (fun _ => pure _) _ _ fun _ => ⟨_, rfl, hs⟩
end

theorem hit_le (hZ : Bounds Z qH u qU qE qL qP) :
    Pr (game T Y true t₀ Z) (fun o => o.1.2.hit) ≤ u * tBind T qH u qU qE qL qP / 2 ^ num(digestBits) := by
  set n := tBind T qH u qU qE qL qP
  rw [game, law, sim_guarded T true hZ.other, Model.run_def]
  refine Pr_bind_le _ _ _ fun t _ => ?_
  rw [Pr_map, Model.run_hon, run_sim, Pr_map, run_sim, Pr_map, mul_div_assoc]
  refine run_hazard (w := wKeys) (v := wStep T) (fun m (x : State C c k × TLog C c k × _) =>
    x.2.1.length + m ≤ n) (fun x => x.1.hit) (fun q m x hx _ o ho => .inr ?_) (fun q m x hx hb => ?_)
    hZ.key (hZ.step T) _ (by simp [n]) id
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    have := length_full T _ (cost_guarded T true q x.1) x.2 a ha
    dsimp only; omega
  · rw [compose, Pr_map]
    exact (hit_step T _ q x.1 x.2 hb).trans (by gcongr; omega)

/-! ### Derived seeds -/

abbrev EA (C : Consts P) (c : ClientCfg P K) (k : KeyCfg P) (Leak : Type) : EQ → Type :=
  SumR (SumR (Rom Bytes Block).RE fun _ => Block) (Ans C c k Leak)

/-- A step with the log as state. -/
noncomputable def logged {β} (p : LProg C c k (β × State C c k)) (L : TLog C c k) :
    T.model.Prog (β × State C c k × TLog C c k) :=
  Model.hon ((fun o => (o.1.1, o.1.2, o.2)) <$> p.sim (full T) L)

variable (Y) in
/-- The game as an adversary that asks for its seeds. -/
noncomputable def viaSeed (t₀ : Tag P) : ∀ q : EQ, State C c k × TLog C c k →
    Scheme.SeedAdv T.model (EA C c k Leak q × State C c k × TLog C c k)
  | .inr (.srv (.key src)), x => Model.call (RG := fun _ => Option Bytes) src >>= fun o =>
      Model.alone (logged T (rest T Y x.1 (o, x.1.servers)) x.2)
  | q, x => Model.alone (logged T (step T Y true t₀ q x.1) x.2)

variable (Y) in
noncomputable def seat (x : (State C c k × TLog C c k) × Sv C c k) : State C c k × TLog C c k :=
  ({ x.1.1 with servers := (sch T Y true).reseat x.2 x.1.1.servers }, x.1.2)

theorem dec_derive (h : T.KdfApart) (m l) : T.β.dec (deriveIn C m l) = none := by
  cases e : T.β.dec (deriveIn C m l) with
  | none => rfl
  | some x =>
    have := T.wKdf_enc h x
    rw [T.β.dec_eq_some e] at this
    simp [wKdf, kindOf_deriveIn] at this

theorem full_newSeed (h : T.KdfApart) (b src s L) :
    (liftL ((sch T Y b).newSeed src s) : LProg C c k _).sim (full T) L =
      (·, L) <$> (sch T Y b).newSeed src s := by
  rcases src with _ | ⟨j, l⟩
  · rfl
  · simp only [Scheme.newSeed]
    split_ifs
    · rfl
    · refine congrArg (Comp.sample _) (funext fun m => ?_)
      cases b
      · show (full T (.inl (.inl (deriveIn C m.1 l))) L >>= _) = _
        simp only [full, dec_derive T h]; rfl
      · rfl

theorem step_seat (b) (q : EQ) (hq : wKeys q = 0) (s : State C c k) (t) :
    step T Y b t₀ q { s with servers := (sch T Y true).reseat t s.servers } =
      (fun o => (o.1, { o.2 with servers := (sch T Y true).reseat t o.2.servers })) <$>
        step T Y true t₀ q s := by
  rcases q with (e | x) | (q | l | ref | _)
  · exact e.elim
  · rfl
  · rw [step_srv T b q hq, step_srv T true q hq]
    erw [(sch T Y true).servers_reseat t s.servers q hq]
    simp only [liftL, subst_map, Functor.map_map]; rfl
  · have : (sch T Y b).clients ⊤ (.load l) s.clients = (sch T Y true).clients ⊤ (.load l) s.clients :=
      Scheme.load_derive ..
    simp only [step, call, map_bind, this]; rfl
  · simp only [step_probe, map_bind]; rfl
  · rfl

theorem rest_seat (s : State C c k) (t t' o) :
    rest T Y { s with servers := (sch T Y true).reseat t s.servers } (o, (sch T Y true).reseat t' s.servers) =
      (fun o => (o.1, { o.2 with servers := (sch T Y true).reseat t' o.2.servers })) <$>
        rest T Y s (o, s.servers) := by
  cases o
  · rfl
  · simp only [rest, map_bind]
    congr 1; funext L
    erw [map_bind]; rfl

theorem game_eq (h : T.KdfApart) (b) (Z : Adv C c k Leak α) : Pr (game T Y b t₀ Z) (fun o => o.1.2.Bad) =
    Pr ((sch T Y b).seeds (Z.sim (viaSeed T Y t₀) ({}, []))) fun o => o.2.1.Bad := by
  have e := sim_map_state
    (h := fun q (x : State C c k × TLog C c k) => logged T (step T Y b t₀ q x.1) x.2)
    (h' := fun q (x : (State C c k × TLog C c k) × Sv C c k) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      Model.serve (sch T Y b).newSeed (viaSeed T Y t₀ q x.1) x.2) (seat T Y) ?_ Z (({}, []), {})
  · have e1 : Model.hon ((Z.sim (step T Y b t₀) {}).sim (full T) []) =
        (fun o => ((o.1, o.2.1), o.2.2)) <$> Z.sim
          (fun q (x : State C c k × TLog C c k) => logged T (step T Y b t₀ q x.1) x.2) ({}, []) := by
      rw [sim_sim, Model.hon_map]
      congr 1
      generalize (({}, []) : State C c k × TLog C c k) = x
      clear e
      induction Z generalizing x with
      | pure a => rfl
      | query q k ih => simp only [sim_query, Model.hon_bind, ih]; rfl
      | sample p k ih => exact congrArg _ (funext fun b => ih b x)
    rw [game, law, e1, Scheme.seeds, Model.serve, sim_sim]
    erw [e]
    simp only [Model.run_map', Pr_map]
    rfl
  rintro q ⟨⟨s, L⟩, t⟩
  by_cases hq : wKeys q = 0
  · have : viaSeed T Y t₀ q (s, L) = Model.alone (logged T (step T Y true t₀ q s) L) := by
      rcases q with _ | (q | _ | _ | _) <;> first | rfl | (cases q <;> first | rfl | cases hq)
    rw [this]
    erw [Model.serve_alone, step_seat T b q hq]
    simp only [seat, logged, sim_map, Model.hon_map, Functor.map_map]
  · obtain ⟨src, rfl⟩ : ∃ src, q = .inr (.srv (.key src)) := by
      rcases q with _ | (q | _ | _ | _) <;>
        first | exact (hq rfl).elim | (cases q <;> first | exact ⟨_, rfl⟩ | exact (hq rfl).elim)
    rw [call_key]
    simp only [viaSeed]
    erw [Model.serve_bind, Model.serve_call, logged, sim_bind, full_newSeed T h,
      (sch T Y b).newSeed_reseat t s.servers src]
    simp only [map_bind, bind_map_left, Model.hon_bind, Model.hon_map, Functor.map_map]
    congr 1; funext o
    erw [Model.serve_alone, rest_seat]
    simp only [seat, logged, sim_map, Model.hon_map, Functor.map_map]; rfl

theorem cost_logged {β} {p : LProg C c k (β × State C c k)} {n} (hp : p.Cost wL n) (L) :
    (Model.alone (logged T p L) : Scheme.SeedAdv T.model _).Cost Final.Setting.wStr n := by
  refine Cost.liftL (Cost.liftR (R := T.model.RE) (Cost.map (Cost.sim ?_ hp L) _))
  rintro ((b | q) | _) L
  · simp only [full]; split
    · exact Cost.bind' (n := 0) (m := 1) (Cost.ask ..) (fun _ => (Cost.ask ..).map _) le_rfl
    · exact (Cost.ask ..).map _
  · exact ((Cost.ask ..).map _).mono (Nat.zero_le _)
  · exact .pure ..

theorem kdf_le' (h : T.KdfApart) (hZ : Bounds Z qH u qU qE qL qP) :
    Pr (game T Y false t₀ Z) (fun o => o.1.2.Bad) ≤ Pr (game T Y true t₀ Z) (fun o => o.1.2.Bad) +
      ((tBind T qH u qU qE qL qP + u) * u : ℕ) / 2 ^ num(digestBits) := by
  rw [game_eq T h, game_eq T h]
  rw [sim_congr_zero (z := wOth) (h' := fun q x => if wOth q = 0 then viaSeed T Y t₀ q x else
    pure (Classical.arbitrary _, x)) (fun _ _ h => (if_pos h).symm) hZ.other]
  refine (T.seeds_close Y h (Cost.sim (fun q x => ?_) (hZ.step T) _)
    (Cost.sim (w := wKeys) (fun q x => ?_) hZ.key _) _).1 <;> split <;> try exact .pure ..
  · rename_i hq
    have := cost_logged T (cost_step (t₀ := t₀) (Y := Y) T true q x.1 hq) x.2
    rcases q with _ | (q | _ | _ | _) <;> try exact this
    cases q <;> try exact this
    refine Cost.bind' (n := 0) (m := T.cKey + 1) (Cost.ask ..) (fun o => cost_logged T ?_ _)
      (by simp [wStep, wCall, KQ.wKey, Srv.wKey]; omega)
    cases o
    · exact .pure ..
    · exact cost_readLog.bind' (fun _ => (up ((sch_costs T (Y := Y) true).keyGen _)).bind' (m := 0)
        (fun _ => .pure ..) le_rfl) (zero_add _).le
  · rcases q with _ | (q | _ | _ | _) <;> try exact Model.Calls.alone ..
    cases q <;> try exact Model.Calls.alone ..
    exact ((Model.Calls.call _ _).bind fun _ => Model.Calls.alone ..).mono
      (by unfold Scheme.wDerived; split <;> simp [wKeys, KQ.wKey, Srv.wKey])

theorem kdf_le (h : T.KdfApart) (hZ : Bounds Z qH u qU qE qL qP) :
    Pr (game T Y false t₀ Z) (fun o => o.1.2.Bad) ≤ Pr (game T Y true t₀ Z) (fun o => o.1.2.Bad) +
      2 * u * tBind T qH u qU qE qL qP / 2 ^ num(digestBits) := by
  refine (kdf_le' T h hZ).trans ?_
  gcongr
  have : u ≤ tBind T qH u qU qE qL qP := by unfold tBind; rw [mul_add u]; omega
  norm_cast; nlinarith

end Final.Uc.Bind
end Sylvanite
