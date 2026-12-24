import Sylvanite.Proof.Math.Uc.BindLog
import Sylvanite.Proof.Math.Uc.RareBase
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Spec.Uc.Sylvanite
/-! The world of keys on strings is the typed world of keys. -/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Bridge Hash Nizk Consts Pair
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) {α Leak : Type}
  {Y : Parties C (proofs C.hashes c k) Leak}

variable (Y) in
def Lowers (ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR' C c k q)) : Prop :=
  ∀ (X : (typed T.W Y T.Good).ClientSim) dev L
    (U : Aux (shape T.W X dev L (finder T.W T.β) ι)),
    (∀ ck, U.keyOf ck = (C.suite (proofs C.hashes c k)).keyOf T.Good ck.K) →
    ∀ {α : Type} (Z : (Rom Bytes Block).Adv KQ (KQ.Ans (shape T.W X dev L (finder T.W T.β) ι)) α)
      qH u qU qE qL qP, Model.Hashes Z qH → Model.Calls Z KQ.wKey u → Model.Calls Z KQ.wUpkeep qU →
      Model.Calls Z KQ.wEval qE → Model.Calls Z KQ.wOther 0 → Model.Calls Z KQ.wLoad qL →
      Model.Calls Z KQ.wProbe qP → ∀ t₀, ∃ Z' : Adv C c k Leak α, Bounds Z' qH u qU qE qL qP ∧
        bindAdv U Z ≤ Pr (game T Y false t₀ Z') fun o => o.1.2.Bad

variable (Y) in
noncomputable abbrev ty := typed T.W Y T.Good

variable (Y) in
/-- The pair `X` is `Ok` on each program that the typed world of keys runs, and `Still` on the marking query. -/
structure Mirrors {σ τ} (X : Pair (TQ' C c k) (TR' C c k) σ τ) : Prop where
  str : ∀ b, X.Ok (Comp.ask (.inl b))
  keyGen : ∀ s, X.Ok ((ty T Y).keyGen s)
  upkeep : ∀ sk, X.Ok ((ty T Y).upkeep sk)
  blindEval : ∀ sk t r, X.Ok ((ty T Y).blindEval sk t r)
  validate : ∀ pk r, X.Ok ((ty T Y).validate pk r)
  stored : ∀ sh r, X.Ok ((ty T Y).stored sh r)
  extract : ∀ (E : Entries C c k) pk, X.Ok (liftR (E.extract T.W pk))
  mark : ∀ kid t, X.Still (.inr (.inl (.inl (.ht kid t))))

theorem ok_servers {Q R σ τ Leak} {X : Pair Q R σ τ} (S : Scheme Q R Leak)
    (h1 : ∀ sk, X.Ok (S.upkeep sk)) (h2 : ∀ sk t r, X.Ok (S.blindEval sk t r))
    (q : Srv) (hk : q.wKey = 0) (ho : KQ.wOther (.srv q) = 0) (s) : X.Ok (S.servers q s) := by
  have on : ∀ {β} i (d : β) f, (∀ sk pk, X.Ok (f sk pk)) → X.Ok (S.onKey s i d f) := fun i d f e => by
    unfold Scheme.onKey; split
    · exact (e _ _).map _
    · exact .pure _
  cases q with
  | corrupt i => exact on i none _ fun sk _ => .pure (some (S.secret sk))
  | upkeep i => simp only [Scheme.servers]; exact on _ _ _ fun sk _ => (h1 sk).map _
  | eval i t r => simp only [Scheme.servers]; exact on _ _ _ fun sk _ => (h2 sk t r).map _
  | key => simp [Srv.wKey] at hk
  | _ => simp [KQ.wOther, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish] at ho

variable {T}

section
variable {σ τ : Type} {X : Pair (TQ' C c k) (TR' C c k) σ τ} (h : Mirrors T Y X)
include h

theorem Mirrors.newSeed (src s) : X.Ok ((ty T Y).newSeed src s) := by
  rcases src with _ | ⟨j, l⟩
  · exact (Ok.coin _).map _
  · unfold Scheme.newSeed; dsimp only; split
    · exact .pure _
    · exact (Ok.coin _).bind fun _ => (((h.str _).map _).map _).bind fun _ => .pure _

theorem Mirrors.servers (q : Srv) (hk : q.wKey = 0) (ho : KQ.wOther (.srv q) = 0) (s) :
    X.Ok ((ty T Y).servers q s) :=
  ok_servers _ h.upkeep h.blindEval q hk ho s

theorem Mirrors.load (l s) : X.Ok ((ty T Y).clients ⊤ (.load l) s) := by
  cases l with
  | full pk r => exact (h.validate _ _).bind fun _ => .pure _
  | short sh r =>
    unfold Scheme.clients; dsimp only; split
    · exact .pure _
    · exact (h.stored _ _).bind fun _ => .pure _
end

theorem keyGen_val [pl : Plainly T Y] {H s l o} (e : (l, o) ∈ ((Y.keyGen s).eval H).support) :
    ((C.seeding _).keyGen s).val H = some o := by
  obtain ⟨v, hv⟩ := (pl.det s).eval_pure H
  rw [hv] at e
  obtain rfl : (l, o) = v := (PMF.mem_support_pure_iff ..).1 e
  rw [← pl.val, val_map, (pl.det s).val_of_eval hv]; rfl

theorem validate_canon [pl : Plainly T Y] (hL : T.Lens) {H seed l} {sk : SK} {pk}
    (e : (l, some (sk, pk)) ∈ (((ty T Y).keyGen seed).eval H).support) :
    ∃ l', ((ty T Y).validate pk (some (kref C sk.1.kid))).eval H = PMF.pure (l', some (canon sk)) := by
  unfold ty typed at e; dsimp only at e
  split at e
  · simp at e
  rename_i s _
  simp only [eval_liftR', Comp.eval_bind, PMF.mem_support_bind_iff] at e
  obtain ⟨⟨l₀, _ | ⟨a, g⟩⟩, h1, e⟩ := e
  · simp at e
  have hv := keyGen_val (T := T) h1
  simp [Seeding.extra] at e
  obtain ⟨-, rfl, rfl⟩ := e
  have := eval_of_val (Seeding.checkKey_keyGen T.supported T.completePk T.costPk.det hv)
  have w : ((C.seeding (proofs C.hashes c k)).wValidate T.W (cut (T.W.pk (g.pk, g.π)))).eval
      (fun q => H (.inr q)) = PMF.pure (some ⟨g.kid, g.full⟩) := by
    rw [hL.pk _ _ _ _ hv, Seeding.wValidate, Function.partialInv_left T.pk_inj]; exact this
  obtain ⟨l', ev⟩ := pl.validate
  refine ⟨l', ?_⟩
  unfold ty typed; dsimp only
  erw [ev, eval_map, eval_liftR', eval_map, w, PMF.pure_map, PMF.pure_map]
  simp [expect, canon, Option.filter]

section
variable {X : (typed T.W Y T.Good).ClientSim} {dev L}
  {ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR' C c k q)}

noncomputable abbrev Sh (X : (typed T.W Y T.Good).ClientSim) (dev L)
    (ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR' C c k q)) := shape T.W X dev L (finder T.W T.β) ι

def toAns : ∀ q, Ans C c k Leak q → KQ.Ans (Sh X dev L ι) q
  | .srv _, r => r
  | .load _, r => r
  | .probe _, r => r
  | .keys, r => r

def conv : ∀ q : ((Rom Bytes Block).E ⊕ Bytes) ⊕ KQ,
    SumR (SumR (Rom Bytes Block).RE fun _ => Block) (Ans C c k Leak) q →
    SumR (SumR (Rom Bytes Block).RE fun _ => Block) (KQ.Ans (Sh X dev L ι)) q
  | .inl _, r => r
  | .inr q, r => toAns q r

def Rel (s : Keys (Sh X dev L ι) × SLog) (s' : State C c k × TLog C c k) : Prop :=
  s.1.servers = s'.1.servers ∧ s.1.clients = s'.1.clients ∧ s.1.seen = s'.1.seen ∧
    s.1.cks = s'.1.cks ∧ s.1.stale = s'.1.stale ∧ entries T.β s.2 = ent s'.2

variable {O F hF} (h : Mirrors T Y (pair T O ι F hF))

theorem lift_ok {p : Comp (TQ' C c k) (TR' C c k) α} (e : (pair T O ι F hF).Ok p) {l l'}
    (r : entries T.β l = ent l') :
    Lift (fun x y => x.1 = y.1 ∧ entries T.β x.2 = ent y.2) 0
      (((Sh X dev L ι).logged (p.subst ι) l).eval O)
      (((liftL p : LProg C c k α).sim (full T) l').eval (T.ext O)) := by
  rw [eval_right T O ι F hF]; exact eval_left T O ι F hF p l ▸ e l l' r

theorem sim_readLog (l) : (readLog (C := C) (c := c) (k := k)).sim (full T) l = pure (l, l) := sim_ask ..

include h

theorem foreign_lift (ref) {l l'} (r : entries T.β l = ent l') :
    Lift (fun x y => x.1 = y.1 ∧ entries T.β x.2 = ent y.2) 0
      (((Sh X dev L ι).foreign ref l).eval O) (((foreign T Y ref).sim (full T) l').eval (T.ext O)) := by
  have e : (Sh X dev L ι).resolve l ref =
      ((partialInv (kref C) ref).bind (ent l').key).map T.W.pk := by rw [← r]; rfl
  simp only [Shape.foreign, foreign, e, sim_bind, sim_readLog, pure_bind]
  split
  · rename_i e; simp only [e]; exact Lift.pure ⟨rfl, r⟩
  rename_i pk e
  simp only [e, sim_bind, Comp.eval_bind]
  rw [← add_zero 0]
  refine (lift_ok (h.validate pk (some ref)) r).bind ?_
  rintro ⟨⟨a, _ | ck⟩, l⟩ - ⟨_, l'⟩ - ⟨rfl, r⟩
  · exact Lift.pure ⟨rfl, r⟩
  · simp only [sim_bind, sim_readLog, pure_bind, ← r]
    exact lift_ok (h.extract _ pk) r

theorem mark_rel (t₀ ref) {l l'} (r : entries T.β l = ent l') :
    ∀ o ∈ (((mark t₀ ref).sim (full T) l').eval (T.ext O)).support, entries T.β l = ent o.2 := by
  unfold mark
  cases partialInv (kref C) ref with
  | none => simpa using r
  | some kid =>
    simp only [Option.elim, sim_map, eval_map, PMF.mem_support_map_iff, eval_right T O ι F hF, askT,
      run_ask]
    rintro _ ⟨o, ho, rfl⟩
    exact (h.mark kid t₀).right l l' r o ho

theorem step_lift [Plainly T Y] (hL : T.Lens) {U : Aux (Sh X dev L ι)}
    (hU : ∀ ck, U.keyOf ck = (C.suite (proofs C.hashes c k)).keyOf T.Good ck.K) (t₀ q)
    (hq : Model.wCall (Rom Bytes Block) KQ.wOther q = 0) (hι : ∀ b, ι (.inl b) = Comp.ask b) {s s'} (r : Rel s s') :
    Lift (fun x y => x.1 = conv q y.1.1 ∧ Rel x.2 (y.1.2, y.2)) 0 ((keyStep U q s).eval O)
      (((step T Y false t₀ q s'.1).sim (full T) s'.2).eval (T.ext O)) := by
  obtain ⟨⟨sv, cl, seen, cks, st⟩, l⟩ := s
  obtain ⟨⟨_, _, _, _, _, hit⟩, l'⟩ := s'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, r⟩ := r
  rcases q with (e | b) | q | ld | ref | _
  · exact e.elim
  · simp only [keyStep, step, sim_map, eval_map]
    have := lift_ok (X := X) (dev := dev) (L := L) (h.str b) r
    rw [subst_ask, hι] at this
    exact Lift.map_iff (this.mono (fun _ _ e => ⟨e.1, rfl, rfl, rfl, rfl, rfl, e.2⟩) le_rfl)
  · by_cases hk : q.wKey = 0
    · have := lift_ok (X := X) (dev := dev) (L := L) (h.servers q hk hq sv) r
      rw [Scheme.lower_servers] at this
      cases q <;> try cases hk
      all_goals
        simp only [keyStep, keyCall, step, call, sim_map, eval_map]
        exact Lift.map_iff (this.mono (fun _ _ e =>
          ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, rfl, rfl, rfl, rfl, e.2⟩) le_rfl)
    cases q <;> first | exact absurd rfl hk | skip
    rename_i src
    simp only [keyStep, keyCall, step, call, Scheme.servers, Shape.logged, sim_bind, Comp.eval_bind,
      PMF.bind_bind, ← Scheme.lower_newSeed]
    rw [← add_zero 0]
    refine (lift_ok (X := X) (dev := dev) (L := L) (h.newSeed src sv) r).bind ?_
    rintro ⟨⟨_ | seed, sv'⟩, l⟩ - ⟨_, l'⟩ - ⟨rfl, r⟩
    · simp only [pure_def, sim_pure, eval_pure, PMF.pure_bind, Option.elim]
      exact Lift.pure (by exact ⟨rfl, rfl, rfl, rfl, rfl, by simp, r⟩)
    simp only [sim_bind, sim_readLog, pure_bind, Comp.eval_bind, PMF.bind_bind]
    rw [← add_zero 0]
    refine (lift_ok (X := X) (dev := dev) (L := L) (h.keyGen seed) r).bind ?_
    rintro ⟨⟨a, key⟩, l₁⟩ - ⟨_, l₁'⟩ hy ⟨rfl, r₁⟩
    rcases key with _ | ⟨sk, pk⟩
    · simp only [pure_def, sim_pure, eval_pure, PMF.pure_bind, Option.map_none, Option.elim]
      exact Lift.pure (by exact ⟨rfl, rfl, rfl, rfl, rfl, by simp; nofun, r₁⟩)
    have m : (a, some (sk, pk)) ∈ (((ty T Y).keyGen seed).eval (T.ext O)).support := by
      rw [eval_right T O ι F hF] at hy
      exact run_fst (pair T O ι F hF).fst' _ l' ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hy, rfl⟩
    obtain ⟨l', v'⟩ := validate_canon hL m
    have v : (((ty T Y).validate pk (some (kref C sk.1.kid))).subst ι).eval O =
        PMF.pure (l', some (canon sk)) :=
      (eval_subst_of _ O ι hF _).trans (((h.validate _ _).same r).trans v')
    simp only [pure_def, sim_pure, eval_pure, PMF.pure_bind, Option.map_some, Option.elim, eval_map]
    erw [v, PMF.pure_map, PMF.pure_bind]
    refine Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, congrArg (st ∨ ·) (propext ⟨?_, ?_⟩), r₁⟩ <;>
      (rintro ⟨_, ⟨⟩, e⟩; exact ⟨_, rfl, e⟩)
  · have := lift_ok (X := X) (dev := dev) (L := L) (h.load ld cl) r
    rw [Scheme.lower_clients] at this
    simp only [keyStep, keyCall, step, call, sim_bind, Comp.eval_bind]
    rw [← add_zero 0]
    refine this.bind ?_
    rintro ⟨⟨a, cl'⟩, l⟩ - ⟨_, l'⟩ - ⟨rfl, r⟩
    exact Lift.pure ⟨rfl, rfl, rfl, by simp only [hU]; rfl, rfl, rfl, r⟩
  · simp only [keyStep, keyCall, step, call, Shape.keyFor, eval_map,
      show findRef ((ty T Y).lower ι) sv.keys ref = find sv.keys ref from rfl]
    refine Lift.map_left ?_
    cases find sv.keys ref with
    | some o =>
      simp only [pure_bind, sim_bind, Comp.eval_bind]
      refine Lift.bind_right fun b hb => Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, mark_rel h t₀ ref r b hb⟩
    | none =>
      simp only [sim_bind, Comp.eval_bind, eval_map]
      refine Lift.map_left ?_
      erw [sim_map, eval_map, PMF.bind_map]
      rw [← PMF.bind_pure (Comp.eval O _), ← add_zero 0]
      refine (foreign_lift (X := X) (dev := dev) (L := L) h ref r).bind ?_
      rintro ⟨a, l⟩ - ⟨_, l'⟩ - ⟨rfl, r⟩
      exact Lift.bind_right fun b hb => Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, mark_rel h t₀ ref r b hb⟩
  · exact Lift.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, r⟩
end

theorem lowers_of [Plainly T Y] (hL : T.Lens) {ι : ∀ q, Comp Bytes (Bridge.RB Bytes Block) (TR' C c k q)}
    (hι : ∀ b, ι (.inl b) = Comp.ask b) (h : ∀ O, ∃ F hF, Mirrors T Y (pair T O ι F hF)) : Lowers T Y ι := by
  intro X dev L U hU α Z qH u qU qE qL qP h1 h2 h3 h4 h5 h6 h7 t₀
  let g := fun q => conv (X := X) (dev := dev) (L := L) (ι := ι) q <$> Comp.ask q
  have cost : ∀ {w n}, Z.Cost w n → (Z.subst g).Cost w n := fun e =>
    Cost.subst (fun q => (Cost.ask q).map _) e
  refine ⟨Z.subst g, ⟨cost h1, cost h2, cost h3, cost h4, cost h5, cost h6, cost h7⟩, ?_⟩
  unfold game law
  rw [romT_run, flat_hon]
  refine le_of_le_of_eq (rom_le (c' := (((Z.subst g).sim (step T Y false t₀) {}).sim (full T) []).subst
    T.β.lower) fun O => ?_) (congrArg (Pr · _) (rom_run_out _))
  obtain ⟨F, hF, h⟩ := h O
  rw [T.eval_subst_lower, sim_sim, eval_map, eval_sim, eval_sim, run_subst, Privacy.Pr_map]
  have := run_lift_idx (ε := 0) (w := fun _ => 0) (v := Model.wCall (Rom Bytes Block) KQ.wOther)
    (h := fun q s => (keyStep U q s).eval O)
    (h' := fun q t => (g q).run (fun q (s : State C c k × TLog C c k) => ((fun o => (o.1.1, o.1.2, o.2)) <$>
      (step T Y false t₀ q s.1).sim (full T) s.2).eval (T.ext O)) t)
    (fun m s t => m = 0 ∧ Rel s t) (fun q m s t e => by
      simp only [g, run_map, run_ask, eval_map, mul_zero]
      refine Lift.map_right (Lift.map_right ((step_lift h hL hU t₀ q (by omega) hι e.2).mono
        (fun _ _ x => ⟨x.1, by omega, x.2⟩) le_rfl)))
    (Cost.zero Z) h5 (s := ({}, [])) (t := ({}, [])) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [mul_zero] at this
  refine (this.pr_le ?_).trans_eq (add_zero _)
  rintro ⟨_, ⟨sv, cl, seen, cks, st⟩, l⟩ ⟨_, ⟨_, _, _, _, _, hit⟩, l'⟩
    ⟨-, _, -, rfl, rfl, rfl, rfl, rfl, -⟩ b
  exact b

end Sylvanite.Final.Uc.Bind
