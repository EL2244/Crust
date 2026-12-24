import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Final.ForgeCost
import Sylvanite.Proof.Math.Final.World
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Proof.Math.Protocol.Dummy
import Sylvanite.Proof.Math.Oracle.Hidden
/-! How many hash queries the parties make, and that only last steps ask H2. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Consts Nizk
open Sylvanite.Comp hiding pure

namespace Weigh
variable {S : Suite} {Z : Seeding S} {a b : ℕ} {α : Type}

/-- Calls of H2 weigh `b`, the others `a`. A key id takes three calls. -/
def ws (S : Suite) (a b : ℕ) : S.Q → ℕ
  | .inl (.kid ..) => a * 3
  | .inl (.h2 ..) => b
  | _ => a
def wz (Z : Seeding S) (a b : ℕ) : Z.Q → ℕ
  | .inl (.inl (.h2 ..)) => b
  | _ => a

theorem hc (q : S.HQ) : (hash q).Cost (ws S a b) (ws S a b (.inl q)) := Cost.ask _
theorem extra_cost (q : Z.XQ) : (extra q).Cost (wz Z a b) a := Cost.ask _

theorem lift_cost {c : S.M α} {n} (h : c.Cost (ws S a b) n) : (Z.lift c).Cost (wz Z a b) n := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | _
  case inl.kid =>
    exact .bind' (extra_cost _) (fun _ => .bind (extra_cost _) fun _ => extra_cost _)
      (by simp [ws]; omega)
  all_goals exact Cost.ask _

theorem cl_cost {c : Comp S.cl.Q S.cl.R α} {n} (h : c.QBound n) :
    (liftCl c).Cost (ws S a b) (a * n) :=
  Cost.subst (fun q => (Cost.ask _).mono (by simp [ws])) (h.smul a)
theorem pk_cost {c : Comp S.pk.Q S.pk.R α} {n} (h : c.QBound n) :
    (liftPk c).Cost (ws S a b) (a * n) :=
  Cost.subst (fun q => (Cost.ask _).mono (by simp [ws])) (h.smul a)

theorem firstSome_cost {Q R} {T : Type} {w : Q → ℕ} {c : T → Comp Q R (Option α)} {m}
    (h : ∀ t, (c t).Cost w m) (l : List T) :
    (firstSome c l).Cost w (l.length * m) ∧ (firstSomeN c l).Cost w (l.length * m) := by
  induction l with
  | nil => exact ⟨.pure _ _, .pure _ _⟩
  | cons t l ih =>
    constructor <;>
      refine .bind' (m := l.length * m) (h t) (fun o => ?_) (by simp [Nat.succ_mul, add_comm]) <;>
      cases o
    exacts [ih.1, .pure _ _, ih.2.map _, .pure _ _]

variable {Dcl Dpk ε} {cp cv cpk cvk : ℕ}

theorem keyGen_cost (hZ : Z.Faithful Dcl Dpk ε) (hK : S.pk.Costs cpk cvk) (seed) :
    (Z.keyGen seed).Cost (wz Z a b) (a * (S.P.keyTries * (cpk + 6))) := by
  refine .bind' (m := (List.finRange S.P.keyTries).length * (a + (a * cpk + a * 3)))
    (.bind (cost_forFin fun _ => extra_cost _) fun _ => cost_forFin fun _ => extra_cost _)
    (fun ts => lift_cost (firstSome_cost (fun i => Cost.map ?_ _) _).1) (by simp; ring_nf; omega)
  refine .bind (Weigh.hc _) fun r => ?_
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (pk_cost ((hZ.pk .. ▸ hK.prove ..).of_sample _)) fun π => ?_
        split
        exacts [.bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl, .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem checkKey_cost (hK : S.pk.Costs cpk cvk) (pk π) :
    (S.checkKey pk π).Cost (ws S a b) (a * (cvk + 4)) := by
  refine .bind' (m := a * cvk + a * 3) (Weigh.hc _) (fun r => ?_) (by simp [ws]; ring_nf; omega)
  split
  · refine .bind (pk_cost (hK.verify ..)) fun o => ?_
    split_ifs
    exacts [.bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl, .pure _ _]
  · exact .pure _ _

variable (W : S.Codec)

theorem validate_cost (hK : S.pk.Costs cpk cvk) (pk) :
    (Z.wValidate W pk).Cost (wz Z a b) (a * (cvk + 4)) := by
  unfold wValidate; split
  exacts [lift_cost (checkKey_cost hK ..), .pure _ _]

theorem blindN_cost (hZ : Z.Faithful Dcl Dpk ε) (hC : S.cl.Costs cp cv) (ck t xs rnd) :
    (Z.blindN ck t xs rnd).Cost (wz Z a b) (a * (2 + S.P.nMain + S.P.blindTries * (cp + 2))) := by
  refine .bind' (n := a + (S.P.blindTries * a + S.P.blindTries * a))
    (m := a + (S.P.nMain * a + a * (S.P.blindTries * cp)))
    (.bind (extra_cost _) fun _ => .bind (cost_forFin fun _ => extra_cost _) fun _ =>
      cost_forFin fun _ => extra_cost _) (fun ts => lift_cost ?_) (by ring_nf; omega)
  refine .bind (Weigh.hc _) fun r => ?_
  split
  swap; · exact .pure _ _
  refine .bind (cost_forFin fun i => (Weigh.hc _).map _) fun r => ?_
  split_ifs
  · exact .pure _ _
  refine cl_cost ((firstSome_cost (m := cp) (fun t => ?_) _).2.mono (by simp))
  unfold Seeding.blindAttempt
  dsimp only
  split
  swap; · exact .pure _ _
  split
  swap; · exact .pure _ _
  refine .bind (m := 0) ((hZ.cl .. ▸ hC.prove ..).of_sample _) fun π => ?_
  split
  · split_ifs <;> exact .pure _ _
  · exact .pure _ _

theorem blind_cost (hZ : Z.Faithful Dcl Dpk ε) (hC : S.cl.Costs cp cv) (ck t xs rnd) :
    (Z.wBlind W ck t xs rnd).Cost (wz Z a b) (a * (2 + S.P.nMain + S.P.blindTries * (cp + 2))) := by
  unfold wBlind; split
  exacts [(blindN_cost hZ hC ..).map _, .pure _ _]

theorem dummyBlind_cost (hC : S.cl.Costs cp cv) (ck t) :
    (S.dummyBlind ck t).Cost (ws S a b) (a * (1 + S.P.blindTries * cp)) := by
  refine .bind' (m := a * (S.P.blindTries * cp)) (Weigh.hc _) (fun r => ?_)
    (by simp [ws]; ring_nf; omega)
  split
  exacts [cl_cost (Client.retryN_cost (Dummy.qb_attempt hC ..) _), .pure _ _]

theorem respond_cost (kid t ct z) : (S.respond kid t ct z).Cost (ws S a b) a := by
  unfold respond; dsimp only; split_ifs
  exacts [.pure _ _, .bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl]

theorem evaluate_cost (hC : S.cl.Costs cp cv) (sk t r) :
    (Z.wEvaluate W sk t r).Cost (wz Z a b) (a * (cv + 2)) := by
  unfold wEvaluate; split
  swap; · exact .pure _ _
  refine (lift_cost (.bind' (m := a * cv + a) (Weigh.hc _) (fun r => ?_)
    (by simp [ws]; ring_nf; omega))).map _
  split
  swap; · exact .pure _ _
  refine .bind (cl_cost (hC.verify ..)) fun o => ?_
  split_ifs
  exacts [(respond_cost ..).map _, .pure _ _]

theorem finalize_cost (st r) : (Z.wFinalize W st r).Cost (wz Z a b) (a + S.P.nMain * b) := by
  unfold wFinalize; split
  swap; · exact .pure _ _
  refine lift_cost (.bind ?_ fun o => ?_)
  · unfold accept; split_ifs
    exacts [.pure _ _, .pure _ _, .bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl]
  · split_ifs
    exacts [(cost_forFin fun i => Weigh.hc (.h2 _ _ (st.inputs i) _)).map _, .pure _ _]

theorem simAccept_cost (kid t ct z r) : (S.simAccept kid t ct z r).Cost (ws S a b) a := by
  unfold simAccept; split_ifs
  exacts [.pure _ _, .pure _ _, .bind' (.coin _ 0) (fun _ =>
    .bind' (k := a) (Weigh.hc _) (fun _ => .pure _ 0) le_rfl) (by simp)]

theorem prf_cost (kid k t x) : (Z.wPrf W kid k t x).Cost (wz Z a b) (a + (a + b)) := by
  unfold wPrf; split
  swap; · exact .pure _ _
  refine lift_cost (.bind (Weigh.hc _) fun r => ?_)
  split
  swap; · exact .pure _ _
  refine .bind (Weigh.hc _) fun r => ?_
  dsimp only; split_ifs
  exacts [.pure _ _, (Weigh.hc _).map _]

end Weigh
open Weigh

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {a b : ℕ}

theorem w_keyFn (W : (C.suite N).Codec) (Good ck δ t x) :
    (keyFn W Good ck δ t x).Cost (wz _ a b) (a + (a + b)) := by
  unfold keyFn; split
  swap; · exact .pure _ _
  refine lift_cost (.bind (Weigh.hc _) fun r => ?_)
  split
  swap; · exact .pure _ _
  refine .bind (Weigh.hc _) fun r => ?_
  dsimp only; split_ifs
  exacts [.pure _ _, (Weigh.hc _).map _]

theorem w_loadShort (s) : (loadShort C N s).Cost (wz _ a b) (a + (a + a)) := by
  unfold loadShort; split
  · exact .pure _ _
  refine .bind (lift_cost (Weigh.hc _)) fun r => ?_
  split
  swap; · exact .pure _ _
  exact .bind' (.bind (extra_cost _) fun _ => extra_cost _) (fun _ => .pure _ 0) le_rfl

/-- A weight on strings and typed queries that charges typed ones at most as `wz a b`. -/
abbrev Under (w : TQ C N → ℕ) (a b : ℕ) : Prop := ∀ q, w (.inr q) ≤ wz (C.seeding N) a b q

theorem Under.up {w : TQ C N → ℕ} (h : Under w a b) {α} {c : (C.seeding N).M α} {n}
    (hc : c.Cost (wz _ a b) n) : (liftR c : Comp (TQ C N) (TR C N) α).Cost w n :=
  Cost.liftR (hc.mono_weight h)

theorem under_one : Under (C := C) (N := N) (fun _ => 1) 1 1 := by
  rintro ((( _ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl

/-- A block is a digest and the rest. -/
def halves : Block ≃ Digest × (Fin num(17 - digestWords) → Word) :=
  (Equiv.funUnique Unit Block).symm.trans (blockSplit num(digestWords) num(17 - digestWords) rfl)

theorem patch_eq (r : Block) (d : Digest) :
    (fun i : Fin 17 => if i.val < num(digestWords) then Hash.wordAt (encD d) i else r i) =
      halves.symm (d, (halves r).2) := by
  rw [Equiv.eq_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show (if (i.castLE (by decide) : Fin 17).val < num(digestWords) then _ else _) = _
    rw [if_pos (by simp), encD, Hash.wordAt_bytes]
    fin_cases i <;> rfl
  · show (if (Fin.natAdd num(digestWords) i : Fin 17).val < num(digestWords) then _ else _) = _
    rw [if_neg (by simp)]; rfl

theorem digest_patch (r : Block) (d : Digest) :
    Hash.digest (fun i : Fin 17 => if i.val < num(digestWords) then Hash.wordAt (encD d) i else r i) = d := by
  rw [patch_eq]; exact congrArg Prod.fst (halves.apply_symm_apply _)

section
variable {A B T : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype T] [Nonempty T]
  (e : B ≃ A × T)

theorem unif_split : PMF.uniformOfFintype B = (PMF.uniformOfFintype A).bind fun d =>
    (PMF.uniformOfFintype T).map fun t => e.symm (d, t) := by
  rw [← Sylvanite.uniform_map_equiv e.symm, Sylvanite.uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp]; rfl

theorem unif_patch : ((PMF.uniformOfFintype B).bind fun r =>
    (PMF.uniformOfFintype A).map fun d => e.symm (d, (e r).2)) = PMF.uniformOfFintype B := by
  conv_lhs => rw [unif_split e]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply, PMF.bind_const]
  rw [unif_split e]
  exact PMF.bind_comm _ _ fun t d => PMF.pure (e.symm (d, t))

theorem unif_fst : (PMF.uniformOfFintype B).map (fun r => (e r).1) = PMF.uniformOfFintype A := by
  rw [unif_split e, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply]
  exact (congrArg _ (funext fun d => PMF.map_const ..)).trans (PMF.bind_pure _)
end

theorem patch_law : ((PMF.uniformOfFintype Block).bind fun r => uniformDigest.map fun y =>
    (fun i : Fin 17 => if i.val < num(digestWords) then Hash.wordAt y i else r i)) = PMF.uniformOfFintype Block :=
  (congrArg _ (funext fun r => (PMF.map_comp ..).trans
    (congrArg (PMF.map · _) (funext (patch_eq r))))).trans (unif_patch halves)

theorem digest_rare (y : Bytes) :
    Pr (PMF.uniformOfFintype Block) (fun r => encD (Hash.digest r) = y) ≤ (2 ^ num(digestBits))⁻¹ := by
  have e : (PMF.uniformOfFintype Block).map Hash.digest = _ := unif_fst halves
  rw [← Privacy.Pr_map _ Hash.digest (encD · = y), e]
  refine (Hidden.pr_unif_unique fun a b ha hb => encD_injective (ha.trans hb.symm)).trans_eq ?_
  rw [KeyCfg.card_digest]

namespace Setting
variable (T : Setting C N) {w : TQ C N → ℕ} (h : Under w a b)

def cKey : ℕ := P.keyTries * (T.cpk + 6) + 1
def cLoad : ℕ := T.cvk + 4
def cBlind : ℕ := 2 + P.nMain + P.blindTries * (T.cp + 2)
def cEval : ℕ := T.cv + 2

include h

theorem w_keyGen (s) : (T.sch.keyGen s).Cost w (a * T.cKey) := by
  dsimp only [sch, typed]; split
  · exact .pure _ _
  refine h.up (.bind' (m := a) ((keyGen_cost T.faithful T.costPk _).map _) (fun o => ?_)
    (by rw [cKey, mul_add a, mul_one]; rfl))
  rcases o with ⟨l, _ | ⟨i, k⟩⟩
  exacts [.pure _ _, .bind' (extra_cost _) (fun _ => .pure _ 0) le_rfl]

theorem w_validate (pk r) : (T.sch.validate pk r).Cost w (a * T.cLoad) :=
  (h.up ((validate_cost T.W T.costPk _).map _)).map _

theorem w_blindEval (k t r) : (T.sch.blindEval k t r).Cost w (a * T.cEval) :=
  h.up ((evaluate_cost T.W T.costCl ..).map _)

theorem w_start (k t l) : (T.sim.start k t l).Cost w (a * T.cBlind) := by
  dsimp only [sim, clientSim]; split
  swap; · exact .pure _ _
  split_ifs
  · exact .pure _ _
  refine ((h.up (lift_cost (dummyBlind_cost T.costCl ..))).map _).mono (Nat.mul_le_mul_left _ ?_)
  show 1 + P.blindTries * T.cp ≤ 2 + P.nMain + P.blindTries * (T.cp + 2)
  rw [mul_add]; omega

theorem w_finish (st r) : (T.sim.finish st r).Cost w a := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure _ _
  dsimp only [sim, clientSim]; split
  exacts [.pure _ _, (h.up (lift_cost (simAccept_cost ..))).map _]

theorem w_point (k t x) : (T.lst.point k t x).Cost w (a * 2) := by
  dsimp only [lst, lastT]; split
  swap; · exact .pure _ _
  refine h.up (lift_cost (.bind' (m := a) (Weigh.hc _) (fun r => ?_) (by simp [ws]; omega)))
  split
  swap; · exact .pure _ _
  exact .bind' (Weigh.hc _) (fun _ => .pure _ 0) le_rfl

theorem w_permit (r t n) : (T.lst.permit r t n).Cost w a := by
  dsimp only [lst, lastT]; split
  swap; · exact .pure _ _
  split_ifs
  exacts [.pure _ _, (h.up (lift_cost (Weigh.hc _))).map _]

theorem w_reply (st) : ((echo T.W T.Good).reply st).Cost w a := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  exacts [.pure _ _, h.up ((lift_cost (respond_cost ..)).map _)]

theorem w_again (pk t r resp) :
    ((echo T.W T.Good).again pk t r resp).Cost w (a * (T.cLoad + T.cEval)) := by
  refine (h.up ?_).map _
  unfold again; split
  swap; · exact .pure _ _
  refine .bind' (m := a + a * T.cv) (validate_cost T.W T.costPk _) (fun o => ?_)
    (by simp only [cLoad, cEval]; ring_nf; omega)
  split
  swap; · exact .pure _ _
  refine lift_cost (.bind (Weigh.hc _) fun r => ?_)
  split
  exacts [(cl_cost (T.costCl.verify ..)).map _, .pure _ _]

omit h

theorem qb_point (k t x) : (T.lst.point k t x).QBound 2 := T.w_point under_one k t x
theorem qb_permit (r t n) : (T.lst.permit r t n).QBound 1 := T.w_permit under_one r t n
theorem qb_reply (st) : ((echo T.W T.Good).reply st).QBound 1 := T.w_reply under_one st
theorem qb_again (pk t r resp) :
    ((echo T.W T.Good).again pk t r resp).QBound (T.cLoad + T.cEval) := by
  simpa using T.w_again under_one pk t r resp

theorem lastCosts {e} (he : T.cLoad + T.cEval ≤ e) :
    T.sch.LastCosts T.lst T.sim (echo T.W T.Good) 0 e 3 where
  name _ := .pure _ _
  point _ _ _ := (T.qb_point ..).mono (by omega)
  permit _ _ _ := (T.qb_permit ..).mono (by omega)
  verdict _ _ _ _ _ := .pure _ _
  reply _ := (T.qb_reply _).mono (by simp only [cLoad] at he; omega)
  again _ _ _ _ := (T.qb_again ..).mono he

theorem costs : T.sch.Costs T.sim T.cKey T.cLoad T.cBlind T.cEval (P.nMain + 1) 3 where
  derive _ _ := ((Cost.ask _).map _).map _
  keyGen s := by simpa using T.w_keyGen under_one s
  upkeep _ := .pure _ _
  validate pk r := by simpa using T.w_validate under_one pk r
  shorten pk := by
    dsimp only [sch, typed]; split
    · exact .pure _ _
    refine .bind' (m := 1) (under_one.up (lift_cost (Weigh.hc _))) (fun r => ?_)
      (by simp [ws, cLoad])
    split
    exacts [((Cost.ask _).map _).map _, .pure _ _]
  stored sh r := ((under_one.up ((w_loadShort sh).map _)).map _).mono (by simp [cLoad])
  blind k t xs := .bind' (.coin _ 0) (fun _ => (under_one.up
    (blind_cost T.W T.faithful T.costCl ..)).map _) (by simp [cBlind]; rfl)
  start k t l := by simpa using T.w_start under_one k t l
  blindEval k t r := by simpa using T.w_blindEval under_one k t r
  finalize st r := by
    cases st
    · exact .pure _ _
    · exact ((under_one.up ((finalize_cost T.W ..).map _)).map _).mono (by rw [mul_one, add_comm]; rfl)
  finish st r := (T.w_finish under_one st r).mono (by omega)
  evaluate _ _ _ := (under_one.up ((prf_cost T.W ..).map _)).map _
  verify _ _ _ _ := under_one.up ((prf_cost T.W ..).map _)
  xfn _ _ _ _ := under_one.up (w_keyFn ..)
  fn pk r t x := by
    refine under_one.up (.bind' (m := 3) (validate_cost T.W T.costPk _) (fun o => ?_)
      (by simp [cLoad]))
    split
    exacts [w_keyFn .., .pure _ _]

theorem under_touch : Under (T.sch.touch T.lst isH2) 0 1 := by
  rintro ((( _ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl

theorem apart : T.sch.Apart T.lst T.sim isH2 where
  keyGen s := by simpa using T.w_keyGen T.under_touch s
  name _ := .pure _ _
  upkeep _ := .pure _ _
  blindEval k t r := by simpa using T.w_blindEval T.under_touch k t r
  validate pk r := by simpa using T.w_validate T.under_touch pk r
  start k t l := by simpa using T.w_start T.under_touch k t l
  finish := T.w_finish T.under_touch
  point := T.w_point T.under_touch
  permit := T.w_permit T.under_touch
  verdict _ _ _ _ _ := .pure _ _
  parse q hq := by
    rcases q with b | q
    exacts [rfl, absurd hq (by simp [lastT])]

omit T in
theorem unif_str [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)] (s : Bytes) :
    unif (TR C N) (.inl s) = PMF.uniformOfFintype Block := by
  have (i j : Fintype Block) (n m : Nonempty Block) :
      @PMF.uniformOfFintype _ i n = @PMF.uniformOfFintype _ j m := by cases Subsingleton.elim i j; rfl
  exact this ..

theorem patch [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)] :
    T.sch.Patch T.lst (2 ^ num(digestBits))⁻¹ where
  law q hq := by
    rcases q with s | q
    · rw [unif_str]; exact patch_law
    · exact absurd hq (by simp [lastT])
  out q r hq y hy := by
    rcases q with s | q
    · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact congrArg encD (digest_patch r d)
    · exact absurd hq (by simp [lastT])
  rare q hq y := by
    rcases q with s | q
    · rw [unif_str]; exact digest_rare y
    · exact absurd hq (by simp [lastT])

end Setting

theorem Scheme.Costs.weaken {Q R Leak} {S : Scheme Q R Leak} {X : S.ClientSim} {k l b e f v k' l' b' e' f' v'}
    (h : S.Costs X k l b e f v) (hk : k ≤ k') (hl : l ≤ l') (hb : b ≤ b') (he : e ≤ e')
    (hf : f ≤ f') (hv : v ≤ v') : S.Costs X k' l' b' e' f' v' where
  derive := h.derive
  keyGen s := (h.keyGen s).mono hk
  upkeep s := (h.upkeep s).mono hk
  validate _ _ := (h.validate ..).mono hl
  shorten _ := (h.shorten ..).mono hl
  stored _ _ := (h.stored ..).mono hl
  blind _ _ _ := (h.blind ..).mono hb
  start _ _ _ := (h.start ..).mono hb
  blindEval _ _ _ := (h.blindEval ..).mono he
  finalize _ _ := (h.finalize ..).mono hf
  finish _ _ := (h.finish ..).mono hf
  evaluate _ _ _ := (h.evaluate ..).mono hv
  verify _ _ _ _ := (h.verify ..).mono hv
  xfn _ _ _ _ := (h.xfn ..).mono hv
  fn _ _ _ _ := (h.fn ..).mono (add_le_add hl hv)

end Sylvanite.Final

namespace Sylvanite.Suites
open Final

protected theorem _root_.Sylvanite.SuiteId.costs (s : SuiteId) : s.setting.sch.Costs s.setting.sim (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) (s.P.nMain + 1) 3 :=
  s.setting.costs.weaken (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) le_rfl

protected theorem _root_.Sylvanite.SuiteId.lastCosts (s : SuiteId) : s.setting.sch.LastCosts s.setting.lst s.setting.sim
    (echo s.setting.W s.setting.Good) 0 (2 ^ 10) 3 := s.setting.lastCosts (by cases s <;> decide +kernel)

end Sylvanite.Suites
