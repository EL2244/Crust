import Sylvanite.Proof.Math.Leak.Defined
import Sylvanite.Proof.Math.Quantum.QDefined
import Sylvanite.Proof.Math.Leak.QExtraMain
import Sylvanite.Proof.Math.Leak.Asks
/-! Liveness in the server games against quantum adversaries that see the leakage of the code. -/
open ENNReal
open Function (partialInv)
namespace Sylvanite.Final
open Model Privacy Suite Seeding Quantum Bridge Scheme
open _root_.Sylvanite.Comp hiding pure

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type} {S : Scheme Q R Leak}
  {tired : Leak → Bool}

variable (S) in
/-- As `Once`, but a test of an output may make two such queries. -/
structure Twice (w : Q → ℕ) : Prop where
  le : ∀ q, w q ≤ 1
  keyGen : ∀ s, (S.keyGen s).Cost w 0
  upkeep : ∀ k, (S.upkeep k).Cost w 0
  validate : ∀ pk r, (S.validate pk r).Cost w 0
  finalize : ∀ st r, (S.finalize st r).Cost w 0
  blind : ∀ k t xs, (S.blind k t xs).Cost w 1
  blindEval : ∀ k t r, (S.blindEval k t r).Cost w 1
  evaluate : ∀ k t x, (S.evaluate k t x).Cost w 1
  verify : ∀ k t x y, (S.verify k t x y).Cost w 2

theorem Twice.full {w ok} (h : S.Twice w) (a : S.fresh.Admits ok)
    {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN}
    (b : SrvBound A qH qK qU qE qF qV qS qN) {qT} (l : Lite w A qT) :
    (serve (S.fresh.full ok tired) A {}).Cost (Sum.elim M.cost w)
      (qT + (qE + 2 * qF + 2 * qV + (S.nOut + 2) * qS)) := by
  have on : ∀ {γ} (s : S.fresh.Servers) (i) (d : γ) c n, (∀ a b, (c a b).Cost w n) →
      (S.fresh.onKey s i d c).Cost w n := fun s i d c n hc => by
    unfold Scheme.onKey; split
    exacts [(hc _ _).map _, .pure ..]
  have rq : ∀ sk pk t xs, (S.fresh.request sk pk t xs).Cost w 1 := fun sk pk t xs =>
    (h.validate ..).bind0 fun | (_, none) => .pure .. | (_, some _) => (h.blind ..).map _
  have sv : ∀ q s, (S.fresh.servers q s).Cost w (q.wEval + q.wValue + 2 * q.wCheck + 2 * q.wSession) := by
    intro q s
    cases q <;> simp only [servers, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession]
    case key src =>
      refine Cost.bind0 ?_ ?_
      · rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
        · exact (Cost.coin _ _).map _
        · split_ifs
          exacts [.pure .., (Cost.coin _ 0).bind0 fun _ => (Cost.coin _ 0).bind0 fun _ => .pure ..]
      rintro ⟨_ | seed, s⟩
      exacts [.pure .., (h.keyGen _).bind0 fun _ => .pure ..]
    case corrupt => exact on _ _ _ _ _ fun _ _ => .pure ..
    case upkeep => exact on _ _ _ _ _ fun _ _ => (h.upkeep _).map _
    case eval => exact on _ _ _ _ _ fun _ _ => (h.blindEval ..).map _
    case value => exact on _ _ _ _ _ fun _ _ => (h.evaluate ..).map _
    case check => exact on _ _ _ _ _ fun _ _ => (h.verify ..).map _
    case session =>
      refine on _ _ _ _ _ fun _ _ => Cost.map ((rq ..).bind (m := 1) ?_) _
      rintro ⟨_, _ | ⟨req, st⟩⟩
      · exact .pure ..
      refine (h.blindEval ..).bind (m := 0) ?_
      rintro ⟨_, _ | r⟩
      exacts [.pure .., (h.finalize ..).bind0 fun _ => .pure ..]
    case start => exact ((on _ _ _ _ _ fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..).mono (by simp)
    case finish =>
      split
      exacts [(h.finalize ..).map _, .pure ..]
  have p : ∀ sk t xs, (S.fresh.probe sk t xs).Cost w xs.length := fun sk t xs => by
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih =>
      refine (h.evaluate ..).bind' (m := xs.length) (fun r => ?_) (by simp; omega)
      split_ifs
      exacts [.pure .., ih]
  have se : ∀ q s, (S.fresh.search ok q s).Cost w (q.wValue + S.nOut * q.wSession) := fun q s => by
    unfold search
    split
    swap; · exact .pure ..
    rename_i i t xs e
    rcases s.keys.getD i none with _ | k
    · exact .pure ..
    refine ((p ..).map _).mono ?_
    cases q <;> simp only [points, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at e <;> obtain ⟨o, rfl, rfl, rfl⟩ := e
    · simp [Srv.wValue]
    all_goals exact (a.len _ _ o).le.trans (by simp [Srv.wSession, Srv.wValue, fresh])
  refine Cost.sim ?_ (Cost.add l (((b.eval.add (b.value.smul 2)).add (b.check.smul 2)).add
    (b.session.smul (S.nOut + 2)))) _
  rintro ((e | q) | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map ((Cost.ask (w := Sum.elim M.cost w) (.inr q)).mono (by simp)) _
  · exact (Cost.liftR (w := Sum.elim M.cost w) ((sv q _).bind fun _ => (se q _).map _)).mono
      (by simp [add_mul]; omega)

end Scheme

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {L : N.Shows}
  {M : Reg Bytes} {f b t : ℕ}

theorem Setting.twice_leak (hL : L.Ok) : (T.SL L).Twice (wTag C N) := by
  have o := once_attempts T.W T.Good
  have lr : ∀ {α n} {c : (C.seeding N).M α}, c.Cost (Sum.elim wHt fun _ => 0) n →
      Cost (R := TR C N) (wTag C N) (liftR c) n := fun h => Cost.liftR h
  have hs : ∀ (q : (C.suite N).HQ) {n}, wHt (S := C.suite N) (.inl q) ≤ n → (hash q).Cost wHt n :=
    fun q _ h => (Cost.ask (w := wHt) (.inl q)).mono h
  have kg : ∀ s, ((C.seeding N).keyGen s).Cost (Sum.elim wHt fun _ => 0) 0 := fun s =>
    (cost_keyGen_pt _).mono_weight (by
      rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> simp [wHt, wPt])
  have prf : ∀ kid k t x, ((C.seeding N).wPrf T.W kid k t x).Cost (Sum.elim wHt fun _ => 0) 1 := by
    intro kid k t x
    unfold wPrf; split
    swap; · exact .pure ..
    refine tag_lift (.bind (m := 0) (hs _ le_rfl) fun r => ?_)
    dsimp only; split
    · refine .bind0 (hs _ le_rfl) fun _ => ?_
      split_ifs
      exacts [.pure .., (hs _ le_rfl).map _]
    · exact .pure ..
  refine ⟨wTag_le, fun s => ?_, fun k => .map (lr (Leak.cost_upkeep hL (a := 0) (fun _ => le_rfl) kg)) _,
    fun b r => .of_mapped (T.validate_leak .. ▸ o.validate b r),
    fun st r => .of_mapped (T.finalize_leak .. ▸ o.finalize st r),
    fun k t xs => .of_mapped (T.blind_leak hL .. ▸ o.blind k t xs),
    fun k t r => .of_mapped (T.blindEval_leak .. ▸ o.blindEval k t r), fun k t x => .map (lr ?_) _,
    fun k t x y => lr (Leak.cost_verify T.W (a := 1) (fun _ _ => le_rfl) (prf ..))⟩
  · simp only [Setting.SL, typed]
    split
    · exact .pure _ _
    refine lr (.bind0 (Leak.cost_keyGenLoad hL (a := 0) (fun _ => le_rfl) (kg _)) ?_)
    rintro ⟨_, _ | ⟨_, _⟩⟩
    exacts [.pure _ _, .bind0 (Cost.ask (w := Sum.elim wHt fun _ => 0) (.inr _)) fun _ => .pure _ _]
  · simp only [Leak.parties, Leak.evaluate]
    split
    swap; · exact .pure ..
    refine tag_lift (.bind (m := 0) (hs _ le_rfl) fun r => ?_)
    split
    swap; · exact .pure ..
    split
    swap; · exact .pure ..
    refine .bind0 (hs _ le_rfl) fun _ => ?_
    split_ifs
    exacts [.pure .., .pure .., (hs _ le_rfl).map _]

theorem Setting.q_failingL {b' b'' f' t'} (c : T.LeakCores L b') (c₀ : T.ClientCores b'')
    (r : T.Rates f' t') (l : T.QLive f b t)
    (kdf : (T.SL L).KdfCore (T.qmodel M) fun T u => (8 * u * (T + u) : ℕ) / 2 ^ num(digestBits / 2))
    (A : (Qrom M).Adv Srv (Srv.Ans Leak.Shown) Unit) (n U z) (a : AtServers A n) (hU : n.work ≤ U)
    (hz₀ : Lite tagKind A z) :
    (scheme T.W (Leak.parties L T.W) T.Good T.β).real
      ((scheme T.W (Leak.parties L T.W) T.Good T.β).failing T.ok A) true ≤
      qfailBound b t n (Count.tags { n with hash := z } P.nMain + n.check) U := by
  obtain ⟨cF, hF, hC⟩ := c.costs
  obtain ⟨_, -, hC₀⟩ := c₀.costs
  obtain ⟨zk, u, hz, hu, hf⟩ := l.fails
  have hp := l.num.2.2.2.2.2.2.2.2
  have cl : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls (upA T.β.lower askStr A) w m :=
    fun h => .upA (h.mono_weight (by simp))
  have bd : SrvBound (upA T.β.lower askStr A) n.hash n.key n.upkeep n.eval n.value n.check n.session
      n.close := ⟨a.hash.upA askStr_qbound, cl a.key, cl a.upkeep, cl a.eval, cl a.value,
    cl a.check, cl a.session, cl a.close⟩
  have e : (scheme T.W (Leak.parties L T.W) T.Good T.β).failing T.ok A =
      downA T.β.lower ((T.SL L).failing T.ok (upA T.β.lower askStr A)) := by
    rw [failing, failing, downA_map, downA_wrap, downA_upA (askStr_lower T.β)]
    congr 2
  rw [e, scheme, real_down]
  have kd := (kdf ((T.SL L).failing T.ok (upA T.β.lower askStr A)) n.hash n.key
    ((Hashes.wrap (w := fun _ => 0) (m := 0) (fun q _ => (Hashes.call q).map _) bd.hash
      (Calls.zero _) _).map _) ((Calls.wrap (fun q _ => (Calls.call _ q).map _) bd.key _).map _)
    (· = true)).1
  rw [pr_true_eq, pr_true_eq] at kd
  obtain ⟨W, hW⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W, W = _ := ⟨_, rfl⟩
  obtain ⟨w1, w2, -⟩ :=
    Setting.fail_workL (m := (T.SL L).fresh.nOut) hU hF (c.main.2.trans (by norm_num)) hW hW'
  have hb : P.blindTries ≠ 0 := c.tries.ne'
  have hK : Pr ((T.qmodel M).run (hon T.sch.fresh.make)) (·.2 = none) ≤ 1 / 2 ^ 230 := by
    rw [run_hon_qrom]; exact r.key
  have lz : Lite (M := T.qmodel M) (wTag C N) (upA T.β.lower askStr A) z := by
    refine Cost.subst ?_ hz₀
    rintro (((_ | _) | b) | g)
    iterate 2 exact Cost.ask _
    exacts [Lite.hon (Cost.ask _), Cost.ask _]
  have tg := T.q_tag l.tag (((Setting.twice_leak c.ok).full (tired := (·.1 != 0)) T.admitsL bd lz).map (·.2.bad))
  have m := failing_le' hC.fresh bd (T.qpointwise M) (fresh_fresh _) T.admitsL
    (fun H o => T.defLawsL c o (T.defLaws c.lens r.uncut r.yields hb o))
    ((T.keyFailL c.ok (T.qpointwise M)).trans hK)
    (T.tiredCoreL c.ok hC.blind (T.q_tiredCore hb hf hC₀.blind))
    (zero_fresh (Leak.q_zeroCore T.permits_leak hp M))
    (le_of_eq_of_le (by simp only [T.tagJudgeL]; rfl) tg) hW hW'
  beta_reduce at m
  rw [Count.work] at hU
  have k1 : ((8 * n.key * (n.hash + n.key) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ n.key * (16 * U / 2 ^ num(digestBits / 2)) := by
    rw [← mul_div_assoc]; gcongr
    exact_mod_cast (by nlinarith : 8 * n.key * (n.hash + n.key) ≤ n.key * (16 * U))
  have k2 : z + (n.eval + 2 * n.value + 2 * n.check + ((T.SL L).nOut + 2) * n.session) + 1 =
      Count.tags { n with hash := z } P.nMain + n.check := by
    change _ + (_ + (P.nMain + 2) * _) + 1 = _; simp only [Count.tags]; omega
  rw [k2, Nat.cast_one, one_mul] at m
  refine kd.trans ((add_le_add m k1).trans (qfail_num (by omega) ?_
    (by rw [Claim.zeroBound]; gcongr)))
  rcases Nat.eq_zero_or_pos n.session with z | z
  · simp [z]
  · exact mul_le_mul_right (qwornErr_le hz hu l (by omega)) _

end Sylvanite.Final
